import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31710 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 128105521160357) (lf 9371873840927309676616) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 1157560360003092588) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826572574799) (lf 129753781469226) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1215997190170869775) (lf 8855220867485170778140) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 7583703057) (lf 1157532865501102088) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 111060070252556) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204310192311) (lf 129755928952906) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447000599) (lf 7379535391378320605224) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825541145) (lf 1157562553120800788) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 765702099425329174) (lf 8120901719) (lf 8120901719)) (lf 1056881)) (node (node (lf 34636696838159) (lf 9372026949020989390894) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819226783) (lf 1157533967294447658) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 6567806592340562624548) (lf 17114587355) (lf 17114587355)) (lf 3359035))) (node (node (node (lf 1188989886728962057) (lf 3539327) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12684976293) (lf 9372081008709192351820) (lf 12684976293) (lf 12684976293)) (node (lf 1486237360290627659) (lf 84671522357256) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129856946281) (lf 9224254840246463135794) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113811198697607) (lf 8855419025868775440412) (lf 113811198697607) (lf 113811198697607)) (node (lf 12550840499) (lf 725164211797442572) (lf 12550840499) (lf 12550840499)) (node (lf 8781650092016033906830) (lf 7231925395697705566222) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056315) (lf 137454792163436) (lf 2056315) (lf 2056315))) (node (node (lf 2080612379) (lf 8855392010868080934952) (lf 2080612379) (lf 2080612379)) (node (lf 67624193450011) (lf 141303619682326) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711884953) (lf 11408850966) (lf 16711884953) (lf 16711884953)) (lf 3326217)) (node (node (lf 270365) (lf 9371783759039157452854) (lf 270365) (lf 270365)) (node (lf 2105535) (lf 1157552659529269298) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 9224263839749136498724) (lf 1826977) (lf 1826977)) (lf 3211591))) (node (node (node (lf 9597722763) (lf 9371864802941729341456) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877562298508) (lf 9150666041026793046100) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 100344827939109294114897932) (lf 97865662087176) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056439) (lf 137450899849266) (lf 2056439) (lf 2056439))) (node (node (lf 114908697059469) (lf 7600896314765679738910) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973625493) (lf 1157562552583929868) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948553) (lf 9224443971639603740686) (lf 16174948553) (lf 16174948553)) (lf 16846119099)) (node (node (lf 120407194820747) (lf 7379517380278345973806) (lf 120407194820747) (lf 120407194820747)) (node (lf 138001260109995) (lf 1157555956453589018) (lf 138001260109995) (lf 138001260109995)) (node (lf 1126021967399051418) (lf 1062960569982205974) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3424537)) (node (node (lf 1324087980348211239) (lf 9150666024534118629430) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 178126521434181) (lf 1157562556342026308) (lf 178126521434181) (lf 178126521434181)) (node (lf 1621357445551554600) (lf 9224137740059081523238) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391829))) (node (node (node (lf 147339658625037) (lf 9371846792941266337816) (lf 147339658625037) (lf 147339658625037)) (node (lf 131404458746027) (lf 9372081016405773746266) (lf 131404458746027) (lf 131404458746027)) (node (lf 8707854109071898132620) (lf 134149546344456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023543) (lf 9224416979728653418564) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 9298140884738121613342) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 1157560353694859278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990910679573102740) (lf 93468420816916) (lf 990910679573102740) (lf 990910679573102740)) (lf 2089087)) (node (node (lf 85837127663781805736280076) (lf 9150485876150976970798) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2072765) (lf 765703206922960934) (lf 2072765) (lf 2072765)) (node (lf 14832853149) (lf 93468823470106) (lf 14832853149) (lf 14832853149)) (lf 3326245)) (node (node (lf 57727112241161) (lf 8043744288718243676218) (lf 57727112241161) (lf 57727112241161)) (node (lf 117661570236615) (lf 1157559258209747018) (lf 117661570236615) (lf 117661570236615)) (node (lf 909387) (lf 7453286339975785627690) (lf 909387) (lf 909387)) (lf 3342697)))) (node (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123428) (lf 9150548940839411433544) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455598217) (lf 1157562559160598638) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735087) (lf 137450362978346) (lf 8523735087) (lf 8523735087))) (node (node (lf 96216999387275) (lf 8043618171436002656284) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686383) (lf 17248092168) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 137448349712396) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306077785) (lf 137452510462026) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13745439023113) (lf 9297996775047603634216) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639145) (lf 141298384551958) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 11006148630) (lf 8120901705) (lf 8120901705)) (lf 2105585)) (node (node (lf 86441664369572614550798350) (lf 9371765743541136310324) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516153) (lf 17248370730) (lf 516153) (lf 516153)) (node (lf 17114587343) (lf 8707628904894762926116) (lf 17114587343) (lf 17114587343)) (lf 3408193))) (node (node (node (lf 92919001325703) (lf 9371648630159615164432) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906349227) (lf 9298122896727891165262) (lf 15906349227) (lf 15906349227)) (node (lf 119860593524939) (lf 90169080578056) (lf 119860593524939) (lf 119860593524939)) (node (lf 111225898279995991730552880) (lf 8781541989675883348018) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7600842263877932630150) (lf 9372026939125384740892) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 1157516373094875148) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965261) (lf 9224173755661961019406) (lf 7583965261) (lf 7583965261)) (node (lf 8389615707) (lf 137455329034356) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 9298140890235679752232) (lf 6107144219) (lf 6107144219)) (node (lf 67623924883483) (lf 1157516374034399258) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626341195803) (lf 909824986230177814) (lf 67626341195803) (lf 67626341195803)) (lf 3293453)) (node (node (lf 1319069) (lf 9371864823832450269238) (lf 1319069) (lf 1319069)) (node (lf 2105533) (lf 1157560356110778418) (lf 2105533) (lf 2105533)) (node (lf 1810593) (lf 9224281854147646013476) (lf 1810593) (lf 1810593)) (lf 3342663))) (node (node (node (lf 10403045515) (lf 9372062961325334003728) (lf 10403045515) (lf 10403045515)) (node (lf 61026049810471) (lf 9150566962934502342742) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793849541) (lf 107761266884616) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 9224434984231558283314) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850316) (lf 9297996769550045495326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702859460757) (lf 1157516373229092878) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995510293) (lf 9932292116) (lf 51132995510293) (lf 51132995510293)) (lf 68727732084797)) (node (node (lf 981886983952629915) (lf 8855256906177794457646) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150620029082) (lf 1157516374705487908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869909) (lf 15972810774) (lf 6241869909) (lf 6241869909)) (lf 3375389)) (node (node (lf 100617059377319) (lf 8043681238323460374586) (lf 100617059377319) (lf 100617059377319)) (node (lf 13691846853) (lf 1157552660871446598) (lf 13691846853) (lf 13691846853)) (node (lf 132506789159081) (lf 8781451911086266007590) (lf 132506789159081) (lf 132506789159081)) (lf 3359067))) (node (node (node (lf 112710479093899) (lf 9371909843336049639448) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384938639) (lf 9372081032898448162936) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556295) (lf 8781713103371979554824) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826975031351) (lf 9224281872839343685702) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108525703317) (lf 9372080983420424912926) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802505322663) (lf 725164212334313492) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907479) (lf 97866467393556) (lf 65427317907479) (lf 65427317907479)) (lf 115457138711704186097745982)) (node (node (lf 121506572230797) (lf 7896134300734210031662) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341883) (lf 1157533967026012198) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 107762474844186) (lf 16980353229) (lf 16980353229)) (lf 3260711)) (node (node (lf 97318121824421) (lf 8855419042361449857082) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 17248911468) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 8781451913285289263146) (lf 614443) (lf 614443)) (lf 3457393)))) (node (node (node (node (lf 891803995215036551) (lf 3473789) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 163831125229611) (lf 9372026963314640552008) (lf 163831125229611) (lf 163831125229611)) (node (lf 128107668906121) (lf 7453115184498247565320) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507191861423) (lf 9076870034442821681194) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113809185431687) (lf 9371783744745506291740) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879653521) (lf 1157555955245629448) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491847) (lf 1125977980355657742) (lf 131406606491847) (lf 131406606491847)) (node (lf 113643749955258445145505848) (lf 9224444004624952574026) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 101715094446217) (lf 8043681228427855724584) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 111061479538710) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 11140382742) (lf 14564384969) (lf 14564384969)) (lf 3449251)) (node (node (lf 122608365592719) (lf 9371864822732938641460) (lf 122608365592719) (lf 122608365592719)) (node (lf 499761) (lf 1157562554597195818) (lf 499761) (lf 499761)) (node (lf 778329) (lf 7453286336677250744356) (lf 778329) (lf 778329)) (lf 3522881))) (node (node (node (lf 110511187435657) (lf 7600842263873569800208) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906250893) (lf 9298140911126400680014) (lf 15906250893) (lf 15906250893)) (node (lf 1679437) (lf 91268592222216) (lf 1679437) (lf 1679437)) (node (lf 132507192074417) (lf 8781560004074392862770) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9346855575561) (lf 7379481342685233922078) (lf 9346855575561) (lf 9346855575561)) (node (lf 93089501971846011145191444) (lf 1157536164304470028) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7583965201) (lf 111060204470286) (lf 7583965201) (lf 7583965201)) (lf 8523833403)) (node (node (lf 50031738740763) (lf 9298275998224501112872) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648923) (lf 1157522971104264218) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139083) (lf 909834881834975254) (lf 138003542139083) (lf 138003542139083)) (lf 3375377)) (node (node (lf 160532187643941) (lf 9371873831031705026614) (lf 160532187643941) (lf 160532187643941)) (node (lf 1450145) (lf 1157536168062566468) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 134151425392676) (lf 2105553) (lf 2105553)) (lf 3490121))) (node (node (node (lf 13624369291) (lf 9371648634557661675544) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510375) (lf 9372026971011221946454) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849485) (lf 111059801817096) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727329169461) (lf 111063828348996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221205) (lf 9371864810638310735902) (lf 221205) (lf 221205)) (node (lf 9002857885867424759956) (lf 1157532865903755278) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262711230484) (lf 84672327663636) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 114852675792889672658419772)) (node (node (lf 15944730714125) (lf 7600896323561772761134) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107771) (lf 909817295487451172) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 1126029657402867734) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 819750800968704134) (lf 9371864826031473524794) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 47834058006599) (lf 1157560357452955718) (lf 47834058006599) (lf 47834058006599)) (node (lf 131957033337000) (lf 8781559997477323096102) (lf 131957033337000) (lf 131957033337000)) (lf 3408225))) (node (node (node (lf 13758505101) (lf 6862900449926877265948) (lf 13758505101) (lf 13758505101)) (node (lf 8781442908838841073806) (lf 137449759055994) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197556239) (lf 9395421196) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114800375) (lf 134153707094086) (lf 17114800375) (lf 17114800375))) (node (node (lf 116558702772373) (lf 9150368779262130241576) (lf 116558702772373) (lf 116558702772373)) (node (lf 1107986675685277862) (lf 1157522970701611028) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135804250415303) (lf 127553281785876) (lf 135804250415303) (lf 135804250415303)) (lf 140204310388959)) (node (node (lf 8117414157133615890572) (lf 9298113871936450363438) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523341855) (lf 1157552658723962918) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 129752707727386) (lf 6376087583) (lf 6376087583)) (lf 3457321)) (node (node (lf 97318121824393) (lf 9298239979323086733370) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 17249026170) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091597) (lf 8560181056392919564330) (lf 139104396091597) (lf 139104396091597)) (lf 3252619)))) (node (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (node (lf 102266259726474) (lf 9371900864724097204300) (lf 102266259726474) (lf 102266259726474)) (node (lf 8560262138234951729288) (lf 9224038644374604775432) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957436039342) (lf 7453367409167124955186) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 113810124955787) (lf 8043708243428550230044) (lf 113810124955787) (lf 113810124955787)) (node (lf 32439284441139) (lf 1125988426656464904) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 93468018163726) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136904835801273) (lf 137454523727976) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 972878685320454292) (lf 9371864816135868874792) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16711622809) (lf 127554154201110) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 801734195516096534) (lf 16711885013) (lf 16711885013)) (lf 3383707)) (node (node (lf 8191210140627843104910) (lf 9372062981116543303732) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564861) (lf 909824989921361970) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 107763145932836) (lf 1827037) (lf 1827037)) (lf 3227973))) (node (node (node (lf 900803498022609030) (lf 8043618164838932889616) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 846773498378748044) (lf 9372062995410194464846) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 44535388872717) (lf 7305676339897124077576) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818463007429755056) (lf 129754318340146) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 82209907429036952849072140) (lf 9371756724247253647390) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101716973740197) (lf 1157554856002420748) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448465) (lf 130851414065166) (lf 14027448465) (lf 14027448465)) (lf 140204713140443)) (node (node (lf 120407194837147) (lf 9150395804158429397038) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 10805788698) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003676356763) (lf 13288128534) (lf 138003676356763) (lf 138003676356763)) (lf 3490065)) (node (node (lf 12148088997) (lf 9150548930943806783542) (lf 12148088997) (lf 12148088997)) (node (lf 1613893) (lf 1157554859760517188) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 9224434976534976888868) (lf 66528037642313) (lf 66528037642313)) (lf 3391821))) (node (node (node (lf 42333143965709) (lf 7379481339386699038744) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105904807) (lf 9298239996915272777818) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306960629957) (lf 9224281838754483224584) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104933028053) (lf 129755526299716) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 417819) (lf 8043744273325080887326) (lf 417819) (lf 417819)) (node (lf 30239992635415) (lf 17248141326) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 8707610881700160389140) (lf 134705007206597) (lf 134705007206597)) (lf 139105067180253)) (node (node (lf 51131384569877) (lf 9371783754641110941742) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548475) (lf 1157552658589745188) (lf 1548475) (lf 1548475)) (node (lf 8389369885) (lf 6567788572444494970906) (lf 8389369885) (lf 8389369885)) (lf 3522847)) (node (node (lf 100067236438150) (lf 9298086856935755857978) (lf 100067236438150) (lf 100067236438150)) (node (lf 118211393167559) (lf 1157552661139882058) (lf 118211393167559) (lf 118211393167559)) (node (lf 1007725) (lf 8781713119864653971494) (lf 1007725) (lf 1007725)) (lf 3514795))) (node (node (node (lf 25840603766799) (lf 8043537106642709839900) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 1157509775756574728) (lf 3288719377) (lf 3288719377)) (node (lf 61029271330831) (lf 7453286323483111211020) (lf 61029271330831) (lf 61029271330831)) (node (lf 136905775308983) (lf 8781713137456840015942) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 2080579607) (lf 7896026211044618059816) (lf 2080579607) (lf 2080579607)) (node (lf 3825655833) (lf 1157554856539291668) (lf 3825655833) (lf 3825655833)) (node (lf 135254427492550) (lf 747682203089190934) (lf 135254427492550) (lf 135254427492550)) (lf 2105473)) (node (node (lf 52228882915351) (lf 9371909855430677545006) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325179) (lf 1157560355305472038) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 6567788577942053109796) (lf 6375989279) (lf 6375989279)) (lf 3359023)) (node (node (lf 128104447402121) (lf 9372080998813587701818) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614661) (lf 1157560359734657128) (lf 114912455614661) (lf 114912455614661)) (node (lf 138554573168844) (lf 8707773023381373927466) (lf 138554573168844) (lf 138554573168844)) (lf 3408249))))) (node (node (node (node (node (lf 1130630) (lf 3539321) (lf 1130630) (lf 1130630)) (node (lf 128104447385737) (lf 8855392028460266979400) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 1157562559026380908) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826572574767) (lf 130853293113386) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1216014783430656015) (lf 9371729701549977747484) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1450159) (lf 1157533965012746248) (lf 1450159) (lf 1450159)) (node (lf 131405666967751) (lf 127552744914956) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144050661371592886) (lf 130855440597066) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 5838921751) (lf 8043618178033072422952) (lf 5838921751) (lf 5838921751)) (node (lf 8120639529) (lf 88521021014038) (lf 8120639529) (lf 8120639529)) (node (lf 5973401625) (lf 801730896981164054) (lf 5973401625) (lf 5973401625)) (lf 2105599)) (node (node (lf 52228882882575) (lf 9298276001523035996206) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 909820594022334506) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 7305676355290286866468) (lf 14967070879) (lf 14967070879)) (lf 3391803))) (node (node (node (lf 84122371432583) (lf 9371630615761105649680) (lf 84122371432583) (lf 84122371432583)) (node (lf 11476967565) (lf 8043744299713359953998) (lf 11476967565) (lf 11476967565)) (node (lf 120410416455883) (lf 9224065665972369047560) (lf 120410416455883) (lf 120410416455883)) (node (lf 111225898279995991999184976) (lf 7453376416366379712562) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 113811198828687) (lf 9150566931048665137180) (lf 113811198828687) (lf 113811198828687)) (node (lf 12550856883) (lf 1157509776025010188) (lf 12550856883) (lf 12550856883)) (node (lf 5436465225) (lf 7453286324582622838798) (lf 5436465225) (lf 5436465225)) (node (lf 8523849851) (lf 135255903092846) (lf 8523849851) (lf 8523849851))) (node (node (lf 32437673631771) (lf 9371900844932887904296) (lf 32437673631771) (lf 32437673631771)) (node (lf 32439015923739) (lf 141303753916438) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 1044928579017981974) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 270361) (lf 8855337975369133785142) (lf 270361) (lf 270361)) (node (lf 1548473) (lf 1157554858552557618) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 111061680865316) (lf 1810649) (lf 1810649)) (lf 3227975))) (node (node (node (lf 10403029131) (lf 9371873810140984098832) (lf 10403029131) (lf 10403029131)) (node (lf 1062952877964951692) (lf 9372026969911710318676) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 114912724082885) (lf 8707664918298619166728) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 8707908135768241799218) (lf 2023603) (lf 2023603))) (node (node (lf 97316511015049) (lf 8043618172535514284062) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702591025317) (lf 1157506477624295438) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027399313) (lf 747678904554274836) (lf 14027399313) (lf 14027399313)) (lf 1144052860663316666)) (node (node (lf 120409073901723) (lf 7600878309163263246382) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001260044443) (lf 1157559254988521498) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029609626) (lf 1126010965704917014) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3473689)) (node (node (lf 161631296618535) (lf 9372026953419035902006) (lf 161631296618535) (lf 161631296618535)) (node (lf 178126521466949) (lf 909835987185123398) (lf 178126521466949) (lf 178126521466949)) (node (lf 1621361843598065704) (lf 7453286337776762372134) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424597))) (node (node (node (lf 9731940491) (lf 9371864807339775852568) (lf 9731940491) (lf 9731940491)) (node (lf 131403384971407) (lf 9298276037806919712880) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898083468) (lf 135249057988616) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69827109511255) (lf 9224434994127162933316) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46732801155093) (lf 9371927861033094037534) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 1157562552718147598) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269854716052) (lf 8781415872393642328084) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 69827243729007)) (node (node (lf 85837127663781805736230924) (lf 9371846805035894243374) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341815) (lf 1157518573862993958) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 7231925402294775332890) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 57727112224777) (lf 9150548933142830039098) (lf 57727112224777) (lf 57727112224777)) (node (lf 113263121064070) (lf 1157560357721391178) (lf 113263121064070) (lf 113263121064070)) (node (lf 909355) (lf 97867943788586) (lf 909355) (lf 909355)) (lf 3285391)))) (node (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 9298140907827865796680) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906181) (lf 1157562559563251828) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438094895) (lf 9076843012845057409066) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113809185431691) (lf 8855274910680699322396) (lf 113809185431691) (lf 113809185431691)) (node (lf 1450153) (lf 1157552656710696968) (lf 1450153) (lf 1450153)) (node (lf 131406606491851) (lf 6272559595874242691086) (lf 131406606491851) (lf 131406606491851)) (node (lf 66528306077753) (lf 8781713139655863271498) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252200188107210772) (lf 9371783751342576058408) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639129) (lf 141298653020182) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 1125990074983677974) (lf 5973286937) (lf 5973286937)) (lf 3219847)) (node (node (lf 86441664369572614550765582) (lf 8043618184630142189620) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516145) (lf 1157552658992398378) (lf 516145) (lf 516145)) (node (lf 14966972575) (lf 8781415881189735350308) (lf 14966972575) (lf 14966972575)) (lf 3440961))) (node (node (node (lf 110511187370119) (lf 6862900443329807499280) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906201741) (lf 9371909873022863589454) (lf 15906201741) (lf 15906201741)) (node (lf 113263389532298) (lf 8781388844198808289288) (lf 113263389532298) (lf 113263389532298)) (node (lf 111225898279994892218925104) (lf 9224263847445717893170) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7600842271574581174410) (lf 9372062967922403770396) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64324987412501) (lf 1157518572118163468) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448785) (lf 107761669537806) (lf 5436448785) (lf 5436448785)) (node (lf 8389615675) (lf 137455463252086) (lf 8389615675) (lf 8389615675))) (node (node (lf 50031738724379) (lf 9371927866530652176424) (lf 50031738724379) (lf 50031738724379)) (node (lf 94902964506261946789871642) (lf 765700457674129434) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 67626072629275) (lf 11945787414) (lf 67626072629275) (lf 67626072629275)) (lf 3211535)) (node (node (lf 1319065) (lf 7896134305132256542774) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 1125997774183022642) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 127554355527716) (lf 1777873) (lf 1777873)) (lf 3408201))) (node (node (node (lf 11476787339) (lf 9372080975723843518480) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810447) (lf 9298140915524447191126) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871749) (lf 9224254817156718952456) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727597867093) (lf 9224443991430813040690) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252850312) (lf 9371783745845017919518) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134702322458773) (lf 1157518572252381198) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327672045589) (lf 1044916484389912596) (lf 64327672045589) (lf 64327672045589)) (lf 68727732019293)) (node (node (lf 981886983818403978) (lf 9150404811357684154414) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 9224227824150619963546) (lf 1157518573728776228) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369947) (lf 16375513110) (lf 8389369947) (lf 8389369947)) (lf 3391773)) (node (node (lf 96218610196615) (lf 9298059835337991585850) (lf 96218610196615) (lf 96218610196615)) (node (lf 14228717765) (lf 1157554859894734918) (lf 14228717765) (lf 14228717765)) (node (lf 136904835670185) (lf 107763280150566) (lf 136904835670185) (lf 136904835670185)) (lf 3539291))) (node (node (node (lf 13758472331) (lf 9372026936926361485336) (lf 13758472331) (lf 13758472331)) (node (lf 131404458745999) (lf 141302814277665) (lf 131404458745999) (lf 131404458745999)) (node (lf 43435743043599) (lf 9224434961141814099976) (lf 43435743043599) (lf 43435743043599)) (node (lf 1684415537923154006) (lf 127556637229126) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 117110136316053) (lf 7379481348182792060968) (lf 117110136316053) (lf 117110136316053)) (node (lf 855785096552530086) (lf 1157515274120101908) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 65426780905495) (lf 107762072190996) (lf 65426780905495) (lf 65426780905495)) (lf 140204578824415)) (node (node (lf 103914386137229) (lf 8043735274921919152174) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 909818394999078950) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 108861986488346) (lf 14832738461) (lf 14832738461)) (lf 3309863)) (node (node (lf 101716168335525) (lf 9150566947541339553850) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 17248927854) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 9224173771055123808298) (lf 1941613) (lf 1941613)) (lf 3482023)))) (node (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 12550791339) (lf 9372062992111659581512) (lf 12550791339) (lf 12550791339)) (node (lf 8560262142083443769540) (lf 9224002615577585745928) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203773255855) (lf 9224443987032766529578) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 96217938927759) (lf 9371846795140289593372) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686377) (lf 1157559253780561928) (lf 16174686377) (lf 16174686377)) (node (lf 131405532684431) (lf 91268994875406) (lf 131405532684431) (lf 131405532684431)) (node (lf 113643749955257345633878072) (lf 9224480033421971603530) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 119307280490633) (lf 8855337967672552390696) (lf 119307280490633) (lf 119307280490633)) (node (lf 16711622837) (lf 141300800765974) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 1062940778772611094) (lf 16711885015) (lf 16711885015)) (lf 3482023)) (node (node (lf 855771900802187406) (lf 9371873829932193398836) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 499745) (lf 1157532868319674418) (lf 499745) (lf 499745)) (node (lf 778321) (lf 97867541135396) (lf 778321) (lf 778321)) (lf 3547567))) (node (node (node (lf 110512261177481) (lf 6862999522521609830416) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684927117) (lf 9371927887421373104206) (lf 12684927117) (lf 12684927117)) (node (lf 59928551710789) (lf 8707610875103090622472) (lf 59928551710789) (lf 59928551710789)) (node (lf 9445818464107210014896) (lf 9002920932959310135346) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 44531361882121) (lf 7600842271570151194654) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337380) (lf 10805673996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448525) (lf 8707773007988211138574) (lf 14027448525) (lf 14027448525)) (lf 69827243499579)) (node (node (lf 6107389979) (lf 9372062974519473537064) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 1157533966220705818) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733373595) (lf 13153894422) (lf 121510733373595) (lf 121510733373595)) (lf 3408145)) (node (node (lf 19596116005) (lf 8855392018564662329398) (lf 19596116005) (lf 19596116005)) (node (lf 2105521) (lf 13154656324) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 135250937036836) (lf 1712289) (lf 1712289)) (lf 3539273))) (node (node (node (lf 13624500363) (lf 6862900447727854010392) (lf 13624500363) (lf 13624500363)) (node (lf 97318524510351) (lf 9298276023513268551766) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871693) (lf 8560199052099731406856) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712114357) (lf 8707773037675025088580) (lf 16712114357) (lf 16712114357))) (node (node (lf 417813) (lf 8043708244528061857822) (lf 417813) (lf 417813)) (node (lf 9002857885867424645268) (lf 1157533965415399438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 6567788569145960087572) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 114852675792889672658288700)) (node (node (lf 51129237069845) (lf 8043618181331607306286) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074909) (lf 1157536165915082788) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1126030756914511894) (lf 6241820701) (lf 6241820701)) (lf 3522845)) (node (node (lf 100067236446375) (lf 7896134307331279798330) (lf 100067236446375) (lf 100067236446375)) (node (lf 179225630408775) (lf 1157562556476244038) (lf 179225630408775) (lf 179225630408775)) (node (lf 136355079848104) (lf 129753513033766) (lf 136355079848104) (lf 136355079848104)) (lf 3440993))) (node (node (node (lf 13758603405) (lf 8043492070646436053020) (lf 13758603405) (lf 13758603405)) (node (lf 8781505959783715651726) (lf 1157502079175065608) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61029271330887) (lf 91268860657676) (lf 61029271330887) (lf 61029271330887)) (node (lf 16712130743) (lf 135253218738246) (lf 16712130743) (lf 16712130743))) (node (node (lf 116560313385109) (lf 9371729708147047514152) (lf 116560313385109) (lf 116560313385109)) (node (lf 1107989974287311014) (lf 10805739540) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568621101254) (lf 129752305074196) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 9445881521099733975230)) (node (node (lf 1302559) (lf 9371900848231422787630) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 1157554857747251238) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 130852219371546) (lf 8523604055) (lf 8523604055)) (lf 3506473)) (node (node (lf 128104984289447) (lf 9372026955618059157562) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877828) (lf 1157554862176436328) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16980517101) (lf 8781541985277836836906) (lf 16980517101) (lf 16980517101)) (lf 3277175)))) (node (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879669925) (lf 9371927886321861476428) (lf 11879669925) (lf 11879669925)) (node (lf 8560262142083443769480) (lf 909801896485765128) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144046262788145326) (lf 107764085456946) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 113811198697611) (lf 9371873816738053865500) (lf 113811198697611) (lf 113811198697611)) (node (lf 3959873587) (lf 1157503178955145228) (lf 3959873587) (lf 3959873587)) (node (lf 8781587041621250719886) (lf 8707628892800135020558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445854497302812229816) (lf 130857722298476) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320454280) (lf 8855364989270316662824) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1531963) (lf 141302814277654) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 882798990016725014) (lf 14564368537) (lf 14564368537)) (lf 3178761)) (node (node (lf 999903581619609742) (lf 9372080995515052818484) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564857) (lf 1157536166854606898) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 7453376408669798318116) (lf 1827033) (lf 1827033)) (lf 3293509))) (node (node (node (lf 900812294115631238) (lf 7896107262643771342864) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1062952877965000868) (lf 9372081009808703979598) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 59928551661581) (lf 93467615510536) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023669) (lf 130853829984306) (lf 2023669) (lf 2023669))) (node (node (lf 82209907429036952849072136) (lf 7896026205547059920926) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101716973740181) (lf 1157555955514064908) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 135249460641806) (lf 14027432137) (lf 14027432137)) (lf 16980598971)) (node (node (lf 102814874558603) (lf 9297969756748374245422) (lf 102814874558603) (lf 102814874558603)) (node (lf 105015911211163) (lf 17248239642) (lf 105015911211163) (lf 105015911211163)) (node (lf 138003407790235) (lf 1126008766681628694) (lf 138003407790235) (lf 138003407790235)) (lf 3522833)) (node (node (lf 12080971941) (lf 9371909859828724056118) (lf 12080971941) (lf 12080971941)) (node (lf 46734412161093) (lf 1157555959272161348) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642281) (lf 9224443983734231646244) (lf 66528037642281) (lf 66528037642281)) (lf 3490125))) (node (node (node (lf 147336437301261) (lf 7600842268271616311320) (lf 147336437301261) (lf 147336437301261)) (node (lf 96218744414351) (lf 9372026973210245202010) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 127552476479496) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104933028021) (lf 130855037943876) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220629) (lf 9371909846634584522782) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 1157552657113350158) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 7231889370199221420052) (lf 121510330671253) (lf 121510330671253)) (lf 9445872513900345000124)) (node (node (lf 85835946946058649289785356) (lf 7600959373956556062766) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548469) (lf 1157559255659610148) (lf 1548469) (lf 1548469)) (node (lf 14832853205) (lf 91269800181786) (lf 14832853205) (lf 14832853205)) (lf 3178789)) (node (node (lf 1384489) (lf 9371873833230728282170) (lf 1384489) (lf 1384489)) (node (lf 113812943986823) (lf 1157554860163170378) (lf 113812943986823) (lf 113812943986823)) (node (lf 893003) (lf 9224434977634488516646) (lf 893003) (lf 893003)) (lf 3539297))) (node (node (node (lf 43432789811215) (lf 9371702679952213475356) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703087) (lf 1157516372826439688) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 97865930522636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114783959) (lf 9224434995226674561094) (lf 17114783959) (lf 17114783959))) (node (node (lf 5838675991) (lf 8855256902879259574312) (lf 5838675991) (lf 5838675991)) (node (lf 8120639543) (lf 1157555956050935828) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568621101254) (lf 765696601867108374) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1056895)) (node (node (lf 34636696870927) (lf 8855419035764380090414) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292335) (lf 1157562554328760358) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 91270471270436) (lf 8523603999) (lf 8523603999)) (lf 3391797)) (node (node (lf 97318121808009) (lf 9371864833728054919240) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502125765) (lf 1157562558757945448) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 8781559999676346351658) (lf 1957999) (lf 1957999)) (lf 3424633))))) (node (node (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 9371900862525073948744) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 1157559260625666158) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856700463) (lf 134151828045866) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1216014783430770703) (lf 9371765730346996776988) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879702697) (lf 909815644542287880) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 129751768203276) (lf 122609439695047) (lf 122609439695047)) (node (lf 2039929) (lf 134153975529546) (lf 2039929) (lf 2039929))) (node (node (lf 47832447049751) (lf 8855274917277769089064) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639513) (lf 141297579147286) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 891802890870751254) (lf 8120901717) (lf 8120901717)) (lf 2105597)) (node (node (lf 52231030431767) (lf 9372062977818008420398) (lf 52231030431767) (lf 52231030431767)) (node (lf 9371806279240076607646) (lf 1157536166317735978) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967038159) (lf 7453250307880231714852) (lf 14967038159) (lf 14967038159)) (lf 3506491))) (node (node (node (lf 92918464454791) (lf 6862891436130552741904) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906201765) (lf 8855401038958056620110) (lf 15906201765) (lf 15906201765)) (node (lf 113813212455051) (lf 6567779555349635563528) (lf 113813212455051) (lf 113813212455051)) (node (lf 111225898279995991999184944) (lf 108863597101106) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 6420178585566483398790) (lf 9298140883638609985564) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 102266796671155) (lf 738678858970333196) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965263) (lf 97866064740366) (lf 7583965263) (lf 7583965263)) (node (lf 69827377979483) (lf 137454926381166) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50029859676187) (lf 8855401018067335692328) (lf 50029859676187) (lf 50029859676187)) (node (lf 67623924949035) (lf 141304022384662) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978075) (lf 1071950177184858134) (lf 67626206978075) (lf 67626206978075)) (lf 3195149)) (node (node (lf 270353) (lf 9150485880549023481910) (lf 270353) (lf 270353)) (node (lf 1548465) (lf 1157555958064201778) (lf 1548465) (lf 1548465)) (node (lf 1810641) (lf 8707773020082839044132) (lf 1810641) (lf 1810641)) (lf 3260743))) (node (node (node (lf 11476770955) (lf 9371900831738748370960) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 9372062998708729348180) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 8781451894593591590920) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056371) (lf 9224416969833048768562) (lf 2056371) (lf 2056371))) (node (node (lf 6493974569610265067656) (lf 8855274911780210950174) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134702591025301) (lf 141296773808142) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948497) (lf 765693303332192276) (lf 16174948497) (lf 16174948497)) (lf 68727732084845)) (node (node (lf 837756402579759242) (lf 7822239238048180518958) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 7010609527555859234970) (lf 1157560354500165658) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1126020867820175514) (lf 15570108438) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3490073)) (node (node (lf 161631833489447) (lf 9372062982216054931510) (lf 161631833489447) (lf 161631833489447)) (node (lf 117111747322053) (lf 1157536168196784198) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803273) (lf 97867675353126) (lf 136905372803273) (lf 136905372803273)) (lf 3359063))) (node (node (node (lf 112709673787531) (lf 9371873814539030609944) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105872015) (lf 9372063014101892137072) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 137448081276936) (lf 1695823) (lf 1695823)) (node (lf 69827109511223) (lf 111063962566726) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46732801187861) (lf 9372026940224896368670) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 88520618328084) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 9224137730163476873236) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 69826975227999)) (node (node (lf 86322065875085) (lf 9371864819434403758126) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341807) (lf 1157522971909570598) (lf 4228341807) (lf 4228341807)) (node (lf 16980353237) (lf 97866870046746) (lf 16980353237) (lf 16980353237)) (lf 3211559)) (node (node (lf 89464347826477860678582280) (lf 9298122885732774887482) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 117661167575174) (lf 1157562556744679498) (lf 117661167575174) (lf 117661167575174)) (node (lf 1007691) (lf 8560090984400371990570) (lf 1007691) (lf 1007691)) (lf 3408241)))) (node (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034107016) (lf 9371927884122838220872) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502109321) (lf 1126035157578367094) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203907735759) (lf 8781713122063677227050) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 87420906365063) (lf 9150422815860589019164) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450129) (lf 1157554855733985288) (lf 1450129) (lf 1450129)) (node (lf 122609439694991) (lf 765690004797308942) (lf 122609439694991) (lf 122609439694991)) (node (lf 113643749955258445950943288) (lf 9076861044835752968266) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252200188107210760) (lf 7600959370658021179432) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622839) (lf 141299189956630) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 801731996492808214) (lf 8120901657) (lf 8120901657)) (lf 3350935)) (node (node (lf 122606218076303) (lf 9150485879449511854132) (lf 122606218076303) (lf 122606218076303)) (node (lf 1056831) (lf 1157555957527330858) (lf 1056831) (lf 1056831)) (node (lf 17114587295) (lf 9224137738959569895460) (lf 17114587295) (lf 17114587295)) (lf 3473729))) (node (node (node (lf 110512261111943) (lf 8043492064049366286352) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879620749) (lf 8855419053356566134862) (lf 11879620749) (lf 11879620749)) (node (lf 119860459298954) (lf 9224110701968642834440) (lf 119860459298954) (lf 119860459298954)) (node (lf 132507192107241) (lf 111062620389426) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7600842271574581174406) (lf 9372080982320913285148) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64325524299813) (lf 1157522970164740108) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965257) (lf 108861181181966) (lf 7583965257) (lf 7583965257)) (node (lf 68727731871803) (lf 9224444023316650246252) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3959676955) (lf 9298239969427482083368) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550600218) (lf 1157518573057687578) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765570287955624935450) (lf 1071954575231434774) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244303)) (node (node (lf 1319057) (lf 8855364996966898057270) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 1157562555134066738) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 129753378816036) (lf 2105561) (lf 2105561)) (lf 3424585))) (node (node (node (lf 13624270987) (lf 6862891440528599253016) (lf 13624270987) (lf 13624270987)) (node (lf 61026049777679) (lf 9371927891819419615318) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 108860778528776) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867061) (lf 9224471013028577312818) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252833928) (lf 8043681222930297585694) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 6936804533563976614036) (lf 1157522970298957838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 1071938082556788756) (lf 64327135043605) (lf 64327135043605)) (lf 68727329366109)) (node (node (lf 981886983952621706) (lf 9297978763947629002798) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094124085) (lf 1157522971775352868) (lf 4094124085) (lf 4094124085)) (node (lf 6241869853) (lf 16509747222) (lf 6241869853) (lf 6241869853)) (lf 3440925)) (node (node (lf 100616656707719) (lf 9371846811632964010042) (lf 100616656707719) (lf 100616656707719)) (node (lf 14228750533) (lf 1157555959406379078) (lf 14228750533) (lf 14228750533)) (node (lf 136355549880520) (lf 111061815083046) (lf 136355549880520) (lf 136355549880520)) (lf 3318163))) (node (node (node (lf 10537279629) (lf 9372062965723380514840) (lf 10537279629) (lf 10537279629)) (node (lf 7010555477762724118670) (lf 141303082745889) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61029271330891) (lf 9224443968341068857352) (lf 61029271330891) (lf 61029271330891)) (node (lf 1684415537923153974) (lf 129755660517446) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 117110136348821) (lf 7895990182247599030312) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 747686058761961492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856315822102) (lf 9224263830953043476500) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 140204578824383)) (node (node (lf 8117414157133615939732) (lf 8855392014166615818286) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228243487) (lf 1157536166049300518) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 111061009776666) (lf 6376087639) (lf 6376087639)) (lf 3326247)) (node (node (lf 92919941079177) (lf 9298140900131284402234) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 17248977012) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389533805) (lf 107763548586026) (lf 8389533805) (lf 8389533805)) (lf 3506545)))) (node (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745452171) (lf 9372081006510169096264) (lf 11745452171) (lf 11745452171)) (node (lf 7969930299079227113608) (lf 78074452492296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139654084813006) (lf 9224480015829785559082) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 113810124972175) (lf 8043699236229295472668) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686353) (lf 1107974028146950152) (lf 16174686353) (lf 16174686353)) (node (lf 131406606491791) (lf 6567806580245934718990) (lf 131406606491791) (lf 131406606491791)) (node (lf 136905775456441) (lf 129757942218856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119309428007061) (lf 9298059825442386935848) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416524441) (lf 1318934) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 1071947978161569814) (lf 14564384921) (lf 14564384921)) (lf 3514795)) (node (node (lf 999887088878043278) (lf 9371900851529957670964) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 466993) (lf 1157533967831318578) (lf 466993) (lf 466993)) (node (lf 761945) (lf 8707664933691781955620) (lf 761945) (lf 761945)) (lf 3178821))) (node (node (node (lf 110512261243017) (lf 9371756716550672252944) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906349221) (lf 9150666037728258162766) (lf 15906349221) (lf 15906349221)) (node (lf 42336231399437) (lf 8781397851398063046664) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107209818288) (lf 9224281861844227407922) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 82208726765350394861289480) (lf 8043564129339985739806) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93091568025198314593337364) (lf 17248124940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448521) (lf 127552879132686) (lf 14027448521) (lf 14027448521)) (lf 8255135803)) (node (node (lf 87421711769739) (lf 9372080988917983051816) (lf 87421711769739) (lf 87421711769739)) (node (lf 138001394393259) (lf 909815645750247450) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003676356811) (lf 1126007667169984534) (lf 138003676356811) (lf 138003676356811)) (lf 3440913)) (node (node (lf 160532187643941) (lf 9371900852629469298742) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105505) (lf 17248583748) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 137449960325156) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162443))) (node (node (node (lf 7453250302387237781643) (lf 8043492068447412797464) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221931) (lf 9372062999808240975958) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323589) (lf 8707773004689676255240) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980549845) (lf 9224281871739832057924) (lf 16980549845) (lf 16980549845))) (node (node (lf 221207) (lf 8043735266125826129950) (lf 221207) (lf 221207)) (node (lf 1499191) (lf 909815644944941070) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 7453232284685629177876) (lf 134704738771141) (lf 134704738771141)) (lf 114852675792889672121417788)) (node (node (lf 51129237069837) (lf 8855274920576303972398) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107765) (lf 11007172644) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 6567779565245240213530) (lf 8389369933) (lf 8389369933)) (lf 3359007)) (node (node (lf 95668787273862) (lf 8043708259921224646714) (lf 95668787273862) (lf 95668787273862)) (node (lf 179226167279687) (lf 17248632906) (lf 179226167279687) (lf 179226167279687)) (node (lf 1117024664621220008) (lf 130853024677926) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3473761))) (node (node (node (lf 918820095555379338) (lf 9297870667660967264284) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8781505959783715618958) (lf 1157503178686709768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232104501263) (lf 93467883945996) (lf 52232104501263) (lf 52232104501263)) (node (lf 140204444672215) (lf 137452242026566) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 116560313417877) (lf 9150395800859894513704) (lf 116560313417877) (lf 116560313417877)) (node (lf 1107989974220161190) (lf 17248190484) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122060287959238) (lf 130851816718356) (lf 122060287959238) (lf 122060287959238)) (lf 9445881521099197104318)) (node (node (lf 17044242358287) (lf 8855401021365870575662) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325103) (lf 1157555957258895398) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 135250265948186) (lf 6376054815) (lf 6376054815)) (lf 3522857)) (node (node (lf 101716168335497) (lf 9298276008120105762874) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877768) (lf 1157555961688080488) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175177933) (lf 9224263843047671382058) (lf 16175177933) (lf 16175177933)) (lf 3342711)))) (node (node (node (node (lf 1188972293469110281) (lf 3473791) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879669901) (lf 9372026965513663807564) (lf 11879669901) (lf 11879669901)) (node (lf 8560262142083443753096) (lf 9126985736) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139654017433774) (lf 8560172053591711318066) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 96217938911367) (lf 8043744272225569259548) (lf 96217938911367) (lf 96217938911367)) (node (lf 102816619602099) (lf 1157506477490077708) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297806) (lf 8781415869095107444750) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445854497302006923448) (lf 134156257230956) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7969822190145161560200) (lf 9150512894450206359592) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 67624059232283) (lf 141303082745878) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885001) (lf 891806189405683734) (lf 16711885001) (lf 16711885001)) (lf 3211529)) (node (node (lf 1318945) (lf 8043618185729653817398) (lf 1318945) (lf 1318945)) (node (lf 1564849) (lf 11946696754) (lf 1564849) (lf 1564849)) (node (lf 1827025) (lf 108862657576996) (lf 1827025) (lf 1827025)) (lf 3342661))) (node (node (node (lf 900812294652502150) (lf 8043681215233716191248) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1062946280492531852) (lf 9371909876321398472788) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 100344237589254090412032012) (lf 8781415865796572561416) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056437) (lf 134152364916786) (lf 2056437) (lf 2056437))) (node (node (lf 82209907429036952849055752) (lf 8043600158137004769310) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 99517816152213) (lf 1157559254048997388) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948557) (lf 137448483930126) (lf 16174948557) (lf 16174948557)) (lf 17114816731)) (node (node (lf 120407060603019) (lf 9371756733043346669614) (lf 120407060603019) (lf 120407060603019)) (node (lf 138001528610987) (lf 1157552657918656538) (lf 138001528610987) (lf 138001528610987)) (node (lf 1126021967399051466) (lf 13556596758) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3375385)) (node (node (lf 1368103) (lf 9298140897932261146678) (lf 1368103) (lf 1368103)) (node (lf 1459212463857270853) (lf 1157559257807093828) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 62129453998121) (lf 93469628776486) (lf 62129453998121) (lf 62129453998121)) (lf 3359055))) (node (node (node (lf 1207006483456327693) (lf 9371765728147973521432) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 131403384971431) (lf 9298276025712291807322) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 129751499767816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905641074869) (lf 135253084520516) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1946361877) (lf 8855419026968287068190) (lf 1946361877) (lf 1946361877)) (node (lf 65424633258007) (lf 1157555955648282638) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470204565) (lf 7305676346494193844244) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513899808129212)) (node (node (lf 85837127537679366701088780) (lf 7822320302841473335342) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685058205) (lf 1157560355171254308) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 8707610884998695272474) (lf 14832853197) (lf 14832853197)) (lf 3195173)) (node (node (lf 22542605918217) (lf 8043735281518988918842) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 1071967772794011722) (lf 118210990497927) (lf 118210990497927)) (node (lf 892971) (lf 9224443984833743274022) (lf 892971) (lf 892971)) (lf 3211625))) (node (node (node (lf 43433863553039) (lf 6715398554930970476572) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288670225) (lf 1157518571849728008) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 9224173754562449391628) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114783927) (lf 9224444002425929318470) (lf 17114783927) (lf 17114783927))) (node (node (lf 30238650343447) (lf 9150404808059149271080) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 1157559254585868308) (lf 3825639449) (lf 3825639449)) (node (lf 135254830145734) (lf 10334978070) (lf 135254830145734) (lf 135254830145734)) (lf 1056893)) (node (node (lf 52228882915343) (lf 9371927869829187059758) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819292319) (lf 1157522972178006058) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 8781397866791225835556) (lf 14967070935) (lf 14967070935)) (lf 3424565)) (node (node (lf 128104984289445) (lf 8855365006862502707272) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 1099008062255956076) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523751535) (lf 9224281857446180896810) (lf 8523751535) (lf 8523751535)) (lf 3449251))))) (node (node (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 8855401035659521736776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035269) (lf 1157560360137310318) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735119) (lf 135251339690026) (lf 8523735119) (lf 8523735119))) (node (node (lf 87420906365067) (lf 7600896313666168111132) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879702673) (lf 1157536164036034568) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717255) (lf 130851279847436) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528440393833) (lf 135253487173706) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1253401) (lf 9150422822457658785832) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 90170758299670) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 909817289648668694) (lf 5973385241) (lf 5973385241)) (lf 2105593)) (node (node (lf 86441664369572614550798358) (lf 9372080992216517935150) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516157) (lf 11409825834) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 93469494558756) (lf 17114587351) (lf 17114587351)) (lf 3350935))) (node (node (node (lf 110510650499207) (lf 8043483056850111528976) (lf 110510650499207) (lf 110510650499207)) (node (lf 12684976269) (lf 9150548944137946316878) (lf 12684976269) (lf 12684976269)) (node (lf 120410282221707) (lf 7453223270889304653832) (lf 120410282221707) (lf 120410282221707)) (node (lf 111225898279995991998988336) (lf 8560181060790966075442) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7600770206283894702214) (lf 9371927859933582409756) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482805) (lf 1157515273583230988) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 8781451897892126474254) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979451) (lf 135256305746036) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 3959660571) (lf 9150548923247225389096) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949019) (lf 738678859909857306) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909840411) (lf 1125993373518610454) (lf 52232909840411) (lf 52232909840411)) (lf 3244301)) (node (node (lf 1319071) (lf 9371846809433940754486) (lf 1319071) (lf 1319071)) (node (lf 1548449) (lf 1157559256599134258) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 8781559996377811468324) (lf 2105565) (lf 2105565)) (lf 3293511))) (node (node (node (lf 13624254603) (lf 9372026932528314974224) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 9372081013107238862932) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 9224173752363426136072) (lf 114912724082829) (lf 114912724082829)) (node (lf 137455464251570) (lf 8781713126461723738162) (lf 137455464251570) (lf 137455464251570))) (node (node (lf 7674566190327676371080) (lf 9150422816960100646942) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103915996881045) (lf 1157509776159227918) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 909808493555531796) (lf 1744981) (lf 1744981)) (lf 68727732084829)) (node (node (lf 981871590655615114) (lf 7896026214343152943150) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9224227824150620029098) (lf 1157562553523453978) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331803290) (lf 15838576662) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522841)) (node (node (lf 161631833538599) (lf 9372080996614564446262) (lf 161631833538599) (lf 161631833538599)) (node (lf 116561924391109) (lf 17248600134) (lf 116561924391109) (lf 116561924391109)) (node (lf 136905372803241) (lf 8707664934791293583398) (lf 136905372803241) (lf 136905372803241)) (lf 3424599))) (node (node (node (lf 10537246859) (lf 9371900836136794882072) (lf 10537246859) (lf 10537246859)) (node (lf 131404458746023) (lf 9372081028500401651824) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104534087) (lf 9224416946743304585224) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528440148023) (lf 8707773038774536716358) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99516339658901) (lf 9372062969021915398174) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642841255) (lf 141297176461332) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 7453286327881157722132) (lf 1761367) (lf 1761367)) (lf 115457138711704186634616894)) (node (node (lf 103914386186389) (lf 7822347324439237607470) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228341791) (lf 1157532867514368038) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 8781451904489196240922) (lf 14832803997) (lf 14832803997)) (lf 3227943)) (node (node (lf 89464347826477860678565896) (lf 9371909862027747311674) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 117661570228358) (lf 17248878696) (lf 117661570228358) (lf 117661570228358)) (node (lf 1007659) (lf 8707664936990316838954) (lf 1007659) (lf 1007659)) (lf 3441009)))) (node (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 9298239987019668127816) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 1157562559697469558) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735727) (lf 9224434979833511772202) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96216999387271) (lf 9297996768450533867548) (lf 96216999387271) (lf 96216999387271)) (node (lf 1974449) (lf 1071945231127920648) (lf 1974449) (lf 1974449)) (node (lf 131405532717199) (lf 9529638926) (lf 131405532717199) (lf 131405532717199)) (node (lf 113643749955258445950812216) (lf 9224434997425697816650) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107194376) (lf 7896107275837910876200) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622761) (lf 141300532297750) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 909818389160312854) (lf 14564384981) (lf 14564384981)) (lf 3416479)) (node (node (lf 122608365592731) (lf 9371846808334429126708) (lf 122608365592731) (lf 122608365592731)) (node (lf 499769) (lf 1125993376136511530) (lf 499769) (lf 499769)) (node (lf 778333) (lf 7231925407792333471780) (lf 778333) (lf 778333)) (lf 3506497))) (node (node (node (lf 92919001391241) (lf 9371702673355143708688) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906250917) (lf 9150566958536455831630) (lf 15906250917) (lf 15906250917)) (node (lf 119860593516682) (lf 7453232278088559411208) (lf 119860593516682) (lf 119860593516682)) (node (lf 132507192074449) (lf 8560199075189475590194) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187857) (lf 8043537107742221467678) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 1157533965281181708) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436416017) (lf 9224263827654508593166) (lf 5436416017) (lf 5436416017)) (node (lf 8523833435) (lf 9224480052113669275756) (lf 8523833435) (lf 8523833435))) (node (node (lf 6107160603) (lf 9372026945722454507560) (lf 6107160603) (lf 6107160603)) (node (lf 103916399648939) (lf 801729254693158938) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 1125997771565187094) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293455)) (node (node (lf 1351717) (lf 9150512902146787754038) (lf 1351717) (lf 1351717)) (node (lf 2105529) (lf 1157533969039278148) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 130852890460196) (lf 1777825) (lf 1777825)) (lf 3457353))) (node (node (node (lf 11476885643) (lf 8043483061248158040088) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 9150666042126304673878) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629963) (lf 9224263824355973709832) (lf 130306960629963) (lf 130306960629963)) (node (lf 66528305913909) (lf 9224263857341322543172) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 188437) (lf 8043699237328807100446) (lf 188437) (lf 188437)) (node (lf 9002857885867424759972) (lf 882794047180668942) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200349672429617172) (lf 1125981278890541076) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 114852675792889672658419804)) (node (node (lf 1286173) (lf 9371765740242601426990) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 1157533966891794468) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 16778215446) (lf 6241820749) (lf 6241820749)) (lf 3473693)) (node (node (lf 100617059360903) (lf 8043699252721969889338) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 1157559257941311558) (lf 1630279) (lf 1630279)) (node (lf 136355549880488) (lf 8707773021182350671910) (lf 136355549880488) (lf 136355549880488)) (lf 3375457))) (node (node (node (lf 112710479126669) (lf 9372080980121890029592) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715651750) (lf 141303619682337) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104534031) (lf 765688905285681164) (lf 52232104534031) (lf 52232104534031)) (node (lf 1684412239320891446) (lf 130855172161606) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 98966516727957) (lf 8855220874082240544808) (lf 98966516727957) (lf 98966516727957)) (node (lf 1107989974287311026) (lf 1157516373631746068) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 103367511432038939215052822) (lf 9224281845351552991252) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 140204578693311)) (node (node (lf 8117414157133615939724) (lf 9150539919346505515054) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341871) (lf 17248337958) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 127553684439066) (lf 6376087631) (lf 6376087631)) (lf 3424553)) (node (node (lf 128104447402149) (lf 9371927876426256826426) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 17248993398) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 108863060230186) (lf 68727060930637) (lf 68727060930637)) (lf 3539313)))) (node (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (node (lf 12550758539) (lf 9371873843126332932172) (lf 12550758539) (lf 12550758539)) (node (lf 8560226109437932765320) (lf 81372987424776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139654084812974) (lf 7305793456577180106802) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 96217938911371) (lf 9371864809538799108124) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 1157560353292206088) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 7453250295785603809294) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641238713) (lf 134155988795496) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 828750302635262088) (lf 9371846801737359360040) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622825) (lf 2105366) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 1125991174495322134) (lf 14564368585) (lf 14564368585)) (lf 3547567)) (node (node (lf 999903581619609754) (lf 9372026952319524274228) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96718788214909369626001440) (lf 909824986230177825) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 9224173767756588924964) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195205))) (node (node (node (lf 756688309946753158) (lf 9371765723749927010320) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15906152589) (lf 9372026966613175435342) (lf 15906152589) (lf 15906152589)) (node (lf 59928551710733) (lf 9224119709167897591816) (lf 59928551710733) (lf 59928551710733)) (node (lf 9445818464106941382832) (lf 127555295051826) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 82209907356971112272592904) (lf 8043591150937750011934) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93091568025198314593222676) (lf 1157552656979132428) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948559) (lf 129751902421006) (lf 16174948559) (lf 16174948559)) (lf 17114833147)) (node (node (lf 102815008792731) (lf 7822230230848925761582) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 1157536165243994138) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 909835981346619414) (lf 122610245001371) (lf 122610245001371)) (lf 3457297)) (node (node (lf 19596214309) (lf 8855401025763917086774) (lf 19596214309) (lf 19596214309)) (node (lf 9445588753034933305504) (lf 1157552660737228868) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1908841) (lf 8781713118765142343716) (lf 1908841) (lf 1908841)) (lf 3195211))) (node (node (node (lf 1155085) (lf 9371702677753190219800) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 9372081014206750490710) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 8781559980984648679432) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443416757) (lf 127556503011396) (lf 16443416757) (lf 16443416757))) (node (node (lf 417815) (lf 9371900839435329765406) (lf 417815) (lf 417815)) (node (lf 34638307680295) (lf 1157536164438687758) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307415701) (lf 91269397528596) (lf 119311307415701) (lf 119311307415701)) (lf 114852675792886373586534460)) (node (node (lf 51129237020685) (lf 9150422825756193669166) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107741) (lf 17248321572) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 90170288537626) (lf 6241755165) (lf 6241755165)) (lf 3490079)) (node (node (lf 100066833784966) (lf 8855364999165921312826) (lf 100066833784966) (lf 100066833784966)) (node (lf 179226167328839) (lf 1044946175029739594) (lf 179226167328839) (lf 179226167328839)) (node (lf 909421) (lf 137450094542886) (lf 909421) (lf 909421)) (lf 3490145))) (node (node (node (lf 1171471) (lf 9371657643955939688476) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1157506477221642248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197523471) (lf 7231925394598193938444) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204444672183) (lf 9224416980828165046342) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 954862087519273109) (lf 7379517376979811090472) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3825655861) (lf 1157552657516003348) (lf 3825655861) (lf 3825655861)) (node (lf 135254830153943) (lf 137448886583316) (lf 135254830153943) (lf 135254830153943)) (lf 9445881518900173848766)) (node (node (lf 34636696870935) (lf 9150548926545760272430) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325087) (lf 1157559255793827878) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 137449289236506) (lf 8523604047) (lf 8523604047)) (lf 3244331)) (node (node (lf 128105521160359) (lf 9372062984415078187066) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485861384) (lf 1157559260223012968) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16980484301) (lf 111062083518506) (lf 16980484301) (lf 16980484301)) (lf 3375481)))) (node (node (node (node (lf 1188989886728896521) (lf 3506559) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 15906250923) (lf 9372062994310682837068) (lf 15906250923) (lf 15906250923)) (node (lf 1663051) (lf 1071931485487022088) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 8781532982476628590642) (lf 1974385) (lf 1974385))) (node (node (lf 113810124955783) (lf 9371909845535072895004) (lf 113810124955783) (lf 113810124955783)) (node (lf 12282405043) (lf 141296639590412) (lf 12282405043) (lf 12282405043)) (node (lf 8781650092566125265038) (lf 9224137726864941989902) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445854496202495295672) (lf 135255768875116) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269787) (lf 9371873823335123632168) (lf 1269787) (lf 1269787)) (node (lf 67624193450035) (lf 141303216979990) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564270233) (lf 909820588183601174) (lf 14564270233) (lf 14564270233)) (lf 3293449)) (node (node (lf 270367) (lf 9297996782744185028662) (lf 270367) (lf 270367)) (node (lf 1564833) (lf 17248436274) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 8560181053094384680996) (lf 2105567) (lf 2105567)) (lf 3162439))) (node (node (node (lf 900812294652559497) (lf 9371846788543219826704) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1062952877965000844) (lf 9371927890719907987540) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 100344827939109294114947084) (lf 9224137723566407106568) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007219) (lf 135251876560946) (lf 2007219) (lf 2007219))) (node (node (lf 79724190736521) (lf 9371765731446508404766) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573461) (lf 1125988426924900364) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027432081) (lf 9224434964440348983310) (lf 14027432081) (lf 14027432081)) (lf 17114816699)) (node (node (lf 120409073885339) (lf 6863008546213539004462) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 1157554856941944858) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253801626) (lf 1044946171204288534) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408153)) (node (node (lf 30239724216359) (lf 9371927874227233570870) (lf 30239724216359) (lf 30239724216359)) (node (lf 178125984563269) (lf 1157560357318737988) (lf 178125984563269) (lf 178125984563269)) (node (lf 66527500509225) (lf 8781415882289246978086) (lf 66527500509225) (lf 66527500509225)) (lf 3457359))) (node (node (node (lf 147339658526733) (lf 8043618169236979400728) (lf 147339658526733) (lf 147339658526733)) (node (lf 105015105904783) (lf 9372063002007264231514) (lf 105015105904783) (lf 105015105904783)) (node (lf 8117504253868195217548) (lf 130851011411976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135043461982617780) (lf 137452107808836) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 29139004497941) (lf 9150566932148176764958) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633159703) (lf 1157559254183215118) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716100) (lf 7453250299084138692628) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 9445872510601273245884)) (node (node (lf 85837127663781805736280084) (lf 8855337970971087274030) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548445) (lf 1157562554194542628) (lf 1548445) (lf 1548445)) (node (lf 16980353243) (lf 6567806586843004485658) (lf 16980353243) (lf 16980353243)) (lf 3309861)) (node (node (lf 57727112241189) (lf 9371900854828492554298) (lf 57727112241189) (lf 57727112241189)) (node (lf 118211393151111) (lf 1157555959674814538) (lf 118211393151111) (lf 118211393151111)) (node (lf 1007727) (lf 7231925411090868355114) (lf 1007727) (lf 1007727)) (lf 3309929))) (node (node (node (lf 43433863667727) (lf 6862972507520915324956) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703081) (lf 1157522969896304648) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967755) (lf 107761535320076) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577650871) (lf 127556905664586) (lf 16577650871) (lf 16577650871))) (node (node (lf 47830836387863) (lf 9371765736944066543656) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639541) (lf 1157560354097512468) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 747687700647411734) (lf 5973401685) (lf 5973401685)) (lf 1056889)) (node (node (lf 52231030431771) (lf 9150666020136072118318) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325175) (lf 1157532867782803498) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 9224119724561060380708) (lf 14967070927) (lf 14967070927)) (lf 3359031)) (node (node (lf 101716168319113) (lf 9150512912042392404040) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 1157559260491448428) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211023) (lf 127554758180906) (lf 7584211023) (lf 7584211023)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p31710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c9c41b8f93850212c43154f918e0a1c0c4e386f901d2039c4da89890aa23e3e1aa86d69f170c1417f885d01ce26227c4c7090e0a17e438185a7076a0ea47c48f8b1f1b221403981709f1704f42f587030e0e271438489c30e0a271c37c85ad076a0ebc2ac83570dae3e1c405839506060c1438788ff10ba1f9408e862b006a12b44d34f898e061c1c4e28705138e16b42d386490c96138c4da4f8786ae156434986d70ff23e16406880a9f0714347c0c11910b93c9e2d883b5076601c406644d18c9614142a8869309a23c9c3fc43c39eea0f0a7bfc7070e12173a7bac79d1dce06da3cdcef903891d863af870d8f9a1e6a0d8cb59176e06c43b0870d078515262e68bf6827b1c0c38489c30e0e27142dc89a70b7623fc2db85eb0e0a271c37c83b3075e15247c082970bf204f422d83c5136a192c2a88f71041a06bc0dc898906aa0bfc15986d70efa1ff44074f718e0a1c0c4e38707138a26d43258709138616e44d385bb11fe00b401a8f711e4603cc7ba413d8e061c244e18707138a16e44d385bb11fe16dc38289c70b6216b42d383af0752137c20e84131efe26d401a81b90c960b4c078813d1e5d1d1e38b87469f031524381870913861c1c4e285bb11fe0ebc78e8f7f8e061c1c4e28705138e26244d0c64d17d915262f585490c7e1c0c38389c50e12270c2dc89a70b7623fc2d885b70b5a107401a885d0a1a0c14019883709620a040d280130c921c144e386f90b4e0ed41d48f7f0cae13844c480db06aa043c39f87410e1e1c443bd880b0e6a1e2c15a86d70da202f41cb85590a96015c18f8885137e268409f816e9eff1c0c38389c50a1a0c1438489c3034a19242dd88ff0e0a271c1d783a90cbe26d40dc8551059a036c087873f1efb1c3c3e084d08a931c2438285f90e06270c38389c50b72269c2dd88ff0b6e1be42d685a70b3e0ecc1d783a90772112c1e2865f136a18ec31e863f037214f410682cd137e00cc1ff80db106e13cc0d284b10a9226ea7bdc02d00052bfe57f868715ed3de609586ad168d3dde2ac81629eeb2bf438183a90b4e0ed40b888851ee6037442e4f738b5a0ed41d781189ee3302c5a187030b3e0ed41d08b21032e22fc0ba8adf1edf012c0014f6d867e0a927b5c23f1817013c001413d82ca2af47b587050e06271c001813b027a26844df86ad0d86302a7b5c009001a2b7c38185b1076a0ecc54980cb016220da7b4c3a907423b941a44f678e121c0c30a4f658086000a402c01f0ec61c6e402871a9de71db477983d49ec70ecc1d0800f001a09b27b0c04900053d7e15781b69ebb1c2438285f89eb71c0c2c485b49eb30a2c0dc82068adb1bfc280856d0b2d3d3e25d8f4e9e6f167c3818f369eaf0e842cf8198827704ec0014f558b2e1b9c15887ce9ea71dec15b4f3186f6072479a8f309ea30a0c11f4f4f878a105279dc4b50afe3d1479d85b508463d3628b83cc8c731c2426086389e9719041774f49878a158c22f4f478e1218e27a2c55b0aba0f327a1c42309313d063c483969e7712d479d85b49e7f06e41064f3d8d06000c1ee84f49e770fec24c4f3987b6000a79bc617093d3cd632182f29e671c5c3ed4f3183920baa796c7110ff515262a48f2c95df2bbc0ad4f2d8ada3cb214cc36305313cbe0d4856b00e605ba796c4ff0b2e133e26787d11e4f20343e047d78e2a1f5c2cb48178b3612623ddc3db00210bde3ec87ba8563206440b4299869a0bdc14c83971e4e0ac2795c80d0ef53ca6105800f08353c9e3bd880d0f113c960078414954f172c34f4aa585160d6c0dc8aa7154a0eda791c28b06b606e411c4f2183563c142d683b69e3f058c15b874d0ffa1df278ec1b906b60b3a78dc35b05160eda08bc1ab022d3c6628b84bb1e2f0f1420e4aef8ea20e5c38a878e95db2bb457783b69e2b15a436f4f138dda185a5b0cb6116c60eda788c00f00053c3e1608f0d83d606ea785c0ef01ea146c7824f09857a03ba783c1ab0a3e046a782c1ab02353c0e2ee8da4810b0214396c72d0f453bfe1ab8efe8ecf1d9c396c7f10e593c0640c878086830d0410c4eff8dfa15641cb81630f1220343a54efd8e0218a4565c3970fd21fac3c6490787fa0f82482c249049a2b2a480c5b1076a0ecc35ac07101911aa638287030d521aac35886b514c11abe3848707120e24042dc89048d531c1438186af13de1aa44fc46af8d5e1a8c4f64eef9dde0f4a77dc7cd0f4d06d60e181b51df31d6c3b14eed8e121c1c776470d8e1a1e7277bc70d0ed93bd63b683d71de71c343d4472b900e1caa5a2cba901b22d12778c7090e0e17342e783e903b60f4c0e18eef8f4e1f343b549c18e121c1c2de85bf13813bb62de85bf149d3bae59d8ee981b22e7a773c70d0ec13b9675b8ee38c8a2e7a770c7090e0a3b5a76fc44d079926b6305860313593b762dc8bf49db71c243838703138a270430089ae9db30ff42e64ed7889617e276ac3eb07a53b4e0718afc9da30b64591475b900a1d6a767cb4101b22e92391c8050e453b3601380ca9d9717842f18b849d9319a44c24ec78cce28e2762c00d00051e5640287949d870b7c0e24ec180823afe00280029d7b010400147a1900e1e823bbc7f10eed1d9640387649d771c24381825d0c2d3ae65c5824917e93ade06c8b3a9d6b035c58b4eb387660ebc0e482089d6316c42d683d90825) (ReplayFast.packedGroup 6 0x271c37c8f87117e17bc41b8071135106c632489b1098e1c0c38489c30e0e271423689a70b72142409e8705138e16c42d38bf30bde26a44da846300ae01c40398837110a22fc18182ff11fe26240dc81b0936b1c0c38489c30e0a271c09e8707138a11b44d385b917e617bc4d48649136214242d683b5075e13744da805700e201cc41b8885117e0c147c049b58e061c244e18707138a11b44d385b915ee04f42d685a7076a0ecc1d783a9048605c44428f81035e1c0c38489c30e0e271423689a70b72142437c830501be1a4c4c487ff03721c4c47f877104fe006c0f349b188da0f2c38189b508da2ae44d849bb80523c124d8c5a70b6204f43818705138e1c244e1846d134e26ec4d4846300ae11740238707138a16e41d983af00e201cc41b888513620c0c18282ff11fe21744c481b9041a00a40014ab98e121c1c2e649bb8bde0eec5dc446d827a1c0c38489c30e0a271c23689a90bde2fa2312cebd019514060dc82d288db1c0c28088ff08da004c2d683af1e4e20dc00a8fa08a03140409e8be88a0311b4009813d0e061c1c4e28705138e16c42d685a7075e3e8c79388370c4a1174231841d082a011c02b80730b6e221428088bf0c9a26247888f588a031c0c38389c50a0226ec1ee8002917f1c1438189c706ae156438489c309620a040d28707138a1be41da88be93631c1438189c706ae156438489c309620a040d28707138a1be41da864b0a0a22fe34987f90ff61c3c388874b0e6a1f4c0b080b90b2e047c0be80771eae22fa312c7030e0a271c7d1846d00261c1c4e286f90b5a169c1da83af07520ee41e289b50c9614142a886250b6e1a4c3fc870f0f82134c06d811d10ba03847c646258e0a1c0c4e383c5136a1c1c4e2864b0e12270c2368013027a16c42d683b3075e0ea420d820d0416003c0dc81d90cbe2fdc3108c0504ba2f2c11f446d827a1c0c38389c50e12270c38289c70b6216b41d983af0c4a16dc2dd88ff08da2a3420e820d0bde26a40dc83c51312197c3268a9288db1c0c38489c30e0e271431285bb11fe16dc09e8705138e1be47cc8f95006a00b4019885d106e068c28684b11ee226a42aa85ef1572015c05e87330e6a1cdc39c870f0e221c4c38a87b90e821f543f68441087e04342cb8627077211b44d88eb113761a0c2748c0095731c0c38489c30e0a271c2f7813d0b4e0ed41d983a9157201644428f6b02dd3dc6381870913861c1c4e286250b7623fc0198837006a21740168f951f3204f42d885a71f06118c1e28f709f2305bc7c4c05100053dc6381870913861c1c4e285bb11fe04f438283b30752090c7b881b90cbd3e0e3818709138612c438389c50a1a068c02b80bd0e661cd439b870f0e221c4c3a587410f1a1f540868185110a29b60348002830b1c1438189c70df2167c1da83a10ab20d5c2cb8161072e061408f8197117d189609e87030e0e271438489c30e0a271c2d885ad0b4e0ed41d786250bde26a47d18a6d1f22118c02b807100e620dc44281a5050215641ab87ab0e661c3c3a5816102c6036c7c18f889f471c0c38389c50b5a0ebc1828f951f433c1442e4bcb80d6000a536c7030e0e27144da85050e0a271c3258709138618942f789a9027a1be41d983a90d261fec388873514da2a2c7938a93106e0a0432f87ab048606e42e74a6d8e061c1c4e289b50a0a1c144e3864b0df21a4c3ff87130ee21fec38887350e12270c31285ef135204f42d885a707660ea47cc87ab08c6090c20781af17ee079c32f81b911fd1eae02b8071106e06943d54625827a1c0c38389c50e12270c38289c70df22a345f98405081e3e6431287e70e221fec7ca8a6d136a192c282869294db1c0c38389c5027a2a347ca8bf3080a103c5dc8bcb07d2131c53685011f3f0f547cec3c11f371e543cf4f9586060c1447f803510b929b609e8a8d17e6101420787030e12270c7cc86250fce1c443fd874114da1c1c4e28705138e1be42d685a70d261a44324864d1f2a13944c4810d01d62172312c13d0e061c244e186f90b62169c2cf862b0c4a12a425284b10bf626a44d8883708c602fc24f4f9984fe0a0447f8033106d3e5e2d683af1e093e56330813d0e0616b42cf8bf3080a2f2c27d84eb13753e4609e87030e12270c38289c7078a26a42f78a8d081e2fca7c4c11f027a1c0c38389c50e12270c38289c70df216c42d685a7076a0ea406d84e502da192444286931f0e05443fd85ef0e2226a439a846300e220dc4dfc2810f5712c405e413d8e061c1c4e287090e0a16b42d3859f0bf204f428085050a1226ec4da89a7078a137c1cac63b09ed04f638487050bf204f42f587030e0e27144e386f90b5a169c2cf8f8901b60e54324864b0c9a26d44c484df01d603b41dc844b078a217444289a7034615641ab87ab0e1e1d2c405815f0daa047c29f89bf1f1714ac5ea47ab8e061c244e184ad0e0e271418281a30df216b42cf873f0f561fe408583f30d2213ac33084f713750e567c480db027a17ac3818707138a1c244e18705138e1be42d883b507663e2c44281a10ab20d5c7c386d7072a0c0c182880b102623fc42e870f0e2a1f943a8862b02c612b42588057134e20dc01a80cc9f173e2406d87090e0a17e409e85eb0e061c1c4e289c30df23e2c34987f90ff6200438787110e2a202c3f387451f2221740d1810f0026)) (q (ReplayFast.packedGroup 6 0x235e09d8f5d09460ecc1d7820d041217b600380028a9305d456d431f923216ec46b8ba082771c1c3818a1f0e12287409d89190b7617b209dc1af0e061c1c50f870514421c2450e86f9027627ec28485b9037226441e4864d06aa0bfc34987f90e1e1dec15b80db0a920ace38387050b5a169c270865e82771c0c4d38703056600d4431803310821c1c50f87051442193409d42b38e061c1c50f8705144226d44e18057035e1c1c3818a1f0e0a28842d683b5075e0acc420831f112e15641ab81b913220bfc50b80db01be26a250bc1a11e3d0c7e03689c2856706e43848703143a12c414081a51386015c0d78707143e1c1451086f90b5a0ed41d7899106aa0bfc09d8863023a036c15b877b0efa1c3c38887330f121d3405c839705663ddc44b42b380ee1c1c3828703076a05940748f570cbe23440bd8b4282771c1c3818a1f05fe1c1451083550e12287414081a5138606bc37c85a7076a0ea42868a1701b6037c44b816d00862ffc387877b10160acc09d83970f161c443fd8af882770a5c381870514421be409d88d1026e04e44e88a1b063e152c369413b8e060ebc1d0836706da0dac4e88965027a04ec0e582ea97ff1c1c3818a1f05fe1be43fc8af98d2616dc54bc9c50005285e3838703143e143417f870514420d543848a1d09620a040d289c300ae06bc37c859f076a0e8415b877b0e1e1ccc39f87890172042c1cb80770302066c46849c3835e3d743838703143e1c145108709143a16b42d383b507660ebc1d485ed0b6e16e42dd89fb123226c442089c3034a08fc0dc899106aa285c0b88897152e082c08e88631d76037c57d862115f12a5e17f8013006a218c28680df021e0adc795873e942f1c1c3818a1f05fe1c1451083550e1228742dd89190b7227ec7ae80db056e1dec387873f142e004c01a8863150314340874a178b6e16c42d683b3075e107410583cd09ba2ffc3108ebb180927162d885ad07660ebc0168f2893871c0c3838a1f0e1228742f685bb12321c1451089b58c9a269a4d8c5b1076a0ecc01980cc8bdb2f9c38387090bda173a4d4c11d10c517b638185ed134f06e44c849898e121c1c0f785ce8bdb2f9c7ae87070e06287c3828a210e120ebc1d0864d0bda2ffc31f8ba30c76173c60081ef129f253c5b945ed8e061c1451087090bda28724a7c2ed11ff0b6c09e48d781a62bda45fc00b000522e61df8761036522163838703143e1c1451083af07521924326864b1322286416980db01da03ac44b8863034215641ab81630a1a0c14087885d8e96203439f483792ca01f450b48358e261fa23d5c00b0195128e1d983a90486011411d446d8e121c1c2e780350b990256384870717ee2d6c10185d48127024c09e8101012911065418a8107d62a2a0d8c69307ee1ffc3f587ae812b0fa409e87090e0e1c0c2d6859f0c7618fc2e684f714a229542dc8ba105ba2fe2049c13d01fa036c2cf83b5074206c404a8093033502561f480db0e121c1c3828703075e0ea447488e511ce235c2dc864b01c62a4c5fb88b90baa080c16940938742167c1da8197009204f406d83af0752024c1688003000a002c53d82df0c862a5a049c13d01b603f4080809503620e842cf83b5032e110417c87070e06024c52280e31331024e1f480db0e061be42d6859f0b7211b4049862b0fce1c443d687fb07ee0fd434884cd079e198427d8a3c88db1c2438385488883012438487070e0a1c0c5338a651486192c75f8a92812b1c24381859f076a0e8425684af094623944238a37012a066a0d8c5ad0b4e138a049c7050e0609ec13f8281036219344258093130d06c638183af075206c404988350a0220ba0d8c703075e0ea449e850111e506161d983af1d7e082a09ec703117e21740d889b10e12270c38389c508da269c2dc813d0e0a271c2d883b507660ebc1d489b50c9a26240c289a90bde2fcc31182d30476090c07680450882000c03a80130036032c47f800b1eb1188e384870703721752220c13d0e061c244e18705138e17bc5468707138a11b44d385b917e6155445f885d060a06c44d88509095a1be41d983a100ae1104315862304f609fc14085fb129e23fc41b81f9017e09d2220c1a30b5a169c3f287e70e1e1c443dc87410882043c1dc80db09c906163818707138a22fc42e8305034611b44d385090e12270c2568f531ee2015c0398071110a20dc14087ab0e661cd439b870f0e221c4c3a587410f1a1f540c2810c9ee33d4c3818707138a1c144e389b50c9a262445f885d060a1c244e1846d134e16e428484ad027a16c42d383b30752118c12183b9035e06e41fb88ff0f6609fc0f387170ee926d63818707138a22fc42e830503621c244e1846d134e16e428484ad027a1c144e386f90b62169c5ff86930bde1ffc4d487130f5e3d4c1fb89b50772118a7a9c703117e217423689a70026005c7938836917f26c4381870913861c1c4e2846d134e16e4284813d0e0a271c37c83b307523dc47b980db01d603a44c4888506aa0bfc34988bf0ff2090c38781af1ea53dc64d887030e0e271438289c70c9a3dac4c441b18e121c1c23685cd03613dae0758f72936b015c381870913861c1c4e2846d134e16e428484ad0df20c1434987fb0e2222fc0d18735110a01b441b8281017922fe02b87030e12270c38389c508da269c2dc85090e0a) (ReplayFast.packedGroup 6 0x73446d81cd17d204ec21d843307660ea45568ab10006014c11f4aad8006019c0774a1f8c7e073409d8ba3172610ec2198aad1736285e02380028ec31d841e049919eba073409d899117d1253e5d18c01075e0e844a7499187662ffc32480db0e121c1c38287030b620ed44c88a6714ca22a42aa835711b6265c17f88d1035e285c02b8059136b0334423499187662ffc32480db0e0e1c1438185b1076a17bc53488ad0aae236c4cd82ff06a6000c25181af142e015c02c80cd1095236e16588d085af073409d8f5d1f2e0b5a411c5bf125d0b5e2d383b507660ebc1d482d7041a0b2c00180ef00ce08fc027816e85af16c42d6841d0e0e1c1438187ab104617bc5348a1510de24d42dc82d6904716c42d6841d0e0e1c0c5f98bb9151a0fc47688a12839b04ec38185b10b5a0ecc1d78837132226d43dd8a1f083a2ffc7ae81cd001e082c3d585ef17e62ee45468b7303c20fc448b41cd906e26d450f899117fe208c3dd800102761c242d885ad0b3e0ed41d983af07423d74769820b039607340058f37027a13d40cd863b0856236c6008bbf08662f8a769c5b10b5a107438187ab10c617bc48c8bf31da316ec48b48238b6216b420e882310c12ffe383870501d2039c32f48618b6216b420e87090e0e1c0c435886d12322182411c7070e0616c42d683b507660ebc006800f0196082c78288230f56215c43688610b762ea600c8a8a943f20dc4da87bb02761c2438387050e0616c42d6859f076a0ebc1d08ab9082a0f7431d863f001a003c2fc82f303363c1409e82b511b621b4333886891b71c243818ba911b6294407e8a1e97531c2438387030cce04045328a1f8bde2c723ddc7050e0616c42d6859f076a0ecc1d783a1143e003400780cb03363c1442588e910de2bbc55c87bb07ba28ec52b807b01fe2b12577c7050e061c1c534870914ce16c42d6841d142a16e400b8a8a943f1c14381870714d21c2453385b10b5a105455c8919142926d6004800702761c2438387050e0616b42cf83af074218ec31f85f909e60bcc4da813d056a28764dd85ef14ca28663338a5093771c1c382870314d2199c52b499187660ebc1d483a1132203c407a82cb1e4200041d983a9004601d44d0cf5d0485264600086571eba03bc7cb8029004601d41d983a90376090a4b2c3b3075e0ea41d080071e4124662dc8441176e225e1f68bc890c71c2438385ad0b6210542ea8703142621b4499801b08811eae38487070baa1c0c532886b125e28442df82d780362a2a15acba91da22de209dc7090e0e3d7409d82d709460ad43d588370006173c2d885ad07660ebc55c802d1e4a081a420c7090e0e16c42d684150b9920de26e83cc8f57225c15a864913a2015c16b85b702761c1c3818a1f0e12287437c85b10b3e0ecc1d789191ee6218c0d1850d0d261fec38887350fce2bbc3d58841050212c405e80b90c52004c03b85fb040e003c0e5849f106d246609d8f5d11a3128c001489782763d7438184a30e0e287c18189191376000a15ac13b1eba1c0c2518707143e000c15a83031376246215ac7090e0628743828a2113a2225c036884109620a040d28ed302ca036c4d0829700ae0b5c2db8707143e1be42cf83b507422ffc50c85050c960ad43498b4313221fec40080e70e221c5443187350e8a042c05c8175032e234244bc13b1eba1c0c3848a1d0e0a28842518ed30006036c4e8805705ae1c1c50f86f90b620ed41d9889700ea06842ac835702c61d2c3d5870f123217543c4827f004e032c047808d12ca23441b68303072d3b4e09d87030e0a28843838a1f0b5a169c1d783a905a63dcc271899110c628643268ed297ff036c16b85b70e0e1c0c50f870514421be407480ed10c6264428682b48f5716c41da83b3075e00943d58206856b19341aa82b515f31a4c3bd880d0ff126ee3838703143e16b41d783051376218a4d0c7070e06287c3828a2102760ebc1d482cf13422642577cf7f05ad286e20783c893f71c2438381f90b9d274609d89c39eba0ecc1d48242936b2e8c1d783a1000e2dcc1758b1d13530b6409e48d780963afa442c7170e750c7e31f82d285af0b5c3838703143e1c2450e88d7123216ec57b813b1eba128c0018f7310c62c6c18f8109000a2a2a18fc7030e0a28841d48f5d076604ec11d82d7063e1c1c50f8709143a235c48c85bb0946000c4d48b3d067e27441a88f7310c6143414b8af70606083c12180570df2167c1da83a11636066c08488d1110a0d9c349832b1e021fda4d4c13b0e0e1c0c50f8709143a235c48c85bb16b2167c1da83a113510b5e09d87070e06287c3848a1d11ae24642dd8b591eba128c2cf83b50742000c16b89a9823e26d45b881dd151600144d442d785ae04ec7ae84a30e060ea41d9824300061c1c50f8709143a235c48c85bb0476167c1da83a1167a059419f8075028a02340cd42d782763d74251870307520ecc121800301b61c1c50f8709143a235c48c85bb14d609fc18180570e0a288437c85b1076a270c08f8165112e01d41ab8aef05ae001c3d542d797420ebc1d08b7105ae0bac09e49c38e0e1c0c50f8709143a235c48c85bb17422cf47728f6917f60c9c4e849b58e0e1c0c50f8709143a235c48c85bb167a167c1da83a1001626a658d819715b605d446849a7802a2a2a18fc7070e06287c3848a1d063e))) (q (q (ReplayFast.packedGroup 6 0x1c0c2d3859f027214f451f41398a9615b2045c06f0e121c1c38186f90b6216b42d3859f076a0ecc16b808b09ba112c22d83cb14862914066841b0c7618f442285b709e614f40d284b1050218ac51e8a3f0fd2152c38987d50ad9022e38387030b6216b420a8841017e022c50940bf886611045d783ef176d022e42085ad0b62105431f82d70c92036c38487030df20ecc1d783a907422844045820d041606bc165898f0c7a089479382ff06aa0adc1a3883f0ef627340d282810e1e0a643c4813d072e07241b28962811716b42d884151082188a037c7070e0a16c42d684c71eba022c09c864b00de02fc20a852d0cbe21040a0862387262f9a296c5ad0b621054384870307660ebc5498bbd179e0fb4508852d0c46245c420820c8c471c2438381db0b7617545fb452d80061f3c0dc862307262fda05fc06f02721414325808b1eba10c426385b10b5a14b420980bf17ee2ef45e7839307d6000c3678b5b03721f3a1c7cba716ee0ebc1d0838f16411f3e2d885a7075203d40398a6f1e5d1b3e0ed88b8817f1c1c38283b3075e197c31f82cb0c7602fc10483af07420bbc00181d900d6085479140bf8b62169c01d8901017e000c026845e8a5b004c06d87030df216b42cf83af074216dc4fd852d0c7e18ec23682ed09e604f417d82b50d26199c40088690e2a068c3a2810e8a5b10c45de87090e0e17342e783e903b6080c45c8b5a80df04e4325808b098e1c24383806f0a5a173401685ce8a5b001c2d885ad075e0e84209852d07262fdc58d8b710c7e0e3c5d0452d800e0ecc1d783a10052082407982cb057a2c845bb8ba7071f0bac4d4406f8b620ecc1da806f0196022c2d68139098e0ebc782838e87271c2438183930b72208a1c9c7090e063b44508438f81e621042d685b1082a1c0c43081410f56246441f80b7122d05061d983af1e7d02de2dd89a680df04e40458f5d098e036c38487070e0616c42d683b507660ebc1d483a100ee001400584151e4203c4079806f019a3d643d585d5123220fc48b85bb15160054430406f87660e841d483af1e4216b42d884150e06015c0378ab910c2082c3d58919107e12c40d285050c961c243818141016e02e400b8281142105062a88f7d0e6504e60458f5d0aa2131c3838703071e14b443685070d9e03c407980730726000438387030df216c42d383b507660ea422f816f023e218c55880c9085e28e44248139027e239c4fb857900f60d9c2cb818902821f3a558c7030e0e1c2453286f90b62167c1da83a10846297c55888490502127c2fd86270fd21c4c3ea85970ae2066c4734863875e00140058f5910c52ac62d883b507662ac21c9c7030e0e1c2453285b1076a0ecc25284b1072628e442484531563024406446cf9eba1b3c26385b10b4e117c536c5a7076a0ea47c880f0913f1d043fe87d28d9f3d7453684c701e114b61c787070e06022c7ae855101b61b3c45583570a5a000c44f88e70b62169c2cf83b5074201ac0cb8a6f80a2117a44fc7070e0616c42d383b5076601ac22f8051113e10940268ac71472032403d884893331c4c39b452d87660ebc1d483a11e421c0c38387cb11ce000445585b10b3e00145378a390932108c22981470a591f2e2d6859f076a0ebc1d08f05000a066a296c5b10b4e117c20f87070e0626644738ab11472108c52f81250ae2057c3a9852d0e2e1f2a558c3b3075e0ea41d08f2114df1c0c383870914ca008c002802b0052212450989330baa01ec2de8ada9333167c1da83a1032d227e08f87070e060ed4213804d14be3d5c09288e68d9f1c1c38185b10b4e0ed41d48bff01ce266432886cf000601a422f805102dd1b3e5e78bbd0b6216b4367802b08291b3e38487070e06284c1f683eb15262fdc01485d4871f1c1c38181a1034622ac4368bff01ce29bc328899881173d7426387070e0616c41da83b308b60f2c1c7808b034606944368849006203322b7c7550311022e381838f0e0e022c27f8a55099f16b42cf84f4828320643aa408b8e0e1c0c1c7870914ca3d7422583b90aa21be42d8859f099e0504045859682833d74225838f098e0f2c36787070e061c242d8859f0ade297c0a088e70af228e424b84990092000c0508616828316b41d781410272000c078802b1e0915be38387030b62167c2b785711472239c24c809f0132000a367c7070e06169c2cf86cf0a7e297a367c7070e06167c1da83a10ae2065c473408b894a12c41c98a39109212640458002899f154406d84ce87271c0c383870914ca16c42cf84a5096228e4424809109310e3e26383cb1eba112c1dc855101b61be42d885ad0b3e0ebc1d0864b0a0a134c3e087c30e1e1c4439f87f9101e1b5c367838f07260d5c349868f0b6e198420d8013021e2ac431f84f3113e199c177813c913f1c0c44f8bff10d12ac62f28be0955b014c00148db8e121c1438188e90bde239216bc7090e0a0b5c38385f90cbe0b2c0e688d085af3d740e6883705ae236c32b88d103da06ea50fcb1d17460ebc1d082ef18020b7409e48db8c7e04ec3848705132204f431d85f9129e16b42cf84f711b60ad250ec0431ead26461d783a105d5128e1d983a90486128c03a48db8e121c1c3818a1c912f018c001443388820fc444b42d7839a0ebc1d082d713223d7431f8a1f086618ec5df88d113120bb447f8b668867) (ReplayFast.packedGroup 6 0x23921aac7030e12211c497827d108621ac00a870714ca0c1428681a300ae16b42cf83b507420014004803f033623941aa80bd0e6a1c443a089a702190d5638187090e0e16c42d6859f0956129c09d8a37093211342e78412839b1c0c384884700da00043838a65108621ac182850d03461be42d885ad0b3e07341aa84ab094e12bc09d8a3714223ce4502892f002a043c53b8745000a001c38a849915ce2004226898f0722104a502c7090e06000479c85b10b5a167c0168869082a02842268617092d073603687030e0e1c24532884310d60c1428681a30df20ecc1d783a104f209f44c0892f039607340878a770e8a0014004871504da2b9c4008223131e08241c8c6610b6e1a421aac7030e12211c036870714ca210c43583050a1a015c4ef81cd80260ebc1d987030e1200544978355040e06bc00b8a11138a16dc3838a65060a14343828a670df207347ac89970c9a2be415b43558e121c0c2cf83b50742002c0e58ac30336260403c88e4839b1c14381870914ce169c1da83af07520d5c1aa83511152265c4f9816d1eb204dc00581cb11ca2b0c03c898080db1c0c383870914ca210c43583050a1a015c3828a67075e0ea406d81cd07220d5c1aa88a9132e05940768f2f00da04ec42384ab13be004c00b8015142224bc4e28f59079a003c42041cd8e061c243828a67039a15642aa88a900e604ea4efc1a3021e02f43a087fd0e6926a62d6800d000a002c7a78ab91325073638187070e122994421886b060a143437c81cd001a001400589930b6e26a434886930cc219244c789189353036c38187070e122994421886b060a14340d180570e0a299c2d6859f076a0e843fc88010e1e1c543a587450532042c4548165032e23944d3c0ff09ea29424caca4301da265a4c9c5b10b5a0ecc1d7820b08361eaa4c7c7090e0616b42cf83af074213ec179891f94a2040409e41cd8e061c24421886b0b5a167c1da83a1033623940e6898f01fe247c528498f81b61c0c383870914ca210c43583050a1a068c02b870514ce1be42d3859f1626042c48c873f0c921c3c3a5880b05321b4c45486a102ca150c58287e58a56296a0e6c7030e12167c1d083b50336239406d870714ca210c43583050a1a068c3828a67039a11344c78a5101fe042c48c873f0c921c3c3f280731151263e2cf85ad0e061c24421886b07420ed40cd88e5123f13d41eec7090e0616c41da83b307be00241ee8a3701962844423801700f629d20e6c7030e12167c1d083b503362394000884310d6073448c80ff14a210ac1ef84ce9233036c38187070e122994421886b060a14340d180570e0a299c590810b0c96193439f8a43132e1c3c473c0ed0e960a64454489396862b7c0ba8b2090d31c0c38485b107660ed406588470b5a167c25384af095628dc508813b0932113420a48658e0a1c0c3848a670e0e2994325864d148603ac4cb486384962dd23bfc8190efd210e1d983af07520e8479080570e121c0c3828a670e0e29942d683b5075e046406d8843000600a401587cb0046001449785d507262394423830314d62c6c56d827d030205d477f8b3d02ca22a2430c5410d421b4a421c3b5075e16b408c80db0e061c242cf83a10082066c4728843108b019c45448438e0a1c0c3848a670ab2067c02b82990e961c3c3998041008a004c1d983a90742018c0358847027612ac05e827904fa2604497826d03da3d7411d483f9e0a21aa411c7090e0616c42d383b507660ea422f8427009a01442128a5b019205bc7ab8a37108e22a4472807b024a2b1a3f2c6f90b62169c3a5880b05321b5c02b85eb08c51f3e182868f021e20043c4c7d90e89022e311808b07d63ae45b8408b96d22e041248bcc80331c2438385b10b5a006420a85cd01151b461248a7c8c472dfc5dd824916cd022e2d38019011616b4381806f0b62105405f84df140904e602688be80331c2438387030b6216b42cf83b507660ebc09c841b0792112c22d80cd0032299450988490a5a24cc1058be70da22a0c3118a910d1a126430a46238e0e1c0c2d8859f0bf6188c24b8a388da30fbc5e3452d8b7a2ea200cc5b10b5a04e420d83c90896167c00c84990a5a125a346c7090e0609a430b452d8e121c0c30b84678136028400140198e121c0c30a808b027216c42d6841b07960ecc1da83c908b60334296844b0e121c0c1d78019041a152c3468a11107e069414084670f1211a43688bce8f131c0c5f086d18c9a06e44c744678e061c2450884a50df230145e68bdf0c4e193434484670fd2263c38980ed0faa224c2ac85968d1b1c2438185b9108e1a341f7862315211a363848703179e2a0c3268017132e03ac435462387de11a4543454b97922f642348bf48a5b1c243818a01146e210c2dc8a8b17ee005c326886501d6264a00cc5b10b5a106c381839317922a2c5ec8bf508d2280448f8019108504e638487070b9a01bc38487070e0a1c0c2d68139148a3d3c2fc44418e121c141a6c4310bf10a661ab8162827301bc04585b70e121c1c38287030df216b41d785cf0bf23b847a78f27148621140d284b1050218ac3f287e70fd21c3c388871310161fec3ea8441147a04e414c8a3f0d4219143608f1d13be26541a6864d0da1110638186f90b5a167c1d784f30cc2190c33f8f1d027a265417d864d0d1910ce3268f8e8533)) (q (ReplayFast.packedGroup 6 0x211c00a892f03721be41d983af07520b4c10686490b6e1a4a0c5c7030e12019c4cb87f90e0e29942d683b5075e0e8408c886501d62c8452182bf0a0a062c17d855483170ed41d785ad023221941d087030e0e1c2453286f90d1e1984177832b0279019e39f87050e061c24533870714ca1934033886b031614142848a431422018c2d683b507660ebc1d483a102323c8459082d709ba00ac411800283171c0c383870914ca0bfc3828a670c9a1be43fc868f0cc21cfc033886b03163dca1aaca510cce04f20c5c7050e061c24533870714ca19341538063075e0e84590865f05ae1374411832b000604f431f896505d502d62d885ad083a0f1407a406785fe068428680df0215018e38287030e12299c3838a6500ae210c43581a30a1a0c1403189970316019c05a418b8e0a1c0c3848a670e0e299403189970c9a062c472884310d60c1428680570df20ebc1d080fd027a0d5417786610d1e1fe4387874b00da019c454406d8346156406f829880cf01b4033800286ab1c24381884310d6062c47280ff14a216b42cf864309ed018e1aa863f00c5134609189f280c701b403180030e061c240c588e50082010c449406380c61c0c384870514ce1c1c53285ad0b4e192c2718a4288e72bfc57e406380c60d5403687030e0e1c24532884310d60c1428681a300ae1c1453380db057a1544001804108e6043c39f870f0e960a6442244738e121c0c2d883b507660ebc009820d019624bc00a884680c7018c38187070e122994421886b060a0ebc1d485b7131211cc16980db09a215bc52144d18e0a1c0c3848a670e0e299437c84d08b2714fc52d456f8e0e1c2403185cd13f615bc1fe84730b5a169c26f456f8e061c242d883b3076a01b4031898908e6000c02080cb108e011c1d783a905a6154406d818b11ca1c1c532884310d614340d180570e0a299c37c859f10d2126451b857900f6165c56f87d10c961c3c4738a4288e718fc1aac7090e0e0d542e787030e120d540c588e5108621ac3838a65075e0ea423982d1059e164c2b7447380da018c1aa81d7075e0e8423946cd8e861fac3b8459380c601b4384870303ae062c472884310d608dc2c980ff0cfe29422a8c7050e061c2453385590aa222a40768a428b271c14381870914ce2c8448c86cd16390d561d783551e3915be1d783a105de04f407e8b2116361a1c5914555827a11ce31d82ee86ab1c0c384818b11ca210c43583af074218ec177813d01fa0cae38187070e1229942d6859f164613dc50c41cd8ffa1d020c5c06d011a000a05ac8a90ab2037c14c885d021502763c58396811b0ed40208a1c80c701b400187090e060ed41d983a1008a0104021808d04da3d5c4c088e500f2018c423408d8e0a1c0c3848a670b4e167c1d483a1008a010402180471dca0d2c2a18ae313e61ab452d408b8e121c0c30b406d8e061c24421886b0002022c04e800d011e024451b861b00da2c3c58f8469162601c4215406d8e061c24045884310d6027404688e5012228dc2bc808f13020db400680050016264c2db807700da1c1c53283050a1a068c02b870514ce1be42d383b5075e0ea41d0898f01fa198409e869105d61fdc3fc87190e1e1d543a58189023e05b4454855902460a644f980df053a265a04ec7030e0e1c2453283050a1a1be42d8859f076a0ecc1d783a1019600240038027004a066c1c985d511ca2c6c56d8b71131e03f40c081750cc204f459e869105d61fdc38c8781013a09b45c582471301027614b87050e061c24533820f067e27cc1a8832a81171c243838355013a00b42e687090e06027400383b3074200144238355005a284425783af0412088c1368981001216c479b80a108e6022a050c7090e0616c479b861a813b0d543818709108e210c43585b107660ebc1ee809d142212bc0508ab9041602fc0e58f3708e5028600087090e0e002c2e68184813b0d540e687030e12211c036870714ca210c43583050a1a068c3828a670df2169c1da83af075227142db855500ee002c0508a37094e062c4c0809d11ca15e405a838b1eb2265c32680df0d2622a43fb816d0e32047c2b740b58e061c24421886b0346015c05a418b8e061c24421886b0346015c13c80b58e2602e2050c555001601dc1aa89c50b6e1c0c384884310d6211c1ee81cd0e0e2994182850d0346015c3828a670df216b404f80a111ca26041b682790e2602e405a85930956042409d818b1e9e1d5452187190c961fdc34947138e061c1c3848a65060a14343828a670df20ebc39a87110ff61a4c3268f59132d15563818709108621ac423835507ba16b42d8841507660ebc1d0886908e63cdc0e5826d0446081a239c3550e061c24423870714ca210c435850d0346015c3828a670df228dc4d389810c3601f413c8add15a602e423984690e6e2b5c389844d0faa04ec2aa8596934f1c2438183b30742072c30a827487bb000438487030e0e167c1da83b3075e0e84006800f0336082c47283dd0b9a294479c80ff146e01ec56243558e061c244238001108621ac0d18057125e005413e83550f56269c3888735017a02d42538077146e3ce443449a784fa005438187070e122994182850d03461be42d885ad0e821dbc3fd810d0722106c2db81e50d2206f4330898e8723000438487030b3e0ed41d08f39001a28dc53a819b00f6) (ReplayFast.packedGroup 6 0x29942868305056e037c4cb80630df20ecc1d486930dae17ac12181b907262ad403180870b4e16c42f58461077604ea21ecb37086e2a8a15bc1a109c1057e0c587050e061c2453383570ab20684031870714ca1be42d683b507660ebc1d4811910ca03ac06d899702be1d343a887110e2a1df440982b70dae06bc219c5eb04850a7604387030e12169c2cf83b507420a7408f819711ca04942c9429d8e061c1c3848a650a0a1c14533864b010e0d5c2ac81a100c61be42d885ad0b4e0ed41d7852f10d6046406d815f0e9a1d4438887150f86204c26986d70772117c09d82d708762af2043c7050e061c2453383570ab21c1c53285ad076a0ebc043811f053a004c2198a430a5e21ac21e81188a5f14140d0830501c21386087885d02bd10f638187070e1229942198a430a0a1c14533864b053a021c028811f06ae15640d0814f0df2036c0af800301e21d2c014802b0e1e24bc1c987f906061a4a219c29d010e1c243818051023e019c3828a6706ae15640d080630df216c42d685a70866138426f80db0c920b5c0af84630ea217ac38a88130dad10ce38487030b5a167c1da83af0742000c0028009033613d44728a5101fe21ac08c886508790a762198a890e121c0c043811f0e0e29941d983a107520ebc0338f2110d60c1428685b1076a018c0668847053a296c29d80510e0a299c1ab855903421be42d6859f021200540af892f0e961c3c3fc8a970b6e1a4c34886490c9a19844cb864709ee0a7c48f44338e061c241d983a107520ebc790886b0b620ed403180cd108e284400b8a88853b148c0438051029e167c1da83a1085e051c0cd809f000500662f58018810f107c03380630e121c14381859f076a0ebc1d0819711ca021c52d81250ae22a8c219886b01fa04f429780df132e15545a386c3053a3d2a2aac7050e061c2453383a907421a8435689f3053a0d22297c7030e0e1c2453283050a1a1c1453383570ab2068403186f90b620ed41d9815f0e961c3c39f87d1021e165c00980b3136910ce38187090742167c1da819711ca15c4092870514ce0d5c2ac81a10b5a0ebc1d4811901b621940af8b430e921c643e4852f0d421ab44f9863f0691021e38287030e12299c1ab8559034216b41da83af031610cc435811901b621940af8b430ea21c5440980868867019c38187090742167c1da819701f223920c5c0d500cd021e1ab85590df2169c2cf864910c1019e38287030e12299c1ab855903421c1c53286f90b5a169c1d783a900ce1c3c3a5880b010e062c2f584330dae1b544cb86490c960b4c52180db02be155477084de8aab047c35087090e06169c2cf85431f16296a0c5c06307520ecc12180878e0a1c240c585f90e121c0c3828a670e0e29941ab80670e1e202c2ac86f9031617ac36b864b14861b5435086490866265c043874b034216b42d383a907420f14272822501b60af41a3815f13e60ca4585418b810e019c38787c10e0a1c0c3848a670ab2018c3838a650b6216b42d383b5075e062c23183b9078a290c325850509a6036c070811910d5062e0c580870276018c54f83bb80c61c2438185b1076a0ecc1d48059108e0324013832b9ede08fa043c0670e1e202c38287030e12299c1ab855900c61c1c53286f90b62169c50880871486192c36b85eb0796118c09d83bb177a197c0dc832a89a317ac1d983a9009e08fa043c7030e12021c06d832b0372265c06f8f7310d50cae38487030e0e29941c985d51635021e0c581af00ce1c3c3bd874b0e0a1c0c3848a6706ae15640d080630e0e29942d883b507660ea41d0815f023e0adc4cb8299108e0324002832b03da080c57382bd030a012c043834509a22392195c7090e0e00f41c985d501d62bda15fc04d00050a660578298856f193417f82b6853306e47b5803e8317019c38787050e061c24533870714ca0afc52185550c9219344cb856f0372062c50887ab01d60caa0c5c0630e061c242d883b3076a0334423870514ce15640d080670e1e1d2c2aa86490e0e299432689970ade0a6402c89d1057e290c2d6818b1e2d15be3848703057e290c2d883b3076a018c06688470b5a169c1d780db0ade0474272871310d51556384870300ce1c3c15f8a430b620ecc1da8063019a211c405874b0e0a299c1ab85590df216b41d786d70bd6155406d811d10d6037c4cb856f03161074389c3c50276016453981b9002a24ba2b7c7030e120ed41d785ad01b6047443580df132e06e43d545558e061c242d883b3076a018c06688470e0a299c2ac81a10b4e0a6402c89d108c60f14508832b087b13745f6432b8e061c242d883b3076a018c06688470b5a0ebc08e8a77002e21aa15fc7030e1216c41d983b500c60334423880b0f821d2c3828a6706ae15640d0870714ca1be42d3864b0a0a1b5c2f582bf0532134c02c83b908c6274215fc7090e0616b41da83af01b6038408e886a83171c0c38485b107660ed403180cd108e019c38787b90e961c1453383570ab206842d3859f03160ee41e2813b00b212ac0b0843d023e3b9420f8ac10a861f920c5c7030e1216c41d983b500c6033442380670e1e202c3828a670ab21c1c53286f90b4e173c54f805913a206e423189970bd610ca033c7030e120684031870714ca16c41da83b30e7e1fe40338997031621ac2868305021a042c00980db019a)))) (q (q (q (ReplayFast.packedGroup 6 0xea41da806702de0ecc1d783e303aa03b41ff83fd0a7e083431e863f044a062c5f38ecf00321c0c3108605167e300c5ed852b146503b62d885a708be0b5c4e181b90565024e03387090e0a16c42d683b307520e8402a823f04723b842fc84251ece09cc049898907c607540f6841c8127019c2d383a9076a05bc1d083b30c7e0d1402a87090e0a08fc2fc84270e061b0c2128f6704e6062c4c8813d012606fc5b18b7504962b22049c3a9076608e431f806707420d14381823f00aa1c2438285f9084e1b0c2128f6704e6169c1da816f031610c477087070126197c15981bb098e03bc1f18035020e0fa407640938b620ecc1da80c90e063c8c049882e83171c0c0c5888281db188c1de87970e161c74076890500422a42076c6a916f5024e1d983a1075208fc03380550e121c142fc84251ece09cc3818427047218fc1a286c305963c8c04981d51321024e09e8019050212c40d285a707520ed40b783b3075e0e8413981d1012603b40c5829d16520544576429d8e0a1c0c0df8905125624d448582998d5a30220c5c7050e06261c4be8f7912b103de0958b4681db1c0c54d8aa915562b04551824706522562033c04f00ce02ce7ae80868127006438387050e0622ac456889110f6226c44182fb06a20d8c2dd86051df9021e1d983a9047d019e1da8051009e16c41d980490192134408f85ad0b3e019c7a4863b09ee0f92037cb7117f20b6c5d040678b4e16c422f83a9076a018c0b886490e0e1c1438185ad0b3e0ebc1d0865f07963c8c1ff83fd0c7a18fc08e853d068e019c0378a69148a2124499886d0ab20d5c28380e1002a0c0415b406f876a0ebc2d6811d00321c1438186f901261434182806f1096021c417409380321c1438186f910ce215c43785050606021e2dd8f8680df00643828703016e24ac491893512161ab40708b0080cf00643838703115621ec41480b710a1018e38387050b62169c1d983a905ae117c26e865f059608e200cc7090e0616c42d383b507660ea40318067115205c40b78019010e2ffc16b806f0012000c024882301920ffc01c406f8752018c2d383b50e061c2403388a902e2021c16b816f0e0a299c2d8809300061344028882308c213740378a4281271c0c383870914ca0ea403185a7076a019c454817101b6024c0438bff10d6068c00c80130df214343e786610b5a167c1d783a1000e0bcc27d8354810f024c5f640198126018c00c80b31579006604380630e061c2403388a90752169c1da81710e0a299c38385b117fe03b432f84dd08c6208c00c80f7000503b6381870900ce22a41d480630b4e0ed40b88bff02de0ecc16580ed01ee0586001815f809e08e207bc7030e1221ac2d883b3076a018c066884707ba24bc3d58015072103b638487030752018c2d383b500ce22a40b880ed148615443838a6517fe21ac182850d010e024c06d870514ce1be42d885ad0032118c1dc84d307961f0420d870f0b6e1fe434940b38e061c242d883b3076a018c066884701262a4c0588adf0e061c242d883b3076a018c066884701262a4c2d383a900ce22a40b780491f2e21ac00a892f010e05c41d78003001626a41c78207057a03ca043c7030e1216c41d983b500c6033442380930b4e0ea403388a902e216b41d782d71526021c4978015107d024e1d480630b4e0ed4381870900ce22a40b8870514ce1c1c532864b0c9a2652043c7030e12018c3828a670e0e299405989970c9a169c03183a9076a1c0c3848067115205c416b8bec80cf018c38287030e12299c3838a650b620ed41d983af07520e840338093019a3c84423886b010e04ec02c8a730212005454e892f05ae2af4326899701670ecc1d481b91341021e38187070e1229941d983a107520ebc0498f2110d60c1428685b1076a018c0668847010e1c1453383570ab202cc07b864b0c9a290c4cb818b1e9228443d58017056e036c28040f7816616c403180870b4e11842f587030e0e1c2453283b307420ea41d7806701263c8443583050a1a0ed40668847029e1c1453386f915263e1c0848017002a16dc57e8a11125e3d240a080f6816716c403180870b4e11842f587030e0e1c2453283b307420ea41d7806701263c8443583050a1a0ed406688470e0a299c1ab855903421be42d6859f0c921b5c405870f0fa21fe4347866109ee29442748ab5151202cc2cb4093810e019c38287030e12299c1ab855900c61c1c53286f90b6216b42d3859f075e0e84009829d1486062c0af886b0a1a0c1415b82990c9205844e88f4908c228442f580930dae202c38787f90d1e198427b82f314a2001c27583e5178d05860d087050e061c24533855906ae062c270816100c616c41da83b30752016442380c9000a1104195429983421c14381870914ce15641ab8013053a290c0c584e102c2057c435870714ca143418282b701b616b42d384e5053204ec1dd83c885331c14381870914ce15641ab8013053a290c0c5815f10d61c1c532850d060a0adc06d85ad0b4e037c4cb83af0752139416980630b620ed41d983c50532211c0648005037200f2270c7030e12004c14e8a4302be21ac3828a670ab20d5c0c5870714ca143418282b701b616b42d384e10c92138a1ddcf5d077513863a8871510261d2c38787f90e061c24009829d1486057c435870514ce15641ab818b0e0e) (ReplayFast.packedGroup 6 0x18c4258057050212c405e87310e721cdc40c87d90fd61de440087430d1e04343308003011a23a407f80fd14ae271c75882f3039228ec0de898700f60db4302824e887b1c14381808d00860104474854916790f7e21d846314410f76382870301360ed42d683af07bd04ee3818705013619243838a6900321be41da85ad075e0ee409d8a1507ba004c0c4830507bf046443743dd80321c14381870714d216e41da85b10b5a0ecc1d7811d151621bc00b884b0c4a033209dc7030e0a04ec4cd88ad01361c1c5348019076a16c42d683af05ae047420d886f00c6050449a80b7112e212a1dec09b0e0a1c0c1ee42d78e0a1c0c3838a6905ae0e1e1818305126a00d443742d787fe004c04d86490e0a1c0c3838a6900321be42d6859f05ae21bc2868be70b7624d4019884b050212c41c3868f0cc213cc52b83bd14420f761e28a4701c22bd21dec1a10aae016405e873b0e6e1e4c3f587db0e86165c274810c870f006425882810e0a1c0c3838a690a1a06843fd88010ffa1f6439a8745017a043c02c80e114420f1452342fb89ea295a16bc7050e061c1c5348019006a06c649a85bb17cd05b62798a5682771c1438188ad013619243838a6900321be41da85ad075e0a9c17f82b30cbe0ee409d886f023a004c0c48a15078a3d740b64189895a16e428481b082db026c15983b5075e16b408e87050e0e197c1e28031006a06ec251413b8e0e1c14153863b0c7e026c159865f0e0629a400c80df15ee16e450a83c514423d7409d415d85de06220adcf6502d9041626e83ca81371c1438183b50b3e0e8431f815b0c76057438287030b5a167c1d783a109e6041417788e9138e1f2c04d429d938e064e3418098831302644e3415d801a04141de415b82b618fc16b85b10b4e057426e845f00061c1438183b50b4e167c1d483a100a601342138051068a06640b789f90d860bec456415d82b61c1c3828703076a16c42d3859f07660ea41d0865f059608e40018053009e012c10b82150a7e05bc0648199012e261c42588e900f22b1a0adc2d700d6000c16b81890e061c14038884b00e622b402b80db0326107c00c84b1034a1c14381870714d216b42cf89650f9623a40ad8a3b084629842a6812502ba1d4c3c987db0ada295c1ef84f482b700642588281034a1c1438183b30742056c03d8579024602e44fc873110321ef423d85fb0c0a261c109826e832703bc32b80f083130064381870505ae01c442584b1050201cc456806b00ae036c1da859f07420f740c9811f00060a740c483871476056c1dec19b11d10e1e38487070b62167c24c83db0b9906261da85ad075e0014006811b10821374078415b834a01ec2bc80b90e621cdc40c87eb0eaa1d3c0c4838702b50a7638287030e0e29a400c83b50b62167c1d983af07420a741948007000a082424c819b126a28ec47485bb00f62b6a0c9c3bd03250f7638387050b62169c11b82cb08ba137432f43bd8e0a1c0c1ee8a6101b60ed42cf83a10b6e0ef40cb88e887bb169c2cf863d0a850ef600c84b10502069438287030df216c42cf854d024a057459b87510e961f6440687ed0e6618a405c85fb08e201dc24e8a3a8327000c38287030e0e29a400c83b50b62167c1d983af07420a741948007000a082424c8935147616ec56d8193077701ec474432980321c1438185b10b5a0ecc1d7820d083624d4192c52d14290a7638287030e0e29a400c83b50b5a0ecc1d7800f0012082408d8935016e21ba082c7050e061c1c53485ad0b3e0ebc1d084f705de295c09e8667020a2c8a14cc3ff0791026638287031376026452b41bf8fb21d4209dc0190e0a1c0c2d6859f076a0ebc1d084f7143e046417785ef027a026e4dd8a5710de02660808b2280c7018c0014097812e229c448813110ed025e14e88cb024a27ba049cab7167a054457b4067837e019c193832916f9019e5c883231759018e32487030b4e0ed41d983a90742019c0b78093009a012c031823f0c7e0d141aa83910132026c0c580970276229c4488877026206fa09dc3a9074218fc1a2835507220bec09d409b87520e841a285a7076a05bc00c87090e06091430d809b064a276c3028abb05322d02192c5a707520ed40b783a1068a026c3848703048a186c00c81bf025628cc3028abb0533054457d409b8e121c0c122861b00321c14456889b114e2244302829881330ea402583a1068a01341aa839100ee1c1438180990136062c19288ad10ee229c44886ad02622d1a1c8c7050e061b0a1aac5a70b3e14fa192c3a907420d142f587050e060c9436182fa864b068438287030df227e44f788cb0ab20d5c36b857106da049440a81890e2e1d6217dc703053a06fe5968b47064a2cc209dc70313de232c0928b3a81db2b2c315409380ce0ed47ab85b1076603242d383a902de006438387030b3e0ebc0498053042a085c045849d037e04ec4e1845f01da08241958be706aa0bec45585bb10f50d5600c87070e0621242dd882e86570ffc01d42fb8b4e167c29f83b51eae1c0c5f382b7053a2a8c56380b114f10ade00c87070e0627dc2dd890a853b04ac09188e2827716c42d3863f044a118409d829d0c76253a14ec5a707520ed40b780190e0a1c0c2f7843d11b622b409189f881db1c2438385cf07c60ff407641bf8126014c2cf85b1042a022c24e82170b4e)) (q (ReplayFast.packedGroup 6 0x17ec23b849f1475062601287050e0616b42d383b9099a09ea0b6c5b10b3e0ecc1d081b08277009438287030e0e29a42d685a7075e0ea416984e50137266c3278a46805f1c143818a15002600941da859f0742066c474802f10de2ae45fb8adb1636060c1ca402f8e0a1c0c2cf83a1076a066c474819f00322854256801300461c2438386f900fe17540fc8203005e212c1408003013602ec39c87d90fda04ec2f58f928277008c468409b8e0a1c0c2d8859f07660e8403d80791476261c24c805304d901fe38287030b3e0e841da819b11d2008c2d88adb17922c6c0ba8b3d0006014409d4023804a1c14381870714d2006437c83b50b6216b42cf83a100fe285425685b90a1206240098009033623a404d8bf715b62f2458d8183072a21bc0118029109624d4140807b060628ec24f85fb0c521fa43f587ff02da1a421cac19f0e0a1c0c3838a690a1200642dc84ad004a1be42d685a70b3e0c1407f8a5709f6198434887fb0ffe20043fe87eb0fb21f4c3d787450b2e0fdc08784cb0772036c13dc4e5148d06c624f8275011905b633084eb02d9062600c87050e061c1c534807f142a16e41da85b10b5a0ecc1d780cb1096046c437801715722a2a0aec275130d04ee5ec849908d628ea04dc07f157102363828703147600644c38605013501fe38487050e0616c4046884b00fe11941ed815d02763cda0aec07f031217ec1ed80190e061c14046884b09620a040d2870714d21be41da85ad0b3e0e84009802d0056066c49a886f11d216ec181850d0c521fa43f587ff0e861a440868661036104ee12287090e0e16c42d683b3075e0e8420d85cf0396081c136813b044605747788a7b01622aa20aeca8301622aba09dcad31de22b2204dc7050e0628ec38489870c3601f456e407f8e0a1c0c51d809b00fe02344258709076a16b42cf83af0742046c0cd886f11d201ec53a8add002a186c4d38934813701fc00c84a50e061c14046884b050206943838a690df20ed42cf83a1002600b40cd893511d216ec03d862901761fb4047c7d90e7102361da85b107663b3203fc0010e0a1c0c00c87070b5a167c1d983a10bf618144c3827512ca073c007886f138e3cf409d40258e0a1c0c3838a6900321be4324809b011a16dc0ae8f7310de068c182850d0d261fec3fe87350fce01fc02b808f004a212c14084b10c5202f42fd8017002a285449a81891476269c1ee41898b62167c1ed849e804b1c2438383b50b620ecc0658027004a1752047c07f00ae1c14381870714d2192404d815d1ee621bc182808d0b6e1be428686930ff61ff43f387350346006403b81571096023c0488987147609ec25286050c51055e14084b1017101fe38287030e0e29a4324809b02ba3dcc4378305011a16dc37c850d0d261fec3fe8735034600641da85ad0b4e0ebc1d48171115a06244258281096201fc0ab8077001a002c05c80bb00b2005c00a8a21142a24d47ac8f4f0cbd055e381870502ba0624425809b1ee621bc1ca815687bb18144c34395872a02c4561810915890e5654e8109153d055e381870502ba0624425807f003212c41d4809b0b4e0ed40b888ad0e0e29a43248f7310de0c1404685b70df2143434988010fb21d143fd87fd0fa6068c2cf83a114ea29cc53b810d02ae165c16bc19b030623a203fc01905021be438287030e0e29a4324809b02ba3dcc4378305011a16dc28686930ff61ff43f384b10c5217ec39a81a3076a16c42cf83b30742004c0048007000a02ec0cd849f04ea23a451d807f130d06261da85b10766033400280c882bb02342db86490e0a1c0c3838a690e121be40ae818905ae0e5443783050a1a1a4c3fd87fd0fce0f744d885ce87bb16dc00c87050e061be41d983a9109600dc7c9820308650e56046846d02b90b5e046815d031227ec00985b70e0a1c0c3838a6900321be41d983a100ae0b5c4378031006a212c49a81a5050212c418180bd0e72000c3ec804500821dcc3f6826d03ca18a4482898685af015c0ae8013011a16dc32487050e061c1c53480190df2068c182850d0d261fec3fe873505ae26fc42542d78e0e057404681890e1200cc2e741b181fe05b20aec15d0b5a167c1ca415d8e061c141da83af013616b408e886f0c7e18ec3828703075e0e840ae41898e0e023438485cc827713ec04c40b780ca000a046c0b70752026c2d383b5011a056c0b840b78e0a1c0c3838a6900320f7405b87050e061c1c5348019005a06c205bc7030e0a026c7b9886f0e0e29a400c83b50b6216b41d98189142a271420d8935001a02dc065884a811b026c38287030e0e29a400c83b50b620ecc0468f7310de0b5c0c4813b142a03344e284a39096110605b893485af1c14381870714d20234456801900120b5c1eeca15077b16e45f342d78b6216b416b841282771c0c382809b011a3dcc4378001115a0ed42d885ad076604ec0c48a1508360ef400680cb00e90626381870501363dcc437813b07721c1c53483050c92006437c85b903122bdc127c109163504ee3828703076a16c42d683b3083a2bbc50a884b017e0034065408d8e061c1404d83b50b6216b41d983af0276023408e841d10de285457780bf10961894031408d82761c0c38288ad034219243838a6900321be42d885ad075e0e8400983dd060a14345f385b90b76285449a84130066) (ReplayFast.packedGroup 6 0x2ae41fe8134812b024c06d81af0e0a1c0c3838a690032004c04a827b014200cc018893510de16ec18180b703461434366810e8143025401783ff072a09ec009809301b6008c01287050e061c1c53480190df20ecc1d0884b034a02842dd8935006a07b4437815b16ee0c14286810f13be2b7c3a281350fb21fb4057862682b71c0c38280950e0e29a400c80a10b7624d401a886f03da212c0d2802f07fe0e5413d80130126036c01186f907660e843458689021e277c3a287410fb21ff43f68735017604d431385fb04ea261c126824b16e608945b1413580ae1c1438185b10b4e17ac0b08463115a039602c8a2081431c0c382884b034a02541ca827b0026024c06d81af0e0e29a400c86f9014217ec31487e90fde1fac3c987430eea02dc49a803510de0c1454040b78606079a050c02f012a101456d80230e0a1c0c1da859f07660e8405081ed03aa09cc0cd8b1b11d205d46058b3c81432fd456d87050e060ecc1d080a116e10256009802f079e008c38287030e0e29a400c86f907660e8450a84ad0b7214241fa87b10fb21fb455c8adb012a212c01d828103da18a45b880af8bf60286126815c812b0ed42d883b301922ae400c87050e061c1c5348a150b72008c001843d1635024e0d7802f0046009438287030e0e29a400c83b50b620ecc049884b019603240508a150b72025409a80b70791028601287050e061c1c534801907fe10140198135126a16ec5fb4093805e009438287030e0e29a400c83b50b5a169c1d480a102b605c4456809307fe10142728135148e2fdc57e80e50b76266c0dc893481271c1438183a90b4e0ed4050815b02e222b40098019096202bc01783cf00461c1c53486f9142a00ec2dc85090406024c1fa87b100061f6426887ed1f25056e009801909620a040d2802f079e1c14381870714d2015c05e873b0e6e1e4c3f587db0f661d0c0ad8a150b7214241fa415b802600bc01287050e061c1c53480190df20ed42d685a70b3e0e841ff840509ca291c2828af5026a2b7c5fb8bbd0b76132449a8597006a21bc18282d7021904d657a818917690286050813515e905660128afd0e0a1c0c3838a690b5a169c1d783a908e6190c168899b0c9e138c52341358e0a1c0c02b8159142a0ed41d785ad023a21bc0178023004a1c1c53480190b4e04d445680e1148e13941fe83bb088105663818705076a0ebc2d6811d10de00943838a690032005c0ad8a93031229da050c7030e0a0ed41d785ad023a21bc0d780250032169c1d4817107ee22b407080df148e266c27280a100b228840dc83c5126a3dfc19240a18e0a1c0c1d783a114e600545528934805f02841d983a10e061c142d883b5005e032c425859f093e02341398023042a000a050c3b3014205b40ac83a91d7608e20b6c7030e0a16c41d983b5005e032c42583290e121c1c1d782070b9d028638187050b620ecc1da802f0196212c01187090b5a167c1d084a5083626240b680a104da18545568498894b056438187050b620ecc1da802f0196212c3838a69003228542dc8ab915b62a2c0588ab688db1c2438385ad0867105450a85cd017d0fde54e8a7701622b0a0acc0230e0a1c0c1da859f07420fdc0ac88e887ef008c50b87050e0616c41d983b5005e032c42587090b3e126451d807b15ae2b4c234861515b90f7e22683dd808e01d20adc50d09620a040d285b9002e02f41fb873b0f261eca0accf65033104d61da85a70752036c0ad402f80461c14381870714d200641da85a70752004c01785b90b76285449a827b006a00cc437884b03460c1428684b1026a02f44ef87390e761cdc06d87d90f261fac3c787db0e8604340ac815b0777036c01287050e060ebc1d488ad01be14044cd41598e0a1c0c2cf83a1076a066c47480db0df2169c1d48a9b02e206040c188ad072e05642cb41358e061c1400c870714d200bc2dc8a150b7624d4019884b006a21bc2d885ad0b6e104c13d801300460ed42d383a900ae04d40f6816d0bf6079406d8171115a037c1c3c1b91335079602b801909621c14381870714d221bc28683050346009437c810f0e8a1f643f6862702c222b402c8a2103720f144cd80f3148e193c57e4161876a169c1d4816f09a2000a09ac05700321c0c382870714d200bc2dc8a150b7624d4019884b096200d4437850d060a068c2d885ad0b6e104c13d801300460ed42d3859f075201fc08787410ffa1cd405d81b102c2000c0788a6d02de126409a83bb1475058602b87050e060ed42d383b307520f145108059115a05840b741b1804a1c14381870714d20ebc1d4847315fa0b4c575864313360aa4578407f804a1c1438183b50b4e0ebc1d480db02e20b4c45680df133500be38287030e0e29a40178387005e09ec03f840f072a1c0c38283dd1096069400981e50fb21ce405d80bd03621fa43f587ff0e8a1c1c53486f9086624d401a820310de1434087869301b604ea0d8c05700321c1438186f90b62169c314862b036217ac1ef8bae8867076c7bf41e58e061c141ee884b005e01fc1ca827b00261c1c53480190df21dcc3f686290bf605b40de81f9126a0c0c0f243dd80460ed42d883b3112e03221cac7050e0600641da85b1076612c4254884b0d6a288213fcaf705a60abc4cd427b80321c14381827f050224d4019884a83631c1438185b10b3e))) (q (q (ReplayFast.packedGroup 6 0x8c01280051ede00c2012c0230062012c00180250f7500c601280230e121c1c38287030b6216b40188005001a10ca018c0311d7a008a018c5a70b620094059845f0046013475f803080ff2fd41248b7080631c1438483b3075200c42fc823e806316c41d983b5019a009401185ad0b4e0ea41d0845f009a00c4006848901523d9c13783e3083a262411c40318e061c142d8846d004b008c03b87050e06006438487070df20ed42d885ad0b4e0ecc1d783a9006216dc017807f00820124025816f115a068404a80cd10960a0425880870bd63e4c3f687d90e7202ec0ab805914420264012811d10de005c0708a151e9e291a04cc7030e0a169c011807f00920ea41da804102de22b42d883b30e0e1c24018804b012a03344258019034201dc37c85b7010e17ac7c987ed0fb21ce40ab8059144200bc2d680990b9e3d3c79180f481332ae40184095881e1732012c02300fe010454e802515fa1c1438185a700920ea41da816f115a012c018802f0e0e29a42d885ad07660ebc066811d14ee212c4378015002e016449a8a1514423d3c791809a80ff008c01287050e060ed42d683af0752000c002800b023621bc04c809505a20e3c03f899b05562c340848a7e812b0ebc011800b07420252050cef3038902661d7802300160e8406d807f012b3cd43818705076a0ebc01185ad000a046c4378031005e1c1c4e384cf032501fe3818705076a0ebc01185ad000a046c437800b006200bc2db870714d2167c1d082eb138e01fc08082fa80ff143418281a30df2042c5868b090e8a0b6c3ec88010d2100ce0018005083500c65f3803300621c14381870714d200642d885ad0b7216ec50a89351ef6106a019c031004601dc38287030e0e29a400c83b50b6216b42d383a9008201240b788ad03422f9c2dc85bb142a24d420d8033002609ec01a884b10de12c4182850d01761cdc3f58743021e037c1c3807e80630ee401187050e061c1c53480190df20ed42d3859f07520f3c0068031142a12b42dc850907e629ac3d687fd0fa63af40018ab70092013459e816f17b222b40aa85970a4e14fc530407984b60862018c023001a1c1438183a9074200c40018049009601341a289f900ce0d541c8403187fe0ebc38187050e0e29a400c80790b7624d4011800d00620ed42d685a707523af4001804902de22b404a811d02b221bc06f8141133502561d782bd1e1501e6011800d07fe00c43828703076a16c42d383b30752025403c82bd1d7a000c0668ab70092212c0b788ad016a039203cc023001a000c5d080230e0a1c0c1d483a10092012c03c409595161c1438183b50b5a0ebc57b811d049e21ba03cc345167a2e2c19189f88063008c1d983a900063af40258238805f1c243838ed880472b6401783b50b5a0ebc0118031080a046c03c408d808a000a03cc7030e0a16c41d983b5005e008c01884050196212c1fe808d004a16b42d3859f075e0ea41d0886f1512137c00a8095126a0b3c1038643033613dc474809900f2271c0e48986812b02340178023006210141fe80f3004a1c1438183b50b5a169c1d783a905a6047409d84e5133621bc04a8afc8063008c046802f004a1c14381870714d200642d685a707660ebc1d4803105a602844cd85bb126a08341ff803503621394437809581c6291a018c023011a00bc38287030e0e29a400c83b50b3e0ecc1d783a1006216ec49a820d006600d4425886f033623a403c807b130e28ec75983d9053900c606d80230e0a1c0c1da85ad075e025443780310235025638287030e0e29a428680948063008c046802f0e0a1c0c1da859f07660ea41d080311096066c58d88e902ea01ec59e8a3b1e7210f40af4095815e004c1ca8094815f023438287030e0e29a400c83b50b620ecc1d780cb041a128a04ac7050e061c1c534830514d6006437c8a8b021e09ec3a287d90fda18ac2eb86288047023401783cf0e0a1c0c3838a690032285425685b90a1202541fa87af0fd61d0c55c8a6b0142036c011886f060a043a011c7030e0a008c4cd808d00321c1c5348a150b72025455c80a114d612b4284802f079e0fd43d687fd0fa61be41da859f074203ac073819b1636291c45688e90306154c2cb4023812a006438287030e0e29a450a85b915720234535802517ee2d642568509005e0f3c1fa87b10fb21e3c01186f9076a16c42cf83b307420bfc156800303362c6c21e88e9030203241cb8281109502860128bf716b21c1438183af075209fa04ac7050e0628541da85b10b5a0ecc1d780130196212c00b811b10dd024e56f8adb0d0e2b82046c0a10e061c142d883b3076a0254065884b034a024c06d802f079e16b42cf83af0742046c0cd886f11d2005c00a8a15126a02bc1ec8a3b011a01ec56280fd1e62271a057c7050e061c1c534850d060a00941d783a114ae03fc2ba8b2102161cf440c87c509de198434389bb1636271c4c482f28143025438287030e0e29a41da85ad075e046c437850d060a006438187050b620ecc1da80950196212c2588281034a024c06d80230e0e29a41d08107021e277c3a287d90fda02842db85b90b762bbc50a893503ca17ec3108a8d015e089413940af8bf61c0c38285b107660ed4065884b0b3e0234770849c8143006438187050b620ecc1da80950196212c2588281005e008c37c8a8b0c56) (ReplayFast.packedGroup 6 0x6220afc6430065056e382870302b500ce05d81830066057c0278219048a06c40de824f038e1dac3e687a707420ebc17685ad0b3e13cc383838713721c244db813d04fe0f543008edc82bf3b945f8859f0b4e3b942a081bd07420ebc176815f02da2fba019c2d70c8a060c2d6859f09e606f405d83b3075e0e84027821904ea061417983870a0a167c0de8183009e086405d83a1076609d40c285ad09e60e1c0dc803304f60d545fc40338b6216b401941b997ea301c58f82df03710b5e3228bf1030619142cf85a70a8216b410bc4f3070e058a0c1c5ad0b3e13cc0de80bb0e120ebc1d0821705da3da41a182fb0312060c122824f070e0fdc13f4183837a02ec7b483430b5a167c279818907420ebc17681830236128a0c1c1bd05f616b42cf84f303120b5c1c3818285af06f41d083af05da16b42cf84f30e121194127838704fe04f430189b6842f0cfc15182170426167c2d386450a821c242d883b5085e3cdc5f880bb037a0b5c2ef82b485af06142d6859f09e602ec2d88003000a106c16b8bea876b167c2d684f3017616c424b8bef01c6129408d8bea81773aec05d8643053b1c1c38185ad0b3e0ebc1d082eb09e902ee75d8b6f01760a740d843958e0a1c0c1a184cb0d850a7675d87030e1218542328617048a02ec13fc24f070e060205dc7030e12185c30a824508ca02ec7788bc681771c0c3848617072a0cfc32282451d761c1c382863f01762f445e48bd3179e1a1c13f82d5038e1db43c387f50cda0aac35189f484ff2f442d6859f09e61c1c1c3829d137102ee1ca833f1d761c0c384861508ca185c12285b10b3e098c24c80530c8a0ed41d0819b029a02ec7ae827f099e2fea13fc38707ae1e9c3e6876b038616b42cf84f31dda09fc5f743958a123aec1f98bc70e06142475d83950e0e0ebc1d0852f09ce0bac341452f8e061c2430a84650c2e09141ca859f0e0e16b40c082d509eb13d4341452d8f9a1cba293c4eb07ad09fe20b827f05be176458e45098c860e5638187090c2a185c13183b51eae09142328ebb15b22fbc1c383af07420bcc2d6859f09ea14241ca8b6e8a132ccc587829d02ea22ea1cac395030114166078bfb04fe06e2280cb8117160fac5bf44ef8e0e1c0c2778ec7027913be3318669135d13a6343866e83431c240d084e90b7e16ec4fe44e98e121c1c51a85bd13fd13960f081c489c3192c4b944d38cde1e94268c7e30fe5133e2ec8bf2899714ec77244c985b60792256c00900050e4e1c98a2a856b0ad4603418383060622252c59f0b4e15042d684f30e121c1c3818245094a2fc42208a2f145a28cc3318603180d12960c184a918110c0e383830283431c2438381a08947038c5f741b98e121c1c0dc4325894a128c5e6430386060c9447885b911d512a638287030b4e167c5158a2908321a9c2a0833f13a511ce2398247049a2e32239c86316c505c6383817108e51296238847717890e5616f8b16853b0a745b4427f84fe2dea15ac395179905c638382b51dda05c2251c46b17bd0eee2cf85ad09f61c1c5e68bf517760fac1dd8473856a28242dd890e88db0e841d782ed049e04f213dc6e3027a064c13d8b7088833e2c59d443d8e0e1c0c00c8a5f0b7624aa17fc2ff15c5057e0af815d0e0a04f40af86a7137910ce38487050032296435389e885af0b5c5f340ff8e121c0c07f44198e0a1c0c5148a2b0d4a288a20bceef038d058e382870302c605744f386a513c90fde09e8601136d0fd63b2879682c71c14381816313c10fce75b8b6486071c24383830285f70e841d782ed179a2f4c5e88b6905f62e521ddcc07072b13ac58f4387978e0e1c5f741838e121c0c0c18968872726ac3328a26871f1c243838a4f0cca26da16bc19305ae180c15a438789d62c5a15ac709070d093e1278b09056a0b745b241618e121c1c3828160870f24947768a0686ab0ca40c9c7070e0600641c981930b7a284a194c6e317dd0b5e384870705ad0c962dd85bd12c10c0e4bf88ef0b7e257a17fc3a1075e0bb456e8ac915c22b3417dc6e311fd0b5e4bb88ed0b7625d2169c11b0e121c0c4eb860313b50ab638487070e0625444ac895712aa24fc3328601180d0aae35586b100450a7616f8b0e83cb1c2438381e51382268c2dd89a484ff0b7c592427b85be2c6a127c16d05690796384870711f623f42dc88f6837326dc47c85bb137106c658780d71729068648d891d0b7224320c9c7070e060e4c4994189963e035c5d240e38e0e1c0c07141839456180c51240e381c6060c3328663128d060e381870701c604f4333897880df0ebc1d082ed00de04f20c0cef5038d05c62dc892682db0b6c5cf416394961a9c526416194c624b42df8a0e82bf1c1409e899d0d4a267a0aec6b30d5a008a0adc15914661a9c51841598e0a1c0c4ea89db0d4a27620a0c703004625f43568958827718044bd413587d60efa07bc0f70237182c302801881ef1c240c5860112aa220435980f682032dd40f68a9080f701ec03e88b481ff256c500860313f9039e0d080e10602043a072c28d0191038e4a58ec912ed037e20b85ab083102ee2598f42816f12ec2ae85b4816b1c0431440b389860322057c7050626196c34d409b835205c204cc3570da902562888585096a16d2043c5f7079900c60d280590aae058a012c3050a1a165c44f810a8047)) (q (ReplayFast.packedGroup 6 0xc940dc41859dc200cc38487070e0a16c42d683b3075217342fc85cf082a114c101823880ff3b8403f859f0b62022c24f804d030a000a0dcc1b90bc60ca20dcc03303720eee2f1850083730f4c3cf87a90f2a3bdc0dc83bf0c4506e60e183bf16cd06160058184813f0fac04f40fd9f360f4a03fc59f0b62022c24f807f057d027e0dc83d280ff16b42d884130b3e022c24f846500661c2438283b3075e0ea41d0800b013e001405f85f908460eec3a5807f0bc62d8203fc74b0b5a0ebc782803307660ea41d086d117162f2439b807f1162105c07e88588da30c0c0f086d08e972a445fa81e116e90eee2d685b108261c24382870311d6245c48a89131222180c35283bb0c8230223a4c7491516077c53d474983ba078c5b847458c26126a3a1c35f047d1d0614484a88e7f003c0ec473d8a2e143c1f0473b959e2b442da473987d2174239bcb1b16320eda39ac0d71a291cce1238ca68e630d6c14183b68e5f2cec59c83b68e53099c78947118e220a4c1e48727897a3d1a390c3ff04151c7e06b8d488e3b0af438cc20303751c5e26887688e2b12dc1f1471383de0752388c28f0c710b0e16181ba8e1f12fc072470b8c8a364a37dc00f001a324a37cc30d08311bde6ab80d51a111b3e1f486ce8deb389417ac0d71a710bc617a839b05e11bce68886450dd3035c6e246e7862e1062370c20508311b7e1fe83c88dbb1d6c35a46db85de074a36bc25703e607520b4c147035205a42da46d5881e0f2a369c3f907c51b361fe83e28d6b07740d946b185be071a2ffc5ff0f091aae12381c68d530ff41f2469f855206da34ec3ef07a91a6e18482ee8d270b0c786469184ae07a40ea468f86fa066a345c0b100bd1a2625b82931e8d19be0f181b28cdb076c0d9466b86c2128a30fc2450c3e1862334c359047d199602181650295198e3228dc68c6f1b843354635854e06da0d1c16501e903de29180f6804b068c012463386123cc2280c0330a0118ae0198b8881cf141c07340998dfa0262314c30f1e35189e3838aa68c4b1bfc34846218df61b9a30dc6fb0dd1069637f868e817b069405e40b9834a02e2087c1a3021d042e0d1810a821b068c086460b8dfa1b4a303c6fd0da9181638086268bff1f643ab45ef8f0e1c822eac7cd0e51165e3e6871e8b271fac3df45718ffa1f1a2b7c80d0f0515b63f887268aab201c3ee4551900e1c722a6c7db0b2d15263e985968a871f442cb43978f1e0e5a0cfc78d072d061e0cf81868363177c0d840e5835a0392059c1ad0165055e0d281568a5f1c047c945098a2e3d3a282c30f1eb113d625d8f4889df1c1478a44cf861e3c72066c1ad0199031e0d680c6818b06b406240cb835a032a064c1ad019105be0d4816e8337069c0cd4197834e065a265c7090c6d12a63848634894b1c24319411d8356047208cc1ab0231128e38286de89431c1c34f449b8e061bda220c7070d391066383869a832b069c0ca4199834e06621fbc7030de90fce38186f287af1c1436e43b58e0a1b6a1c9c35f1e5d0e3e029842e865300cc5c042d78ffa1dba15ac61f08ca186213fc3970b2e3ccc3c84277872e1e4c3c842718bca179c2ec8df88363178c2eb8e0e82db12842ce849a82b709c41ce8276817727ec42040338652190419486450362056c19480530b3e16c405d8033093e132c217403382b6014c194803304fe096c005807903aa1b040fc898907660ea421683b510821134121415f87a61e843ae415b817609fc194864502da057c0ad85b10b3e125c1c9427f8b5a167c27983290c8a02ec2d883af07420bb413f8bcd172a2f445b482db1dca04f41ca8497056a3b6c3008663071d09fe16b827f06510b5e19486450d4200cc384870705ae17342e783e903b60e1c12780a0876b1c2438385b10b5a112c2e689fb08290ca65f885df02bd0c9630385ff003100ce0198bc680f3012c03c42fb809e073e19f8218806700cc32180939d6a2e7a019c0bb00660ca402981cf085e0bec0498bf10a763b3c19284771d6e2b32192c0330652014c0e7842f01262fc429d859f0b5a13cc5a283af07420bbc15a42fb82c60bea0e7c0bb0652167c2d8849f02da0bea019c329064a00cc04982d70b6202ec2cf84970b5a13cc0b6815b17e20ed402783430432073c15a85e117c5073e0e78002876b0ca477543938b3e16b427983af07420bbc15a8bee8653024c3228bf0864b024c05d8c09017619140c442d78b6202ec2cf84970b5a0ebc1d08b7516f22db45bd84690c8a0bb427982b589de1c1c381839282c7012c45f415b864a11a456b4093870e024c0b182fb0b5a167c27980bb0b6205b424f83290e06056c515416d875e0e84177835482c705b4049c2b505f6058c02985ad0b3e13cc35080bb0b6218fc1da821904b6127c1c386a105ae024c23b84a8876b014c05d85b10b4e167c19f82a30a8210bc24f835584b6002c0ec41638b5a167c27980bb0b62125c1c385a70b3e1a8429e87030832058c234833f17c611043718a4c85f700cc5b742b58b5a167c27980bb17ea301c15a82d70d0e18fc60242d78d421c1c38287030b4e167c5298a550d4e1a944f18a49067e150214ec25b00160a8c0ec427f872a3b9213dcf9d07a506e67cd83be8307177c2f28bde82bf02ec5f5415b88ee2b62019c1bd0066057c14e415982b205740ad416d8176) (ReplayFast.packedGroup 6 0xe1c50440939dc22ed203ec01900fa03dc1d983a10126089415f827281271c1438485f90752114c1d9823900a6006403e80f70005022e7ba83be80fb1c2438184870c29018e03e8bed00320ecc1d0808b1ece018c0198273027209ba031c08b1ece1c1438485f908a6006407b806301261b8c7b3863f031103de1d983a1001a003c13a40938c762fba045c7050e1217e4229863b0c7e1a8400c83b30742022c0198487091209d4007806302760622045c01907660e840458487091209ca045c7050e1217e421186a107520e8431f83470c7616b42cf821680fb2fb431e8bf080df0064109839080cf00241f240239f0a150a00cc7090e0a17e427380f708963b2c03e80f7005e1c1438485f90896006400781d5011616c42cf83b3075e089410683ff07c6235c24e40198032019c27387090e0a17e403e808b0b6216b42d3859f0046188c5b3822b049a117c39d80531d89008e27387050e1217e4045844b0046191403740238e0a1c242fc844b09ce022c011864100df17840c18be48047139c00c860908d9006638487050bf201f438387030032003c39f81d501ee116c0498023130a018c037811a8127024c273811b0c7a18ec09d411b8e0a1c242fc80f708962f842f084e6812703dc03e8019001e075439f87090e0a17e438386490236190c33f84cf07ca0f1404989831276193c4b84093812605644b7411b81ee01f42738bef005e046c3438be682371c1c38485fd12fd024e325809281ef019c5da40938ca224e2037c6490c9a24f414f84ce8033019c38387030b5a169c0498023130a01bc31d813d00fa00bc5f3802f0e0e1c0c4c2801907660ebc0c5406f8e0e1c0c04989850032019c03e83b3075e01bc5df802f03162fe2037c0f70e0e1c0c04989850032019c38287090bf201f41d983af0236112c017814100de062e2dd85b911e61c844b141418b4e167c31f853d17da1c1c381898500461934343893d17f60a840a0411b8e0e1c0c4c280230b5a169c08d863f027b2ef426f84e082372d9c1d783a105da23fc5c940f78126019c1d783a10c82191407b82ed16ce2e4c47f8bbe8127019c27387090e0e1c142d685a7075e0e84049863d0c82191417680f716ce2e4c5df84df177a0b6c0f2894b0c96253207bc7050e1217e403e802f08961914320863d09ce03dc2f08be081ef0ebc1d082ed01ee17845b640f78e0e17845cd8be317b20b6c343894a81c7013c1a182188127139c04986430275024e1d783a105d6139c03e87070e06024c34180e3173e2c5c16c8b6e81c71c24383894b129218044a183d90b9a0ef44a040938b5a167c5f784f701c5019e03e8093001e002400680670772139c38487050bf2022c38387030b6216b42d3859f09be04f40c5811b12da25bc4b880f712e6127421183db12d617344ae86a50b722fea08dc5b10b5a0ecc1d7811b044a081c7bf841d04962dc41268ada84971c2438381930c06290449085bf1405062e2d383b90b5a019c26f807d01260ebc0048f05001e003400084e70e121c142fc85b10752062c07980f10a0a0e4c7bf841d17ce0c0c08d8225039e0b3a09ec5a7077216b403384df00fa024c1d780091e0a003c00684e70e1216c42cf83a90742190432282ef09ee093c09e81e5031603cc16784cf044a3dfc08d841d01c60c0c5fc41e59366180c4a2418b97da133457a40f78e121c0c4b9896d0c02259a049c0f701250566326893682772fbc3718bf081ef079407b87050e1210942fc411b87660ebc1d483a1120a092c5b040f78b4e191438287090bf2079422984e707520e84001805100a6109c0b7834b01ee05645f840f78e12046c07b813b031507961dc87090e0a17e42d885a71796117a033c3b909ce1c2438285f900fa022c2d885a70b3e0ea41d0863d0c7e18ec0f2845f0a7a08ac11b806b068e0acc3328067000616c42cf83af07420034007849d05e60ab20f2c7050e1217e4229863b0c7e18f41dc84e700fa0ecc1d783a907420b4c11c80530006002400782f3049e079409e42b3875e0ea416682b283cb16c42d683b3075e26441038f7f083a079423942d38e0a1c242fc84530c7618fc31e83b909ce01f4045822505a616dc2bb824f05fd15de2d885ad001e0dbc20e83e3084b109400142d385a60bfc007898900c611ce5fd86e317f10bfe3848991027a0bfc2fe894885ff04f43848473135a122417f42d385aa1cfc12742ad85a60ab2273c08b17d511ee2d6859f09ed0eee3cd81b28497092c1248ac8865317a4194407d80fa022c01983bb170a178c5ef43bb8bc2022c01985e917190dbe0f680dc864b07b411c41b988be17e2080cbd317820fac5fd40ff8e121c141a683be817f0fac45c407f808e114c215407d830a01fc2d685b11dc2104c20f808b0e121c142fc843108a602fc03e83bb01fd037600381d480fb16b42d8841300662e345dd8bcd17ea2aec1f583bf0606064c0d087990aee0dbc2b6805f0bce129c03e861b08f6164c40e40bf875200cc1d982390b5a16c420983af03b63c8c0dc80bf041606f419280ff177604041df87970f3215442b6802100c2041c06e814f01de2bea07fc7090e0603fc08d895f0c02258a192caab0bc62aea0dcc01303b61c1c38181b917762f345fa810107d60efc3cb87a10eca15541ea81c50b86139c16a86670d06301a0dcc1ed03b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8c1f383d18afa0f42011c0230c15052e1a1814a8a0b15ac04d450183fe06ea27dc3f1077d13ce00783e289cf02c400f44e18982132a264c1ed08e509a6005826903b1125e233801e8927389c1f68e1c88f7158c0c2416b858e05aa239c35b037511b600783e688d3014c21544678bde1e7221ec3ed077d10ce2c4874485ff0bfc2e143a984b6002c1d48078884b0d6410c43db83f203721e8c511016d0ef6027834302990ede12e80e286fb003c0ea837d04310ece22483fb03090ebe00780bb075307541bec37306120e521bbc3950431066612e83a103320ddc0cd419984ba0e84176821906fa06621d0c58b0b1a18720ccc04f03310e56145835900650e4e18480328723130420d4351835a06ac0038350870f069c0d4833f02890d460f68036865306b40d38328865706a40d58f088653096c05243258dba1d8a181c4b70c220a2426542ff9df61f7a176c25d043200040ec42eb8c2e187434481d480bf017c00f85510e49050e1bb85830286065a169c7650f420f5433381c4859b143c27b42b7862e189a159c58706fe1a041f942ad889610aa155c3610bee0f5a14ac295019905060f085c30282071214fc63d094505ae0b580ee84e7116c1e4426f8c5a093c1c18614849f18b430c424b80ea0a34065421781ea03c41888f04803300643984169803205a205bc019016d025600c809483cb006479d41cb803218a20c2c0190b6900ce00c83b6805f00640ea81d9043e0c241db4019805e061400c85dd17d100be0e583b3075e0ea41d0802f1dd21cba017c02f072a00ca0c2c1850397191401741b98862119421541a182c223820c9c125111d00ce0198b16831715ec1b88f54831322544678123139d00ce06b80331dc62fc20c1c1e1038505c627582df014105864f68123114904f6027814c82773cb42a4411b8e1a0f0207fc0051ec103de35288ca8177014c10c4093808e1134215407d84d20dba037c00f07c9018e0038062805f00bc5f8406383da00f2017c5d9005d00ce2f28bd4805f2fa400cc06317aa17a400c802f0bca2e42017c189003303dc7ae8431044a01f41d983af1d76082407f802f07d201bc00c85e5030600cc322863d0eb62d9434f8b76803300bc1f480ff044a03dc75d807d07660ebc104801900de084c05d81930bd217ec2f581df0d5e17941a8836903063b9408f832d1e0215bc404881b0c0e163c30d406f875e0e845a485e516be191432082ed169a13245ae403381ee3aec07f80330126119400c82450ec61ed4210852300de04045bd40ff8bd201f45c5813d0066024c07b849300fa17a45c58ebb16e208941d983af04122d642328019048a3d74218890101fe1edc3b281c30e92002419540f7806600bc1f4801901ee0f942cf85ad0bc21794604864109ed04060ef81c281770fa4383870502c216f42dc8930812700bc1f480191ece03dc1f14033865202ec0808f6700fa00bc1f480630236152c1e8846907d60fbc5dd8a910792116c00c83b3006604047b3802f07d216b42cf83a9047207b404981710cfe13ea08dc5e901760404019807d005e0fa41d983a90a022e2c1e4845b07de29f419281a08203018c2d8859f092e1a3424c40bb806600641d983a1020101f601783e9157100be00c87090e0a0ecc1d483a1017601f401780330bf2116c11c8989020309bc13684671ecd01f603e8be681ff018c5ec84210bca148c0378bfa817701f409e80bb1716018c2f48bd8817704f400c82450e121c1c2d885ad07660e842e785cd03b603fc05d841504de080c7b38f5d08ca10c408088b916923bc45a7410181762ebc7788b6681ff3d74218813d01fe262438487070b9e076c031811b020222e42f48b5282372ec42f48b7e820322e45a5407d80c61c2438285b10b4e04ec11581b90276046c031807d03ca01bc2db8101044a00cc03180190b62167c1d983af0412083475d825b03960ffc0c5411b823604ea0f2c5a70b3e190429e413b827601f432081e50bce2e220f2c5e9172104060808bf0831712741f141898bd219140c2cb7d01ae2c2a0c1c019048a089475d8b5f16f605760ef81b302b33be40e141419dee1f8203ec07d17e204ec2db870707660ebc1d48bef0c7a2fb434385e9171200cc1128645027a2d5c1678b9f055226341ff8a89041a078c47a413d80c616c42d38f5d0456117a09dc06317a901f62f3807c8203040409d40ff80321c2438183b3074209bc13684930c2901f603e801901fe00cc10a8f3900063d9c07b413b856e057421e411b84260062080c7090e0e1c14080815d0d4a27c44fa85bb121104063828433020216ec49486a712050406383870514ba1a9c4f540ff80c617945c2409387660e84139826f0016075a03ec07d0032024c7b1847b07c9024e350806300321c1438185a70b3e084c29e80ff02ba024a07fc7050e06272450686a71415024e4e686a5139501f62f3862a80c701f40c28be70b3e03fc2d6807d09e63b840318185012616c420987070235024e03e8bc700fa061404983eb17cd03fe03e81851dc2190408080ff1ece04ea080c5010bce040207fc07d0066190c1d483a10c820d1c2d685b11dc2061420987050e0603fc15589cd0d46272a07fc46500fa19040498bd307a61e7c3ca80fe827701f4019813b0bbe179c5c6413b80fa00cc3208b910bc6302208dcbef0d0e) (ReplayFast.packedGroup 6 0x142c0c540238356217c0d48889034e230c0ce86490cba196c4ee81610aa6141c01140bd824e069c461812503520e9c2d486fd14e20a7c0b0409d824e0c9c085827d0356217c0d48889035a20e40d388c3024a16bc1d6819d074e0ec41cb8f41013a023c3c480171f0a0b5c4e480e11206005407389dd093612842db85c503ce27a40d784b1017a015c12140e1824e0c9c085827d035a20e4092873b01c212c44f44327834e230c0d4837106d6025c18e899c821706a40938889034e230c1d385a906a60d5c4c5832702c103860d5885f035222240d68839034e230c2d7819d072e3d043c48f85002e272415b849b13ba154c28380e104fe05e408540178f12023c28580168937192432c81610ab2182a13ec1ad107209f414089030e7627a21c6c5af034e0c0417e88af116e197415b41938b5e0eb40d38821102a188433084190c9219640c9438b8b5e16841d6839f0cea136420c413b834e06a41b18369117a0c7404b4131860209f400a83970276023c09843278cb6128a05ac1a70352048c18e8097035a20b4258834f0b5e0eb40ce80af08821be43a588e10d8616dc3248c0d0c16204440988350fae1b9405a431d8b5e16841cf867709b21be2170c49b0c820fda0d2c5b30762183c25441938c16238200bc017095e043c098c1510179049e09381308277005413e8691021d04c60d381a9025b04b443941258b420e7c35086a507e619c4092412b8a9215c427641258d4a16a41d386a107ae069c0d482e1024a04c409586ad10e9049635085a1073e0fcc33083f7035a06a4340831d02760e2c09288250962129c445860d110d04ee193850d060a16a41d386a107ae064c37e85290a4a06b40ce81a90b660ec409d87d70b6e20047a381a50d9209fc1c68125104a0a04445438d835a069c415828111890c762d483a70d420f5c0c983270b420e7c1fb85fb07e619841c6831c8d03069c0d488c7024a22320c9c1a70352064a1c6c1ad03520e2c092836d104a21fc258860f11150e2e0d681a7105612c425388c50c1a2302193c1a7035206ac426812510a50c761c58389071a14a429281a7033a06a42d983b10a1a04ec3eb85b710021fb47a381a50d8a1814462812511150b8635085a1073e1a941fb85fb07e619842d483a707ae06b40d3819d0b660ec40d582e11e8e1a0418e88c3107227b442f89eb13d21bf41ab83050a1a0a042588327110a1d1c13b817b02ee18960ab815102150c760d681a7033a0c7419087490246237c470882d0c4a2372340c1ad033a06a40d58889114a228c413884f11420c7419086258dfa0c142868281096209dc193c8030fde0694362860485c31a842d0839f0d4a0fcc33083f70b520e9c1eb81a7035216dc3a28327063a0c8436382e10aeb228c09188de85c31d2433081ad033a06a437f83050a1a18943fb87ff10061dfc41a82770d9604ec3a681230af215d40bc88271132227417082790c261a0443e474d8bf606b40d3882d016a09e446e860f11691b2e2fd81ad034e1b2c091882d016a129c46e860d11a51b2e2fd81ad0352209c05a84a71142183444c46c78b520e9c35083d7034e06a43a588a50d8e1b2c31d8bfc8e97048c2ac88e08e93069c0d481ab10aa048c427413b8dfe0c14286813b0c491d162fd81ad034e06740d481ab118620e44f6888910be27ac37e8559060a143431287ff100220d405a89e90c1a27542bc84a70fad1cee2d983b10b8e3d1a352c1a70352025c2d483a70d420f5c35986a5034e230c0d4812111111ace0d381a90d661a9c0d046a5834e06a435281938326232239bc2830485047618880eb0a360472282c25b03a9136631e83f2851b01cc28240cd851a033226ac4d509b20612398c44b08591c8613182188e2b0f9425a83e68e130d8414182388e0f10b4259842e87271574230406787fe019a0e7c33f009e0af415281cf03760a0c1bd82210725094e12f825300650fee1fd83ca8e0b0ab42bf842c8e070e6419e85b50b591b761fe85d08da3097430c40a7835a069c0068489014d082600485af035a16cc0d58413041200fa0acc1dd02b21ad2357cef903651a8e0ee88b884130eb41d8820d000e0822348c1cd01391a36187830703ad1a2615e81ba815b0fb40b840ab81560004056467f828a158404d4651880a00241f142418b9e174428e83130ca6106432182d0847b08f41d2824089fb0c1c0dd40b5850212c405a44f989fa166c27c464f86120a140e4820a8c9b145c28783e48c9715842a04233846a08bc019422d845a08cc019462b809a1224215462989c21c5426543038c721c547a3428985120c0c27084f2810f021c32f4627891e10aa311c71b003d182614680c48c07001c0f6836f0d2206ec1338063003102ce0dd81d706f60c1c00c4063800e018c18881ba80c700dc059806288e3180c23884771c45180e718846b1c5116f610d85bc8c030864110821b04b200ca2fec001042a1c4a2dfc1ef062606ea2dec22103de084c0e9837303760c1c01945bb896e086c1128f46855715a415545b98446089423145b587060de405d45b186f60dcc05d45ad853e1b0a2d3c5890b3f0dfc1f945938b120de41f9458d80a615bc23445838c2a18741448f468aef15f40c285110a1e0f2a04ac0950b0a0f2c28781848adf0f3421683c90a2e15fc2ad84b50309152e234838f0a87)) (q (ReplayFast.packedGroup 6 0x65a182c1df03650c06357810085fb0a3c7a342f9887604d2042c08507a50bde395808085c314ec21740fd87da03f216bc3eb0f521e74169c3d3037204d2167c1d906120752166c2e503b10ade15b8e470bc6379a15bc5d70bba37a207ec0fd087908360ea81d906120832158c2b10bae177c6dc42b19b6e17646dd403987da0f4a01bc0390d9e00da14fc5d70bc6380214ac5d90bbe3a6a146c2e303b10a1612e81d885030594078427f859e0d74078427d89160fca13cc5970ebd0676215857f0a81064e0c985db033909de1f683d484d3001c0eb41e78702066a0e6c1ab035203ba0e4c25d084906fe06b8c8e834b09740ea41a1890e10bc2a1842a833f156c2b1842c8317077c0c5419d8bd2326a0c9ccb30bba325a0c5c2df038a1c5c274418987d60f520bfc04708fe111c215417d848a070a0bdc009080a0f920bcccbd0bb232da0bbc541002905a61e8842e82c305842f385dd197d058664f85d91935055e28a83e082ab010c0b4406383da018a0a9c60902a30d44301413d87f20eca09dc37d0e7d04ce2b7842a80f712cc03d4131861213f2097c44b0e0904b612c81d482530ebc39f412380161412090c3a904d1043e2be82cc821b012c19440f784ba1872076c33f027903861af828c817b012c39040a7809a029a05cc04f070d02d628e82b6815f131414a409985a6170a04bc0530859023e31685ce80f712d41e4406d88ee09340c040598a8e16642a2403189d60f52011c55f0769006e141826c802f0a141bd81c904d90056070801502660054070812901c200540d381a9025e21c200ac1a9002a222407081a70259005607080230bd6069c0908749024600c403d801b07120c8409d81510a1a01640ab874b0132203c0e6801501aa043200ac0e10242048c0d381ad105a1d24018807b00360e2401185eb064201643a581570132204c00b88cd102220d41b288b506c622f40098015115e193c2db85c90a5e058202cc0e102421d24091803100f6006c09d81510a1a069c0d48369012e0d9445a81ad105a008c2f585a1033a16cc0368161096217dc46780590aae02bc3f6808f05ee1f5c05c843f08de01dc20f88d30c261272057c1ad034e20b425885a1073e03dc2fd82e080db16841cf806c80f7069c07081210246008c38086fd02c217cc4704031835a069c0708121024620b42d0839f04f20a0445a8161006201b630782e0806306b40d380e10242048c416828102c2008c2fa88cf00b217cc3a58157069e1d242f583ad074e1b0c05e8099157e204c1158237037e2e3c018806d0646036c45b831f1755006e0d380e10242048c1a78749033a06a41d385a9003616442ca85030a0e143428588d911aa0544466838b071a025c13b81930d421acc32c83b48037069c070812102461d2401185eb035201ec17c830505fa22f40a888b7063a025c05781570e961b0c35980991026202415880ed0ae6236433c801b016a0582076c1ad034e03840908123105a06743eb84b10c420584330801a815f16bc1d385a9015e196c32083b480f706b40d380e10242048c416834f0e92008c2f585af033a06a42d9819f04ee0e5c41a88150f12005c46681770262055403d827f0e96155c0a985530312043c46a85f100260f140b0841d0b6e03b203dc0e10242048c0d388af119a06b4416834f004617ac2d983b10b1e05e430281610b92132c0bd81570c0e02f4306860f00f6234a0bdc5f3004505e603b81a701c2048409185a1035216cc1cf85fb08f2234c24f83d911b215cc170809682ab0674090834f02ee09dc40a819f106a26640d681a701c2048c41680230bd616840d4839f02aa02e42c78059031217dc2fa815702c2181c07b86a1017a17ec1fb4177835a069c0708121024620b401181a9095612c40c485f502c105560cf827f1332055405c412181c2069c09088c281db0a0425880ec82c3069c0d488a10246237200dc1a7035203842d0839f07e6025c2d783ad08821d2401181ad035618b42e385c5007e05dc0b08015003620f20bbc1a7035221e409188ae82c32a6454a86e3151d0546070815113d5055e07081a7035206820a8c1a7035215d2093c0470859009601286c2824b18b430b410b891e10ba07bc2810c09039e0238453085903860d381a90292038205fc1df017d008e0d381a90292008c070c39f074e0eb41d8872e817b02f435686a711c502f607b88c2813b18ec1f940258c8210ca011c0250266008a012c023034e06a4012812910e100960978023834e06a409388c3004a27a4011837106da025c0d28952804706a40938889034e230c2d983b1004a27a4254809d02c20d5c2ac85fb0356217c01189eb0a1a0c1405e81ad107204940ce80e1012e15ec30d881f10421f5c13b84a704f22754308895281c316cc1d884a9035a20e40d388c3033a0694306895313aa09e42bc84a704fd02761d385a9013900960d5812710be008c4f580bd035222240d68839034e230c0ce83a70b5200940b0809d853e0f5a012c2810a1a0c141ab802502fe05f40bc8397011e1e24312402586ae156425882810a1a0c1413f854d02f605dc442815702a20092011c0bd024e06ac42f81a9111206b441c81a7118604942d783ad033a0e9c2d4810b013a0c0417c82fd120626744c5873b063a27a404b84b10af6008c2518419056e058433089c90ab2) (ReplayFast.packedGroup 6 0x542a54129802a04a2099c015026500be00a802e8033005400c41e5802a07920e6c0151eb5072e00a81ca830b00540c24033802a00ca0d6c015035610ac21783c50ab20f820d4c01503561b344838001035106ae1fc8443079106a62ac842e834f112c1e6410b809a042a066c071019903e61e485f50ba102e6026812e80d706dc00dc31d0d15005605c806b002a2e740d481ad00360f7c1034015874e0a5c00a40b9874e2c5405c80f880d706ac1d3403786420c0200dc03700362eca01bcbb3041200dc17083a6806f117c03581ab1542069c01b41ab839a00da035c037039a01ac22f8b15166a10d406b8b2f065606aa0d3c045034d082610483a788be2ce2104c3a70762082405c853e87630e9c10483b101722e1a1eec04d0c4d0ec61d385a10b52117c5958541012d0e9e1ee8057041e0824103c3a70762081c11c43dd841e00dc1ee8ab28a7f2e3c2f28b8287bb06b40d483dc834f06b40d4853e802b069c0d48051002a051a29fc01b00e913a62ed838c878720140e243ad816220c21cfc7a509a213a200ac53b00290d1e22583c8839b013c0e6423b81061d9c0e1417787fa0f2a00ac177034e06a41d3839f002a0d1c028814482ef16840bb41418d0e050201bc037040e082658a80f981ae2e7200ac5a1074e16a41cf83470a7a005201bc20907620e9c11c81ad035201d402185a10b5200dc29f80f88413006c1d883a7047208ec22d8bb2839b16840d381a90b52051c0a283430a7906ae1d681ab04122c9a0d5c1a90356073200dc431035206ac00d806b039b073407882a7098e0f0a1d6c3ad15ca0354574401b877216cc2d4801b0b722d522a2c053000606f4008445f81aa2c52104c0d5160d006e1d383b10036082411c445d848e070a1d6c0cf01a22c0a00dc20900350a6e14d821084130ee403585af035216a40d581cd01e20b2c26f4207865601aa0aac00f0a8901ae58a80cf15e5006e035815508620e9c1d8823b08a617d400d4155877216cc2d4841f08ba117c115806b083e00dc07c85a1034e06a42d4853f0a7a1b040a240f98b5e16840d383a70b660e7c00a8155068900de2d785a1034e0e9c2d985a9073e191429e801502aa0d2a00dc3b90b42069c2d9839f03562d445c18207162200dc0038009000a08245b58bc300362b5424c824f048e2f7423b885b01f222ca01bc1ad035600da103cb51040e3c4454283b90b5e16cc20a8bc307da22e40ed81e30b75081e5428b51075a0ec41038b6b0d460fa41f885bb8ba22f5a2dbc4d709b6061208ac11501e5168e145820a857f001415f459583d60ae40dd45918b0a13da2c7c3950375146e28e86f88233146c08c457b87361714220863b094115e61bd837304310d76145874281370d7404d457583c20fbc0b843c18b2e1c3401083c1020e131c079457381de03cc2b3816e84af156c2c08184836b07740da41f384ae07cc0e9411981d604622a4c2610a9115c61478616853b0a7403c44b980a60cdc12c8218896f014c300424b896e18443a04197809e0d7c0a240a99e8a1502052c0a5032e02a20e8c00b03a1024603a84b90122092a2b7c62d0acb17e41b0855f8aca0ed22acc55b0a1e15f40c2447b87960f24287847a8aaf11341e443a98506155a1b5c2cb037504b6003812c86030c041b54169800e05a2031c3ab00c50e2e2ee838a86a717741d443018bb60d4a170c0510601048602882e0821b0484005810c8aaf05341c0827482af147c0ab40b7880602da132c1650289048e1aa812300f209941b9869a8aa718742a6c5bb0c2d152612a803286070a4c181454785660baa2a2c48707c50b361f881e309cd0996005825b021a0b34132452f83be0eea294c48707cd09a60fc82688a4b3c142d1816e84cb048c12d826506ed029e0268489001a029a286c2db0d55142e31685cc894f1e843b283d3094e070a264c42f0d7a18521a8c10d00f2048c19e81f707290b4e1f584d91df61c34169412d89920d440f6821b0259141e0ba824d010914162ee85e31cf102861f581df01410996174826503b113f625e84fc825b04b401945038ba613f614984a889db123c127411b87d6046c26cc75f0609134e2698e7d0bc637d2269c5e70bbe37ca262cd1d0bce34ea258c5e30bce354a257c5e90bca349a255c62d0ba1129e0ed8738893b17842f48e0289370884787803286d70dac6fc446f848a093a223cdc10bbe36fa21fc5df187d0f561ea8e808867108c70485df1c05108e2f385e31d490fde6d183d78bca36d21eac5e51d410ece1d983d19bee179470443b38bce17a474443af8abe17e21d4c5e70bc63ab21cbc38b04e2383a1c6c38d0bca1784756438d9d1e177c745438b8bce17a47474177873e16a41d3834902ed0e262278533012d0e1e2f38d4286df09140ae41d78bae3a42053c3e3014e0f9a0b4c35103ad04ee12e813a814f029c24481690c55075e264836f03da075c0dd828306f61a3401940b38e2607bc059437d8d1a00621b8c2951d410db62eb8ea486d7178c74543698bc63a0a1b2c4cd19c10c862ed8320863f176c18f4363863a06da164c2c90cbd0d5e29d80e686a717842f48e0c860314ec216424983be092418043218bba0c82194c37b04d90c9e217842b084613cc1e8846c86470cf410c43218bae37ea18fc5d71ba10c762ea875e8063134c01841978b16))) (q (q (ReplayFast.packedGroup 6 0xdd422983448d4b0dd400c46818d02035c34dc0d51ac9132e14784ca8d2315742be81848c031804695468d81aa35ca340ccc90a63034467e430181aa35d2174c57f0a6211f40c240eb881e1b5438c820301d600fa04ac209088611241808095071d059e0b3833102890b9617482e5006519e62258f4d068d19d622582ad025e19d233bc04d001a0682141c5830c3a1c6414182c1058e126c11f4675879a0f2425a845e8cdf0cf4019462b8b3a18aa0eac00f03a9197669680d51acd196e1fe85cd0a3205da036c4eb05be01b232cc48508fa117c259813d079915a636185690cd50f961fe83e48c9f10a421580510a8118ae24585828c4f34f4312c0d71c590c461888e048c43110c0c240b9817201341d38481055910fe21f8c3c8c37059407744418a5200041f0844108550f961f283e3071602222c8c3e50b220f8a307c58b0146079a2a1c44308bd144e289842a8923011c2a144838922120a2b3c56709bd182e61385e11855099e13382eb06fe076216ec1eb05ca074a018c68709d60b7401842ef85de0e6416845499ac2034467044bf81a2035466442b98572006214cc5ab102d00ee0fc803a83eb0aec0fa417b843600cc1bc83830431032628e84188113161423d406582f61b5414c86510a1e158c2c2838b030900ee06e8007081e286c01d84bf0bda022403280c888a70e641d2826c887b11ac1e9429b8d521b341fe858509650a4621d843c81cf039c03f857f08a60d1c03d83cd0a2e3d140c24279866e0a9208cc22103760a2c019403d837600f408c83ca826b0a4406240798936038a030c60301a6035c66481351a7201e4684806104f234cc2a48d3d1f12183c2258d470bb2353c09085d70c163524690848f05360042307c60301ae152469e805104f204cc69945c78bca353a105c3150415152606b80790a92342213cc0d700f2342413c8d3d0a93176c6a385e9044a348213cc0d700f2342409a8d390c06171c13c44378bce348214dcf0f04421522030c0d70c06018407f8c8e80c3035c03c8d09026a34e4301806108ca11ac69e812104f3353c2f38d21044a057e2ec8d4680c3034c06b8cc900f2342409a8d390c0601841e983e907d634cc1e481050796057c69085e91a7a014403b80d70bd234f42ac817d8bba351a0afc563044208946a384ef0bb634f4221845f0bb214dc6a787030a95018606b80791a120184690815f02d234420afc7a91dee1e8c3bb86ab048e0a6a030c79f0f2a1c8c06b80791a1204d469c8603044631c41128d4705f234cc21b8061029e17642ed8d4f029634f203cc0d7026a34e4301817d1a22183c690804f04f2353c1a180e300f209746478d4908ee057c2f68c1c82bf0fbc0af866e84f3180c06b860f1a42013c0be8d11026a34e42ef85d91a92351c086822b191e31c42f68c1d03c60fbc33780b104f2007a307c0d7026a34e430185e70c16353a0bec0d7026a34e4301817d1a9e1834690860b8bba17a46a38d3d05c2171c2dbc44b1a6505f606b86030bb2351c2f385df0bca34846a48d3d009e136477d870d0b6e34cc2ac844b07b904d606b86030c1234443058d21009e05f4684860d1a9e17646a385df0bca13646a48d3d0e1a121c21582ad086204d4699460d86de038a0bec0d70c1634843048d110c06013c2568c1d000608940068d47191e07841118c710162183469984370d1617643928d4f0eca05f40714437886210dc1048d3c8c1b0fc421d805e8c17035c30185e90bce178c69e8d4f1a92121c090460981ae003c301860718163482303c0d7001e180c2f485e31a7a352402881a08c0b035c67e44b387920f2c259845e8c07035c300c0d919f909fe13f80f28be70fc40a0c2db028117c61a180bc86e310ec045436d852a0db41b845c782420b842328431013d16f621882e08b773bec38683d3037306e41df414b80a214ec0a545b98bb231722dbc5b7086204d22dbc05105c210ac6a784650bbe35242438ed51a7104d609a83bf1a720fc42568c1c8b67035c69e40c1818201d22a3c25d0a8e0a1228ac51501e1144e0b280908987034c06b8cc88397072c15240cb85260c2401940278986009c06542878b56144c037849e81930a1c06445af87060fca2d4c7090bf10dce1b9831c8b430c5c019435986b200cc19e823e8b1f102c1e5453d828a0524028853c805700ac78344418ac612ec0c240cd897e033218cc5210632106205ac5cb016a18ec220458d809e04ea2bbc62d0c291566156873103ca0d1a2a5c12101c614ec1a180248a93086c019833b07f1150e2268132847711dc126823a8a7f147425a81848927124c1f783f11c2d135622f83ca8907120c0c243658ec206da188c3651bd9045e1888116896f11b438a857f03090e5e6e3833381ae344a0fac33f003202ea0cbc333032d07c60f881f500650e2e259837d880e0f22187c3a3061e15ca138c38b04e20e5c2ed8dfc802b00541be449b802a152223dc01508f5117e00a85b687f3005425b4257802a095a1efc0150ab10f1600a858e816f005405b43b1802a126a059c015016504ee00a813a864f005419341a1802a06821d3c01509a90e5600a8542839f00540e7422d802a08b21bbc0150c0108ce00a823284a70054129432b802a16f2190c01506ed0c7600a8394860300542bb4095802a0252104c0150b1904f600a813c840f) (ReplayFast.packedGroup 6 0x69c22581ab07be10a41ec8346884f15f42c28428883b19f42cf432787ea0ffa00ec327090e007421780510e5e0fd61f083e381aa179c6bb43e18bce353a193c487003a0e3c217830380a20ffa00ec487003a00041f185290afa144427b801d00a2190c12bc19b0343036406a8d2a833718146b241558b920c0a054ce3900bb03646b8401d803a0ee424381a1064e10ac218855d00ba1cf426f863f02aa18ec08780a907c2110425e865707d2095c2e485370376066c30e4155803a0174243873d085615741dc84df0342002478c83e10c76043a02ec72f00ba055418043f19a8e0e5606b8e388603070475085e71c0107062ec85dd1c11055602e84870856157400e83b902aa0c042ce81c10446118a180c487085615741dc872f0cee150417d81e7072907060d08009003a0554243842b08620c9c2be85810a6e0f8430e83e9048a1bdc32183bf0f2e1e743b28ee703820c0435880d51ab5070668886b51839066e12286f70c020efc3cb8765001203546ad8d651842077416c81c082af1ba4688415582aa1cbc6a7805d02bd055602e872f01ae053e72085d91c7103c62c0862a816f16e4632407f8bb2375a02ec487085610c40d08009064e00741dc867700fe02dc222819b089e055427883e107d201746888c8f183a31c46a281e10162125c27d405d890e10ac00e83b90342002405b84450336113c0aa84f107c20fa40ab807f086219dc1fa805d01ae190c620405d803a121c215843103420c9c27d87970eca1554078805d0df6060c30f867a81e331cc32184e505b231ea02ec4fb0f3215b43cb855101620fc4067805d03c2335c0a780f087eb316c6418cb50162033c1df8cf10f3203c42b6814f00b9066e2cd857d083a0f820aac487085617d4054413d87ea13ea084c0d71b2502a639784870c32185435385ae803b121c05484290e5e10ac00085290afa193c2ad801d079a34ca054c01d090e02a4084852907c2000425d8d33085e1bf409e85810b050426054801d090e34cc0d586fd0e4a160c2c3847a815316dc00ec4870cee066c03f80b70152112c6558c7f1cae0074236852907c2372c00483e9189202c40f083c305be0b642138e5c803b066c054844b090e111400e8691085e0144391401d8cee066c054844b1956121c03f8c7f016e395c218851109e205541f18e5d1b96002416f8c4909ca02c40f0876b0b2e175400e805d0212053c2878cea889f113c2228184835b06b42c1419b890e02a40cd842f000201441f185290e421c9637e813d0b0e18aa0cdc0a90e5e121c2ae87450a6e066c0d586fd027a06142c183e109e206b62d783f30c320e74393419b835a066c2ee8dec884f190c70d419b81521d140cd817305ee0e5629b855d084e1cbc243864305f60cfc2d781450c2a03840b284bd08c5066e24383950012312429b84270cee066c19f82f781ae386a0cdccab086202ec122826103360514070816518fe1a2c05882f70e491d16054855d0e5e15042c0862b0dfa1c82054c48708560144390848708521cbc21580010a5215f402880a8835b121c0d6842b00a21d0e06a8d70835b121c72c81ab0dfa160c0d683e30a52161c09e41ad9cb21bf424381ab0b06000421781ad0b0204f41e547419842034460b473f897e3342298c0cf0a611cee06c8de28e730364384472f890e048438c47239a661c8606a8d688e33180c38bc6450e111c5606b8d108e273484387c0d71bc50ffe1ff8d208e131a6c695467b83c21702264cd0d01aa3562201c0d91ac102de243824f0aee18b435380b70b5e1adc26485f90002111422783e30806061205bc4870aee02dc33d8528816f121c2bb862d0d4e0004217842b016e19c428546a7890e1a9c2c08529000210ba37ec3fd0dfa0f2a382c0d91aed1c0606a8d768dff3d4411f828f0c311bf624381a88df31a54102808e83d307a40f580328dcb138c72045a199ee13a60678d4e89c7035c6a7438d9aee03546a740b9809a112c33c8731079a3d1405c84e2847702c411d405f8162017a12fc28b0b41075e274838d0bb2075a061c19f0a2e061200cc25f003102960198253000a012c06180a48113003c04446e385be13ac1cfc39f03110bfe0f183ef05fe1a7207dc0fb00411b4e19783e7843e00ca159c2b30b4e0f9a367c0510a7605322fbcef70385139e3af86b480e301c4387443b86c217dc39b401b8876006c0d9414382160f7424780bd04c6050c066c0cd015503760f880dc84cb010c13243f187e2139a365c0d51aad1b2626e80f28d8f1914362cd930d83035c68446b388ee149a357c2e300651ab6383842d089e0612355c48d03091aa622683dc8c9b122c0c24305889a0b8208ecee70609045e08e811705823c1c1e544fd8ba613f42e645038a0617322bdc3ab0746090a25bc1e107e20f021ffc0d51ac102661f781e10aaa026212bc51704ad02262ad864d096d019e03383ff0af602241f1457b80f61b4a220c48708810a1e28e828685df0c1c177417b844205ea2b8c00d1edd024600080908247012c09144b7801e12da08ac2c10229054628e857a80fb01f40a844e9883e13a21d8c2510ae10d46005835086e70c241b94199821a0662144c21b0761075614481d48a2b20140e1450f8a1e1452353c5850b0e18522ffc48f0241114e6a682db1a550cb606c8cf8830f061c2ff832c868b)) (q (ReplayFast.packedGroup 6 0x3646b646fb819e343a37bc0d319a91ba606a8d6c865b035c19646e79b86035c68744f381b2370a23ec0530959100623e840109e5168e2d181ba86bb0d7407a46e18bb61794731435d86ba06ea36ec2c1037508c62f485e51b19009e11880268daf176c2f28eae8d73176c2f28d508cff0cfc02781cf01da088433f413182620bca25dc5e90bca37aa209c4bb0825041e0828106892f125c1e4458388961592187c315061d129622183cc86cf138425242878b360a1a18bc58306d502160d78084816b0c5c05a418786ce061a355c6b90d551b4e6f580d71a4d1b1e06a8d0a8d73035c0698cc28b0f035c68b41558b0e0552355cd0d019e334a353c0850d8d00ae162802a8d47012c10c469d81b21812348c0d50c09151e18c808e810b1a7404285470d2203fc0718245068602f40ac85e118bd1a7604285470d2203fc0718245013e1a7234fc5e10bb631a234ec15918a110162028d288d23027c348867702911a4604f85398a721914343c5e91c591a160698c168a7319146f1418d809214e40c681468cfb33a40678d2a8cf733840678d2087830a9c1e0876a8a8f027c2a386048c3f315c2eb8c54810b021433d861e80c3035c0308d448cf7027c33bc0d70bd234f230fc085013e151c302861f0c8219a606b8d4c8c3f0b6c0a480e30c7a09140e380d70ec61d6c34f8d4a8c1b176c6a345c581ae027c69e45238cfe0532237c0d7198d02163228555010a027c2a386051c6e1834210c5e91bc510160678ce6810b15543228085077b176c71c434d9c7205ce2ee8de2810b19142aa809f0a8e18142be8405079e32942f48de3009e0d0c0718229048a098412f83e90c7a0ef42bb86410c5a11ac042846f02e61edc0a685230d720d342104405813e151c30285550c8a15f431686411c4a18f431b8e1b0bd2378c071822b0452098463d825f086a0fa420286a318810ef625a84990a72162c1de43a9809e0d0c1d480e28afb178471d4017802e146a2b3c0c90955155604f845285ff1a1c17f418b89d6062a253c0d51a7d0c8e24d8323006511be23587a108de0fa421e446f879e12ac285862d062e1064253829908dd134606a8d3c891303bc2b380f284bf12ac12f850a88cf0b3423384fa88a7191471643bb89a21552051c0d51a05027e051809f0e15028e360809f813e0eec22980a305c21134090843109121194760857d1a66312416c84848afb0bd407e824981ae3072051c4530a7615f404f804d0bfe171430f82490e62028c11e42499cb6092472b457d8c3e1714229812105c2027c24685ff0776195c1ef840b0966034c2be46578bc6396a30fc5c508a604841708431013e122423285ff009a187c07e8ebf0bc6317a30fc5e31cdd171604f8453014605241dd44538c060eee04f87170bfe191471d80a3043b178c6f140a38a760b8409080a30705027e2a3809f08a60d5c1dd821d02fb035c0be421d837a08740a444538c060eee229861f06ae19141dd4453837a187c322821d1bc5027e04f87190706171422982e101ae34cc225817c8b8b0524229c2e10c8a378c70d844b0777177471c409f8e32048417083830c8a119421887130cae19a404f81bf02421194322824701ae351432084530bc6177420b83bb1a9217146a346698e320e0c32b86450e26035c69c801d0cb7178c6a446578c8a048438984651a56329412386511c4a190471f818189d60b7c0c04651803a188e2f18e3a8293035c69040a38686038c05180730291087617084510a760d5c09082270686038c381821d0b5a184c13a414b85c201cc0a5410185ae3bdc080454b81ae3412242c1dd07750c960ee832508b910ee311879e870714ec170834301c610ec2a583830d850ba624282e88c9f360c00e8d8a8c9b0fb42dd45d181621452174c3df05d106a60d481768a230b7c27585108b27318431d8c628afb178c67a41a98cb206a22bcc44d0126049c0f283c88173013433a80b8814b02941298322890b121429a838e8a8f19140d043db81aa35221aac0d51a710bb602285ec849704342be41e384ba172412781250b260bb207dc00f07c900be2cb8efb07de078c07d869c8017002c12d804b06aa10942bc802e82ab07e41ed84050ca2092c2e8406f801e151c0d2828504ba01bc0aa82b30c2d0b3e31686d704ba1ca41678229006518e62b783cc820f0f2c28584ab09ae1b9a010c1070b2e008231bc6dd1db2196c37340678012019a310c4ab0dc2142a30fc6451ac9169e12785a7024918160cd8d6d0bca35da300cd5f01ae33ea0cdc645033517160ed85c48beb1afc10981248b93049420e824e8b8b0fa425540878596137404345b783b6023a2bec62d04ba1b442be838b0931161e0fc8585880a12aa28dc4ab0a36023a2c1c2cb020a00d4364457d8de204922b6c3370da5156e16085008aab142c2bb86850c6d1026206840880d315ac034816e8a57035c60f452985fa185a288cef50389104e2e28413089618e2287c52b1ac9060e1f78eef030510762c4841c89ef10a4278c47f0c991306260834680473b5c01187308903120435540b387920f340b480b30a2e106a011c361004512961a384a4892f11a40f2809688db11b4643409d8b6a0272243c39d048511ee145866888db32e40588c5e888b12e4019444187fa140a204c40903090f7e224862085d311a4174809687b3) (ReplayFast.packedGroup 6 0x960238257004a0edc1a641b9881612ca012c04704ae188c6f180251c5905e662185d71889052e06b8c90808f052c02380c482bf179c636414b81ae348406b815f0295011e31e804682bf17942f08d4f04ae038c12e8d488297095c02380d7029605e431d80611a9e078c0af417981ae022a0a5c0d7029634f2046ce5f0bbe396a023c047037d01ae2328576808f005403580d7008e1e1c69982a908d602343af81b6811b3bec01c8c1c808f035c0238d3c80d7011c33b804704ae01ac06b8d3d1a42005406b83cf0bb6351c357864704960182035c0d71a7a348406b80e304ba1d2a023c047037d00961c1822b0049011e03580c50f0e0aa4035808d04ae005406b80d31a6605e46908c1d07da0aa4023808b82fa3522023c0911992022c218804682f3035c69080d700a230741f6817902fa35240e4808b00c2351c21883890c5a0ed42fc417d8bbe353a0bcc37118e101ae0468257002a1e1c0bc806b06ae05f2035c2a905c210c4090846501ae307403580fd18fd05e60bc81b906ae009470041b985c210c40908465070637b407e8c3a82f317ac0bc8025029105e6154838318ea06dc3af8ded052230ea012c2e108a2048429d822701c60d0c38184a3004902360df808d041e095c124805102f21564180417980a214ec1708731086211340bc82a9036e1d7c2ea868b0bba32120bcc5dd1d39023612b824900a206e42ac817904ae01442ac8749002a095c12481b90f0e070415483cf00f6035c63881b70ebe1754046868a83730b84226838319320b84226843118ea381434582a906c506662f385dd1c91061e1f687a90f3a06e401c4175890e086209fcc2107da35a209dcc6707da398209ac5c903b1005600a81351c4900ae26e8105034600ac1404135802a0bd2093c25d034a0a141b98218808f011c289409381761994132853703cd024612e8285034a0dcc05d407b808e113404985ed142e04d409380910afe04fc03d825d017504d6023844d012617b450b8127012215fc325408d8862125a02dc51f083501660298558802b00542f3813a802b005402d8ca4802b04ec02d800f030e1dec04681a100b63104716800f002a31ec05885e11c7616340cc81a500b218142878135105a05d46954187803a177c71d413b80b6005472040fb8c5a16a202dc05b002a03162f384e280b71c542d9805b029102062ef85e118b1006e22581a71dae19542b24015802a006c7124015810217a400a4081803638b469580c50d3501160fc851b04d1006e17a8607002b005471280150102378c65280fb0342003c0c38e1b07b238b462085e11c7604ec0d282cf008a076c71c801b18f5061e07d81a1001e386c1ec8e371c5a3104233808d18f503ee0a58708810300540408de2818b003c7c4408181f6003c02d81a11c5a08342be405b801e2ab200ac0151b0e152c3b883d8802b005402d8081001e1dec50b8c74810300546f7805b85ea003c04687150ee2320200ac0150291015e0d084ad00a2180a00ac0d901ae34e423e863d0ee21c5400780570d42066c6288cb11d0a038c1a1858d01620aa4122825904a2005474181b7018a1d743af88330e561754041808100b611e41a7818688fb11f40d043539c2a177c70841b183620d4a24ec49d06d11a7e32283d882c71cf474185d71d01048e0b181228c3f1a7c30f4123824619143c2435586aa35aa3c2c1390f0a1a1e3438de28f0b05242f487848f0f035c6a54785827216ca3c1c57d1c591e062f48f02890314d424044cb89963b5a3bfc5dd1d351df670f85e31bbd1dee6f187151bed1de674487151c811d1670185e11bed13ee61c84fb1be11c8673b84fb189d1abe3a28e890bbe3a0a1ecc3d91b2512ee25d87211bc10a762ef85e31bd5048e357829d02461abe09c83b28c53392c2f38de886a70d4c70683530bb2384a17cc5df1a4d0bde71b8e1b1c720be463d429387d60fb4629420785ee34ca094c00f025212e41038251002a183c7b681970d5d075600781d5052618a21ecc7151b4501ee049807b093d02261ec87310112069a3b9c76f0ee50a463868290890f121c1a447758e6e0bea2b4c63d0ad11dce39b824301760e741a447718296180a3b7c05307320e9413a84248297052c1c1476d88d20e3c29b83de8b7b01442f643bf8b7a0efa3b3c12105c2119421880fc8e5b1cb404147558d821d52240c04d090210ba3aacd930c8a1d5219cc33905491d5e6ce8da31af6364c3ab809f1b691d8617d82610e6e07d41d182f31ed91d5e31f87570c8636ac6d88d991b661b8c68447578bce1d5c04f8d8700a61d6401182ad033e184417d47598bb236b23abc7571af235f42ef86451afd067e2258731025e15040cf83cc8eaf027c3aacdaf0ea7177c6da474f819e3422051c0a31aa9141e23b8506849b11dc1268182841b09740d2828b04191c5638a86c087cb00041f247158e2a035c04285c68e2b1c543a8841f0e9e1a72233c43508cd1d462f481488e9f16343a6c0d70e9717846a4474981ae351a0d0c7491c5a00263a481a10012000c6b2804f08411d262d985e90c06052402784ac8e8f17a42ed8e008e8b17942f08ea48e7b17842ed8e9a8e5f315c2ef8c588e530344302413d827a1392393cdcf0bc23762392c24f0b5e15da390c5e90bce38d238cc2311b091c5e6a185d91a811c2e2ec8e528dfb)))) (q (q (q (ReplayFast.packedGroup 6 0x122c3b641f1892e150c1e541b38de218aa0a0c6c10282190c6c94141828236d42f38d868283001c1e783f7083e1d5c0a08755001e09140d684651b66001c0d941e3891618b404784ab0a3a14fc22783af0d5906ce6bd81811a1100e601c80b10e5906b61c787250b0215da0cbc443089205f622f858f03090556003876082831d646da4129838e0b5415240fb889618e200ac3ef0281003e1278125091616d41f94007800e34240038755002a03ec6c3800f0d9503ee00a80070c8a179c6da40f18d721c5a044c5e5197900ee3218eaa800f001c01d824b02a900ee125800707660224003803b00290226003808881bb190c743406f813637ba01dc00f0d21005e2f28e74800f005401d80070c8a190c2f38eaa800f001c00a803b0c8a0f82003c0150076001c32285e70b7a1c02003c0070076037400a806f0c8a03c431f8661041e03f400b81f30bce13ac63283ed04ee033c3808f9f0f3e33dc26380fa81fb083c18040f189d618fc07685e718ca0bfc74c40ed8bce3aa206ec06f003a005401d86450137179c73a403b802a001c037809b007603743218e0680770054003806f013603746908015000e01bc04d864501ba03b427583b90c7e03c46ff826903e630ec1f6827700763e7c3cf84c7062203ee3ad8635054a068c198823881e3381427582ff007616f461d40ed8c8a0c0416a84eb0cc218fc00b8e05073e37fa06ec053097209740e480dd01da074c0ed8321036607dc3af8ee70c9a0b5c62d40ed84ba0a8c05d409b803a37bc007835480df026c00a8cb90c8a01ba04dc09b1a92005404d864502f9026e00a80fb0136191407686431d4503b632185df1d55026e04d86450845026e32280f101da380c25c801b067e0bec29b853304a2079c29e819700660b8c7b681f5013608ac1b640ed8d661e7c3ad85df1c1212e407640f181e21a3207dc0150496108c07d8e6f1c0604a434640fb81f6177c73a40ed80360bec29b825103ce065c07640fb81e204a421940f181aa177c6bb40ed806606dc17182a71ed9006e17d80ed0c1e0e3a007c25d05f5001e00380150c8a003c72d86451cbe006c2f38dec8037097417d8722801f177c72f4007801e006c00380150c8a0ecc00a86451f120c9a03dc4371a9d00ee1f183fe8037005401d80fb003501be2ef8cbc8037001c60581e301fa1812007c015001e03c400d8645079e06b41d980150c7e01ec03741d5883613042b241ad802a003c078801b0c8a0c020cfc5dd1d3d006e1e780150c860974322801b05f6181432280d502ab171c69e40fd81aa03f2078c0f1049610ca093c29f0efe380a078c0f101f7005402c86450d5d03c600a864506d900ee01d8007050a0694321825d0c8a0b9c0f8822905d6167c20e859d05fa1b42065c42f085603c422181ac80f7005432285790ab2000403d406f88960f341e486790722160a00dc05300dd003e125801b001e39d40658d39002a097417d808c8197179c6f7408d81aa35aa03dc44b01f501be00a825d04320cdc0e482fb00f6067c121828f076209f43684017802e169a007c01b003a003c12583b2801f006c00e800f04960054321825d024e0694142828d0c0a0b9c159861701960d6c1af822900de055478584be8037006c1258e750bbe39ba00dc01b0113092c357401b8496006c0468401001e00541f286cd07fa190c0448591050e140a00dc24b011a003c00a81d50036285c11e81d5003604a414880d51a92175c6a342919ae6175c6b8424b8c8a005209aced70982132a07dc0fb026908c67a386d0843b1e046c287810bb63622106c2310e32179c6d44015802a1b12048c3691bed01160228c9d0bce3302022c5e30bbe327a00ac045002a001c048820d024e16f4343420d808a1c22048c0450f06011400a85ed00a6011e10e8e3a808b0054048804701b218141068007024e0184022863d0765083602381f98e9a16ca022c1f904d20114339808e83c7014c2f641878bae392a048c18701220d320dfc1bf1c7102460c380151c7202440dfc5db1c5902460038091037d07663a38df70bba3a020c3c04701ae03f63068d3c808f00542de8602805738cc2f28e4c804b116c31c4015808e329400a80470496009400a804704ae0edc2104025808e15f400ac025008e03f462081d91c3638b4015804704ae005402887670c7639040c385ef0bce378c11581e318f60b3471b41d9808e009407e8c411c3638b400a8257008e00ac0ec876700a2061c773820d04b339042f38de2841b087c114825d05ca19b40e941d98ece191a07ec02b004a011c12b8c41002a03f40ec8e3b0bbe39020ecc3ed079e083401c879f0f2a0efc71640fd9c32387c3be85df04560e0c710402b808e0ef412b8047004a31040a78e2d002a04841708465086203f470d4025808e0094015863d0495049e02781268057095c02381d90055066614e86288057009431d8257008e009412c836d059e06640278c0b04ba072410c802b0676090c1d5828b0db506660cc8290859f011c33e42919bd617646f342598c7a0092106c465024211c2012c047004a0834125c5e51c810836012804704ae10841db857c804b011c12b802503b338b40b9c0510ab100960238e3903b200940238e2d02e6095c0288015079e09740e4807b04860a3c14583b10c3210740e941d9808e38e40dfc5d71c75) (ReplayFast.packedGroup 6 0x190c010876f0eea05bc27e831908320c4c07740dd802a005c02980930af219d40de814d01ba1dca0a6c1f30c06053a08cc49b0a5103ae0298675106e0aac26e8edf020a122c1c7857b0b02187430a8255093609a416440cb891618ec06540e989421a0c32340dd80a6103c50d86d50126110c26b853701ca1db42c5829d029a051c074803f040a0c72049c197092d00be19f809302a9008615f840f1436190c10081f10886122c072838f0b0218741308021040a0bcc24d832f039500862e98319007d005e3578021002e00bc31f806780c238b2017c0170c4e008400b8e7f1d0a03ac00a8d3d005e39940c580dc805f00bc0338c50805f011437440178bca1b9407580211d32077c00b8015005e319446b8cbd08d6353c288803a805f13640178d4e80bf0044605402586de0bea00bc02500ce005a012c1b9002e17943bc402181d6009426e81050c7605dc36a83e900423a1c7328c5103ba05c469e4021804a04141f484dd0daa18ec075805f004217946324021820a101c11c817d039a091426e83e90041017e36a80b702ee03ac0ee85e5023100860ee81b503860a9c3b5802101e500960e08e89004a103c69e85d91d0206c4312402581d607047428e89002a31440ee85d91d0208e402f80b5004a32c40be8c810162073412281b50a2a0aa41f481b11c5907361278589024907060e681c1081e06c4084c5e5021107360dc81c18bca1b920dcc0eb0c8617946a78eab18ca0b7c2424187816210ec21e41518bb239b2084c5db1d41039e74985d91d19021e73385d91cd1011617d824502b100560de830104720054043818701ce0ecc225867901720d1c1e68565045e13040dc8185091613dc2138581008a191a073c0150602061c11b81bd057a0ecc0dd80b902e60d1c11a80cd006a15ca00ac0150e26005418083b3017205cc2f38108808b1874194826d02a21a0a00ac301002a011405c817307fd01161e88015808a0c0400a80e7076506e609a84e1074a0ed2073c63f068e07dc1f486430bce04640ef8e98808b0c0431f80150766112c05c80e703ee03ec50d80451bde380c63a8c991876077411d404586020ecc2258a1b0c7e03ec05c80150bce01142f1832518d906c632181068323190c7054187810e0ecc07d8432816b11541be4087820a0dac05a808682c3065c1e483cd080e117a0a5c0611bc504263828e4081d70054075814b1b3a34246d5810900ea012c3218ebf1b6615d4614414b80ea00540028dad0eaa017e131805e81d701d42b8801480bf08e41278125092a0e2c0dc81cc802b01d4002820d017236b2002c1bd002a017c01e800501d605840a5802d0bb201840c34161857e06f42f5827d0bb2018472040eb800a06f401e81610412088422680eb039e0af40988aad037600a42b940eb8bb203aa098c1cf057a033609881ba800b00f40a081c1041208840cb821b006606c4129848d0322001406641b18bb232f20b0c5eb02c105d618b828502e900f62ec803c8297012c0e782bd1d7e06ec1118131861e168a01ec5db1d110016101840f000a00f2034c221057a086c0e781bb04460c3c0198337054a0dec10c804b00020a6c03441199cea353c0b88eaa81d7052c654405f8bb236d2016c8d70285005603b807501d6017c0d8802d0232005418b8646802b04640de81750bb2390474c8ea91d5639d400a8c64823308842f581bd039e0af40dd82230ae61c4418785a3023200a419b8aad00060a9410a837f0c2e075a016c05f01d601dc03a85dd0e2617ac0de82bd04fa06ec10581310aae00b450b413183f60af423d823f054a0e64098420b8bd609c20d8c05f01d601dc03a81bd0362082c23e81bd041605d4323420b839e0af40dd8223061e019c2d141b18bd606c42f5801d04e105d61b581750516082a13ec2bd0376168c1458309062a0e6c1d1823f054a186c1a5405f81d601dc02f80748367030c1e483cd09b61022061c4490886102426a405f8bb2176c2f5829f00be030c2f5836c818701dc13e82210412014c0d9844303e20f7c06182fd0a3e03cc160849b02f6185a02fc64300ee17ac7228e350bae082472584310892110c22681b3030a31f40f883e9081a311c0f0805e853f190c2ee86d284e7007470140eb80ee01d42f581bd050a03ac139829f038109ce142814102ee1b7c13984d70886007420c8440853f191c034c22100e205040e782bd044600447858573000601a478383c884e701c4142814102ee1b7c31b84db097a118413982bd00e63c2a075c5d901d50a76029853706760532148c49b009e0a3610c821b067600ca143c48b0c3903ae32186e480e3286c03880ea850b1374082836b106e0b2c2e582ab0cbd09f606b8d4284e70ff4082864684d314742094251841e1272125c1410789054e0a9800684031aa42bc400b8016001a0bac2cb0d91018e03180068013107c004414184021b72091c123000d02d628e80b4814b012c0524075828236740038d7b00ea027c34f407587ae368c0a08db51b3a00742ef8dae8087007441b84dd07f618fc00380530ede196433a844d0eda1cdc0ba40279eca09cc22d81650086009c03a423d82ee136c36f83fd0c82041c31b862f08c108e622c84db079907de00e81a70896160c36f8367026a0e942af41ad83c606b20a0c141000e1a9c6bd41f58bd219146c041f38b36)) (q (ReplayFast.packedGroup 6 0x351a043c0190282000c32081d9046609bc14c8419011e142c10184b5082901560a0805b00a901c62ff860280b71bb4119405580860492024c14106ea1a941254043828209ac11940198292178c38f40058a760b8402881210e0e127c2c58599028e0594231400380061a9c002400380aa006400286450006012400e865905d2010c15b4055800a016c00c864500aa01962ed82251c71000e00c80050c8a000c71240558032015202dc0190a720012024c4d707f5010e0d581a70896117c29a84288033018400c809d000a18f402481a9008501261fe814102ee135c20c80651e0a1b7c31b84bd08be136c11b816b09fa128c11684830dd6241c30e810f06ea1b0a021c019000a18f411e81f8808337bc2ee8e6c806f0cf437682610c2e02a431784990b3215fc2d6401985ea000e00286a70086000c00286450032010438440198032089400180190172001432280430d0d00660de800500060f3c0388027006e058c02581330892110c024821b0186117c1e5805b01e60b0400c83590d4500de2f8803680e300143228043069901a62ff87088093166c240404182ca063402080ff08be021a020c04108ae0302021c297000a02143628003000a010c0138060808700140018603009207640a480d700c2010c32d4049809214ec17081210e0e1124246817d00c1010e11c80b502fa1bac24a8576806f012c110821b0646156c03440278442050410d825300660cf43514003800a000c01b8305010a01d4013822303b100de0de8005010a01d4001863d0086089403880370c8a06fa021c0050c7a00dc3228ca5037a001404280750c7a00dc0018645079e024c02886750242010c232809501960ada04acde30bba091c72181831885024e002863d006e191421080050c7a00dc22940718a7602541d4403780c2000c002808500ea0f3c0de807100be0014042807500060f3c0de809d008600dc64c8193047202d40be8cbb0bc60b6c65c8107039a1bac1f482450aee119420b404380e200447c44037813a00140428075028200dc02181d9047202d4083862d02fa0fa406486eb0b9e15dc0ed84651dde1172021c037013a00140428075028237dc0ec8239016a041c316817d07d203240e6843d0b9e09143d481db0bed00de002808500ea01c40de815b0e8a00dc05a80c7048e0f3c0b6804308d6178c2368830808732047418c5108ee0eb2001c005010a01d432286030006088c248868680070014042807500860334104822500a6086c001855b03660d640bd85350ad1000e0218005010a01d406682250c06000c32281bd0126329471b8179049a38ea066c0050086000c0428075037a03a4065815b0c82033409340e98c06001400186451bc6329471b8247188231ec0f083ef0ba103360d985350ab61914225813508521aec35b858b01d1032e0d985350b3616742cc848b0dd613dc22582828127086c0298221064601a616080cc8087001404280750c8a06f430180550bd201a432080930086378a049c0050c06015400186451c6e32946208c7b03c20fbc0c3406980aa178400286450cb9015622980048087156c32282210436126c019833d0dda0bc41c283a10329000e034809300aa0014042807500e2010c001409d8c820012049c069000a021403a81410c8a06f40b086410b32166c29a809307d20274225842909ee11942c4858b02b60f4c3d18777019603a617883850465032e18d86030196357c2f18d668197032c10885e30e65032e64a8de90a0e346204ec1bd000a021403a80690126058429a85990c7a01c41e7809d03760d74335847b0a121b0c2c48428813b0014042807500d218f40a0864102c2166c20c82c7013a0e7411f40938c7a050432081610b36106429a8645068e0f2404985350b32027437785ad068a0a1c27e409d806607f414785ce81270e64163836104961b0c37584fc80d30014042807500e2050411080930196101c03483cd09b6117c112808500ea086c01986ef067a16b40f280a902c501a60028641028218f4064840b080e08840de8069079e142404e40cb800a021403a81410c7a190404983cb0792135c26d8419044a118425e85cc8153126c30e409d813a08e40b78216813b08840a0821b00660cf41c9846109de15ac36186ed0952173c26780f4812708840a08209089611240298093043605ec29a83590b59021e14081170345008604385db0bca39ea00bc0d51a75005606a80f0800b06f400b8175002e06bc0028015004208941ea4043837a0f3c0084021802e06bc0028015037a0894104844d0042010c0988ea11c72180c2ef8e9b012b0824221822103e60a441ef845f0229010e104821b00a60254110855b018605ec019859b0b6203a415e82788043005400b821b044a08840d78005037a05040348161006602a40c7829c802f005c00a80530cea00b400a801700a619d401088370556112426e84a5020a010c06580eb0836166c28e809d0cbe0d6c162811906d903ae00b801500a619d40108043012603ac1b640cb80a61b5420480cb06d9008600b801500a619d4010802d805a0db2010c017002a014c33a802106d900be0a88e748043005400b8053004219d40a6802f00c2053a017c643005d053606e85d9071903763a18d468043005c00a81a90a8a005400b84970126166c2cc857900a619d40de840f01ba) (ReplayFast.packedGroup 6 0x4dc099813f00fa017209bc13f026608dc03e8137188204cc09a813f046e01f400e8c4d026604fc11b807d1892002411b807d18b608dc03e864118c60fac31e8c610062307209fc133026e05a409e85e3187504f62958c4482770b4415f8062826f04cc322813b02d204da09dc645026608dc03e813a81270074049413b80ba30ea09bc43f0bc6057a09ac133026a04da004c641001104d62f48135187504de0998c51026b05a4091400983de18f404785bf001104ce6de85e702631bcc6eb412b8956142c3108203040a1464290827e81f31b54207850b0a321882057c49103de03e40dd84730dfe08fc2458161015d03e60f781bb01f2023c2df86530191041e0838119810a00143aa8075083e0464090c26301c61a7208cc107010a045e0028d86821f1b642fc41078bca035c083810e822b07341f98124821f00146854107810a138a082ccf701ff000c72f40f59896000c60c40f1999e000c69a40ed8916014429b842e81d700142f485e71b36027c6d040e9800a367c0428e7681cf01fc6e940e5865a1322066c1210686038c30786ce8197067421640c79baa175c6e940c59baa177c6eb40c387d2142a060cf5f1d3902d62758ec302e214443b483e908ca0eea038c5d718bd00160388004815707fc161409d85c2048429d834301c6184c2b4409988ea04aa002c0050cfa191404e8225013a001405a8099044602aa05ac09d000a088c01e80b501820262054c0d10151030633f82fb07020ae47b6868f0a6e006a05ac09d007a050c1b640ab843619fc11082fb07020ae42808032813b02ac04e40af8c6207f412040ab8bce00142d040a999ee029e2ec8cf2813b001433d409b8a621cfa04cc4bf00590256189808e8127112c33c80fb068e07541e64087891e042c2768577048a16042d786710b6e070a041c44b026501c600284c280d7179c2f48cee80bf33942f28cde80b7014421785370e49015e69d85e51a6d015669a85e71a3500a625882f91a4900861c38d1e801b35b42f28c22800b015c010800d000a000c0138055057a0cdc15282250b6200a202bc00d00ca0152014c6e1005101560018021040d00a63858e548043008402a800d057a073c1118005044206ec2b9822500522ab400a802c80ab003403280218042095a01ec03d07a9010e2ec8e88805b35dc2ec8d70804300340108221044a00142ad829106d900860068223001a0894010802d0c4e176c1f8402d800a00741b64021801a08841128005000600b402b805b06da008402180f104c602f402a82c10376076c18a817101e601ac263863b04f6119402f402d801a089400281bd155a00b40084065857a088c0e7822100ca0122035c6d701cd0126024857280cb0b0418781ba80b708840a0805a80af015c006403f8b56145c072803e80bf186417e80af0b4a16ac05584df026e03d202dc25300960a3202bc1bd00bd015614983eb0bca04ea021c2250522075a006c00d000a000c01ccded0bce397a006c055000a019402b863f000a00e438e8043001a0f8404d806b0bce3aac3718e98801b37bc7028d21001a37fa021c64300ad00e602b863f057a01c4021864300b6020c6268e731cd634e416f80388107020c6318c5b0dc63072041c0050106179c75585751d31020e00283e080b739c46308d4b1d4e15d474b404380ae01c415e8055000a1a2432181db00b6020c0218432810732b460a8cbb015a323a038cdef18763484344864303b602b4703405b8602179c11b805b1ce901ae31f80ec80870afc0a08f0b06be0f74247804300e61bfa034c2731bdd019600e843280af001402b825880b7091c2f38c8918ca02c402d405d8bce319202dc3ed0a29010e02184ec80af052400280c480ab00141d940498a4a3c2a01cc4e5096e1daa002c645000900363718e06800b003400280391c4a007471d80550092378a02ac005001a00e43288e248073003400180050072088c1108053044a015471d86411c7e086c19181410ab638dc17b8c4101321e5a02ac0050072012611285d71c7100e6002800d1bc6178c71d8069000a378c2f18e3b069a08dc65282470c8238fc0018e1b18f600e4620855b009238dc31e8e3d0dc634aa024c6410c7a18b410185670b9d00e60018e1b07da00e405884650a2a076c0f081bb1c6e0b041378232801b001400680651c5900360028686801312ac064808e800b00341128049000a0034001864100ae015414b80090bb61cf46428e9f18ba10d416d813d1d2a0504110807900b9015e2ed82251cb10126006822500910156111800c809300142d9801d0e3e175c3a4400d8ea200140068237006d0036002800d000a0154024829700ad015664c8cb10bc6007465c4049800a190402a80490033007400c40498c7a01246fb8c811d0e31447428251048e143405885f30ed639fc29681410106016c0354055806e0012006c0a7001a3d8437e4049800637b4728801d0cad00de0ec801d024d00160028060804f088410d855b00650016024822500920504110821b004e000c01b805306460014301403780920504110821b0066009c01b8162809318f417a8019009201c402a81d88093052400c81410006021c320809300b615dc0928465048a012411983810cd20b6c06c841707d21b3c2558203027d024e0cf85dd196e143406c876b1ae23bec09084650a4e))) (q (q (ReplayFast.packedGroup 6 0x1403a8e57004a1c8a05bc05d0016001400a8023001e003403a8053016e0b4c05c8d4500a6001403a82d301aa35bc01fc63f045600cc02980ed04520cfc17d81e70936148c08882bb1eda03cc2448633007d02e6002800d00ba014c03a80b705a602ac00580150046003c71b40b7815601740058005002a008c006800f003a001403a8e6b003a389400e8d3901aa00946b540ab80ba002c002801500460184007c053001e1be404080bb084a02f2007c053001e020410281ac8103098411483e680db13c42344023800a003400a801d00ea0174029800b00da02dc62682d31892000c1568c170e82034c620863f05f61844011406d800a005400e8c4d18b6001400a805d00a6002c03680810c9218fc31d85931882003c16d8685048a071c00182290ed6312424d85bb0d2e030a040c005002a01b400580fb1892020432180aa8103001400a800d00ea0174029800b0c8e003c12282610452084c12f83e90b761d7c3b58635025101b62dc803b817201b401d808080fb079c0a2406d80ba014c002800d00ea01b400a800b05a6031c07a8cf71d32390406a8d7701da0bec19f807d03ce099402540f58016353a063c00b09c501b60028015003a002c73a404b801601b46a7800d002a01b402e80a50096002c06b8e40814b002c1c6406d8bb2351c1ca8d47002a003402e87430097014c07682fb0eea079c0b3403b81b6002c0824015802a0f6c00585df1a9e035400ac03b002a177c38f403b807600542ef8e3b00960a5400a404b80ba048c06380150bbe003403a8d730c860bec10f824504ea16c47b682a7036e3a8c3ae87650d62352201dc0150bbe048c6ea40158246002c6eb800b1d4a031c006805d00a6002c65e8c65095a39d46a780d700da00ec720400d801a0174025800b014a00542f28ebf188d00560068015014a38b2072c3d3056a170205ec12506f20f9c10280bc814b005402e80a50096035c75f8c1a817b023c34a8114814b0174091800b041e17940838586802b03e400a85df004f002c632401580ba050c09e800d814a003400a805d0286317a00ac2bf001b017400688d70016017400a85e50bb6304c1158c6a802b002c02e8c59182217641158c54801b01740728027017a0cdc1318571001603e40068643022a3144091800b0bca30dc6168c4f18ce040407a400d804e03e402e800b017a0cfc006800b0029040621a80be804f009c07cc8d700b9039602e80c7017a0cfc39440c780161aba05cc00b09d102962ef805d0096002c75f8c648103002c2d040278016020439785e518d9002e0138123004e017400580a1074616540f5810f00ba089405240ab84923102052c02700ba002c05085950746029403880ab0ab604ec280407180e23172052c22300b9028610d80d907f1027602c80c6804f002c02c802700ba191404e807901f10276005864500b2009c2eb839680f302740724059800a027a013c05d0016009c322822b07060392019c0b900b1009e112805c801701e4019800b000a017405082250c8a02942ed8dc7004e034c66c40a5800a370c00286f7004f0e6c01340a18066002c002805d185e176c1128c3280f300cc005805d01420014112822100f2040432280a5000a13ca052c0050bb60294080cd5d0bb635b2050c00b014200ce005805d043600cc08080d906ed040602e800b074616540f58101021f09741db81d304460c1c18585730d010406005805d02d2089430f403380ba002c0b48001006607ac11281a50c3d00ce02e800b0bfa00040b4821b044a088430f82670065036619a866e8143001402e822501b1002e00580a1020204360918dcc8203178409181011af9028600580850ea9002e02e820f0016021432280a1184e041c612400b80ba002c322803500c2371201ac10d000d002e02e8035001630c4087805d0016083c0428075184e012c131810706823092087c05d001600d408780850c15043e61785e11869002e01a800b0eaa02146e6803500161d542f081018c8a021407cc7351b91036618f8726816719141cb40a581b2371a005c00b006b0d44003400b801602943228034814b002c059808500ea012c131842501c6090c1d580a4816b176c0838d948167002c32282ed006a028604288d700e900d637385db072d002e320863d01f219040508645001602cc322862d0256104401a80b5012900d601a8546812b09fc0798205012902ce03a80850d5502862fa80bc80bb017400280a1010a02cc0fa80b300ba00142aa80a0816b137c2b1810e8167017405080b30bd200142e240b3810a001404f81191b09028608080b300ba0ecc18183b31c12177c0348433060234840508e070c861c3a050c0051b0e198406a84eb05be35840508dff00b602d40ed81e28267338c2ef8ce482030ecc059805d1bda0c0400180b902e61522059c5e718ca03f402e83b30bce0e342f384e3057e014425685e70b42000c6a78051000a01d42f38cbd0866390472f8e75048e01f40808e9880fb0144321805b03c63aac0ed80b480bb017403e8c3b0bba317203ec13300fa05a4003407d826a04e4099405d8266048c09a8133027e04e400e805d0896020c33c8173000202cc2d2859d098211fc27b86150d7a150202ec133046e04fc03e805d1875032600e823700fa07bc255808f0b7e147406484150ce211fc2bb405d846e) (ReplayFast.packedGroup 6 0x140428d77002a3902015c005043209140124005800a00cc04f802b003a1d4c0028dae8057001401980750016004c3aa85fb028600ac075864e8057002c009800500ea00cc3aa81430062035c0198001000a01d4026809f0eaa123c15683dd0216157420f800b037a1d5c043802b0ed6016c32686431b1d00ce01b80050eaa00d42f481070bca01d4131803300761914051403b806a00142f285e9020e01d43aa826300661b1c3024037806a17a408b4035800a368a019c0e305f6365a018c0051a02179c2f48d0b00b2341a017c02f000a1d3a017c0db010a00bc2f385a0805f033c69080cf01b6026c06980151a5500b62f3800b03ba0fb465e824708ba0f040da402b800215dc2c08540804f002c00984fb0bce1c82012c1590015008e000801b844a048a00bc44f00d900360068446801f375c2f38dbc801b178c2f38ddc800300040068017019a0004006800f0246006c00b80a107360a24340400f802e003c000800d0c8a01e4000809d002f003c000836d001a039c00b80ed0045006e10d82210b2a111200bc12300a609740e48033017616d40bd85950691003e0028001013e003c00b801d005d005e0008005013e0db2007c00f0006005c0008005013e02a2007c017001a00040058053001e139c3268005013e034408285d91cb1005e0058001001a014c00784e70c9a001404f8017002a00b200bc0050002027c0a780d3020a176472c800319e50056022800a801f0014000809f001a002c00982b1028601d2006c00d001e17742f380150166376a00ac00f0002001404f80fc801b00040938139000e0c0431e8015001e17740058d471d3a005c3208645015e3a7c71c800d1d29005e0008301001e177400580151cb21d9c06e4015801e005401b8504802b000400e8040801f003c000830100b236f2007c00f0002049c09c80070bf6002c18086450c8202bc0348de31bda1d9c201400f860219140a5400d87de00c2000c1d9007a003c0b18645001a086c12e80010432006c06c400d801a373401e800f002a058c12e800100661afc10c40158bb6003401e86630bb60034199400f801a048c00785db1ba5003e0918dcd001b00f40028085043a19143c080b51b2236942eb8da7024201d2005c00b001e0054021800d001e3a0400ac00d00160422006c00f00160174107803b004e0894006802b002a179401a81070096015c0278017004a3a641028584804b018403a4017844a01d401f80e9004a005c3024061804a0e3201fc04f074600fc102808f06260c3410982a480af0684715404b805601741078035020e17940058e410056012c23580350bca002c02e805705f6190c1228eab0302353a02bc02b0bca0292027c56d00c1012e02e8225001a002c044802a806b00ac00580350bca375a015c02b006a003c6e6402b801e0014006802b007601740258219048a01d40ae8e7e80970174109804b067e003c302802b094e0014006800f002a181403a84d9023a03540688efb0fc2018c698804f004e00ec007800b095a015a027c1df009d018e0018cc68097003c002805d045600ac025800d00ea009c0d08b99172e328c7118e2f18f2018c70c80030809018e08e87e109b23bec29781df07d6046c05f81890b860f4c27f854f0872199c08180988057001400a80270076002c02e802b0452126c01f406181020862015c005002a009c01d800b00ba0e8c102803f011e0c4c1868213054a002c0078005002a009c10284ab011e1a5c02e822b00c21be418c840f07d2012c00680751c3200ac04a8ce7055e13341b2404b800a0054013803b001e002c02e8229009600fc24d86f9040a12ac0478697063208ac06b8061052e034c04a8cc680c313d42b7404b801e035c69f800f004e035c0258d31000a003414b81a100ea00540ef84d9023a3bec3f0815d048a3994027c3eb01c9012e069800308dd00fe05e8218804f003c01385e518a100ee01d85e5001e017402784d10c0900ee02e800b009e0e3201ac05d0246089402e8123001e002c0eb8035000300042fe81a504ce08840f4403580ba002c00781d704ba048c019817b0b2a006a019c12304ba0864195854d01ed006e0f5869305ba3c3c0e982ef0375003e02e8033001e088c091400f8016006c00780e6806700d4019800f803601740058dd71862177c1128dd5001a003c6188d1100c203546e2803f1ab500d6019801b1ba6006c019800b00fd00ce02e800b0246086c112803300e2097401180bb0b3a122c1958230806707b409681bb00c60c1c12d81d08047014c01a825d01760cac2a985b502f60b741f9401b800a00cc00d804b015600ec02e800b00460cfc03980a680470014019801b009600ec2ec8cf30076002c02e801b0066001405d8737001a176412280ab004601ce068802c80470d6c00280750c7e3db416a81c70ec61d6c060401b80ba02ac0118005002a01f404b838f0036114427880730136044c077835b05760a8424d80ba80fb001400a805d0046002c01980ab00761764006805300fa158405b8073019502de0bf800500ea03b4113816505f600940c280e1093611a43088e95040a1a642e7407d80ba001400a80330156003401d8053016e03b419f807d05f502de2ec80dc815700cc005814f01ae00ec2ec8d470067008c0028015001a01740058033001e02ac05b8e1b0066)) (q (ReplayFast.packedGroup 5 0x62004c019002a0024000806b044a017a00cc009000600640918cd48033000c09186fa802f033c01040158c8a0012004c0050c8a0ecc0028003021a002c0098064800b001400b8687002a182400440178012001400e8047000a0064004c009002e1ce40cd401780120fd400280090c02001439d4009800a005c00f80090976035c010401f82460052004c017000a024400080150012019a00bc00100a2020c00286f50016005c06b8d330ece01ea00bce1b00161d9c12c40158006055a002c0150046005c06b8004802f000c000822519fd005600181af0246344406b81af024600166e28003800600140428015002e0ecc2f48107003e047c018401f800a02141c64017802a000c00280851d11005600a8003000a02141d940158bca005c001800501ae007c00a86e8803f17940018e2c802f000c00b85e51a79005e00280850006350c2f48107095e34bc00a838c8007002c002802500a6139c013864d002e34cc017800b004a014c00284e7004e1934042801701e2177c77d800100060ab4097844b199a119423f83d307d20fbc1e38ccb074e15ba00bc02f01ae00a400b800319d1005e014800b000a077401280530056035c27380270c9a165c01980850002004c71085df1c3e050c1158ca118ee03540588d63003e0e24114833b01da0fa424983e7002e1a642854029804a001400a80d50052000c04d4029804a001400a800b00a6139c013864d1ad1009e0128033000a009c00a86f4804f00cc69c8033011900960198005010a00bc00080350052179c01d870d005a134c6768caf07ba000c2188e4f004e009412284ec805b00a401d85e7000a021400585a1006e1934026802c8077002c2738004806f001404280290bce03fc2d04029806a00cc0028085005e00040148c8b19ba04cc026848f006e0ab466d402980660014042802909a617ec0344029806a32640018ded009a00a4005800503ba0214056864d0ed6071416c803706a6190c0cc40378052002c00281dd009a19343b581c505b202b40428001010e0b4c0c88de4805300cc01a8005010a00bc0058001005213146468cc5009a000c02a864d05a61dac0438d22806b00cc0028085037a002c0098077002200d42628037142e002c0028085005e3314001805507da077463780b1003e15443ae86b4806f002c1928004806b001401a8247004900d60178ce1037a002c009803300ee004450b800300660014042806f18ea37b400580b1000a07741f683c3003e040c38d879f04ed00ce0028085003a10cc0198005003a00d406b80d51ae6005471d4035800a021400e808a8067007400280850bbe022c06b80d50063) (q (ReplayFast.packedGroup 3 0x1420f8538800700142f2800302610016002864500120034003800b0006003a003c139000d002e00286450016003409180030189002e004801d001a002c009812302860044556400d800208940008009046e0014001800b0026005400b8643057a06ec31f8235003200342ca81e900920b9c19c4019800208dc001800b0026007404984f9003e179c03d8e751bae397c6448eab027203240a983ed09d6006465e401f80f6007427c80010016004c04982370006003c037803918ea381c09c80c902a60fb42758c990033037c058883a802f005400b8cf70bce338200bc0050c8a033c03d4009802a002400b8001044a) (ReplayFast.packedGroup 1 0x2001400d8002800b00240038004801300142f48d20800f17942f480d71c12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31710 : (runProg 6 (evenMask 217) (s31710,get4 s31710 0) p31710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h53 h66 h75 h86 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u22 := (R u86 Z1095 86)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u57 := (R u53 (R u49 Z2499 49) 53)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have good : Claims4 f s31710 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1030,Z5767,Z1030,Z1030⟩,⟨Z1850,Z6684,Z1850,Z1850⟩,⟨Z2795,(R (R Z7668 u41 41) u105 105),Z2795,Z2795⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5111,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z5992,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,(R (R Z7009 u41 41) u105 105),Z2007,Z2007⟩,⟨Z3044,(R (R Z7798 u41 41) u105 105),Z3044,Z3044⟩⟩,⟨⟨Z522,Z5363,Z522,Z522⟩,⟨(R u32 Z1430 32),Z6232,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),(R Z7308 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z741,Z5583,Z741,Z741⟩,⟨(R u96 Z1606 96),Z6460,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),Z7501,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3886,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u86 Z1126 86),Z5816,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6786 u41 41) u105 105),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2841,Z7696,Z2841,Z2841⟩⟩,⟨⟨Z345,Z5183,Z345,Z345⟩,⟨(R u121 Z1287 121),Z6042,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z2029,Z7118,Z2029,Z2029⟩,⟨Z3105,(R (R Z7826 u41 41) u105 105),Z3105,Z3105⟩⟩,⟨⟨(R u9 Z619 9),Z5399,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1482,(R Z6284 u75 75),Z1482,Z1482⟩,⟨(R u112 Z2287 112),(R (R (R Z7336 u41 41) u75 75) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3359⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5662,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),Z6512,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),Z7538,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1146 86),Z5847,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1950,(R (R Z6832 u41 41) u105 105),Z1950,Z1950⟩,⟨(R u121 (R u113 Z2930 113) 121),(R (R Z7717 u41 41) u105 105),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨Z383,Z5260,Z383,Z383⟩,⟨Z1347,Z6100,Z1347,Z1347⟩,⟨(R u112 Z2073 112),Z7169,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u121 Z3150 121)⟩,⟨⟨Z659,Z5522,Z659,Z659⟩,⟨Z1510,Z6336,Z1510,Z1510⟩,⟨(R Z2344 u105 105),(R Z7372 u75 75),(R Z2344 u105 105),(R Z2344 u105 105)⟩,Z3434⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5702,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6568,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7577,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3708⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u22 22),Z5020,(R (R (R Z272 u2 2) u5 5) u22 22),(R (R (R Z272 u2 2) u5 5) u22 22)⟩,⟨Z1189,Z5868,Z1189,Z1189⟩,⟨Z1974,(R (R Z6866 u41 41) u105 105),Z1974,Z1974⟩,⟨Z2999,Z7758,Z2999,Z2999⟩⟩,⟨⟨Z472,Z5305,Z472,Z472⟩,⟨Z1383,Z6164,Z1383,Z1383⟩,⟨(R Z2184 u105 105),(R (R Z7231 u41 41) u105 105),(R Z2184 u105 105),(R Z2184 u105 105)⟩,Z3211⟩,⟨⟨Z695,Z5548,Z695,Z695⟩,⟨(R u96 (R u86 Z1560 86) 96),Z6402,(R u96 (R u86 Z1560 86) 96),(R u96 (R u86 Z1560 86) 96)⟩,⟨(R u112 Z2378 112),(R (R Z7427 u41 41) u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3496⟩,⟨⟨Z999,Z5738,Z999,Z999⟩,⟨(R (R Z1812 u97 97) u115 115),Z6620,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u53 (R u49 Z2693 49) 53),Z7635,(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1037,Z5776,Z1037,Z1037⟩,⟨Z1857,Z6700,Z1857,Z1857⟩,⟨(R u53 Z2802 53),(R (R Z7672 u41 41) u105 105),(R u53 Z2802 53),(R u53 Z2802 53)⟩⟩,⟨⟨Z329,Z5143,Z329,Z329⟩,⟨(R u96 Z1236 96),(R (R Z6004 u41 41) u105 105),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,(R (R Z7021 u41 41) u105 105),Z2016,Z2016⟩,⟨Z3066,(R (R Z7802 u41 41) u105 105),Z3066,Z3066⟩⟩,⟨⟨Z567,Z5371,Z567,Z567⟩,⟨(R u96 Z1444 96),(R Z6244 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z7313 u41 41) u75 75) u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z748,Z5597,Z748,Z748⟩,⟨(R u32 Z1628 32),(R (R Z6468 u41 41) u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2435 112),Z7507,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3615⟩⟩,⟨⟨⟨Z175,Z4767,Z175,Z175⟩,⟨(R u86 Z1130 86),Z5826,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6799 u41 41) u105 105),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2865,Z7701,Z2865,Z2865⟩⟩,⟨⟨Z349,Z5189,Z349,Z349⟩,⟨Z1316,Z6052,Z1316,Z1316⟩,⟨(R u48 Z2044 48),Z7127,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z3113 53),(R (R Z7831 u41 41) u105 105),(R u53 Z3113 53),(R u53 Z3113 53)⟩⟩,⟨⟨(R u9 Z625 9),Z5410,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1486,Z6300,Z1486,Z1486⟩,⟨Z2311,(R Z7345 u75 75),Z2311,Z2311⟩,Z3378⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5679,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),Z6528,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2480 112),Z7545,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4902,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1161,Z5854,Z1161,Z1161⟩,⟨Z1955,(R (R Z6841 u41 41) u105 105),Z1955,Z1955⟩,⟨Z2946,Z7726,Z2946,Z2946⟩⟩,⟨⟨Z403,Z5266,Z403,Z403⟩,⟨Z1352,Z6120,Z1352,Z1352⟩,⟨Z2154,(R (R (R Z7181 u41 41) u75 75) u105 105),Z2154,Z2154⟩,Z3165⟩,⟨⟨(R Z667 u73 73),Z5528,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1515,Z6352,Z1515,Z1515⟩,⟨(R u48 Z2349 48),(R (R (R Z7379 u41 41) u75 75) u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3451⟩,⟨⟨Z967,Z5712,Z967,Z967⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6580,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2673,Z7584,Z2673,Z2673⟩,Z3733⟩⟩,⟨⟨⟨Z282,Z5046,Z282,Z282⟩,⟨Z1193,Z5872,Z1193,Z1193⟩,⟨Z1989,Z6874,Z1989,Z1989⟩,⟨Z3018,Z7775,Z3018,Z3018⟩⟩,⟨⟨Z498,Z5312,Z498,Z498⟩,⟨Z1404,Z6174,Z1404,Z1404⟩,⟨Z2208,(R (R Z7241 u41 41) u105 105),Z2208,Z2208⟩,Z3235⟩,⟨⟨Z706,Z5560,Z706,Z706⟩,⟨(R u32 Z1576 32),Z6416,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),(R (R Z7446 u41 41) u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3503⟩,⟨⟨Z1016,Z5743,Z1016,Z1016⟩,⟨Z1818,(R (R Z6636 u41 41) u105 105),Z1818,Z1818⟩,⟨(R u53 (R u49 Z2700 49) 53),Z7639,(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3877,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R (R (R Z1063 u5 5) u17 17) u22 22),Z5785,(R (R (R Z1063 u5 5) u17 17) u22 22),(R (R (R Z1063 u5 5) u17 17) u22 22)⟩,⟨Z1864,Z6723,Z1864,Z1864⟩,⟨Z2823,Z7683,Z2823,Z2823⟩⟩,⟨⟨Z333,Z5147,Z333,Z333⟩,⟨(R u96 Z1244 96),Z6016,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2020,(R Z7067 u75 75),Z2020,Z2020⟩,⟨Z3077,Z7814,Z3077,Z3077⟩⟩,⟨⟨Z605,Z5377,Z605,Z605⟩,⟨(R u96 Z1451 96),(R Z6262 u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z7325 u41 41) u75 75) u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3333⟩,⟨⟨Z770,Z5624,Z770,Z770⟩,⟨(R u32 Z1633 32),Z6492,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2457 48),Z7514,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3619⟩⟩,⟨⟨⟨Z185,Z4818,Z185,Z185⟩,⟨(R u86 Z1137 86),Z5830,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1924,(R (R Z6811 u41 41) u105 105),Z1924,Z1924⟩,⟨Z2873,Z7708,Z2873,Z2873⟩⟩,⟨⟨Z354,Z5225,Z354,Z354⟩,⟨Z1328,Z6072,Z1328,Z1328⟩,⟨(R u48 Z2050 48),(R (R Z7145 u41 41) u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u53 Z3120 53)⟩,⟨⟨Z634,Z5415,Z634,Z634⟩,⟨Z1498,Z6308,Z1498,Z1498⟩,⟨Z2329,(R Z7354 u75 75),Z2329,Z2329⟩,Z3392⟩,⟨⟨(R (R (R Z905 u17 17) u22 22) u50 50),Z5686,(R (R (R Z905 u17 17) u22 22) u50 50),(R (R (R Z905 u17 17) u22 22) u50 50)⟩,⟨(R u96 Z1655 96),Z6540,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),(R (R Z7549 u41 41) u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4920,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1175,Z5859,Z1175,Z1175⟩,⟨Z1959,(R (R Z6856 u41 41) u105 105),Z1959,Z1959⟩,⟨Z2965,(R (R Z7741 u41 41) u105 105),Z2965,Z2965⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5284,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1356,Z6132,Z1356,Z1356⟩,⟨(R Z2159 u41 41),(R (R Z7195 u41 41) u105 105),(R Z2159 u41 41),(R Z2159 u41 41)⟩,Z3180⟩,⟨⟨Z676,Z5534,Z676,Z676⟩,⟨(R u32 Z1523 32),Z6370,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),(R Z7391 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3456⟩,⟨⟨(R Z983 u81 81),Z5724,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1770,Z6596,Z1770,Z1770⟩,⟨(R (R Z2677 u114 114) u115 115),Z7608,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3759⟩⟩,⟨⟨⟨(R u86 Z289 86),Z5062,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1197,Z5951,Z1197,Z1197⟩,⟨Z1993,(R (R (R Z6925 u41 41) u75 75) u105 105),Z1993,Z1993⟩,⟨(R u121 Z3026 121),(R (R Z7779 u41 41) u105 105),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5337,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1410 u75 75),Z6192,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2223,(R (R Z7272 u41 41) u105 105),Z2223,Z2223⟩,Z3254⟩,⟨⟨Z723,Z5570,Z723,Z723⟩,⟨(R u32 Z1582 32),Z6428,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),(R (R Z7469 u41 41) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3512⟩,⟨⟨Z1021,Z5748,Z1021,Z1021⟩,⟨Z1834,(R (R Z6652 u41 41) u105 105),Z1834,Z1834⟩,⟨Z2774,Z7654,Z2774,Z2774⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨Z160,Z3881,Z160,Z160⟩,⟨(R (R Z1094 u81 81) u117 117),Z5801,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1868,Z6763,Z1868,Z1868⟩,⟨(R (R Z2836 u115 115) u117 117),Z7689,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z341,Z5167,Z341,Z341⟩,⟨Z1255,Z6026,Z1255,Z1255⟩,⟨Z2025,(R (R Z7111 u41 41) u105 105),Z2025,Z2025⟩,⟨Z3098,(R (R Z7822 u41 41) u105 105),Z3098,Z3098⟩⟩,⟨⟨(R Z614 u75 75),Z5389,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1458 96),(R Z6270 u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),(R Z7332 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3341⟩,⟨⟨Z774,Z5651,Z774,Z774⟩,⟨(R u96 Z1643 96),Z6503,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),(R (R Z7524 u41 41) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3635⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4854,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u86 Z1142 86),Z5836,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1937,Z6820,Z1937,Z1937⟩,⟨Z2892,(R (R Z7713 u41 41) u105 105),Z2892,Z2892⟩⟩,⟨⟨Z377,Z5246,Z377,Z377⟩,⟨Z1335,Z6084,Z1335,Z1335⟩,⟨(R u112 Z2065 112),(R (R Z7154 u41 41) u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3134⟩,⟨⟨Z648,Z5518,Z648,Z648⟩,⟨Z1504,(R (R Z6322 u41 41) u105 105),Z1504,Z1504⟩,⟨Z2337,(R (R (R Z7363 u41 41) u75 75) u105 105),Z2337,Z2337⟩,Z3397⟩,⟨⟨(R u86 Z920 86),Z5695,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1712,Z6552,Z1712,Z1712⟩,⟨Z2645,Z7560,Z2645,Z2645⟩,Z3672⟩⟩,⟨⟨⟨Z262,Z4969,Z262,Z262⟩,⟨Z1185,Z5864,Z1185,Z1185⟩,⟨Z1967,Z6862,Z1967,Z1967⟩,⟨Z2984,(R (R Z7749 u41 41) u105 105),Z2984,Z2984⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5298,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1374,(R (R Z6144 u41 41) u105 105),Z1374,Z1374⟩,⟨Z2179,Z7222,Z2179,Z2179⟩,Z3192⟩,⟨⟨Z690,Z5541,Z690,Z690⟩,⟨(R u96 (R u86 Z1547 86) 96),Z6380,(R u96 (R u86 Z1547 86) 96),(R u96 (R u86 Z1547 86) 96)⟩,⟨(R u48 Z2364 48),Z7412,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3467⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5730,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1796,Z6608,Z1796,Z1796⟩,⟨(R u53 (R u49 Z2686 49) 53),Z7623,(R u53 (R u49 Z2686 49) 53),(R u53 (R u49 Z2686 49) 53)⟩,Z3763⟩⟩,⟨⟨⟨Z308,Z5083,Z308,Z308⟩,⟨(R u32 Z1209 32),Z5972,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1997,Z6984,Z1997,Z1997⟩,⟨Z3035,Z7787,Z3035,Z3035⟩⟩,⟨⟨(R u9 Z513 9),Z5357,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u32 Z1419 32),Z6216,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z7294 u75 75),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3264⟩,⟨⟨Z737,Z5576,Z737,Z737⟩,⟨(R u96 Z1602 96),Z6444,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),Z7490,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3536⟩,⟨⟨Z1025,Z5752,Z1025,Z1025⟩,⟨Z1845,Z6668,Z1845,Z1845⟩,⟨(R (R Z2781 u114 114) u117 117),Z7662,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3864,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1031,Z5770,Z1031,Z1031⟩,⟨Z1852,Z6688,Z1852,Z1852⟩,⟨Z2796,(R (R Z7669 u41 41) u105 105),Z2796,Z2796⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5114,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 (R u86 Z1229 86) 96),Z5996,(R u96 (R u86 Z1229 86) 96),(R u96 (R u86 Z1229 86) 96)⟩,⟨Z2009,(R (R Z7016 u41 41) u105 105),Z2009,Z2009⟩,⟨(R Z3050 u115 115),(R (R Z7799 u41 41) u105 105),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u9 Z528 9),Z5368,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1431 32),(R Z6234 u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2249 48),(R Z7309 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z742,Z5584,Z742,Z742⟩,⟨(R u96 Z1607 96),Z6462,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),Z7503,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3591⟩⟩,⟨⟨⟨Z172,Z4750,Z172,Z172⟩,⟨(R u86 Z1127 86),Z5823,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1899,Z6792,Z1899,Z1899⟩,⟨Z2861,Z7697,Z2861,Z2861⟩⟩,⟨⟨Z346,Z5184,Z346,Z346⟩,⟨(R u121 Z1293 121),Z6044,(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨(R u48 Z2035 48),Z7120,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u53 Z3107 53),(R (R Z7828 u41 41) u105 105),(R u53 Z3107 53),(R u53 Z3107 53)⟩⟩,⟨⟨Z621,Z5402,Z621,Z621⟩,⟨Z1483,(R Z6288 u75 75),Z1483,Z1483⟩,⟨Z2295,(R Z7337 u75 75),Z2295,Z2295⟩,Z3372⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5668,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),Z6516,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),(R (R Z7539 u41 41) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4882,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1147 86),Z5849,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1951,Z6834,Z1951,Z1951⟩,⟨(R u121 (R u113 Z2934 113) 121),Z7718,(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨Z385,Z5263,Z385,Z385⟩,⟨Z1348,Z6104,Z1348,Z1348⟩,⟨(R u112 Z2074 112),(R Z7175 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3155 u117 117)⟩,⟨⟨Z660,Z5524,Z660,Z660⟩,⟨Z1512,Z6340,Z1512,Z1512⟩,⟨Z2345,(R Z7376 u75 75),Z2345,Z2345⟩,Z3436⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5704,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6570,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7580,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3710⟩⟩,⟨⟨⟨(R u86 Z276 86),Z5028,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1190,Z5869,Z1190,Z1190⟩,⟨Z1976,(R (R Z6867 u41 41) u105 105),Z1976,Z1976⟩,⟨Z3005,Z7762,Z3005,Z3005⟩⟩,⟨⟨Z475,Z5306,Z475,Z475⟩,⟨Z1388,Z6168,Z1388,Z1388⟩,⟨(R Z2185 u105 105),Z7234,(R Z2185 u105 105),(R Z2185 u105 105)⟩,Z3222⟩,⟨⟨Z697,Z5550,Z697,Z697⟩,⟨(R u32 Z1573 32),Z6404,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),Z7434,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3498⟩,⟨⟨Z1005,Z5740,Z1005,Z1005⟩,⟨(R (R Z1814 u97 97) u115 115),Z6624,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u53 (R u49 Z2694 49) 53),(R (R Z7636 u41 41) u105 105),(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1040,Z5781,Z1040,Z1040⟩,⟨Z1858,Z6708,Z1858,Z1858⟩,⟨Z2807,Z7676,Z2807,Z2807⟩⟩,⟨⟨Z330,Z5144,Z330,Z330⟩,⟨(R u96 (R u86 Z1238 86) 96),Z6008,(R u96 (R u86 Z1238 86) 96),(R u96 (R u86 Z1238 86) 96)⟩,⟨Z2017,Z7041,Z2017,Z2017⟩,⟨Z3067,Z7808,Z3067,Z3067⟩⟩,⟨⟨Z588,Z5372,Z588,Z588⟩,⟨(R u96 Z1445 96),(R Z6248 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),(R Z7319 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3320⟩,⟨⟨Z749,Z5603,Z749,Z749⟩,⟨(R u32 Z1629 32),Z6472,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2436 112),Z7508,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3616⟩⟩,⟨⟨⟨Z176,Z4773,Z176,Z176⟩,⟨(R u86 Z1131 86),Z5827,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6802,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2866,Z7704,Z2866,Z2866⟩⟩,⟨⟨Z350,Z5191,Z350,Z350⟩,⟨Z1317,Z6056,Z1317,Z1317⟩,⟨(R u48 Z2045 48),(R (R Z7130 u41 41) u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u53 Z3114 53),(R (R Z7832 u41 41) u105 105),(R u53 Z3114 53),(R u53 Z3114 53)⟩⟩,⟨⟨Z628,Z5411,Z628,Z628⟩,⟨Z1487,Z6302,Z1487,Z1487⟩,⟨Z2315,(R (R (R Z7346 u41 41) u75 75) u105 105),Z2315,Z2315⟩,Z3384⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5681,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),Z6530,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),(R (R Z7546 u41 41) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4903,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1164,Z5855,Z1164,Z1164⟩,⟨Z1956,Z6847,Z1956,Z1956⟩,⟨Z2958,Z7729,Z2958,Z2958⟩⟩,⟨⟨Z404,Z5267,Z404,Z404⟩,⟨Z1353,Z6124,Z1353,Z1353⟩,⟨Z2155,(R Z7182 u75 75),Z2155,Z2155⟩,Z3166⟩,⟨⟨(R Z669 u73 73),Z5529,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1516,Z6356,Z1516,Z1516⟩,⟨(R u48 Z2351 48),(R (R (R Z7380 u41 41) u75 75) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3452⟩,⟨⟨Z968,Z5715,Z968,Z968⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6584,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2674,(R (R Z7590 u41 41) u105 105),Z2674,Z2674⟩,Z3741⟩⟩,⟨⟨⟨(R u86 Z283 86),Z5053,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1194,Z5930,Z1194,Z1194⟩,⟨Z1990,Z6877,Z1990,Z1990⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7776 u41 41) u105 105),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z501,Z5330,Z501,Z501⟩,⟨(R Z1407 u75 75),Z6180,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2209,(R (R Z7250 u41 41) u105 105),Z2209,Z2209⟩,Z3251⟩,⟨⟨Z714,Z5567,Z714,Z714⟩,⟨(R u32 Z1578 32),Z6418,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R (R Z7454 u41 41) u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3505⟩,⟨⟨Z1017,Z5744,Z1017,Z1017⟩,⟨Z1821,(R (R Z6640 u41 41) u105 105),Z1821,Z1821⟩,⟨Z2734,Z7642,Z2734,Z2734⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨(R u86 Z1070 86),Z5787,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1865,Z6730,Z1865,Z1865⟩,⟨Z2833,Z7684,Z2833,Z2833⟩⟩,⟨⟨Z334,Z5156,Z334,Z334⟩,⟨(R u96 Z1245 96),Z6020,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2022,(R (R Z7100 u41 41) u105 105),Z2022,Z2022⟩,⟨Z3078,Z7817,Z3078,Z3078⟩⟩,⟨⟨Z606,Z5378,Z606,Z606⟩,⟨(R u96 Z1452 96),(R Z6264 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),(R Z7327 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3335⟩,⟨⟨(R Z771 u75 75),Z5631,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1634 32),Z6496,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2458 48),(R (R Z7515 u41 41) u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3620⟩⟩,⟨⟨⟨Z186,Z4827,Z186,Z186⟩,⟨(R u86 Z1138 86),Z5831,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1930,Z6813,Z1930,Z1930⟩,⟨Z2888,Z7709,Z2888,Z2888⟩⟩,⟨⟨Z366,Z5227,Z366,Z366⟩,⟨Z1329,(R (R Z6074 u41 41) u105 105),Z1329,Z1329⟩,⟨(R u112 Z2058 112),Z7147,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3121⟩,⟨⟨(R u9 Z637 9),Z5416,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1500,Z6316,Z1500,Z1500⟩,⟨Z2330,(R (R (R Z7355 u41 41) u75 75) u105 105),Z2330,Z2330⟩,Z3393⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50),Z5689,(R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50),(R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50)⟩,⟨(R u96 Z1656 96),(R (R Z6542 u41 41) u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),(R (R Z7550 u41 41) u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4926,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1177,Z5860,Z1177,Z1177⟩,⟨Z1960,Z6857,Z1960,Z1960⟩,⟨(R u121 Z2976 121),Z7743,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5287,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1359,Z6136,Z1359,Z1359⟩,⟨Z2162,Z7216,Z2162,Z2162⟩,Z3181⟩,⟨⟨Z678,Z5537,Z678,Z678⟩,⟨(R u32 Z1531 32),Z6372,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2361 48),(R Z7394 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3458⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5726,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6600,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7613 u41 41) u105 105),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3760⟩⟩,⟨⟨⟨(R u86 Z293 86),Z5068,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1198,Z5956,Z1198,Z1198⟩,⟨Z1994,(R (R Z6964 u41 41) u105 105),Z1994,Z1994⟩,⟨(R u121 Z3029 121),(R (R Z7780 u41 41) u105 105),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5339,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R Z1411 u75 75),(R (R Z6206 u41 41) u105 105),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2236 u105 105),(R (R Z7273 u41 41) u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3260⟩,⟨⟨Z724,Z5571,Z724,Z724⟩,⟨(R u96 Z1599 96),Z6432,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R (R Z7470 u41 41) u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3514⟩,⟨⟨Z1022,Z5749,Z1022,Z1022⟩,⟨Z1839,Z6656,Z1839,Z1839⟩,⟨(R u86 Z2775 86),Z7656,(R u86 Z2775 86),(R u86 Z2775 86)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨Z161,Z3882,Z161,Z161⟩,⟨(R u86 Z1122 86),Z5810,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1869,(R Z6771 u75 75),Z1869,Z1869⟩,⟨(R Z2838 u115 115),(R (R Z7690 u41 41) u105 105),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z342,Z5171,Z342,Z342⟩,⟨(R u9 Z1266 9),Z6032,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2026,Z7113,Z2026,Z2026⟩,⟨Z3101,(R (R Z7823 u41 41) u105 105),Z3101,Z3101⟩⟩,⟨⟨(R Z616 u75 75),Z5393,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1466,(R Z6272 u75 75),Z1466,Z1466⟩,⟨(R u112 Z2281 112),(R Z7333 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3351⟩,⟨⟨(R Z775 u75 75),Z5652,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1644 96),Z6504,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),Z7531,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3639⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4862,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u86 Z1143 86),Z5837,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1943,(R (R Z6822 u41 41) u105 105),Z1943,Z1943⟩,⟨(R u121 (R u113 Z2921 113) 121),(R (R Z7714 u41 41) u105 105),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨Z378,Z5252,Z378,Z378⟩,⟨Z1336,Z6088,Z1336,Z1336⟩,⟨(R u112 Z2067 112),(R (R Z7156 u41 41) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 Z3138 121)⟩,⟨⟨Z652,Z5519,Z652,Z652⟩,⟨Z1506,(R (R Z6324 u41 41) u105 105),Z1506,Z1506⟩,⟨Z2341,(R Z7369 u75 75),Z2341,Z2341⟩,Z3399⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5697,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1723,Z6556,Z1723,Z1723⟩,⟨Z2646,Z7563,Z2646,Z2646⟩,Z3677⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u22 22),Z4971,(R (R (R Z268 u2 2) u5 5) u22 22),(R (R (R Z268 u2 2) u5 5) u22 22)⟩,⟨Z1186,Z5865,Z1186,Z1186⟩,⟨Z1969,(R (R Z6863 u41 41) u105 105),Z1969,Z1969⟩,⟨Z2985,(R (R Z7750 u41 41) u105 105),Z2985,Z2985⟩⟩,⟨⟨Z459,Z5302,Z459,Z459⟩,⟨Z1375,Z6148,Z1375,Z1375⟩,⟨Z2180,Z7228,Z2180,Z2180⟩,Z3207⟩,⟨⟨Z692,Z5543,Z692,Z692⟩,⟨(R u96 (R u86 Z1556 86) 96),Z6392,(R u96 (R u86 Z1556 86) 96),(R u96 (R u86 Z1556 86) 96)⟩,⟨(R u112 Z2375 112),(R (R Z7416 u41 41) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3488⟩,⟨⟨Z989,Z5731,Z989,Z989⟩,⟨Z1798,Z6612,Z1798,Z1798⟩,⟨(R u53 (R u49 Z2687 49) 53),Z7626,(R u53 (R u49 Z2687 49) 53),(R u53 (R u49 Z2687 49) 53)⟩,Z3764⟩⟩,⟨⟨⟨Z309,Z5087,Z309,Z309⟩,⟨(R u32 Z1210 32),Z5980,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2001,(R (R Z6985 u41 41) u105 105),Z2001,Z2001⟩,⟨(R u121 Z3037 121),Z7790,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u9 Z516 9),Z5359,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u32 Z1420 32),Z6220,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2240 u75 75),(R Z7295 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z738,Z5577,Z738,Z738⟩,⟨(R u96 Z1603 96),Z6448,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),(R (R Z7494 u41 41) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3564⟩,⟨⟨Z1027,Z5760,Z1027,Z1027⟩,⟨Z1846,Z6672,Z1846,Z1846⟩,⟨Z2787,Z7663,Z2787,Z2787⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1035,Z5773,Z1035,Z1035⟩,⟨Z1854,Z6692,Z1854,Z1854⟩,⟨Z2797,(R (R Z7670 u41 41) u105 105),Z2797,Z2797⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5137,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z5998,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,(R (R Z7017 u41 41) u105 105),Z2014,Z2014⟩,⟨Z3052,(R (R Z7800 u41 41) u105 105),Z3052,Z3052⟩⟩,⟨⟨Z531,Z5369,Z531,Z531⟩,⟨(R u32 Z1432 32),(R Z6236 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),(R Z7311 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z743,Z5585,Z743,Z743⟩,⟨Z1624,Z6464,Z1624,Z1624⟩,⟨(R u112 Z2432 112),Z7504,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3595⟩⟩,⟨⟨⟨Z173,Z4757,Z173,Z173⟩,⟨(R u86 Z1128 86),Z5824,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1901,Z6795,Z1901,Z1901⟩,⟨Z2862,(R (R Z7698 u41 41) u105 105),Z2862,Z2862⟩⟩,⟨⟨Z347,Z5185,Z347,Z347⟩,⟨(R (R Z1301 u73 73) u81 81),Z6046,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2038 48),(R (R Z7121 u41 41) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3108,(R (R Z7829 u41 41) u105 105),Z3108,Z3108⟩⟩,⟨⟨Z622,Z5404,Z622,Z622⟩,⟨Z1484,(R Z6292 u75 75),Z1484,Z1484⟩,⟨Z2305,(R Z7339 u75 75),Z2305,Z2305⟩,Z3373⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5669,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),Z6520,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2478 112),Z7541,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4888,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,Z5851,Z1148,Z1148⟩,⟨Z1953,Z6835,Z1953,Z1953⟩,⟨(R u121 (R u113 Z2937 113) 121),Z7722,(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨Z400,Z5264,Z400,Z400⟩,⟨Z1349,(R Z6108 u75 75),Z1349,Z1349⟩,⟨(R u112 Z2076 112),(R Z7176 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3163⟩,⟨⟨(R Z665 u73 73),Z5525,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1513,Z6344,Z1513,Z1513⟩,⟨(R Z2346 u105 105),(R (R (R Z7377 u41 41) u75 75) u105 105),(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3437⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5706,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1749,Z6572,Z1749,Z1749⟩,⟨Z2671,(R (R Z7581 u41 41) u105 105),Z2671,Z2671⟩,Z3716⟩⟩,⟨⟨⟨Z277,Z5035,Z277,Z277⟩,⟨Z1191,Z5870,Z1191,Z1191⟩,⟨Z1977,(R (R Z6868 u41 41) u105 105),Z1977,Z1977⟩,⟨Z3006,(R (R Z7769 u41 41) u105 105),Z3006,Z3006⟩⟩,⟨⟨Z478,Z5309,Z478,Z478⟩,⟨Z1395,(R Z6170 u75 75),Z1395,Z1395⟩,⟨Z2188,Z7237,Z2188,Z2188⟩,Z3228⟩,⟨⟨Z702,Z5558,Z702,Z702⟩,⟨(R u32 Z1574 32),Z6408,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2386 112),(R (R Z7437 u41 41) u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3500⟩,⟨⟨Z1014,Z5741,Z1014,Z1014⟩,⟨(R (R Z1815 u97 97) u115 115),Z6628,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u53 (R u49 Z2698 49) 53),Z7637,(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1041,Z5782,Z1041,Z1041⟩,⟨Z1859,Z6710,Z1859,Z1859⟩,⟨Z2821,Z7678,Z2821,Z2821⟩⟩,⟨⟨Z331,Z5145,Z331,Z331⟩,⟨(R u96 (R u86 Z1241 86) 96),Z6012,(R u96 (R u86 Z1241 86) 96),(R u96 (R u86 Z1241 86) 96)⟩,⟨Z2018,(R Z7056 u75 75),Z2018,Z2018⟩,⟨Z3074,Z7810,Z3074,Z3074⟩⟩,⟨⟨Z590,Z5374,Z590,Z590⟩,⟨(R u96 Z1446 96),(R Z6252 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),(R Z7321 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3328⟩,⟨⟨Z765,Z5614,Z765,Z765⟩,⟨(R u32 Z1631 32),Z6480,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2437 112),Z7511,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3617⟩⟩,⟨⟨⟨Z177,Z4779,Z177,Z177⟩,⟨(R u86 Z1133 86),Z5828,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6805,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2867,(R (R Z7705 u41 41) u105 105),Z2867,Z2867⟩⟩,⟨⟨Z351,Z5192,Z351,Z351⟩,⟨Z1325,Z6060,Z1325,Z1325⟩,⟨(R u48 Z2047 48),(R (R Z7138 u41 41) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3115,Z7845,Z3115,Z3115⟩⟩,⟨⟨(R u9 Z630 9),Z5413,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1490,Z6304,Z1490,Z1490⟩,⟨(R Z2317 u41 41),(R Z7349 u75 75),(R Z2317 u41 41),(R Z2317 u41 41)⟩,Z3385⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5683,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),Z6532,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),(R (R Z7547 u41 41) u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4910,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,Z5856,Z1167,Z1167⟩,⟨Z1957,(R (R Z6849 u41 41) u105 105),Z1957,Z1957⟩,⟨Z2959,Z7731,Z2959,Z2959⟩⟩,⟨⟨Z405,Z5272,Z405,Z405⟩,⟨Z1354,Z6128,Z1354,Z1354⟩,⟨Z2156,(R Z7184 u75 75),Z2156,Z2156⟩,Z3175⟩,⟨⟨(R Z670 u73 73),Z5530,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1520 32),Z6360,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2352 48),(R (R (R Z7381 u41 41) u75 75) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3454⟩,⟨⟨Z970,Z5716,Z970,Z970⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6588,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7605 u41 41) u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3756⟩⟩,⟨⟨⟨(R u86 Z287 86),Z5055,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1195,Z5934,Z1195,Z1195⟩,⟨Z1991,Z6880,Z1991,Z1991⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7777 u41 41) u105 105),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z504,Z5334,Z504,Z504⟩,⟨Z1408,Z6182,Z1408,Z1408⟩,⟨(R Z2212 u41 41),Z7264,(R Z2212 u41 41),(R Z2212 u41 41)⟩,Z3252⟩,⟨⟨Z720,Z5568,Z720,Z720⟩,⟨(R u32 Z1580 32),Z6420,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R (R Z7461 u41 41) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3506⟩,⟨⟨Z1018,Z5745,Z1018,Z1018⟩,⟨Z1822,(R (R Z6644 u41 41) u105 105),Z1822,Z1822⟩,⟨(R u53 Z2736 53),(R (R Z7645 u41 41) u105 105),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨Z158,Z3879,Z158,Z158⟩,⟨(R u86 Z1071 86),Z5788,(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1866,(R (R Z6741 u41 41) u105 105),Z1866,Z1866⟩,⟨(R (R Z2834 u115 115) u117 117),Z7687,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z335,Z5160,Z335,Z335⟩,⟨(R u96 Z1247 96),Z6022,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2023,Z7107,Z2023,Z2023⟩,⟨Z3087,(R (R Z7818 u41 41) u105 105),Z3087,Z3087⟩⟩,⟨⟨Z607,Z5380,Z607,Z607⟩,⟨(R u96 Z1456 96),(R (R (R Z6266 u41 41) u75 75) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),(R Z7328 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3337⟩,⟨⟨(R Z772 u75 75),Z5637,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1636 32),Z6500,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2461 48),Z7517,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3632⟩⟩,⟨⟨⟨Z187,Z4837,Z187,Z187⟩,⟨(R u86 Z1139 86),Z5832,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1931,Z6814,Z1931,Z1931⟩,⟨Z2890,Z7711,Z2890,Z2890⟩⟩,⟨⟨Z374,Z5230,Z374,Z374⟩,⟨Z1330,(R (R Z6076 u41 41) u105 105),Z1330,Z1330⟩,⟨(R u112 Z2061 112),(R (R Z7152 u41 41) u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u53 Z3125 53)⟩,⟨⟨Z646,Z5417,Z646,Z646⟩,⟨Z1501,Z6318,Z1501,Z1501⟩,⟨Z2335,(R Z7361 u75 75),Z2335,Z2335⟩,Z3394⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5692,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),(R (R Z6544 u41 41) u105 105),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),(R (R Z7551 u41 41) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3661⟩⟩,⟨⟨⟨Z244,Z4932,Z244,Z244⟩,⟨Z1178,Z5861,Z1178,Z1178⟩,⟨Z1962,Z6858,Z1962,Z1962⟩,⟨(R u121 Z2978 121),Z7747,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5293,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1360,Z6138,Z1360,Z1360⟩,⟨Z2176,Z7219,Z2176,Z2176⟩,Z3182⟩,⟨⟨Z680,Z5538,Z680,Z680⟩,⟨(R u32 Z1532 32),(R (R Z6374 u41 41) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2362 48),Z7400,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3460⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5727,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6604 u41 41) u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2680 u114 114),(R (R Z7614 u41 41) u105 105),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3761⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5071,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1199,Z5960,Z1199,Z1199⟩,⟨Z1995,(R (R Z6975 u41 41) u105 105),Z1995,Z1995⟩,⟨Z3031,(R (R Z7781 u41 41) u105 105),Z3031,Z3031⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5349,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R Z1412 u75 75),(R (R Z6208 u41 41) u105 105),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R Z7274 u41 41) u105 105),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3261⟩,⟨⟨Z735,Z5573,Z735,Z735⟩,⟨(R u96 Z1600 96),Z6436,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),(R (R Z7472 u41 41) u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3515⟩,⟨⟨Z1023,Z5750,Z1023,Z1023⟩,⟨Z1843,Z6660,Z1843,Z1843⟩,⟨(R u86 Z2776 86),Z7659,(R u86 Z2776 86),(R u86 Z2776 86)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3884,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u86 Z1124 86),Z5813,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1870,(R (R (R Z6772 u41 41) u75 75) u105 105),Z1870,Z1870⟩,⟨(R (R Z2839 u115 115) u117 117),Z7691,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z343,Z5178,Z343,Z343⟩,⟨Z1281,Z6036,Z1281,Z1281⟩,⟨Z2027,Z7114,Z2027,Z2027⟩,⟨Z3103,(R (R Z7824 u41 41) u105 105),Z3103,Z3103⟩⟩,⟨⟨Z617,Z5394,Z617,Z617⟩,⟨Z1476,(R Z6276 u75 75),Z1476,Z1476⟩,⟨(R u112 Z2285 112),(R Z7334 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3352⟩,⟨⟨Z777,Z5658,Z777,Z777⟩,⟨(R u96 Z1645 96),(R (R Z6506 u41 41) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2474 112),(R (R Z7532 u41 41) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3641⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4863,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u86 Z1144 86),Z5842,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1946,Z6825,Z1946,Z1946⟩,⟨(R u121 (R u113 Z2924 113) 121),(R (R Z7715 u41 41) u105 105),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨Z379,Z5253,Z379,Z379⟩,⟨Z1341,Z6092,Z1341,Z1341⟩,⟨(R u112 Z2070 112),(R (R Z7157 u41 41) u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u121 Z3143 121)⟩,⟨⟨Z653,Z5520,Z653,Z653⟩,⟨Z1507,Z6328,Z1507,Z1507⟩,⟨(R Z2342 u105 105),(R (R (R Z7370 u41 41) u75 75) u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3432⟩,⟨⟨Z936,Z5700,Z936,Z936⟩,⟨(R (R Z1734 u2 2) u33 33),Z6560,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2647,(R (R Z7571 u41 41) u105 105),Z2647,Z2647⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5001,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1187,Z5866,Z1187,Z1187⟩,⟨Z1971,(R (R Z6864 u41 41) u105 105),Z1971,Z1971⟩,⟨Z2988,(R (R Z7752 u41 41) u105 105),Z2988,Z2988⟩⟩,⟨⟨(R u9 Z460 9),Z5303,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1376,Z6156,Z1376,Z1376⟩,⟨Z2182,Z7229,Z2182,Z2182⟩,Z3208⟩,⟨⟨Z693,Z5544,Z693,Z693⟩,⟨(R u96 Z1557 96),Z6396,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),Z7418,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3489⟩,⟨⟨Z992,Z5733,Z992,Z992⟩,⟨Z1800,Z6614,Z1800,Z1800⟩,⟨(R u53 (R u49 Z2688 49) 53),Z7629,(R u53 (R u49 Z2688 49) 53),(R u53 (R u49 Z2688 49) 53)⟩,Z3794⟩⟩,⟨⟨⟨Z310,Z5103,Z310,Z310⟩,⟨(R u32 Z1218 32),Z5984,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,Z6991,Z2004,Z2004⟩,⟨(R u121 Z3038 121),Z7793,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z518,Z5360,Z518,Z518⟩,⟨(R u32 Z1425 32),Z6224,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R (R Z7300 u41 41) u75 75) u105 105),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z739,Z5580,Z739,Z739⟩,⟨(R u96 Z1604 96),Z6452,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),Z7497,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3566⟩,⟨⟨Z1028,Z5764,Z1028,Z1028⟩,⟨Z1847,Z6678,Z1847,Z1847⟩,⟨(R u53 Z2789 53),Z7666,(R u53 Z2789 53),(R u53 Z2789 53)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1036,Z5775,Z1036,Z1036⟩,⟨Z1856,Z6696,Z1856,Z1856⟩,⟨(R u53 Z2801 53),(R (R Z7671 u41 41) u105 105),(R u53 Z2801 53),(R u53 Z2801 53)⟩⟩,⟨⟨Z328,Z5140,Z328,Z328⟩,⟨(R u96 Z1235 96),Z6000,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2015,(R (R Z7018 u41 41) u105 105),Z2015,Z2015⟩,⟨Z3054,(R (R Z7801 u41 41) u105 105),Z3054,Z3054⟩⟩,⟨⟨Z565,Z5370,Z565,Z565⟩,⟨(R u96 Z1440 96),(R Z6238 u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),(R Z7312 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z747,Z5586,Z747,Z747⟩,⟨(R u32 Z1627 32),(R (R Z6466 u41 41) u105 105),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2433 112),(R (R Z7505 u41 41) u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3613⟩⟩,⟨⟨⟨Z174,Z4763,Z174,Z174⟩,⟨(R u86 Z1129 86),Z5825,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1906,Z6798,Z1906,Z1906⟩,⟨Z2864,Z7699,Z2864,Z2864⟩⟩,⟨⟨Z348,Z5186,Z348,Z348⟩,⟨Z1307,Z6048,Z1307,Z1307⟩,⟨(R u48 Z2039 48),Z7124,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3109,(R (R Z7830 u41 41) u105 105),Z3109,Z3109⟩⟩,⟨⟨(R u9 Z624 9),Z5405,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1485,Z6294,Z1485,Z1485⟩,⟨Z2310,(R Z7342 u75 75),Z2310,Z2310⟩,Z3375⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5671,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1650 96),Z6524,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),Z7542,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4900,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1160,Z5852,Z1160,Z1160⟩,⟨Z1954,Z6838,Z1954,Z1954⟩,⟨(R u121 (R Z2942 u105 105) 121),Z7723,(R u121 (R Z2942 u105 105) 121),(R u121 (R Z2942 u105 105) 121)⟩⟩,⟨⟨Z401,Z5265,Z401,Z401⟩,⟨Z1350,Z6112,Z1350,Z1350⟩,⟨Z2136,(R Z7180 u75 75),Z2136,Z2136⟩,Z3164⟩,⟨⟨(R Z666 u73 73),Z5526,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1514,Z6348,Z1514,Z1514⟩,⟨(R Z2347 u105 105),(R (R (R Z7378 u41 41) u75 75) u105 105),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3439⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5707,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6576 u41 41) u105 105),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2672,Z7583,Z2672,Z2672⟩,Z3719⟩⟩,⟨⟨⟨(R u86 Z281 86),Z5041,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1192,Z5871,Z1192,Z1192⟩,⟨Z1988,Z6873,Z1988,Z1988⟩,⟨Z3009,Z7771,Z3009,Z3009⟩⟩,⟨⟨Z497,Z5311,Z497,Z497⟩,⟨Z1397,(R Z6172 u75 75),Z1397,Z1397⟩,⟨Z2189,Z7240,Z2189,Z2189⟩,Z3234⟩,⟨⟨Z703,Z5559,Z703,Z703⟩,⟨(R u32 Z1575 32),Z6412,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),Z7440,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3501⟩,⟨⟨Z1015,Z5742,Z1015,Z1015⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z6632 u41 41) u105 105),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u53 (R u49 Z2699 49) 53),Z7638,(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,Z5784,Z1042,Z1042⟩,⟨Z1860,Z6712,Z1860,Z1860⟩,⟨Z2822,Z7681,Z2822,Z2822⟩⟩,⟨⟨Z332,Z5146,Z332,Z332⟩,⟨(R u96 (R u86 Z1242 86) 96),Z6014,(R u96 (R u86 Z1242 86) 96),(R u96 (R u86 Z1242 86) 96)⟩,⟨Z2019,(R (R (R Z7061 u41 41) u75 75) u105 105),Z2019,Z2019⟩,⟨Z3075,Z7811,Z3075,Z3075⟩⟩,⟨⟨Z591,Z5376,Z591,Z591⟩,⟨(R u96 Z1450 96),(R Z6260 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),(R Z7324 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3331⟩,⟨⟨Z766,Z5616,Z766,Z766⟩,⟨(R u32 Z1632 32),Z6490,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2456 48),Z7512,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3618⟩⟩,⟨⟨⟨Z184,Z4798,Z184,Z184⟩,⟨(R u86 Z1134 86),Z5829,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6810,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2872,Z7706,Z2872,Z2872⟩⟩,⟨⟨Z353,Z5203,Z353,Z353⟩,⟨Z1327,Z6068,Z1327,Z1327⟩,⟨(R u48 Z2048 48),Z7144,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u53 Z3119 53),Z7848,(R u53 Z3119 53),(R u53 Z3119 53)⟩⟩,⟨⟨(R u9 Z631 9),Z5414,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1497,Z6306,Z1497,Z1497⟩,⟨Z2319,(R Z7352 u75 75),Z2319,Z2319⟩,Z3388⟩,⟨⟨Z883,Z5684,Z883,Z883⟩,⟨(R u96 Z1654 96),Z6536,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),(R (R Z7548 u41 41) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4916,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1173,Z5857,Z1173,Z1173⟩,⟨Z1958,Z6855,Z1958,Z1958⟩,⟨Z2962,Z7740,Z2962,Z2962⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5280,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1355,Z6130,Z1355,Z1355⟩,⟨(R Z2158 u41 41),(R Z7187 u75 75),(R Z2158 u41 41),(R Z2158 u41 41)⟩,Z3179⟩,⟨⟨Z671,Z5531,Z671,Z671⟩,⟨(R u32 Z1522 32),Z6368,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z7382 u41 41) u75 75) u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3455⟩,⟨⟨Z979,Z5720,Z979,Z979⟩,⟨Z1765,Z6592,Z1765,Z1765⟩,⟨(R (R Z2676 u114 114) u115 115),Z7607,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3758⟩⟩,⟨⟨⟨Z288,Z5056,Z288,Z288⟩,⟨Z1196,Z5942,Z1196,Z1196⟩,⟨Z1992,(R Z6920 u75 75),Z1992,Z1992⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7778 u41 41) u105 105),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5336,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R Z1409 u75 75),Z6184,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2214,Z7271,Z2214,Z2214⟩,Z3253⟩,⟨⟨Z721,Z5569,Z721,Z721⟩,⟨(R u32 Z1581 32),(R (R Z6424 u41 41) u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R (R Z7468 u41 41) u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3510⟩,⟨⟨Z1019,Z5746,Z1019,Z1019⟩,⟨Z1828,(R (R Z6648 u41 41) u105 105),Z1828,Z1828⟩,⟨Z2748,(R (R Z7653 u41 41) u105 105),Z2748,Z2748⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨Z159,Z3880,Z159,Z159⟩,⟨(R u86 Z1076 86),Z5795,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1867,(R (R Z6757 u41 41) u105 105),Z1867,Z1867⟩,⟨(R (R Z2835 u115 115) u117 117),Z7688,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z340,Z5164,Z340,Z340⟩,⟨Z1254,Z6024,Z1254,Z1254⟩,⟨Z2024,Z7110,Z2024,Z2024⟩,⟨Z3093,(R (R Z7820 u41 41) u105 105),Z3093,Z3093⟩⟩,⟨⟨(R Z612 u75 75),Z5381,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1457 96),(R (R (R Z6268 u41 41) u75 75) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),(R Z7331 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3339⟩,⟨⟨(R Z773 u75 75),Z5649,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1642 32),Z6501,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),Z7521,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3633⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4848,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u86 Z1140 86),Z5834,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1934,Z6817,Z1934,Z1934⟩,⟨Z2891,(R (R Z7712 u41 41) u105 105),Z2891,Z2891⟩⟩,⟨⟨Z375,Z5242,Z375,Z375⟩,⟨Z1333,Z6080,Z1333,Z1333⟩,⟨(R u112 Z2064 112),(R (R Z7153 u41 41) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u121 Z3132 121)⟩,⟨⟨Z647,Z5514,Z647,Z647⟩,⟨Z1503,Z6320,Z1503,Z1503⟩,⟨Z2336,(R Z7362 u75 75),Z2336,Z2336⟩,Z3395⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50),Z5694,(R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50),(R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50)⟩,⟨(R u96 Z1658 96),Z6548,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2628,Z7557,Z2628,Z2628⟩,Z3663⟩⟩,⟨⟨⟨Z247,Z4951,Z247,Z247⟩,⟨Z1181,Z5862,Z1181,Z1181⟩,⟨Z1963,Z6859,Z1963,Z1963⟩,⟨(R u121 Z2982 121),(R (R Z7748 u41 41) u105 105),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z5297,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1371,Z6140,Z1371,Z1371⟩,⟨Z2177,(R (R Z7220 u41 41) u105 105),Z2177,Z2177⟩,Z3184⟩,⟨⟨Z689,Z5539,Z689,Z689⟩,⟨(R u32 Z1535 32),(R (R Z6376 u41 41) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2363 48),(R (R Z7404 u41 41) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3465⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5728,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6606,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u53 (R u49 Z2682 49) 53),(R (R Z7617 u41 41) u105 105),(R u53 (R u49 Z2682 49) 53),(R u53 (R u49 Z2682 49) 53)⟩,Z3762⟩⟩,⟨⟨⟨Z300,Z5072,Z300,Z300⟩,⟨Z1200,Z5964,Z1200,Z1200⟩,⟨Z1996,Z6982,Z1996,Z1996⟩,⟨Z3032,Z7786,Z3032,Z3032⟩⟩,⟨⟨(R Z511 u66 66),Z5353,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1414 32),Z6212,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z7277 u41 41) u105 105),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3262⟩,⟨⟨Z736,Z5574,Z736,Z736⟩,⟨(R u96 Z1601 96),Z6440,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),(R (R Z7473 u41 41) u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3521⟩,⟨⟨Z1024,Z5751,Z1024,Z1024⟩,⟨Z1844,Z6664,Z1844,Z1844⟩,⟨(R u86 Z2780 86),(R (R Z7660 u41 41) u105 105),(R u86 Z2780 86),(R u86 Z2780 86)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3885,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u86 Z1125 86),Z5815,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1871,(R Z6775 u75 75),Z1871,Z1871⟩,⟨Z2840,Z7693,Z2840,Z2840⟩⟩,⟨⟨Z344,Z5182,Z344,Z344⟩,⟨(R u121 Z1284 121),(R Z6040 u75 75),(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨Z2028,Z7117,Z2028,Z2028⟩,⟨Z3104,(R (R Z7825 u41 41) u105 105),Z3104,Z3104⟩⟩,⟨⟨Z618,Z5396,Z618,Z618⟩,⟨Z1479,(R Z6280 u75 75),Z1479,Z1479⟩,⟨(R u112 Z2286 112),(R Z7335 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3357⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5661,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),(R (R Z6508 u41 41) u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),Z7533,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3642⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4867,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u86 Z1145 86),Z5846,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1948,Z6828,Z1948,Z1948⟩,⟨(R u121 (R u113 Z2928 113) 121),(R (R Z7716 u41 41) u105 105),(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩⟩,⟨⟨Z380,Z5257,Z380,Z380⟩,⟨Z1343,Z6098,Z1343,Z1343⟩,⟨(R u112 Z2071 112),Z7166,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 Z3144 121)⟩,⟨⟨Z654,Z5521,Z654,Z654⟩,⟨Z1509,Z6332,Z1509,Z1509⟩,⟨(R Z2343 u105 105),(R Z7371 u75 75),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3433⟩,⟨⟨Z941,Z5701,Z941,Z941⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6564,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2648,Z7574,Z2648,Z2648⟩,Z3684⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u22 22),Z5007,(R (R (R Z270 u2 2) u5 5) u22 22),(R (R (R Z270 u2 2) u5 5) u22 22)⟩,⟨Z1188,Z5867,Z1188,Z1188⟩,⟨Z1972,(R (R Z6865 u41 41) u105 105),Z1972,Z1972⟩,⟨(R Z2998 u114 114),(R (R Z7753 u41 41) u105 105),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z471,Z5304,Z471,Z471⟩,⟨Z1380,Z6160,Z1380,Z1380⟩,⟨(R Z2183 u105 105),Z7230,(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3210⟩,⟨⟨Z694,Z5547,Z694,Z694⟩,⟨(R u96 (R u86 Z1559 86) 96),Z6400,(R u96 (R u86 Z1559 86) 96),(R u96 (R u86 Z1559 86) 96)⟩,⟨(R u112 Z2377 112),Z7423,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3495⟩,⟨⟨Z993,Z5737,Z993,Z993⟩,⟨Z1809,Z6616,Z1809,Z1809⟩,⟨(R u53 (R u49 Z2692 49) 53),Z7633,(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩,Z3799⟩⟩,⟨⟨⟨Z320,Z5104,Z320,Z320⟩,⟨(R u32 Z1219 32),Z5988,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2006,(R (R Z6994 u41 41) u105 105),Z2006,Z2006⟩,⟨(R u121 Z3041 121),(R (R Z7797 u41 41) u105 105),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z519,Z5362,Z519,Z519⟩,⟨(R u32 Z1426 32),Z6228,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),(R Z7307 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z740,Z5581,Z740,Z740⟩,⟨(R u96 Z1605 96),Z6456,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),Z7500,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3572⟩,⟨⟨Z1029,Z5765,Z1029,Z1029⟩,⟨Z1848,Z6680,Z1848,Z1848⟩,⟨(R u53 Z2790 53),(R (R Z7667 u41 41) u105 105),(R u53 Z2790 53),(R u53 Z2790 53)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31710 ok31710)
