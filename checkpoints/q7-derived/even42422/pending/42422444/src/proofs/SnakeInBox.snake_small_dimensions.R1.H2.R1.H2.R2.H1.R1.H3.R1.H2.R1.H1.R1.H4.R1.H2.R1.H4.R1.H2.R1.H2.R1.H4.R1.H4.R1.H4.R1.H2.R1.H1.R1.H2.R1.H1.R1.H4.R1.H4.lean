import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s31912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 5829873772398985314328) (lf 1126008766681661510) (lf 57349)) (node (lf 12416622757) (lf 1125988426656464904) (lf 12416622757) (lf 12416622757)) (node (lf 52232641470487) (lf 7305712368694143107080) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144050661371822294) (lf 7748434234160559046678) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 96767761850504) (lf 9298140883638609985564) (lf 96767761850504) (lf 96767761850504)) (node (lf 4094124085) (lf 1125988427595989014) (lf 4094124085) (lf 4094124085)) (node (lf 8389369947) (lf 90162369609740) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 1098976173398310938) (lf 1056895) (lf 1056895))) (node (node (lf 34636696870935) (lf 9371765740242601426990) (lf 34636696870935) (lf 34636696870935)) (node (lf 11953868503918762827780) (lf 1157540566109143108) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1876165) (lf 1108015258624950284) (lf 1876165) (lf 1876165)) (node (lf 3309863) (lf 9076689887159191650340) (lf 3309863) (lf 3309863))) (node (node (lf 1532077) (lf 9150539935839179931724) (lf 1532077) (lf 1532077)) (node (lf 1062970472298815684) (lf 891787497707765768) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129856700463) (lf 107759522054158) (lf 62129856700463) (lf 62129856700463)) (node (lf 3244397) (lf 9224471006431507546150) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764917767) (lf 6198817663272125448220) (lf 1062964968028782666) (lf 4764917767)) (node (lf 135802102669491) (lf 115459526115340) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068439) (lf 8707754990291166740488) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827377979451) (lf 9002902903167637831702) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 30238650343447) (lf 9371765731446508404766) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 141303619682330) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 1107975676205760524) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 1107994367903711258) (lf 3326211) (lf 3326211))) (node (node (lf 270361) (lf 9371864822732938641460) (lf 270361) (lf 270361)) (node (lf 5839118407) (lf 108862456578118) (lf 5839118407) (lf 5839118407)) (node (lf 16711983305) (lf 1062931982679457806) (lf 16711983305) (lf 16711983305)) (node (lf 3350935) (lf 1107975676206366756) (lf 3350935) (lf 3350935))) (node (node (lf 61026049777679) (lf 9371909873022863589454) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 1062924286097997832) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 137447141359630) (lf 16443662515) (lf 16443662515)) (node (lf 3408249) (lf 945853783786209330) (lf 3408249) (lf 3408249)))) (node (node (node (lf 110512261243017) (lf 6862945485923151052828) (lf 9224435001823744327762) (lf 110512261243017)) (node (lf 9076653868811560468630) (lf 141298250317838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 9003074032256896827400) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034554964132026) (lf 1098960780236013590) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 117658348617879) (lf 8043708244528061857822) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819226783) (lf 1157560355171254308) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 1062947375842476044) (lf 14966972575) (lf 14966972575)) (node (lf 3375377) (lf 135247849963546) (lf 3375377) (lf 3375377))) (node (node (lf 125355869667493) (lf 9371864823832450269238) (lf 125355869667493) (lf 125355869667493)) (node (lf 13490512069) (lf 141303619682378) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 882795691481792526) (lf 1941613) (lf 1941613)) (node (lf 3457353) (lf 7748515307749944885286) (lf 3457353) (lf 3457353))) (node (node (lf 11879686313) (lf 9298276037806919712880) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 738665108095582216) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 747680004065935382) (lf 139104664576213) (lf 139104664576213)) (node (lf 3473789) (lf 891820483325509700) (lf 3473789) (lf 3473789)))) (node (node (node (lf 25840603766799) (lf 7896044218846057807900) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622825) (lf 135250735710222) (lf 16711622825) (lf 16711622825)) (node (lf 52232909840411) (lf 115454223958028) (lf 52232909840411) (lf 52232909840411)) (node (lf 139104664527037) (lf 801731996492808218) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 50029859676187) (lf 8855220876281263800364) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105535) (lf 1157562554328760358) (lf 2105535) (lf 2105535)) (node (lf 1810649) (lf 1098987168514752524) (lf 1810649) (lf 1810649)) (node (lf 3244315) (lf 7748434241857140441124) (lf 3244315) (lf 3244315))) (node (node (lf 10920724719606218129416) (lf 9371864826031473524794) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 181425459003467) (lf 1157560360003092588) (lf 181425459003467) (lf 181425459003467)) (node (lf 139104396091565) (lf 1098969576328445966) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342675) (lf 1098969576328740902) (lf 3342675) (lf 3342675))) (node (node (lf 133053390684339) (lf 88519813054472) (lf 133053390684339) (lf 133053390684339)) (node (lf 12544200349672429731908) (lf 8707601867903835865096) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2023543) (lf 8707601875600417259542) (lf 2023543) (lf 2023543)) (node (lf 8043492064049366286352) (lf 9076743947946906239044) (lf 8043492064049366286352) (lf 8043492064049366286352))))) (node (node (node (node (lf 4630585349) (lf 7526983234382605828120) (lf 9076743949046417866822) (lf 4630585349)) (node (lf 16443220149) (lf 141297310679052) (lf 16443220149) (lf 16443220149)) (node (lf 65426780905495) (lf 801715507845021704) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050111280234678) (lf 7305793441184017317910) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 936845490254913672) (lf 6862945487022662680606) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 4094074909) (lf 97867339808794) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 4966268940) (lf 8389369933) (lf 8389369933)) (node (lf 2105599) (lf 107757106135066) (lf 2105599) (lf 2105599))) (node (node (lf 52231030431771) (lf 9371864819434403758126) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111747322053) (lf 141300398407748) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 137447141654540) (lf 15906676901) (lf 15906676901)) (node (lf 3522857) (lf 90167336058916) (lf 3522857) (lf 3522857))) (node (node (lf 1925295) (lf 9298140910026889052236) (lf 1925295) (lf 1925295)) (node (lf 43435743043599) (lf 74774172762120) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 108856617779214) (lf 1974385) (lf 1974385)) (node (lf 3375473) (lf 7748515314347014651954) (lf 3375473) (lf 3375473)))) (node (node (node (lf 22541129293831) (lf 6715326497336932417564) (lf 1126015363751493706) (lf 22541129293831)) (node (lf 105015642841239) (lf 141303082745868) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 9224263824355973709832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1702428837122097210) (lf 82470754664470) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 30238650327047) (lf 7822257243650597011486) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228341791) (lf 1157522971775352868) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 891803990382395404) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 7382581274) (lf 3482023) (lf 3482023))) (node (node (lf 1319065) (lf 9298113875234985246772) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 1157559257941311558) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712081577) (lf 1125982378402168846) (lf 16712081577) (lf 16712081577)) (node (lf 3473729) (lf 9224480012531250675748) (lf 3473729) (lf 3473729))) (node (node (lf 3288719405) (lf 9371927887421373104206) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 1125974681820708872) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 1108000964973576206) (lf 16846315731) (lf 16846315731)) (node (lf 3506553) (lf 1107983372787466290) (lf 3506553) (lf 3506553)))) (node (node (node (lf 109962438312073) (lf 9297933718055750565916) (lf 9224471030620763357266) (lf 109962438312073)) (node (lf 8120639541) (lf 107762944606222) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 1107960283043577864) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084845) (lf 9224480004834669281302) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1253401) (lf 8043744273325080887326) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 891803990382395425) (lf 516153) (lf 516153)) (node (lf 761945) (lf 891820483057057804) (lf 761945) (lf 761945)) (node (lf 3490065) (lf 1126035154961088538) (lf 3490065) (lf 3490065))) (node (node (lf 2751782919) (lf 9371900852629469298742) (lf 2751782919) (lf 2751782919)) (node (lf 14564270279) (lf 137449758998602) (lf 14564270279) (lf 14564270279)) (node (lf 68726792233005) (lf 1062939679260966926) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195211) (lf 9076680881059448520742) (lf 3195211) (lf 3195211))) (node (node (lf 16174686377) (lf 10805583884) (lf 16174686377) (lf 16174686377)) (node (lf 185823505580115) (lf 74771756957704) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028053) (lf 82468338352150) (lf 139104933028053) (lf 139104933028053)) (node (lf 3383707) (lf 9002902928456405270596) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9961593105863934074886) (lf 9297996768450533867548) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34638576115739) (lf 747686058896179222) (lf 34638576115739) (lf 34638576115739)) (node (lf 67626072694811) (lf 135247849177100) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872510601273245884) (lf 945847186716147738) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1270064574955225115) (lf 8043618180232095678508) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1515697) (lf 97867340005426) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 129749620441100) (lf 1777873) (lf 1777873)) (node (lf 3375389) (lf 9224173767756588924964) (lf 3375389) (lf 3375389))) (node (node (lf 11879653543) (lf 8043735281518988918842) (lf 11879653543) (lf 11879653543)) (node (lf 51132458688581) (lf 141303753916526) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127393965) (lf 891810587452260366) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359063) (lf 945847188595556390) (lf 3359063) (lf 3359063))) (node (node (lf 64325255864371) (lf 1157532865501102088) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564368595) (lf 9224110701968642834440) (lf 14564368595) (lf 14564368595)) (node (lf 66528440148023) (lf 7231871356900223533078) (lf 66528440148023) (lf 66528440148023)) (node (lf 8043618164838932889616) (lf 9224434994127162933316) (lf 8043618164838932889616) (lf 8043618164838932889616))))) (node (node (node (node (lf 1006706695) (lf 9371765728147973521432) (lf 9076861042636729712710) (lf 1006706695)) (node (lf 34638307680295) (lf 91270269943820) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415303) (lf 882780298721918984) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259286072) (lf 882787997719232534) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14295670941) (lf 8043555122140730982430) (lf 14295670941) (lf 14295670941)) (node (lf 8389107741) (lf 10805133338) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 135247849275404) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 1098986069003108378) (lf 3162371) (lf 3162371))) (node (node (lf 104464343359638) (lf 9298239972726016966702) (lf 104464343359638) (lf 104464343359638)) (node (lf 116561924391109) (lf 1157562556342026308) (lf 116561924391109) (lf 116561924391109)) (node (lf 974959) (lf 82465117093902) (lf 974959) (lf 974959)) (node (lf 3277107) (lf 8707809048879858073636) (lf 3277107) (lf 3277107))) (node (node (lf 59926403915789) (lf 9372026965513663807564) (lf 59926403915789) (lf 59926403915789)) (node (lf 61029271330831) (lf 675614712372772872) (lf 61029271330831) (lf 61029271330831)) (node (lf 13577380161132188794928) (lf 1098987168514752526) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3482023) (lf 9224254840246463135794) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926082057) (lf 7600770212876601507868) (lf 134148204118090) (lf 40134926082057)) (node (lf 105015642742935) (lf 135250735710220) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 1098953083654324232) (lf 5973401685) (lf 5973401685)) (node (lf 139105067163867) (lf 8707809041183276679190) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 10256777044239291973655) (lf 9150422816960100646942) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8523341855) (lf 90170758610980) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 91266847391756) (lf 14967070935) (lf 14967070935)) (node (lf 3211529) (lf 115456103563290) (lf 3211529) (lf 3211529))) (node (node (lf 10773132750418941878276) (lf 9372026952319524274228) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14362984647) (lf 1157562556476244038) (lf 14362984647) (lf 14362984647)) (node (lf 136355549839528) (lf 107756703137806) (lf 136355549839528) (lf 136355549839528)) (node (lf 3178821) (lf 7748434242956652068902) (lf 3178821) (lf 3178821))) (node (node (lf 7583703085) (lf 9372026969911710318676) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 7231799291609604079624) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 1108015258624950286) (lf 2007157) (lf 2007157)) (node (lf 3244411) (lf 9076743938051301589042) (lf 3244411) (lf 3244411)))) (node (node (node (lf 42333143965709) (lf 6863008536317934354460) (lf 9076897092324469669996) (lf 42333143965709)) (node (lf 12416639157) (lf 10805133326) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 9224479997138087886856) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658419772) (lf 891802890870751258) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330573028833030774792) (lf 9371927861033094037534) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 466993) (lf 91270270238758) (lf 466993) (lf 466993)) (node (lf 729121) (lf 107759522054156) (lf 729121) (lf 729121)) (node (lf 3277079) (lf 7748380198661611896868) (lf 3277079) (lf 3277079))) (node (node (lf 100067236446375) (lf 9371927874227233570870) (lf 100067236446375) (lf 100067236446375)) (node (lf 119310502109321) (lf 115459526344786) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873101) (lf 1125990074983677966) (lf 132507057873101) (lf 132507057873101)) (node (lf 3342667) (lf 8707755006783841157158) (lf 3342667) (lf 3342667))) (node (node (lf 168228903354419) (lf 141303082745889) (lf 168228903354419) (lf 168228903354419)) (node (lf 119861130461395) (lf 1107960283042889736) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104664461493) (lf 1098960780235325462) (lf 139104664461493) (lf 139104664461493)) (node (lf 5829873768000938803216) (lf 1062957271447322692) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 26939175854093) (lf 8043699236229295472668) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104751533025091610) (lf 1157533965952270358) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1126021967399051474) (lf 747680004065902604) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 115457138711704186634616894) (lf 1107976775717404698) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33537051025421) (lf 9371864818334892130348) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105521) (lf 97867340300338) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 137447141359628) (lf 1712289) (lf 1712289)) (node (lf 3490077) (lf 882795694300626980) (lf 3490077) (lf 3490077))) (node (node (lf 97318121808009) (lf 9371927876426256826426) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551661581) (lf 1126035157578367094) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368015970476) (lf 97863917256718) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3408225) (lf 1062940778907402278) (lf 3408225) (lf 3408225))) (node (node (lf 11363716799950966136868) (lf 1062938031873163272) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704470319301) (lf 747672309900558344) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672243) (lf 8707610882799672016918) (lf 140204444672243) (lf 140204444672243)) (node (lf 7822338300747308433424) (lf 9076897070334237114436) (lf 7822338300747308433424) (lf 7822338300747308433424))))) (node (node (node (node (lf 1543626759) (lf 7896134288639582126104) (lf 1126008766681956422) (lf 1543626759)) (node (lf 65424633159703) (lf 141300398063628) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 9076680864566774104072) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114393) (lf 891795194558070806) (lf 16712114393) (lf 16712114393))) (node (node (lf 14228553884) (lf 8043591150937750011934) (lf 14228553884) (lf 14228553884)) (node (lf 16980091067) (lf 141303082745882) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 90164919828492) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 945864778902454298) (lf 3260675) (lf 3260675))) (node (node (lf 999903581619609750) (lf 7600896326860307644468) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1630279) (lf 141300532330566) (lf 1630279) (lf 1630279)) (node (lf 974887) (lf 882787994900283406) (lf 974887) (lf 974887)) (node (lf 3424565) (lf 1062939679395774500) (lf 3424565) (lf 3424565))) (node (node (lf 15906218149) (lf 8855392031758801862734) (lf 15906218149) (lf 15906218149)) (node (lf 14899871951) (lf 882780298318823432) (lf 14899871951) (lf 14899871951)) (node (lf 1153054011597390000) (lf 129749620441102) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3277173) (lf 891810590136778802) (lf 3277173) (lf 3277173)))) (node (node (node (lf 79791760605869319544422404) (lf 8855148809891132719132) (lf 1126034055449444426) (lf 79791760605869319544422404)) (node (lf 9076653869361651925158) (lf 141297310679054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 945830695921139720) (lf 5973385289) (lf 5973385289)) (node (lf 138004481663163) (lf 1062931982814380054) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 118208171548823) (lf 7600977379558972555294) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325179) (lf 1062939682818326564) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 882803388063301644) (lf 14967038159) (lf 14967038159)) (node (lf 3293453) (lf 1099008059235991578) (lf 3293453) (lf 3293453))) (node (node (lf 1315079681447600132) (lf 9371783759039157452854) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12101460473106039095304) (lf 141303082745930) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1117024664285675688) (lf 134148203429902) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3293509) (lf 9076599816266155704358) (lf 3293509) (lf 3293509))) (node (node (lf 11879702701) (lf 9372081014206750490710) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 675614718278418440) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 137447141654542) (lf 68727329169461) (lf 68727329169461)) (node (lf 3375485) (lf 9076861031641613434930) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9887797121270329483268) (lf 7379535384781250838556) (lf 1126035154961088622) (lf 9887797121270329483268)) (node (lf 12416622761) (lf 129753177489422) (lf 12416622761) (lf 12416622761)) (node (lf 51133398278219) (lf 97859890429964) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 90167335747610) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12416393353) (lf 8043618178033072422952) (lf 12416393353) (lf 12416393353)) (node (lf 1564861) (lf 141298385141798) (lf 1564861) (lf 1564861)) (node (lf 1827033) (lf 108856617779212) (lf 1827033) (lf 1827033)) (node (lf 3473689) (lf 9224119724561060380708) (lf 3473689) (lf 3473689))) (node (node (lf 1384489) (lf 8043681238323460374586) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 1126015366369067090) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307900154029) (lf 91264431472654) (lf 130307900154029) (lf 130307900154029)) (node (lf 3195219) (lf 9224263840848648126502) (lf 3195219) (lf 3195219))) (node (node (lf 133602945179827) (lf 141296371073032) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 7231862342004387381256) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 7231862349700968775702) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 9371648630159615164432) (lf 1126007667170033732) (lf 9371648630159615164432) (lf 9371648630159615164432)))) (node (node (node (lf 82209907429036952849072140) (lf 8043735265026314502172) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325107) (lf 141297311399958) (lf 12819325107) (lf 12819325107)) (node (lf 137453719216338) (lf 945838390622994444) (lf 137453719216338) (lf 137453719216338)) (node (lf 9445881521099733975230) (lf 97861501337626) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14832607389) (lf 8855419034664868462636) (lf 14832607389) (lf 14832607389)) (node (lf 46734412161093) (lf 1157533969039278148) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 1108000964973576204) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 7748524313849688014884) (lf 3227941) (lf 3227941))) (node (node (lf 11879653513) (lf 8043708269816829296716) (lf 11879653513) (lf 11879653513)) (node (lf 120960239378628) (lf 738665108095467528) (lf 120960239378628) (lf 120960239378628)) (node (lf 7584211023) (lf 891820483057057806) (lf 7584211023) (lf 7584211023)) (node (lf 3514795) (lf 1098969576329035814) (lf 3514795) (lf 3514795))) (node (node (lf 134702859460787) (lf 1098966828892192776) (lf 134702859460787) (lf 134702859460787)) (node (lf 134705007206597) (lf 9002758780282980319240) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672183) (lf 9224119716864478986262) (lf 140204444672183) (lf 140204444672183)) (node (lf 8043708236831480463376) (lf 1062958370958950470) (lf 8043708236831480463376) (lf 8043708236831480463376)))))) (node (node (node (node (node (lf 17314136068) (lf 6862891440528599253016) (lf 8707809067571555745862) (lf 17314136068)) (node (lf 16443187381) (lf 10804641804) (lf 16443187381) (lf 16443187381)) (node (lf 65426781003847) (lf 801715505429102600) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371822262) (lf 8707664925995200561174) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 114359947894920) (lf 9371927859933582409756) (lf 114359947894920) (lf 114359947894920)) (node (lf 4094124077) (lf 1157562553255018518) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 91262015455244) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 1107983372787269658) (lf 1056893) (lf 1056893))) (node (node (lf 52228882915351) (lf 8043699246124900122670) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459208065542299652) (lf 1062957275004371012) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1876133) (lf 1126029657402867724) (lf 1876133) (lf 1876133)) (node (lf 3424553) (lf 9224263839749136498724) (lf 3424553) (lf 3424553))) (node (node (lf 1925293) (lf 9371900864724097204300) (lf 1925293) (lf 1925293)) (node (lf 1695823) (lf 74771756843016) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 1098986069003108366) (lf 8523735119) (lf 8523735119)) (node (lf 3309933) (lf 9224480013630762303526) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4765048839) (lf 6346391615862070296604) (lf 115456103563338) (lf 4765048839)) (node (lf 101717107859607) (lf 141301337702412) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 891787500392595464) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727731871803) (lf 9076689879462610255894) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47830836387863) (lf 7379535385880762466334) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091053) (lf 135250735710234) (lf 16980091053) (lf 16980091053)) (node (lf 6376087639) (lf 1125990074983677964) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 1126008766681628698) (lf 3350935) (lf 3350935))) (node (node (lf 270353) (lf 8043708256622689763380) (lf 270353) (lf 270353)) (node (lf 5302181895) (lf 141300532625478) (lf 5302181895) (lf 5302181895)) (node (lf 16711983273) (lf 82470754238478) (lf 16711983273) (lf 16711983273)) (node (lf 3375425) (lf 1125990074984284196) (lf 3375425) (lf 3375425))) (node (node (lf 11879702695) (lf 8855419053356566134862) (lf 11879702695) (lf 11879702695)) (node (lf 7583965261) (lf 74774172778504) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 1062964968028782606) (lf 16846348531) (lf 16846348531)) (node (lf 3424633) (lf 1062947375842672690) (lf 3424633) (lf 3424633)))) (node (node (node (lf 92369178460297) (lf 8043537106642709839900) (lf 1098993765584846930) (lf 92369178460297)) (node (lf 3825655833) (lf 91270269943822) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 9076861008551869251592) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 1107967979624972310) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 117659959230615) (lf 9298086841542593069086) (lf 117659959230615) (lf 117659959230615)) (node (lf 17114325167) (lf 1157562554194542628) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 97863917256716) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 137447141654554) (lf 3408145) (lf 3408145))) (node (node (lf 125356406538405) (lf 7896134305132256542774) (lf 125356406538405) (lf 125356406538405)) (node (lf 110514274869385) (lf 135247849668641) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 891802890870751246) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490121) (lf 8707745999584586399782) (lf 3490121) (lf 3490121))) (node (node (lf 11879686289) (lf 9372063014101892137072) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 747672307484540936) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576181) (lf 801723200399687702) (lf 139104664576181) (lf 139104664576181)) (node (lf 3506557) (lf 7748524331441874059332) (lf 3506557) (lf 3506557)))) (node (node (node (lf 43432789811215) (lf 8043618171436002656284) (lf 43432789811215) (lf 43432789811215)) (node (lf 1531963) (lf 137449758998542) (lf 1531963) (lf 1531963)) (node (lf 67626341195803) (lf 129749619949580) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513900345131196) (lf 882796790993436698) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 50031738724379) (lf 9297942734051098345516) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548473) (lf 1157532868319674418) (lf 1548473) (lf 1548473)) (node (lf 1810641) (lf 1107994367903711244) (lf 1810641) (lf 1810641)) (node (lf 3277083) (lf 8707664933691781955620) (lf 3277083) (lf 3277083))) (node (node (lf 92919941079177) (lf 8043708259921224646714) (lf 92919941079177) (lf 92919941079177)) (node (lf 181425459019851) (lf 1126029660020228204) (lf 181425459019851) (lf 181425459019851)) (node (lf 132507057627309) (lf 1107976775717404686) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391829) (lf 1107976775717699622) (lf 3391829) (lf 3391829))) (node (node (lf 133053390700723) (lf 738678858701897736) (lf 133053390700723) (lf 133053390700723)) (node (lf 12544308438262711230546) (lf 738665113061720072) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8523817079) (lf 738672809643114518) (lf 8523817079) (lf 8523817079)) (node (lf 7896026197850478526480) (lf 9224317900536851087428) (lf 7896026197850478526480) (lf 7896026197850478526480))))) (node (node (node (node (lf 2483134469) (lf 7895918115857467949080) (lf 9224317901636362715206) (lf 2483134469)) (node (lf 16443154597) (lf 10804740108) (lf 16443154597) (lf 16443154597)) (node (lf 103367511432038939215052822) (lf 9076599799773481287688) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 882787995303313430) (lf 2039929) (lf 2039929))) (node (node (lf 12147990681) (lf 8043537107742221467678) (lf 12147990681) (lf 12147990681)) (node (lf 8389107765) (lf 107762944606234) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 129749620047884) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 945863679390810138) (lf 2105597) (lf 2105597))) (node (node (lf 52231030431767) (lf 7896134300734210031662) (lf 52231030431767) (lf 52231030431767)) (node (lf 125907840344261) (lf 1157559257807093828) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 1108019656671526924) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 1098968476817113124) (lf 3391789) (lf 3391789))) (node (node (lf 1925307) (lf 9371927886321861476428) (lf 1925307) (lf 1925307)) (node (lf 52232104534031) (lf 1098953083653816328) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129856946257) (lf 945864778902454286) (lf 62129856946257) (lf 62129856946257)) (node (lf 3408241) (lf 8707746006181656166450) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13745036271621) (lf 6862900449926877265948) (lf 129749754937418) (lf 13745036271621)) (node (lf 100617327796375) (lf 10805428236) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 945830694042025992) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1702429936633724986) (lf 1098960780235718678) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 47830836371463) (lf 7896044219945569435678) (lf 47830836371463) (lf 47830836371463)) (node (lf 8523341883) (lf 882795697723179044) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 91264431472652) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 134148203823130) (lf 3514795) (lf 3514795))) (node (node (lf 1319057) (lf 9150566944242804670516) (lf 1319057) (lf 1319057)) (node (lf 117661570236615) (lf 1107994370789785670) (lf 117661570236615) (lf 117661570236615)) (node (lf 16174882985) (lf 90162369609742) (lf 16174882985) (lf 16174882985)) (node (lf 3506497) (lf 7231925408891845099558) (lf 3506497) (lf 3506497))) (node (node (lf 3288719377) (lf 9150666037728258162766) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 6051207670890045292552) (lf 7583965201) (lf 7583965201)) (node (lf 16846315699) (lf 1126015363751493646) (lf 16846315699) (lf 16846315699)) (node (lf 3539321) (lf 1125997771565383730) (lf 3539321) (lf 3539321)))) (node (node (node (lf 900812294652559497) (lf 8043564128240474112028) (lf 9224480037820018114642) (lf 900812294652559497)) (node (lf 3825541145) (lf 141300398063630) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 1125974681821495304) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366109) (lf 747687700647411738) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330428900450345598984) (lf 8855419026968287068190) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516145) (lf 891803996489564198) (lf 516145) (lf 516145)) (node (lf 761937) (lf 107757106135052) (lf 761937) (lf 761937)) (node (lf 3522833) (lf 7231871364596804927524) (lf 3522833) (lf 3522833))) (node (node (lf 3691307015) (lf 8043744286519220420662) (lf 3691307015) (lf 3691307015)) (node (lf 13490512009) (lf 141304022384714) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441600868428) (lf 90167335747598) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3244363) (lf 9224254833649393369126) (lf 3244363) (lf 3244363))) (node (node (lf 16174686353) (lf 10805583898) (lf 16174686353) (lf 16174686353)) (node (lf 185823505596499) (lf 945830694041632776) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028021) (lf 945838390623027222) (lf 139104933028021) (lf 139104933028021)) (node (lf 3506559) (lf 9076689904751377694788) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9961593105864873598982) (lf 9371783744745506291740) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 67624193450011) (lf 882794047717539862) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626072629275) (lf 137447140868108) (lf 67626072629275) (lf 67626072629275)) (node (lf 2089087) (lf 1062940778772611098) (lf 2089087) (lf 2089087))) (node (node (lf 1270064576834273307) (lf 7600977387255553949740) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1515681) (lf 141299190153266) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 7382581260) (lf 2105561) (lf 2105561)) (node (lf 3391773) (lf 7305793448880598712356) (lf 3391773) (lf 3391773))) (node (node (lf 101716168335497) (lf 8855419042361449857082) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710789) (lf 141304022384750) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167116) (lf 97861501337614) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3178841) (lf 9002956955159259398182) (lf 3178841) (lf 3178841))) (node (node (lf 33538661834789) (lf 891801246032773128) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510330785989) (lf 6567788562548890320904) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800663) (lf 7305658333195195957270) (lf 8523800663) (lf 8523800663)) (node (lf 9297996761853464100880) (lf 1098986069003452484) (lf 9297996761853464100880) (lf 9297996761853464100880))))) (node (node (node (node (lf 1543577607) (lf 8043618169236979400728) (lf 9224434995226674561094) (lf 1543577607)) (node (lf 30239992635415) (lf 97867339808780) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631495) (lf 7748515291257270468616) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070710125068344) (lf 9002893895968383074326) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 12080873624) (lf 7527055295275178770462) (lf 12080873624) (lf 12080873624)) (node (lf 12685107381) (lf 115459526115354) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 747687700647411724) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 1107993268392067098) (lf 3187075) (lf 3187075))) (node (node (lf 122056529404054) (lf 9372026949020989390894) (lf 122056529404054) (lf 122056529404054)) (node (lf 125358017413317) (lf 108856617779233) (lf 125358017413317) (lf 125358017413317)) (node (lf 909383) (lf 738672804676943886) (lf 909383) (lf 909383)) (node (lf 3309875) (lf 945846089083928612) (lf 3309875) (lf 3309875))) (node (node (lf 11068532865974057410572) (lf 9298276018015710412876) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 122059751022790) (lf 738665108095483912) (lf 122059751022790) (lf 122059751022790)) (node (lf 16175177937) (lf 1107994367903711246) (lf 16175177937) (lf 16175177937)) (node (lf 3506545) (lf 891810587720859698) (lf 3506545) (lf 3506545)))) (node (node (node (lf 79790579942186610048679940) (lf 7822131141761518780444) (lf 135247849963594) (lf 79790579942186610048679940)) (node (lf 135802505322663) (lf 137449758998540) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 1107960283043282952) (lf 5973401673) (lf 5973401673)) (node (lf 140204578791643) (lf 945838392502534166) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 10256777044238889312262) (lf 9297996769550045495326) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819325111) (lf 141298250629156) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 1098969576328445964) (lf 14967070927) (lf 14967070927)) (node (lf 3326217) (lf 1098993765584617498) (lf 3326217) (lf 3326217))) (node (node (lf 1315079681447624741) (lf 9372080995515052818484) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646665) (lf 115459526115402) (lf 1646665) (lf 1646665)) (node (lf 131956697792680) (lf 108856348983310) (lf 131956697792680) (lf 131956697792680)) (node (lf 3195205) (lf 8707664934791293583398) (lf 3195205) (lf 3195205))) (node (node (lf 3288670225) (lf 9372081013107238862932) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 7305586267904576503816) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 1126029657402867726) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277179) (lf 9224317890641246437426) (lf 3277179) (lf 3277179)))) (node (node (node (lf 42334217707533) (lf 7896026204447548293148) (lf 9224480052113669275756) (lf 42334217707533)) (node (lf 12416639145) (lf 17247584270) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 82464848592908) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 90164919828506) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893321) (lf 9372026940224896368670) (lf 10268893321) (lf 10268893321)) (node (lf 1056825) (lf 141298384846886) (lf 1056825) (lf 1056825)) (node (lf 1056849) (lf 1098986069003108364) (lf 1056849) (lf 1056849)) (node (lf 3375385) (lf 8707610890496253411364) (lf 3375385) (lf 3375385))) (node (node (lf 11678318759) (lf 9372026953419035902006) (lf 11678318759) (lf 11678318759)) (node (lf 13490495625) (lf 115457378861138) (lf 13490495625) (lf 13490495625)) (node (lf 132507057873069) (lf 801731996492808206) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457357) (lf 891803993067012134) (lf 3457357) (lf 3457357))) (node (node (lf 168229171789875) (lf 134151224172660) (lf 168229171789875) (lf 168229171789875)) (node (lf 133055269994707) (lf 1125974681820807176) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104664330421) (lf 1107967979624284182) (lf 139104664330421) (lf 139104664330421)) (node (lf 6862891436130552741904) (lf 107759522103364) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 44531361898509) (lf 9298077833243826683932) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107379) (lf 88520752971798) (lf 12685107379) (lf 12685107379)) (node (lf 122060556427474) (lf 882787994900283404) (lf 122060556427474) (lf 122060556427474)) (node (lf 115457138711701987074490430) (lf 1125991174495322138) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 51129237069837) (lf 8043708252224643252268) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105505) (lf 141299190448178) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 1062964968028782604) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408159) (lf 9076680879959936892964) (lf 3408159) (lf 3408159))) (node (node (lf 11879653541) (lf 9372026955618059157562) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 74767730311176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 1098976173398310926) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3440993) (lf 9003074048749571244070) (lf 3440993) (lf 3440993))) (node (node (lf 12416622771) (lf 1157554855733985288) (lf 12416622771) (lf 12416622771)) (node (lf 14295916741) (lf 7748380183268449107976) (lf 14295916741) (lf 14295916741)) (node (lf 136905775538391) (lf 747680008897871894) (lf 136905775538391) (lf 136905775538391)) (node (lf 8043699229632225706000) (lf 9224471022924181962820) (lf 8043699229632225706000) (lf 8043699229632225706000))))) (node (node (node (node (lf 2617368583) (lf 8043744270026546003992) (lf 9076897071433748742214) (lf 2617368583)) (node (lf 93696104730989123407757334) (lf 108862456250380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164759) (lf 9224254817156718952456) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812229816) (lf 7748524306153106620438) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 116560313417880) (lf 6863008537417445982238) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685058221) (lf 10805428250) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 945846087204503564) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 1062958370958917658) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 8043618184630142189620) (lf 1318945) (lf 1318945)) (node (lf 5302198343) (lf 945864784204152902) (lf 5302198343) (lf 5302198343)) (node (lf 581671) (lf 891795194289242126) (lf 581671) (lf 581671)) (node (lf 3506487) (lf 9003074047650059616292) (lf 3506487) (lf 3506487))) (node (node (lf 1062952877965025444) (lf 8043744299713359953998) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 122059751022790) (lf 891787497707782152) (lf 122059751022790) (lf 122059751022790)) (node (lf 16577896691) (lf 7382581262) (lf 16577896691) (lf 16577896691)) (node (lf 3309941) (lf 9002902918560800620594) (lf 3309941) (lf 3309941)))) (node (node (node (lf 92919001391241) (lf 9150296715071022415900) (lf 1126035154961088586) (lf 92919001391241)) (node (lf 9076653869361651925142) (lf 10804740110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 9002956938666584981512) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501134042) (lf 9003074039953478221846) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 118209782161559) (lf 7822338308443889827870) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292335) (lf 1157554857613033508) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 891810587452260364) (lf 17114587351) (lf 17114587351)) (node (lf 3326221) (lf 1108015258624950298) (lf 3326221) (lf 3326221))) (node (node (lf 99517413531813) (lf 7896107283534492270646) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101460473106039078920) (lf 10805428298) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16846266603) (lf 135247849275406) (lf 16846266603) (lf 16846266603)) (node (lf 3342661) (lf 9224173768856100552742) (lf 3342661) (lf 3342661))) (node (node (lf 11879702697) (lf 9298239996915272777818) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 9002686722688942260232) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768852) (lf 1108019656671526926) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3391869) (lf 1107983372787761202) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9887797121271134789636) (lf 7527109337371195686940) (lf 9224480056511715786868) (lf 9887797121271134789636)) (node (lf 12416622745) (lf 141303082745870) (lf 12416622745) (lf 12416622745)) (node (lf 51133398278171) (lf 107756703039500) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245757) (lf 1098968476816801818) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14563877001) (lf 9372026945722454507560) (lf 14563877001) (lf 14563877001)) (node (lf 1564857) (lf 1157559255793827878) (lf 1564857) (lf 1564857)) (node (lf 1827025) (lf 945864778902454284) (lf 1827025) (lf 1827025)) (node (lf 3490073) (lf 7231925407792333471780) (lf 3490073) (lf 3490073))) (node (node (lf 26940786663461) (lf 7822338323837052616762) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486237360290627659) (lf 1157562557281550418) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104396091621) (lf 945847186716147726) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227987) (lf 945847186716442662) (lf 3227987) (lf 3227987))) (node (node (lf 102266796671155) (lf 88519812956168) (lf 102266796671155) (lf 102266796671155)) (node (lf 48933972369477) (lf 7305649318299359805448) (lf 48933972369477) (lf 48933972369477)) (node (lf 9150688575524852891828) (lf 7305649325995941199894) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 6346391609265000529936) (lf 8707809066472044118084) (lf 6346391609265000529936) (lf 6346391609265000529936)))) (node (node (node (lf 82209907429036952849072136) (lf 8043744272225569259548) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001528610995) (lf 1098966829831716886) (lf 138001528610995) (lf 138001528610995)) (node (lf 137453853434066) (lf 1062931982679457804) (lf 137453853434066) (lf 137453853434066)) (node (lf 1153061709118423230) (lf 945853783786012698) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 120958896832669) (lf 9298140892434703007788) (lf 120958896832669) (lf 120958896832669)) (node (lf 42336097181701) (lf 107762944655428) (lf 42336097181701) (lf 42336097181701)) (node (lf 16242262244) (lf 1126015363751493644) (lf 16242262244) (lf 16242262244)) (node (lf 3260709) (lf 8707755005684329529380) (lf 3260709) (lf 3260709))) (node (node (lf 6789194545579406164104) (lf 8855365009061525962828) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129756332400836) (lf 747672307484426248) (lf 129756332400836) (lf 129756332400836)) (node (lf 7584210991) (lf 107757106135054) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 1107976775717994534) (lf 3539297) (lf 3539297))) (node (node (lf 12148170917) (lf 1157559253780561928) (lf 12148170917) (lf 12148170917)) (node (lf 16443416773) (lf 9076545756577952743432) (lf 16443416773) (lf 16443416773)) (node (lf 136905775308983) (lf 7231925400095752077334) (lf 136905775308983) (lf 136905775308983)) (node (lf 9372026932528314974224) (lf 108859033731142) (lf 9372026932528314974224) (lf 9372026932528314974224)))))) (node (node (node (node (node (lf 872488965) (lf 8043483061248158040088) (lf 945864780781600838) (lf 872488965)) (node (lf 12685058213) (lf 17247092748) (lf 12685058213) (lf 12685058213)) (node (lf 47834326425623) (lf 7748434226463977652232) (lf 47834326425623) (lf 47834326425623)) (node (lf 1117028513516011702) (lf 801723204426416150) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 114361021759633) (lf 9372026939125384740892) (lf 114361021759633) (lf 114361021759633)) (node (lf 4094124061) (lf 90170758299674) (lf 4094124061) (lf 4094124061)) (node (lf 8389369941) (lf 107756703137804) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 1125997771565187098) (lf 1056889) (lf 1056889))) (node (node (lf 34636696870927) (lf 8855355985369596788782) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463588810756) (lf 1157554859760517188) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16443613413) (lf 134148204118028) (lf 16443613413) (lf 16443613413)) (node (lf 3457321) (lf 945846087204814884) (lf 3457321) (lf 3457321))) (node (node (lf 1532079) (lf 9150548943038434689100) (lf 1532079) (lf 1532079)) (node (lf 61028331806735) (lf 945830694041518088) (lf 61028331806735) (lf 61028331806735)) (node (lf 8523735087) (lf 1107993268392067086) (lf 8523735087) (lf 8523735087)) (node (lf 3342701) (lf 7305793456577180106802) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1122313) (lf 6420178592157042720796) (lf 1098993765584617546) (lf 1122313)) (node (lf 135802102669479) (lf 129749620105228) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 9002902895471056437256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243499579) (lf 9224263832052555104278) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 47830433718279) (lf 7527109338470707314718) (lf 47830433718279) (lf 47830433718279)) (node (lf 16980091037) (lf 137449758998554) (lf 16980091037) (lf 16980091037)) (node (lf 6376087631) (lf 801731996492808204) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 115454224449562) (lf 3416479) (lf 3416479))) (node (node (lf 1319071) (lf 9298086853637220974644) (lf 1319071) (lf 1319071)) (node (lf 5839052807) (lf 1098987168514752545) (lf 5839052807) (lf 5839052807)) (node (lf 15369576617) (lf 1098960780235292686) (lf 15369576617) (lf 15369576617)) (node (lf 3408193) (lf 9076897052742051069988) (lf 3408193) (lf 3408193))) (node (node (lf 12819226791) (lf 9150566958536455831630) (lf 12819226791) (lf 12819226791)) (node (lf 5436448785) (lf 1098953083653832712) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 115456103563278) (lf 16577880275) (lf 16577880275)) (node (lf 3449251) (lf 97863917453362) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109961364504713) (lf 6862963500321660567580) (lf 1108000964973805650) (lf 109961364504713)) (node (lf 8120639543) (lf 141298384551950) (lf 8120639543) (lf 8120639543)) (node (lf 103972048106303450790821912) (lf 9224434961141814099976) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9372076526007534436538) (lf 1125982378402889750) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 963870386419859607) (lf 9371873817837565493278) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325151) (lf 801732003941990438) (lf 17114325151) (lf 17114325151)) (node (lf 778333) (lf 1107983372787269644) (lf 778333) (lf 778333)) (node (lf 3440913) (lf 1108019656671526938) (lf 3440913) (lf 3440913))) (node (node (lf 125356406571173) (lf 7896161326730020814902) (lf 125356406571173) (lf 125356406571173)) (node (lf 14027399367) (lf 135248588226634) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930605) (lf 90164919828494) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539273) (lf 882796793812254758) (lf 3539273) (lf 3539273))) (node (node (lf 16174686381) (lf 9372081028500401651824) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157846528083) (lf 882780298318921736) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 134706483601589) (lf 882787994900316182) (lf 134706483601589) (lf 134706483601589)) (node (lf 3539325) (lf 8707755023276515573828) (lf 3539325) (lf 3539325)))) (node (node (node (lf 43433863553039) (lf 8855274910680699322396) (lf 43433863553039) (lf 43433863553039)) (node (lf 33539064487963) (lf 88520752578582) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626072694859) (lf 7382089740) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 891803990382395418) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 50031738740763) (lf 9371729710346070769708) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548449) (lf 891810593559330866) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 1126008766681628684) (lf 2105565) (lf 2105565)) (node (lf 3293467) (lf 801730901007810596) (lf 3293467) (lf 3293467))) (node (node (lf 11342766245) (lf 9298086856935755857978) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1157562559026380908) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 1125991174495322126) (lf 139104127590605) (lf 139104127590605)) (node (lf 3424597) (lf 1125991174495617062) (lf 3424597) (lf 3424597))) (node (node (lf 1482805) (lf 1157516372826439688) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230532) (lf 9002749773083725561864) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827109511255) (lf 9076536757075279380502) (lf 69827109511255) (lf 69827109511255)) (node (lf 9371765723749927010320) (lf 1062957271581818948) (lf 9371765723749927010320) (lf 9371765723749927010320))))) (node (node (node (node (lf 4630618117) (lf 8043492068447412797464) (lf 1062958371093446726) (lf 4630618117)) (node (lf 9002857885867424759972) (lf 90170758299660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 9224173752363426136072) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393817) (lf 7748515298953851863062) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14295474329) (lf 6862963501421172195358) (lf 14295474329) (lf 14295474329)) (node (lf 4094009373) (lf 108862456250394) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 7382188044) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 1062957271447273498) (lf 2105593) (lf 2105593))) (node (node (lf 86441664369572614550798350) (lf 8043708253324154880046) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125908377247941) (lf 1157560357318737988) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 1126034055449444364) (lf 16443547813) (lf 16443547813)) (node (lf 3522861) (lf 1107975676206071844) (lf 3522861) (lf 3522861))) (node (node (lf 128655344124076) (lf 9150666036628746534988) (lf 128655344124076) (lf 128655344124076)) (node (lf 61028197556239) (lf 1107960283042775048) (lf 61028197556239) (lf 61028197556239)) (node (lf 111225898279995991998988336) (lf 1062958370958917646) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3441009) (lf 882803390882021426) (lf 3441009) (lf 3441009)))) (node (node (node (lf 22541666230281) (lf 7379409283991684235292) (lf 1099008059235991626) (lf 22541666230281)) (node (lf 135801968418983) (lf 141303619682316) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 1062924286098489352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204713140467) (lf 1107967979624677398) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 47832447049751) (lf 8043618172535514284062) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 1157532867380150308) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 945847186716147724) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 135247849668634) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 9298140896832749518900) (lf 1351717) (lf 1351717)) (node (lf 13826064583) (lf 1157560357452955718) (lf 13826064583) (lf 13826064583)) (node (lf 16711753897) (lf 91262015455246) (lf 16711753897) (lf 16711753897)) (node (lf 3522881) (lf 7305712385186817523750) (lf 3522881) (lf 3522881))) (node (node (lf 3288703017) (lf 9298239990318203011150) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 6124994647185017716744) (lf 14027448525) (lf 14027448525)) (node (lf 16309182643) (lf 129749754937358) (lf 16309182643) (lf 16309182643)) (node (lf 3187075) (lf 8707809056576439468082) (lf 3187075) (lf 3187075)))) (node (node (node (lf 15944059559941) (lf 6862999529118679597084) (lf 1108015258624966764) (lf 15944059559941)) (node (lf 8120639529) (lf 108862456250382) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 9076897037348888281096) (lf 14564384921) (lf 14564384921)) (node (lf 68727329366077) (lf 801730896981164058) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330573028833030774806) (lf 9150566932148176764958) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 499769) (lf 891803994342080550) (lf 499769) (lf 499769)) (node (lf 729169) (lf 945863679390810124) (lf 729169) (lf 729169)) (node (lf 3211543) (lf 7305658340891777351716) (lf 3211543) (lf 3211543))) (node (node (lf 10846928735012546469894) (lf 9150548930943806783542) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14027399365) (lf 1157554860700041298) (lf 14027399365) (lf 14027399365)) (node (lf 1639371844329504812) (lf 1098968476816801806) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3260747) (lf 891803990651093030) (lf 3260747) (lf 3260747))) (node (node (lf 1466419) (lf 10805583946) (lf 1466419) (lf 1466419)) (node (lf 120410953392339) (lf 74774172876808) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 1062931982679490582) (lf 136905641074869) (lf 136905641074869)) (node (lf 3539327) (lf 9224263857341322543172) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1187857) (lf 8043681221830785957916) (lf 1187857) (lf 1187857)) (node (lf 67623924949019) (lf 1157532866440626198) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139091) (lf 82465117093900) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243729007) (lf 91266847391770) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1270064576834289691) (lf 8043699245025388494892) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 2105529) (lf 945853789087875122) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 134148203823116) (lf 1777825) (lf 1777825)) (node (lf 3440925) (lf 882795691884707876) (lf 3440925) (lf 3440925))) (node (node (lf 12416524455) (lf 9150566947541339553850) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 1126034055449444385) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167084) (lf 945853783786012686) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3318163) (lf 9076743931454231822374) (lf 3318163) (lf 3318163))) (node (node (lf 64324987412517) (lf 945844441561317384) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206611) (lf 7231871349203642138632) (lf 134705007206611) (lf 134705007206611)) (node (lf 8523800631) (lf 747680006481952790) (lf 8523800631) (lf 8523800631)) (node (lf 9371783738148436525072) (lf 1107993268392411204) (lf 9371783738148436525072) (lf 9371783738148436525072))))) (node (node (node (node (lf 2617319431) (lf 7822338305145354944536) (lf 1098987168515080262) (lf 2617319431)) (node (lf 65424633258023) (lf 141299189956620) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976631447) (lf 8707745983091911983112) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130805) (lf 9076680872263355498518) (lf 16712130805) (lf 16712130805))) (node (node (lf 14228357272) (lf 6862999530218191224862) (lf 14228357272) (lf 14228357272)) (node (lf 12685107373) (lf 141301337702426) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 882795691481792524) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 1126007667169984538) (lf 3195139) (lf 3195139))) (node (node (lf 999903581619609750) (lf 9372080992216517935150) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 125358554284229) (lf 108862456283206) (lf 125358554284229) (lf 125358554284229)) (node (lf 909351) (lf 747680004065902606) (lf 909351) (lf 909351)) (node (lf 3326259) (lf 9076743930354720194596) (lf 3326259) (lf 3326259))) (node (node (lf 11879686309) (lf 9372062994310682837068) (lf 11879686309) (lf 11879686309)) (node (lf 122059751022790) (lf 747672307484442632) (lf 122059751022790) (lf 122059751022790)) (node (lf 16175177905) (lf 1126008766681628686) (lf 16175177905) (lf 16175177905)) (node (lf 3539313) (lf 7748524321546269409330) (lf 3539313) (lf 3539313)))) (node (node (node (lf 79791760533807327459983364) (lf 7895918118056491204636) (lf 137447141654602) (lf 79791760533807327459983364)) (node (lf 135801968320663) (lf 141304022384652) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 1125974681821200392) (lf 8120901719) (lf 8120901719)) (node (lf 140204578791611) (lf 9076743922658138800150) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 10256777044239291965446) (lf 9371783745845017919518) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819325103) (lf 945846092506480676) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 1107976775717404684) (lf 17114587355) (lf 17114587355)) (node (lf 3178765) (lf 1108000964973576218) (lf 3178765) (lf 3178765))) (node (node (lf 1315075283132653572) (lf 7896044233139708969014) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 40136939708425) (lf 141301337702474) (lf 40136939708425) (lf 40136939708425)) (node (lf 136354744303784) (lf 115454224056334) (lf 136354744303784) (lf 136354744303784)) (node (lf 3227973) (lf 801732000519438374) (lf 3227973) (lf 3227973))) (node (node (lf 7583703081) (lf 9298239994716249522262) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 675614715862499336) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 134148204118030) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309947) (lf 1062947375977168946) (lf 3309947) (lf 3309947)))) (node (node (node (lf 42334217805837) (lf 8043600157037493141532) (lf 1108019656671527022) (lf 42334217805837)) (node (lf 12416639129) (lf 115459526115342) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 90162369511436) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672121417788) (lf 945846087204503578) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416393367) (lf 9372080983420424912926) (lf 12416393367) (lf 12416393367)) (node (lf 1056817) (lf 945847192018108454) (lf 1056817) (lf 1056817)) (node (lf 106390194915959185433296928) (lf 1107993268392067084) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408153) (lf 747687705479266340) (lf 3408153) (lf 3408153))) (node (node (lf 12215189671) (lf 9372062982216054931510) (lf 12215189671) (lf 12215189671)) (node (lf 14027399305) (lf 141301337931858) (lf 14027399305) (lf 14027399305)) (node (lf 139104127639757) (lf 882796790993436686) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490125) (lf 9002902911963730853926) (lf 3490125) (lf 3490125))) (node (node (lf 168229171806259) (lf 137449759055994) (lf 168229171806259) (lf 168229171806259)) (node (lf 133055538430163) (lf 6125057697579801018376) (lf 133055538430163) (lf 133055538430163)) (node (lf 9298276040563618513108) (lf 1125982378402201622) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 7526974222785304559632) (lf 1098986069003157572) (lf 7526974222785304559632) (lf 7526974222785304559632)))) (node (node (node (lf 26939175854089) (lf 9371864809538799108124) (lf 26939175854089) (lf 26939175854089)) (node (lf 138001394393267) (lf 945844442500841494) (lf 138001394393267) (lf 138001394393267)) (node (lf 1126021967399051474) (lf 891795194289242124) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578889951) (lf 882803388063301658) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10478164998020239958042) (lf 8855364991469339918380) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9445588753034933305504) (lf 1107983375673507890) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1925349) (lf 115456103563276) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 9224254832549881741348) (lf 3490079) (lf 3490079))) (node (node (lf 12416524453) (lf 9372026963314640552008) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629957) (lf 675614712372756488) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007367613317292) (lf 1107983372787269646) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3473761) (lf 9076861025044543668262) (lf 3473761) (lf 3473761))) (node (node (lf 134702591025331) (lf 88519813742600) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443416787) (lf 8707610875103090622472) (lf 16443416787) (lf 16443416787)) (node (lf 136905775538359) (lf 9002758787979561713686) (lf 136905775538359) (lf 136905775538359)) (node (lf 9298077826646756917264) (lf 9224480030123436720196) (lf 9298077826646756917264) (lf 9298077826646756917264))))) (node (node (node (node (lf 4764852231) (lf 9372026936926361485336) (lf 9224471024023693590598) (lf 4764852231)) (node (lf 101717107957927) (lf 10805133324) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 891787497976676360) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056315) (lf 8707754997987748134934) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 7527091324072197799966) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 17247879194) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 1062939679260966924) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 108859033698330) (lf 3293443) (lf 3293443))) (node (node (lf 270367) (lf 7600977391653600460852) (lf 270367) (lf 270367)) (node (lf 5839069255) (lf 1157540566243360838) (lf 5839069255) (lf 5839069255)) (node (lf 1612353545167224870) (lf 82468338319374) (lf 1612353545167224870) (lf 1612353545167224870)) (node (lf 3359035) (lf 9076861023945032040484) (lf 3359035) (lf 3359035))) (node (node (lf 1433647) (lf 8855401038958056620110) (lf 1433647) (lf 1433647)) (node (lf 14899863750) (lf 74771756859400) (lf 14899863750) (lf 14899863750)) (node (lf 16846332147) (lf 134148203823118) (lf 16846332147) (lf 16846332147)) (node (lf 3342709) (lf 9076689894855773044786) (lf 3342709) (lf 3342709)))) (node (node (node (lf 110511187435657) (lf 9297870667660967264284) (lf 1062964968163213394) (lf 110511187435657)) (node (lf 9076626847213796245654) (lf 17247191054) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385241) (lf 9076743914961557405704) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501134010) (lf 9076861016248450646038) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 118209782210711) (lf 8043699237328807100446) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 141298250924068) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 97861501337612) (lf 14967038111) (lf 14967038111)) (node (lf 3211535) (lf 1126029657402867738) (lf 3211535) (lf 3211535))) (node (node (lf 125906229502117) (lf 9371846809433940754486) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 17247879242) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941739) (lf 747687700647411726) (lf 1941739) (lf 1941739)) (node (lf 3342663) (lf 7305793449980110340134) (lf 3342663) (lf 3342663))) (node (node (lf 11879702673) (lf 9372026973210245202010) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 9076473698983914684424) (lf 16174948497) (lf 16174948497)) (node (lf 1675405039931916340) (lf 1126034055449444366) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3416479) (lf 1125997771565678642) (lf 3416479) (lf 3416479)))) (node (node (node (lf 17043571204103) (lf 7600896313666168111132) (lf 17043571204103) (lf 17043571204103)) (node (lf 16711622837) (lf 17247879182) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978075) (lf 108856348885004) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067180221) (lf 1107975676205760538) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7969822190145161576584) (lf 9372080988917983051816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564849) (lf 1107976778603741222) (lf 1564849) (lf 1564849)) (node (lf 2105567) (lf 1062958370958917644) (lf 2105567) (lf 2105567)) (node (lf 3522841) (lf 7305712384087305895972) (lf 3522841) (lf 3522841))) (node (node (lf 22542605918217) (lf 8043699252721969889338) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360290627659) (lf 141303082762348) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132507057823917) (lf 1062940778772611086) (lf 132507057823917) (lf 132507057823917)) (node (lf 3277139) (lf 1062940778772906022) (lf 3277139) (lf 3277139))) (node (node (lf 1089973376620331187) (lf 725162012505718792) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 51132995625029) (lf 738665110645800968) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298262528114529304756) (lf 738672807227195414) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 6862900443329807499280) (lf 945863681269973060) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 82209907429036952849055752) (lf 8855419025868775440412) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16845856947) (lf 1157559254720086038) (lf 16845856947) (lf 16845856947)) (node (lf 6241869909) (lf 82470754238476) (lf 6241869909) (lf 6241869909)) (node (lf 1153061708849987774) (lf 1062947375842476058) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1302559) (lf 9372026947921477763116) (lf 1302559) (lf 1302559)) (node (lf 46734412128261) (lf 141300398112836) (lf 46734412128261) (lf 46734412128261)) (node (lf 1941733) (lf 129749754937356) (lf 1941733) (lf 1941733)) (node (lf 3309861) (lf 891802893555384356) (lf 3309861) (lf 3309861))) (node (node (lf 12550791341) (lf 9298086866831360507980) (lf 12550791341) (lf 12550791341)) (node (lf 129757137731789) (lf 801715503818178568) (lf 129757137731789) (lf 129757137731789)) (node (lf 69826572574799) (lf 945863679390810126) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424615) (lf 1125991174495911974) (lf 3424615) (lf 3424615))) (node (node (lf 134702322573477) (lf 1107974028146950152) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 9224119709167897591816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805995245751) (lf 7305712376390724501526) (lf 135805995245751) (lf 135805995245751)) (node (lf 9372062961325334003728) (lf 1098987168514785350) (lf 9372062961325334003728) (lf 9372062961325334003728)))))) (node (node (node (node (node (lf 2483101701) (lf 6862900447727854010392) (lf 9002956972751445442630) (lf 2483101701)) (node (lf 134702859460773) (lf 88520752545804) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003799) (lf 8707664918298619166728) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050661371592886) (lf 9076599807470062682134) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 936845490254913672) (lf 9372080982320913285148) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8389107771) (lf 91270269943834) (lf 8389107771) (lf 8389107771)) (node (lf 6241820701) (lf 108856348983308) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 891820483057057818) (lf 1056881) (lf 1056881))) (node (node (lf 52228882915343) (lf 9298077843139431333934) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463857246212) (lf 107762944950340) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15906676933) (lf 135247849963532) (lf 15906676933) (lf 15906676933)) (node (lf 3506473) (lf 1062939679261278244) (lf 3506473) (lf 3506473))) (node (node (lf 15772115119) (lf 8855419052257054507084) (lf 15772115119) (lf 15772115119)) (node (lf 61028197556295) (lf 1062924286097981448) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 1126007667169984526) (lf 69826438094895) (lf 69826438094895)) (node (lf 3285391) (lf 882803388466102322) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13745036271623) (lf 6641539521041959993372) (lf 1108000964973576266) (lf 13745036271623)) (node (lf 105015642841255) (lf 129753177489420) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 9076689871766028861448) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13946306041455445753914) (lf 1062931982679883798) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 47832447000599) (lf 7600896314765679738910) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 1157516374705487908) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 882796790993436684) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 129749620441114) (lf 3449251) (lf 3449251))) (node (node (lf 1319069) (lf 9371873829932193398836) (lf 1319069) (lf 1319069)) (node (lf 12027664488512367419398) (lf 1098987169387544646) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16712081609) (lf 1107967979624251406) (lf 16712081609) (lf 16712081609)) (node (lf 3440961) (lf 9224471005331995918372) (lf 3440961) (lf 3440961))) (node (node (lf 104465417232550) (lf 9298140911126400680014) (lf 104465417232550) (lf 104465417232550)) (node (lf 7583965257) (lf 1107960283042791432) (lf 7583965257) (lf 7583965257)) (node (lf 16577880243) (lf 1098993765584617486) (lf 16577880243) (lf 16577880243)) (node (lf 3473785) (lf 1098976173398507570) (lf 3473785) (lf 3473785)))) (node (node (node (lf 109962438246537) (lf 8043555121041219354652) (lf 1126015363751723090) (lf 109962438246537)) (node (lf 3825639449) (lf 97867339808782) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 1098953083654619144) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 9224470997635414523926) (lf 2072701) (lf 2072701))) (node (node (lf 117659959279767) (lf 8043735266125826129950) (lf 117659959279767) (lf 117659959279767)) (node (lf 516157) (lf 1157532867514368038) (lf 516157) (lf 516157)) (node (lf 778329) (lf 1125997771565187084) (lf 778329) (lf 778329)) (node (lf 3457297) (lf 1126034055449444378) (lf 3457297) (lf 3457297))) (node (node (lf 1368103) (lf 8043735279319965663286) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 141303753916490) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722466349) (lf 945846087204503566) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162443) (lf 9002893904764476096550) (lf 3162443) (lf 3162443))) (node (node (lf 11879653521) (lf 9372081032898448162936) (lf 11879653521) (lf 11879653521)) (node (lf 185823237144659) (lf 891787497707880456) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028069) (lf 891795194289274902) (lf 139104933028069) (lf 139104933028069)) (node (lf 3359103) (lf 891820485741428804) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9961593097067841052678) (lf 9150422815860589019164) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 67624059232283) (lf 738678859641421846) (lf 67624059232283) (lf 67624059232283)) (node (lf 50033349713947) (lf 134148203331596) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513899808129212) (lf 91264431472666) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1270046982769180699) (lf 9371765739143089799212) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 2105533) (lf 1157533967831318578) (lf 2105533) (lf 2105533)) (node (lf 1810593) (lf 115454224449548) (lf 1810593) (lf 1810593)) (node (lf 3326235) (lf 9076599815166644076580) (lf 3326235) (lf 3326235))) (node (node (lf 97318121824393) (lf 9371873833230728282170) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921925) (lf 141303619682414) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590573) (lf 882803388063301646) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539285) (lf 8707809049979369701414) (lf 3539285) (lf 3539285))) (node (node (lf 31339638579237) (lf 801729253485199368) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530437) (lf 9076536749378697986056) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 6567788570245471715350) (lf 8121147447) (lf 8121147447)) (node (lf 7527109330774125920272) (lf 9003074065242245660740) (lf 7527109330774125920272) (lf 7527109330774125920272))))) (node (node (node (node (lf 4630814725) (lf 7896026202248525037592) (lf 9003074066341757288518) (lf 4630814725)) (node (lf 1499191) (lf 141298250317836) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 7305793433487435923464) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950812216) (lf 8707745990788493377558) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14295670937) (lf 7527046288075924013086) (lf 14295670937) (lf 14295670937)) (node (lf 8389107757) (lf 141300532297754) (lf 8389107757) (lf 8389107757)) (node (lf 14832853205) (lf 134148203429900) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 107759522054170) (lf 2105585) (lf 2105585))) (node (node (lf 86441664369572614550765582) (lf 8855364992568851546158) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1026937276964864197) (lf 1126007669787672644) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15369543845) (lf 1126035154961088524) (lf 15369543845) (lf 15369543845)) (node (lf 3162419) (lf 1125990074983989284) (lf 3162419) (lf 3162419))) (node (node (lf 1417261) (lf 9298239989218691383372) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 1125974681820692488) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161132323012656) (lf 108859033698318) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3457393) (lf 9076680887656518287410) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40133852274697) (lf 7526983236581629083676) (lf 1126029657402867786) (lf 40133852274697)) (node (lf 135801968418967) (lf 135247849332748) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 74774173270024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204713140459) (lf 1125982378402594838) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 10256777031044749778950) (lf 8855274911780210950174) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4228243487) (lf 1157533966891794468) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1062940778772611084) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 1062964968028782618) (lf 3178761) (lf 3178761))) (node (node (lf 29140078370853) (lf 9371927873127721943092) (lf 29140078370853) (lf 29140078370853)) (node (lf 14362935495) (lf 1126008769299300422) (lf 14362935495) (lf 14362935495)) (node (lf 136355549839560) (lf 97859890528270) (lf 136355549839560) (lf 136355549839560)) (node (lf 3547567) (lf 801731998103519270) (lf 3547567) (lf 3547567))) (node (node (lf 3288702993) (lf 9372081009808703979598) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 6567716504954852261896) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 1099008059235991566) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3219847) (lf 945853785665323058) (lf 3219847) (lf 3219847)))) (node (node (node (lf 24740957921293) (lf 8043591149838238384156) (lf 1126029657402884204) (lf 24740957921293)) (node (lf 8120639513) (lf 141300532297742) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 9224470989938833129480) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419804) (lf 882795691481792538) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054252200188107210760) (lf 9298140884738121613342) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499761) (lf 1157533967026012198) (lf 499761) (lf 499761)) (node (lf 1056857) (lf 1062957271447273484) (lf 1056857) (lf 1056857)) (node (lf 3227927) (lf 747687703063347236) (lf 3227927) (lf 3227927))) (node (node (lf 100617059377319) (lf 9371909859828724056118) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270277) (lf 115456103563297) (lf 14564270277) (lf 14564270277)) (node (lf 1639378441399271468) (lf 1107975676205760526) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3293515) (lf 7748524314949199642662) (lf 3293515) (lf 3293515))) (node (node (lf 1378133375436881971) (lf 141301337702433) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1089990970954121427) (lf 1098953083653931016) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664461525) (lf 82470754271254) (lf 139104664461525) (lf 139104664461525)) (node (lf 7895891089861657165840) (lf 945863679390859332) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 9346855575561) (lf 7822338307344378200092) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104751533025091634) (lf 891801246972297238) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 138003676356819) (lf 738672804676943884) (lf 138003676356819) (lf 138003676356819)) (node (lf 69826975227999) (lf 1098969576328445978) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1286173) (lf 9150503889449974857772) (lf 1286173) (lf 1286173)) (node (lf 1450145) (lf 1157554858552557618) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 135247849668620) (lf 2105553) (lf 2105553)) (node (lf 3473693) (lf 7748515306650433257508) (lf 3473693) (lf 3473693))) (node (node (lf 11342766217) (lf 9298140900131284402234) (lf 11342766217) (lf 11342766217)) (node (lf 59928551710733) (lf 1126034055919255668) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855504637150434525356) (lf 1062947375842476046) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3375457) (lf 9224317884044176670758) (lf 3375457) (lf 3375457))) (node (node (lf 11363716799950966136882) (lf 1157540562082611208) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832804051) (lf 7305658325498614562824) (lf 14832804051) (lf 14832804051)) (node (lf 7986667575) (lf 7748380190965030502422) (lf 7986667575) (lf 7986667575)) (node (lf 8043681215233716191248) (lf 1126007667170328644) (lf 8043681215233716191248) (lf 8043681215233716191248))))) (node (node (node (node (lf 4764803079) (lf 8043699234030272217112) (lf 1107994367904038982) (lf 4764803079)) (node (lf 65424633258007) (lf 107762944606220) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 882780301137838088) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130745) (lf 9224254824853300346902) (lf 16712130745) (lf 16712130745))) (node (node (lf 14228553880) (lf 7600869293167915466782) (lf 14228553880) (lf 14228553880)) (node (lf 12685107357) (lf 129753177489434) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 891802890870751244) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 108856617779226) (lf 3227907) (lf 3227907))) (node (node (lf 122058542678175) (lf 9371765743541136310324) (lf 122058542678175) (lf 122058542678175)) (node (lf 125358554316997) (lf 108860308799558) (lf 125358554316997) (lf 125358554316997)) (node (lf 974919) (lf 801723200399654926) (lf 974919) (lf 974919)) (node (lf 3391797) (lf 9224317882944665042980) (lf 3391797) (lf 3391797))) (node (node (lf 12684992677) (lf 9372081008709192351820) (lf 12684992677) (lf 12684992677)) (node (lf 13960339654) (lf 801715503818194952) (lf 13960339654) (lf 13960339654)) (node (lf 16174948529) (lf 115454224449550) (lf 16174948529) (lf 16174948529)) (node (lf 3178869) (lf 8707755013380910923826) (lf 3178869) (lf 3178869)))) (node (node (node (lf 79791760605864921497911300) (lf 8043492070646436053020) (lf 1108019656671526986) (lf 79791760605864921497911300)) (node (lf 7010591510958326464662) (lf 88520752545806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 8707809033486695284744) (lf 5973401625) (lf 5973401625)) (node (lf 138005018534075) (lf 9224317875248083648534) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 100615985504407) (lf 8043681222930297585694) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325087) (lf 1157540563961659428) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 1125991174495322124) (lf 14967070879) (lf 14967070879)) (node (lf 3244301) (lf 129749754937370) (lf 3244301) (lf 3244301))) (node (node (lf 1315079681179164676) (lf 8043618185729653817398) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 12101460473106039095364) (lf 129753177489482) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 136355549610152) (lf 7382188046) (lf 136355549610152) (lf 136355549610152)) (node (lf 3260741) (lf 9002812839971183280166) (lf 3260741) (lf 3260741))) (node (node (lf 7583703057) (lf 9372026971011221946454) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 8707538817509052563464) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 135247849963534) (lf 66528305913909) (lf 66528305913909)) (node (lf 3342715) (lf 9003074055346641010738) (lf 3342715) (lf 3342715)))) (node (node (node (lf 9887797112474236461060) (lf 9371765730346996776988) (lf 1126034055449444462) (lf 9887797112474236461060)) (node (lf 16711622839) (lf 141301337702414) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 91262015356940) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 1062939679260966938) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14563877015) (lf 9371765736944066543656) (lf 14563877015) (lf 14563877015)) (node (lf 96718788214909369626001440) (lf 1157554857747251238) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827037) (lf 1126007667169984524) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 9002758795676143108132) (lf 3424537) (lf 3424537))) (node (node (lf 12215238823) (lf 9372080996614564446262) (lf 12215238823) (lf 12215238823)) (node (lf 14564270217) (lf 1108000967859552338) (lf 14564270217) (lf 14564270217)) (node (lf 139104127639725) (lf 891803990382395406) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162451) (lf 9076689888258703278118) (lf 3162451) (lf 3162451))) (node (node (lf 102816619602099) (lf 88519812939784) (lf 102816619602099) (lf 102816619602099)) (node (lf 133055538446547) (lf 6567779555349635563528) (lf 133055538446547) (lf 133055538446547)) (node (lf 9298276040563618513076) (lf 6125057705276382412822) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 8043483056850111528976) (lf 1107993268392116292) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 44531361898505) (lf 8043708243428550230044) (lf 44531361898505) (lf 44531361898505)) (node (lf 16845873339) (lf 1062938032812687382) (lf 16845873339) (lf 16845873339)) (node (lf 137453853442267) (lf 82468338319372) (lf 137453853442267) (lf 137453853442267)) (node (lf 1153061709118619870) (lf 891810587452260378) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10478164998020239958028) (lf 9371873825534146887724) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1613893) (lf 1157560356110778418) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1098993765584617484) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 891802891139465252) (lf 3178789) (lf 3178789))) (node (node (lf 11342749833) (lf 9372081006510169096264) (lf 11342749833) (lf 11342749833)) (node (lf 1062970472298815684) (lf 74768535617544) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8523751535) (lf 1125997771565187086) (lf 8523751535) (lf 8523751535)) (node (lf 3490145) (lf 9224434977634488516646) (lf 3490145) (lf 3490145))) (node (node (lf 12685058227) (lf 141296371875848) (lf 12685058227) (lf 12685058227)) (node (lf 134704738771141) (lf 747672312316477448) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204444672215) (lf 9076545764274534137878) (lf 140204444672215) (lf 140204444672215)) (node (lf 9371864802941729341456) (lf 945864778902487110) (lf 9371864802941729341456) (lf 9371864802941729341456))))) (node (node (node (node (lf 2617434119) (lf 9372080980121890029592) (lf 9224480031222948347974) (lf 2617434119)) (node (lf 101717107957911) (lf 17247584268) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976533143) (lf 7748524298456525225992) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827377979483) (lf 891795196973989910) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 17044108140551) (lf 8043600158137004769310) (lf 17044108140551) (lf 17044108140551)) (node (lf 16980091061) (lf 134151224066074) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 90167335747596) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 1098987168514752538) (lf 3318163) (lf 3318163))) (node (node (lf 270365) (lf 9298077846437966217268) (lf 270365) (lf 270365)) (node (lf 4899528711) (lf 1157554859894734918) (lf 4899528711) (lf 4899528711)) (node (lf 16175112361) (lf 945838390622994446) (lf 16175112361) (lf 16175112361)) (node (lf 3506491) (lf 9224434976534976888868) (lf 3506491) (lf 3506491))) (node (node (lf 61026184060943) (lf 9298122896727891165262) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465169) (lf 945830694041534472) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 135247849668622) (lf 16443662547) (lf 16443662547)) (node (lf 3252619) (lf 9224263847445717893170) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261177481) (lf 9371657643955939688476) (lf 9003074072938827055186) (lf 110512261177481)) (node (lf 9076653869361651826838) (lf 90170758299662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 1062924286232985608) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034555501002938) (lf 9224434968838395494422) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 100066162573463) (lf 7896134291938117009438) (lf 100066162573463) (lf 100066162573463)) (node (lf 17114325175) (lf 1098968479837356068) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 945853783786012684) (lf 17114587343) (lf 17114587343)) (node (lf 3244303) (lf 134148204118042) (lf 3244303) (lf 3244303))) (node (node (lf 98967590600869) (lf 8043699250522946633782) (lf 98967590600869) (lf 98967590600869)) (node (lf 119310502125765) (lf 134151224066122) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056427) (lf 801730896981164046) (lf 2056427) (lf 2056427)) (node (lf 3408201) (lf 882796791396335654) (lf 3408201) (lf 3408201))) (node (node (lf 16174686383) (lf 9372081016405773746266) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 9224047651573859532808) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1675407238955171892) (lf 1126035154961088526) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3441021) (lf 9224480020227832070194) (lf 3441021) (lf 3441021)))) (node (node (node (lf 43431850270727) (lf 7822257242551085383708) (lf 43431850270727) (lf 43431850270727)) (node (lf 12416524441) (lf 141303619682318) (lf 12416524441) (lf 12416524441)) (node (lf 52232909905947) (lf 4966170636) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067049149) (lf 1125990074983677978) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 32437673631771) (lf 7600842279266732589100) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564833) (lf 1157560355305472038) (lf 1564833) (lf 1564833)) (node (lf 1826977) (lf 108859033698316) (lf 1826977) (lf 1826977)) (node (lf 3195163) (lf 801730898591891492) (lf 3195163) (lf 3195163))) (node (node (lf 10920724719606218145800) (lf 9298077849736501100602) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 181424653697099) (lf 1157559260491448428) (lf 181424653697099) (lf 181424653697099)) (node (lf 139104396091597) (lf 91266847391758) (lf 139104396091597) (lf 139104396091597)) (node (lf 3293523) (lf 91266847686694) (lf 3293523) (lf 3293523))) (node (node (lf 133053122248883) (lf 1157507576733286408) (lf 133053122248883) (lf 133053122248883)) (node (lf 64327135158341) (lf 7748371176069194350600) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040562678857908) (lf 7748371183765775745046) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 7526983229984559317008) (lf 9002956971651933814852) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 114910844559497) (lf 9150566931048665137180) (lf 114910844559497) (lf 114910844559497)) (node (lf 1126004373065261234) (lf 1157560354231730198) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241869901) (lf 1125982378402168844) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 97863917256730) (lf 2105473) (lf 2105473))) (node (node (lf 17044242358287) (lf 9372080991117006307372) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459212463857270853) (lf 945863684692525124) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2007269) (lf 1099008059235991564) (lf 2007269) (lf 2007269)) (node (lf 3326245) (lf 9002902910864219226148) (lf 3326245) (lf 3326245))) (node (node (lf 1433773) (lf 8043735291414593568844) (lf 1433773) (lf 1433773)) (node (lf 129757137707204) (lf 882780298318807048) (lf 129757137707204) (lf 129757137707204)) (node (lf 69826572574767) (lf 1062957271447273486) (lf 69826572574767) (lf 69826572574767)) (node (lf 3178861) (lf 9076897053841562697766) (lf 3178861) (lf 3178861))) (node (node (lf 16443154611) (lf 1157560353292206088) (lf 16443154611) (lf 16443154611)) (node (lf 1761367) (lf 7231925392399170682888) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 801723202010497046) (lf 140204310192311) (lf 140204310192311)) (node (lf 9372080975723843518480) (lf 1107994367903744070) (lf 9372080975723843518480) (lf 9372080975723843518480)))))))
set_option maxRecDepth 524288 in
private def p31912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbcc1738a2900a203ec42b410b813a1a2c34489570cfe137417982e1091a0a4426a82d702160454450433781161a2434789530d16255c27784e50746150c4a084cd066e0e0239fc6890d1e254c34589570a8a239c045868d12aa0bc4173824d0492235c48b813b03351336344868d12aa252434589570b661a3c4a983a30a8a239c04582f105ce13344fd84ff0bbe24e40cd44cd8d121a2c4ab868f12a60e8c2a18941011613bc272835307010e8e04586890d1a255434789530d16255c33f89f306a61cfc1d1878d0d4e1e8c4a884cd129216cc4e8c43b0c251336344868d12aa022c4f9895106960d4c34789530e7e0e8c3c686a70e062c7c26684431022010446b851b02bd2546126824f11ae010440844cd811627cc1a986890d1e254c39f83a30f1a1a9c3d186d713a21a344aa868b12ae19fc30986110b6a133448b80cf011e20421d1c08b0d121a3c4a9867f09de13942c883a312030e044a0473f836a06dc46b803f0fc9133604e85e101161a2427584dd06962c7c2168409129d0cde04586890d1e254c3458957061225042a1835313e5022e27e853d0a821a2434689550d1e254c34589570cfe13ac27284dd0ad6240404584c9099a10d421d843f0886253c4a4893d10220c241fe85b1011a023c42b85d70522166c32b84290f76034c35291370f161f940db859081172404347868b0a7a15ac2a086890d1a25544ab867f09d6139426e808b0b6216cc2da8949122e0ff4047809105ee0c244088857127a04842468291066e1a9437587bb01ea1954239895108d211ac59a43378d121a3c4a983a70d1a255412781210cfe13ac26e86d50e7e1e8406683370c22027420485e10852253a045c5410d121a344aa868f12a61a2c4ab867f09de0bcc178808b10ae1234148913d0cae0b44126824f0f76235c40886a50f1616441d383ab127a1f94020808881171a3c2a086890d1a25544a9867f227e184c3d087a30f521a9435386ab0f761e3436d808b102204840688025226e1f948a1c1b707561642045c68b0d12255c33f808d0116252448b848522830a2c32b513f849e0924408808b122d44f6148848d0c26195c89dc7a122731ef43dd513789de0bcc1788088920324048995135801e44c418351338d1a1a3c29851318e7644be3518138a23f1bf439cc76d0e712406347868b0a7a15b4344868d12aa255c176911f09f616b486f89170b6a240288fc59f09f52a8635686dc927304ec2984901945a1a2427784e505e60bc41738aa101f6215c52f911f010a22843f280df009e018449c88e702fa2402488c50d0b422442896c3cb0ebb000c3ae87870d3144ae00180390d221abe3d686aea2532c7c28d8ad6a24f1064198512588ca0f22891c68f0d1614f42b54849892a03ea147c28f050e0a0c424428f908a0a3c4345121a2021c9a87fd0ff01ed447e17084dd022d44762808316a233135488c8772a237135433887c70edd1c5e38b81f0a2331a9c3d18610a2130aec0a79109220544368868472a22f143c0a151158a06050a889ca1714320bd2888c309092e0de2887c72505ad44361e883d30b5211da885c59b0c05442611f91078b4e0782882c6ad0ef5440e0a78236a2031a9c3d150ff89aa1bac3de877087c311f41f0470b8f7a1c2a1f0c4a308620f0c26a83e10ee243f63de87628eef1aac3bb84d4a1f711ac34d47558ef21d523e3c7c90f8d1b363d786cca1f33c5c2338f0ea1ef1ef438b50f585660ad40ab50f3879243c6076875b0dc31e7c37050ef8a020c52876c53b0ae543ae1fd820ca1d303bc04950cba1961b32873c27b044e16ac0f150e58a7615ba507c1c1053604ec5078a0d05e9438e09490cf09d60bd2870c5a309f5437e09d829b0419437629d90db89fa13ea86cc29b03820bd2088c1250221435e78685111e11435622890cea1a707ec04950d18a0e13ea229c12908a60372867c12901b9433609282b70221432e3d78748a1930f24863c361218b1d2c3ad50c38eda1ed2860c53f09f542f614890bca17f1e7c35f471d8f921c72339c6810ce542f6341848d05ae03dc39290bb8f7a1baa85cc6870b1e42de16b878f0f221ca285ac3f307a91a6e07686e30d361d341b150b38eb61ec63cf87b0a163143427d50af8b4e13ea856c7c90ed11d7e1e4869f8ebe16fc34f879a8eff1eb43bf50ab8a06082c0a246d18f0e1b42484c68f0d161a2448a89130a862422854d07f06c51a5e34b8002a14f41f4370469d80061a7c34e46df81fe03b403586df0d7b1ebc35e50a58832031a3a5c79f0e951bfe00781388d471a8c37f50a3a0e21d5a833c00320ce04e2850c5b50b66427e0e9909da1260f2284dc76d0ebd42663c3875ca12f0d04297509587960754849c75f0eda1c4a848c215211f084c53f508d842a0752845c70f21131eb437b508783da074a35ac7ad0d6942161f98098a1071a3434583f50ba91c463c38710a1030d8483fc0030e9641f63cf8696a0f7003c09a49118d1a1a2c0fe85d691c71a3c345891111c541e68398302a0ef1db43a7507586d60d82839c74720e31eb4398506f8d1a1a2420b8600a0db0c241bb49118d1e1a2c2a385491221238e471854311c141ae09b90698006419e37b87ad0d212a7654e8b3d08ce2d52832c601045e109a831c41907ad418628c851516d1417e2a385491375417628d85151645) (ReplayFast.packedGroup 6 0x262e31189bc930714042974961a2420b5a4aac12101a201f44a9c6d70f4a1b124a8c4ef09ca024484185050a160dda4a7c5030a5d252634586890d1e271434689c30b6616d44d8808f1261250627784e506f124e63bc86da90af0a4407b48118b6a45023ecc68f0d1a1a2c28285d509f215b23dec4d50d8f1b5c3d287728d531aa436343378a0e0c5a048c4ff012104c606885d901ed0246098868b0d1a04f40ff83a301221a3c2ea84f90b3615ac3de83370e7d1ef6347868b02621a342ea84f90ad604f410587d9042104c61d18091026213fc19b47418d1a1a2c344859b0c02180c2eb83ff041e07942e2c3c7212607420d8c4ef05e60bc40428044826304c427f87bc826304c41fa83a301220844347868b09ca0bcc17385df011606c427b84f90b3617142b5873f0e82034c07d80928e8313ac26e84291022215a0d8c1310bbe24e40d88740927b0e6419849398d1a1a2c10588758a1a175a3a0c21110ea1f6439f45df8d1a1a2417682e1046e08e42cd84230c0104c61d1809104221a3434588a1066613fc19b81310b36175c1059123074e1a4c894413189fe1ef41d18091066e0fd41ec82110d1e1a3434584eb09ba0bb417084250472022c48088570e82204439f85390bbe063c0f2820b0a6205640988aa921222a9a480c0d30185239e0bb892090231a3c346868912011f661d386928e832b8c3ec8b0c8e632c7c5a6840316c11bde27584ef06b22282048c2110d1e1a3434582ed05c213fc298852f0666448c3de893901221cc42eb859b161a1bdc3b182390e822b1a37bc6f716091f6610b8a6c8e63084427f868f0d1a14c42978333224624e40488b0504161bda349c68f0d161a2440888e713890246178815909fe0844346868b0d1213bc17986930bae175404881e504160f6404486f7157628a4098805500a61f62349c1590422167439881e504161a4c37bc2f105ce066c40888d68d2727cc5b28abb001204dc37b86930e1e074c1368a988e63167c2ce868d0d1604f41ec893d13e62d345b28009060a1cc43498757079211a454c493d84220dc41b58a1e92731ef41088aef12722b8a3dec68d0d161ef249cc371142904c60078131223e0c1239fcaef16c20bb4170873e924314340a14917961a0dac5a3490191e2150c4e185e9136d23c6346868b0d12271c2f489b881231a3434585d701221752473c54711fd235e34586890d1e271427782f305e20b9c044819b0ffe23fc0298547145121d6282912290231a3c344881090af2bdc8478ade9023150c2a488fc8fef1a3c34684ef09d60d6429743a387f60e8a3f2c2ed05ce43aa3dec5a103fe175a3c7c35306251e3618384cda23e04da19bc68f0d1a05bc298421184221334344868b132e1a3c4c884e505e60bc4173819b11e21b2c3fb833701f621d2365c2f109de0bcc04246ad8d5a1b2a108c4cd0d1a1a244ca868b132e1a3c4c8821112421e3c3de813b0f1a23c443a854516be02442d989828f7b140c899478f8d12084410589208f1b1a241088921099a1a2c4cb868f132213bc17982f1027605dc4788089066e1fda3b1c5030d1e1a340b285308e7f1d8c56b42118d1a1a244ca82490d16265c14581e50a061a3c4c884ef05e60bc417682e10e7e24442eb859b0a6205dc0b2808904721fdc0458123036e0eac2f38af715be145410890b88e7f1a2434589970d1a26542da873e8ec708e43a0c21501151cfe281868f0d1a14c40b28adb0a2a2d9a38bc303223e04d22efc68f0d1a1a2c28285d709f215aa2ecc6eb0f7a1b522bac6a90f1d15c64b08623131514e62ba84f50ae1133627e9122874f0bc4173819a866f15140278a2883631a343448602827b177c27b85d88217169c301408b8d121a3c4a98337127a0e9c34689550d16255c09e88e70a8a19fc0d885910f1e1aa43ba87290f1a1a9c36b876301162d7c2da89170e2e20441278121099a10fc04880cd0216215a09ec6890d1a255419b808b0d16255c17882e70e7e16d448b819b0d1e1a3409e813b0a711cfe344868d12aa1c5c408824f0ec61a3c4a98337127a10fc1d3808b0d16255c33f84ef09ca2d7c30985430f4e250435487410fca1cfc19d47e58d121c5c4088337127a009401791370fc91c5e26686890d1a255419b893d087e022c34589570cfe0bc4173890111ae023c48b828b0492184c3d0819b0d4a04b438b48d7899a1a2434689550d16235c4ab49018ec61334344868f12a61a344aa808b0d16255c473854516be235e2da808f122d1d8e347868d066e1d8a266c33721de1a2c344895712921a3c4a98337127a022c27784e5099a2402450c68f0d1a1d8e27f852e899b150c17c8b048747142c18b43378d1213344a08337004a13bc17982f101120e8c3f244cd811613bc272906d0d121a344aa84cd11ae0934045868b12ae19fc27784e5129216cc21d84850c261e84352876307ca1cfe17b8376899b1334045873f16be0d9427784e50a4a41b419b833301161a24346868b09d613742ef85d503ca166c2cf85a116c22d3457781d10e1e1a4c39887a3160a0d0458f84250806253a3d1c00906051cfe04586890d1a2554345895709de13942d9906d1291133604584ef09ca0ddc344868b12ae1cfc34689550cfe0bdc18489490b6610ec24286130f421a943b183e487471a2434789530d16255c2a1808b09ca)) (q (ReplayFast.packedGroup 6 0x9634586890d1a271c01d83e1007600fc1a981b50d121a2c36587ff0246009440e87790d9201ec03e81b10f2a1cbc38486db0d1a271c42b88dd0082207c22180d0836300f434586890cfe13bc272858f0b2206c42a0858b15f1215e0ac868f0d1a1a2c34484ef09ca0bc41738161025a14c427e83810336265c02988fe903b1a2434586cb0ffe00ec01f80250d1a271c38387d9028e05bc46e824d02bd06d63458689007a0bcc27782f1075602143ff403f807a1a2c34481b5036e237401f87fe83631a2c34484ef09ba0e3c40e403b8d121a2c0d8881f0d1a1a3c29b816f00761ffc3ecc4ef09ba0bc417087d8836303240d8483f94821a2c34483a711fe296c0c88a04903b0e544d747d98736069c3a0c68b0d1226bc01e89150b021a2c34489af122a019452e47318ef21b2237bc1b7075601e2352c68d0d1218022c5c3710702265a1f0c24d049e2374020881e811313fc04440918b3e420a044c091128202241fd83530629022635280890d121a2c01e868d0cfe13ac27284dd0dee0bdc3a083fb13661f642ea859d0b3610944dc873108e226fc1e189cf07c2162c5aa46a5812213bc27286a507f60de2352c6a50d1a1a2c34482f309de139426e82f105ce0b842ea859f030205fc23980fb010a045c21f89150ffe23540308a3c8fcb166c3ddc4ff09f51c6624688570e32195a3d0c41901810916347868b048a08423b2c34306251d0628589948dd71a2c34488f10dd626e2392c59b0e820f642ea47198f861bc63bc86f08de7166c27d46eb814e29fa355c5a109f51a9e28584fa887f10fc441886b01ca20fa21fc43f116a03844b846a585e20b9c31cc50d0a0a066a31bc59f20c517f685b8590887f038c06f88d0811313742778399065a0d0404441f184da4252044c4ef09ca0de404840778686011203ac2e709ca0bcc07d403d8d121a3c17984e505ce00f407d8884807b1a2c344868f138a1a344e184ef05e60bc417682e705c200f404e80770112438c3fd881d00ea084402889d9005e00b44ba88db012228b42da893103e2091629c8693145107c617882e702761494891819a80eb1a24346868f13860bc417082e705da00f404e807721c62074127844309de0bcc04487fb0d162714148848d03e216cc4d88075222225d405bc02f016d07c627784e506fa1504344868d0d1e270c17882e105ce0bb401e809d00ee438c40e824f08861a2c4e2867f227901de344868f004a10fc4d88077103a1a2c4e2848d052201d434689c30886091205bc11f03e101de03a868b0d121a3c4e28291091a047c34689c30cfe13bc27282f105ce2524047893101ea1bb437886a70d561c643e180770cae04b42a0819b016d01d601e809d0d1e1a2427784e509ba0bcc170811511a6037c0708973137a11dc23986390c6e01d440e894912a20fcc5168b0b16820de41b68210887f00f404e868b0d121a3c4e28291091a1a344e1867f09ca137417982e10b6610ec21f811511a603844de847708e618741e086530bd31efc045c6a7011510fe344868d0d1e270c21d868b138a16cc148848d023e19fc27784e501ea1bb437886a70d561d943e183e50cae0bdc1bc821101220dc45164245823e093c0f8c0d10bb203d2045c76507c501d6344868f05c2137401e809d05e60454469868b138a1a344e1867f09d61394221824f014602844db808b079a10a423a85e10bfa187427d80750b6216d41fe89310a1e075c3f2407585221234329913b0c1d00f634586890d1e2714148848d0cfe00f435287bb00ea150432a81f111fa187434586890d1e271427284dd030209120f8c68b0d121a3c4e2848d023e00f435286eb10ae13bc17982f1009e07c203ac4e509de0df403a424592e611dc4c540758422091401e86a50dd601d2122c68f0d1213bc17982f100a207c604287fa8173143c18a40b786fa1a4c10840778b6a09240f840758d121a3c34589c505221234038c11f01ed00f6344868f023e1a344e186d5007a2074221824f019900f6344868f00e224c43d0868d13860bc417682e705c200f48718949011e29f44d8843b0172093446d8041114100f6344868d0d1e13bc17982f100ea1fec044803b007a14da03ac6890d1a1a3c4e18075136e10d43b886f30d162714246811f0cfe10fc1648245011602dc06988d3095a1354087807700e6276221fc7a10d121a3c34689c300ea26dc21a843f0e4a1a2c4e28291023e19fc16b89490c1e17a404580b711a60abc1548913030a25ca21fc2d101731a24346868f138619fc4a4861280eb1a24347807112621e8434689c30cfe02ec04582451292023c4e889b080e31c9437986d50d161a2434789c50522047c34689c30cfe13bc17982f10b6a092450a881d143e131c21a843b087e26dc4d88975141202e405d88d301160ab416b80850ff601c403a4a0994fa02441fd894080e31a3c34484eb05da0b2c0d9807111b6043c02088d30172433a03ac6890d1e1a344e18a1f087e25d421a89b7098e1b5450a881d04921c94379868b138a0a4408f867f141202e405d88d301160ab416b810f036601d446d804113b1287e344868f0d1a270c124868b138a16d43d0867f0c252856124811f08860332085c68d0d1208b408547058f221c12098c121026127ce346868922152656346868b07e2167c2ea46d78f4a1b5a4c8c72705ad) (ReplayFast.packedGroup 6 0x24923fbc6cb0e9e042c3b181870b4a1f9427d84fd0a02144c27284ef06ee0b9c176820d0d162dac5798b3d157a2d745848b6703da0dac324891e8f1f03fc460474186d6247236ec4fd09fe1e3c58f41878d161a2427284dd030e14fc36585a30da711cc31d46cb907e1b720c3c6d3149e2c743a087f715ce2cc4591868f0d1a1a2c27784e509ba0e4c58c847108ca1da440f86cb134626944d382630afe42844868b29030e1f923a2cb230a2a2b3a3a0c6d30dbb2c8c2888b2c8da7207441f874f0da608d43b189f309ca137423884ef07361fdc28982e705da08345798b55167a29745b38abd08ca0e240f689228da7139426e847109de20fc1cd87f70d1e1a3434484eb05da0b8421386010c0e13dc29891030e822dac5ad8a830da6101436e474189d6137421384ef0736144c59e8a5d0e821d1241fc5130a2e2da240fcb31163a1a2427284dd163211c43b4846513511d3e82e874e8fef1a3434484eb09ba1fda3a7c51315b11b6e31590c30e9d1a6634c80028da71da41c38a528d971b2c36d86d2903b144c5b546d38d161a24369406980de01a23fbc5a720ca180a3ecc68b0d1216ac3e447b38f0e1eca3b4c7d90ed22c8a3ecc38d071e2c623e4c27d0c791e3e3248b288e8b0e243a2476987122cf23a2c68b0d12267c4d0861f13351d065aa840514f11cfe2a182108e1311ac1b146dd8d1e1a2436e890a8dd718ac85983ca8dbb26842bf899c8db7189431180248da71b2c4d48621134d1b2e345868912c6259c30f89648d931a2c108895f0c3e2572363c8e10afa237a2c3c8e90c4223ea2c0c5870b0200f235fc989130e151447646b384221a3c345897b0afa23ac2a2897c8d4b03fc00c806b000641f435f4693823e092c068403b81a20ce401d86dc8b9f00bc0d7804f12a917062e085cf09f5070e0e180848cff12d433e458f8452078c15b80be854b0a9433343b5876a124427945398d0e163a256c3bb010910d62e984990cc90976345825d0b96186a1f0c2910ca90e9e280878e848b112425c83af09e503de0918051091603da0d8c11f051a013c07b41198006429c07340dd8b3e0fd41ea4089849e110c26a86c7019901d618883150a0e0df2012c02500ea021e347868d0682260a03ac0250d161a2417984ef05e201d43ff8087069606c203ac075140a1a2c34482f309de139417380fb110e01441bc899680eb0bcc26e82e1022e00940d8834b05e61a2434584ef05e2021c3ff82e111aa018448a81a70d161a2446a81b1004a13bc17882f30696021c3ff8063135e0ca44dc84ad0d1a271c21a807506820bb4275811901ba031c0308915007a0eac09180890cfe1394173822b029e0834899893309ee13f4122808d074e221c47f8289009e43fc1bb848b132d091601281b106960d0417986890d1613bc17880870ffe022434689c713660f4c2db824507c10466344868b09de0bc4179802503620d2c04387ff068201d404484eb09ca137417682e705c2207c34983e107fa00b429c88dd041a05ec08586a5023210a446a86eb00c2255c0a789148d4b01d417682f1004a06c41a586890d16207c27782f3010e1ffc1a0869307c200b446e817b01120b9c27284eb07fa14e410684dd05c208ac08b80be8d271a2c344881f004a0bcc26e82e10d26106408b80c08d271a2434584ef05e20bcc01281b10696021c3ff84dd05da0b8408c88d500c2018c48a89af065226e42c580a30dd6277c4ab802d047e053c46e45398d121a2c499802503620d2c27782f105e6021c3ff80890d1a271c4d985b713f609160378a2c83630094196818989de13741cc407583121b2406486a500ea0094044868b0d121a344e3868f06661d8c28183410a6205640d88a5f148a292c00a800900721acc390873b06060c141b285b707be24cc52b81fb027610642c586930a721cfa0d8c68f0a061a34012853106820ccc36480c90d161a2403a84ef05e20bcc0d880870ffe04b4037801102b2022434586890d1a271c17682e1143228b400480390d661c8439d8303060a0d942db8245141e24ca364c68b0d1201d427782f105e606c404387ff103e00b446e81650d121a2c27782f105e606c404387ff09ba0b840d383990e811a9603a86890d1613bc17882f30362021c3ff8123004a0c6427584dd05da0b8406e8119103e2354017802d12ee23743528329135e1d040318a390142255c88181fb030a4422352c68b0d121a344e38443049e0bb417089b9014612b406686d30f921da420585e111e2255c3b1823e80eb06c4012868b0d121a344e382f309d60bb435280dd103e110c12780748d4b1d8c352834103111a961f0841907c227942c5851913fd162e2d286a487c327a404489fb0d161a2427584e513de0ff41ef89b280eb00f4344868b09de0bc417981b1010e1ffc1d581b7024603444aa86db0ef21e4c01e86890d1613bc17882f30362021c3ff83ab036e009433f859103120d04345868909de13942a080750702221c0288996836b09340b041b1804a0d2c0c4c68f0d1a253a01fc5a520dd00960d882f105c21a2434584ef05e6009404387ff09ba0e6c3a089af007e1404347817f0312045c2b688d500c620fa0d8c6890d1613bc17882f3004a021c3ff87630fb100fe27780250d1e1a342758359129e13bc345868909ca1fdc27e838111ae265a01dc72f0e89))) (q (q (ReplayFast.packedGroup 6 0xeac847c7930b21422e0428083038e012214ec0fb053a025a841c49b052f0a5c07d507d891e11da837c5ab15cd41960b68154a0bb06fc2cc4b5b8582045a598c3330a65221e0ce8886965b194c89c910e9653101c1e34b23841e268258ec36b060e0d841ec845707a92c36107815495f305940aa4a578d6e1a5a0e2c50302ee0d2c52b8141065a07144ce4af7865e0d141cc4af38a5a176a573c1fb03c12b6e0068a0e95af140c27d4acf8032283a563c6990dc603a2557c29b03720bd2554c36b152b004450749e58c8a18f424989e49447288c51082f495272a5454982f4954f0f7c2df4a99842a0742212c42501812a3e1b7836b194d26be1ef82ff85fe1cd43a5835f070626bc1984a83800641c450c4a7f838a166253ec177028529e6880861294e31934240839c94db0ec41964a5f8e960d8252ec1fd03bd296e1db81c285ff0bfc199832f135f0ffc4d74a578a0605dc1a5853294a70f1c527c33307fe0cba525c16502a529161d68398948300245ea4a3d86a643ba51cc533145b06fc4ce4a158832449c19783af1429287e00480130d2d267e00b899e94330dac1834a15865e26cc1a489bc941f1a5c4d2874b138528260ea8a058e221a624ffc5a907aa0f4c20689bc93f7190c31e82bf0cfd27be322863b053219a24f4c47d060d279614f866884af095c30d4241842e075211ec24105b608f24efc5a9068a0d244de89b307aa104c1f684f293b314041a0831293a3115c1ea83d9139f23f418349c787de0f524e2c3031387207c1af49578a32255a4dec46d08de13ca4dcc6430cd20b6433e49b787e20f4a4d9c5a907ad26c68388302935f0f1c3ad87570e9641c41af881f05fd269647e8302934705b41118154934307940e8499f8022350a4cec3b10b31266e1b18995a18a0f224c5c3c700221d724c1c0111a3125f62ce87ba90af119c42b4977842e23fa4bac75d078d25ce198832f07060ccc83c835e92e30d0c18a4967867a0cb2320c341065918fe32084f90c7d225e0ae889692cb144476a49578a2e253a4a8c0071091253e2888f5292930ffc49849418dea0b5a499c5ab123924c61a0832e924b14cc29782611247112c30d491f80222fb248ec50109f524560698048922741cc1af490b801e001c5f648ff83da074247ed071000523c6107815902a923ae069804291c3004434e48df8d3a1c4c0e848dd8a1e051222ac455012d0816102814491b718b427d48d78b72153a3d1c36b0f45234e0378058914307940e94897800e04d2443c20f02ad22161b1888387fe0e0c198486b88ce0cb4197838307fe215e1b190c50ee12126009869c907f0ccc181481f86660e0c196481d802201bc00286970d6e0162408c1d10fef422c09c47d98456055a3d7c5ab0456078a3d6c7350e8a153a3d2c00b02691a9e2ce86a68f3f0f7c1e3479981a602523cbc6470b12152a3c8c50f062d1e1e1e390a3060d1e062ce90b08efb0dbc1af477b83aa1de638a87508eeb115c1c183628ee7079409c477188ce0f2a3b7c5750e5900ee220803a823f047c87f45cf8752173a044c12101111c6608f87188edb1a0c89e476b823e42f2349c43d0d250f8634183e08ed31a14408474384b24362397c2532205184e34286128c231a1430840f5823e03d2338c6810ce1183e342860e8ca31a0c328407d824601f203cc12300f11646343859081a3048406840cd82420332065c1210195033e09080ce8ca71a0c32946578d06195a327c6830c9d195634186548b1b1a1c2c6470d8e5e1c32390c7790e851bd63bc86f48d431c8435047158e421c52373c7210dcd1aee39086ba8dcb1db437246b98eda1ae23a9c7910ea514763d2851c8e9f1e1c3cc46e38f0e1b8a3a2c79f0f011ade3cf86b68d631ebc35844458f5a11123a0c7ad0f2d14763be851c89ab1dec26a472d8eea1352395c77309a91ca63b884d48e4f1dbc26a44458ed6111216bc72b05ad1a4639482d680071a4400146a18d42000a34ac6950005043608e810c80f7048c03d410f823a043a33fc6890cfd10d63458434854b1a2c15241c38256070a256c12b09591bde09186f68e471a1c8a14703824e212236ec25921bd020e0958082810304ac04040858256021207dc12701f5045609281148b331a3c2cc46698d1619a233ec6890cf9186e346861a822704940894117824a045a33dc6890cf519e634486788cef1a2433b46678d16199a332c68b0cc9198e34586628d97057c16b87270b171e94381439d85ae1354882872c872f1c8c16b42f385ae1cbc3964187873a136c1cb409185e613bc26e82ed05ce0b840c386cb0b4a162c20d80910a7e1f643f284fb0a0604541c9820d0dba29c45738b29151e2abc52780ff03da1da444b46dd8a2613bc26e818701221b2c2d2853f07261f6427d84fd09ca14041bb82e70fca0bb4281820d15e62cf452e8abd16ba2c245b381ed0ed21d02048c74f1662061c365868b09de137417682e707261d143b1810b155e2b9c36e84f50a7a024458f8b29041a07b43248a4f0ed2249236ec74f0d961d140858ae70ec62abc58c8b31030e169434584ef09ca0bb417387e509f62ca410684fd0a021b740f68b1f06ee2be41b5891e8e8b1d143a7c6cb030e1d3c3b1810b0fee13d429e80910a260b9c176820d09de13741c9868b16d62bcc52e8abd16ba2d9c0f687690c92) (ReplayFast.packedGroup 6 0xe4012868f0d1a14c43b181590e2e2b0a085c0250d1e1a34853403f807e042c2ef868f0d161a2427784e509ba13ac239863f030206141738a9d0732062436386b30a92151c4d6410b812213bc272856b021517ae25782b12235160601f8039146a0644561457f87be1e1a275c02508e316a486043778b464302043c0870d7d0b8643888bd01be2572108c8231122038c44641898b02238c347858111c905f63e186f101e9042e0438376807f15ac01f8b610a222d7201fc56b00722d942d18025218100e604884eb0ad61a3c27784e509ba187404383770072042c0be82110cda2d8401f84710bd62d320bec4eb0122021c0c4410b8122021c2758189021600e427784e50ad6024404383770bbe19b430e84dd05c205f4238803f15bd0b86085803909de13942b58091010e0ddc2ef868f0d160bc4170861f131e15fc0d38906821700e427784e50ad6024404383770bbe19b4347861d09d613743b1810b15822ab401f836b08e22adc2f5c4650aee261a2efd12304210b9e347868b0bbe23b447d854311f1042e3998763007213bc272856b0122021c1bb84eb05da0b9c364817d06d6245c01f810b12122b8c3928b0b041a07b4495417d8d1e08442f5863b130e05f42bf89028e6700e427784e50ad6024404383770d1e13ac34584650f4600fc48487328f4700e427784e50ad6024404383770d1e1a2c48b87338422187c2bb898e8d93139430e84dd08ed177e0c7868f0d16417c2f5403989de13942b58091010e0ddc012868f0d1a14bc199853102b2187427584dd226600e42ef86c906d62af45aa8717078211940c784710bd51b2604880871611177e048808716121a34048913309de13942b5808706ee13ac345836b04221b2427784e50ad60244043837709d644cc1b582110d1a1a3c01285310a5e00e41998159157a1c5c2a285e3131900e62758091010e0094347868d0a5e0d2c2988159066613bc272856b06ee44cc3b185df0d1e1a343458b67161227dc56c864906d6002400a87a3131e264c39986b1007200dc28c824f08860eac0db86110a7215d43d345df8ec6024448885df13e62c62392c0250d1a1a2c39249098ad62d341b58b00920b0d8c1c1910506611b262f189928b67084c0e844eb8b662cf4364856b16721a2c27584e505da0b9c3b1808715662bf44828511168e00fc08585a30b362cd41fe8aeb16962d04106864903da0f7c494490589de13942b5808706ee0094347868d0a5e14c459e86c916721a2428890b7168e180c300814f065224242c1890e8e7f108c11c46c98d922b4a369c96f01be2202364c51516791afe2b5910916c918ee34582111312188436445eb8d1e1a2c35f418985e20bb417382e10bd60dbc889836b0bd500960128525031117ae2b58b0506da28a22f2c22b017d16ce4828b3c831313bc26e818901210c2e844813683130e64196403d88ce0f22012c5eb031200942bb8189007a024427b868f0d1a1a2c34489ad061644dc300430b8d161a3c0c4803d135a02444c2868f0d160c2c4c785010d161a3434789c1004a245c29b85e5065226d2185c56b09de13941854189807a02444c285eb09ee15ac347868d09de139428083770c7613fc29b86d30b661cfc0c4897a8e7f144448b45b38d1e1a3434484eb09ca180401f832907fa26ac4bd899906d616cc58546d389de13942b583770a8615dc108463b81222614369863b1696192427f8b408da717ac2888b468c771a2434584f509ee18f4131863b08ae1a343008603007e0ffc1078b350da64254575403d8a0200f2186c00f060500f627784e50ad60ddc4c285eb0e7e0c3401e473f8b060092186c57d0e7d00f62c1803c86170ddc185830d21dd26162b585eb163e15ac2818abb0bd6447c2b58b3909ee1a3c34686890c02180c01f83ff041e2d344c28b6508ca0f2c3ab90710a0213fc29b8b0516be0ccc5b4c00f15df0f7c18249858ad62d3427b84f50d161a2431d863d0da6115c1318aee91df1c440e845eb8a022c24347868d0a6e0ccc2818abd001e2cf42b58b5d06d60c0c39b909909fe2d9c27784e506ee13dc2f583ff11de02442f0879f16a923be27b85010d1e1a3427784e50ad60ddc59e8b5d16120dac10884ff16ce13d4345868916d241842f18ad9132626340a986490a8a2dac477817d0c7917ae108868d0d1218045b485e30bd6261289bc3290a6d44ce2b58b5ca263422409c41f188d207c2894c7450a99448e01e854300492bbe84a8aeea24319b4375511f8a222d8236fc0190dbd029e455889b014e201a888c61f11692c7e2898b1e96ab2da401f8b548da716ac345868909ca1374369510b8bc219c2884cb4b06d62c42882c3ff07954286007830695c32b845b5492f82c605022b5d0b10ad51c5e00787168ad71a3c34584ef09ca14f427e83790ad524b685183c692571a343458689125624b4850892ea207003c83c50ff8a0a13ea861c53d218543ae8988302a1c7003c3c650df82b241ea86cc53d21b5243e2bb890e95c314543b18ae0a187142427d50bda2721ca285cc465079542de2c2857b007942c6043809095bf145456f50a7866614ba84ed09d03a1428631090a096332da428c8ad8920b144c58c46c78d1e1a2436348f782c6054a47ac53b0f0123962be89048d8f23d436388e491eb1604347868911ea15fc47b5091836e)) (q (ReplayFast.packedGroup 6 0xac4d2426f8c960a1406f8587024a049c5b288cf07c2194c2da85450b62226410886dd039a09ba878c02f01a143be09286870d0a232c29488cca14f049432580df09e20bbc853868721a7166446550a78c96049406f880d02561f8401788b703ca0a1408d812709e2139c16b86f101ee0b84853906d118d429e093812907b2026a561c5cb0b92026a440c02d03662b0c068464b824e192c8538880a167178c33850a789ce0b9433386690b3a21fc29f864490ff137c16f862f0fca19f2325c125024e20dc154812b0fae20342788287214e21fc12784430c9642cc323863f0886093c34184df02360b7c17987ab0c22178433e464b824e04942c384df05be2d8c8698679087e04940938837095e1a0c09587d7023643ac43e81b707560bcc1ce87ab0c96184a875c4f105de1662869c683024e04ac3eb811b09e2178430887ab05e642ce0d781b7108e29fc43e50a78c8e2034853863f216542de2e68878a167161c093812b0fae42c4500802f005a21b42968842a16304ac09490b10a5a010a858c12b02520112853c4df05be19f43238125024e20dc4068587025217c42fc85f710aa03140508a8120c314fc321458789be0b7c30e867b0b0d417e09581250fba06dc4574b6b824a049c45880e110cd042e09281270215200e09281270252200c070880696cf21fc06f88cc96cb037c24688ce901b04940938129101a037c40246738d0a093c22191188b0f139c172861d0cce04ac092812709e210fc5b08b5f0fd22d9433981af036e161c53f896a8ce7049c43184e705ca1874333896f091a0a4409288ad095e0ac4094881302561fa4340811b16ce0bcc3e6867316d625ac2f1896d0a4e25641d4844107392dae08d82f30f2a04ac4a987e896cf049445684af0252204c09587e90d02046c125824f11b225b4294896b075614b429c89590f2611043bb4b65824a049c21f84e705ca18743338b6116be13c417785990aee25aa4a0c0a1048625040874b61824a049c312862103112d7e09281270c3e042e08588b296bb137c278839896ab2a44505836f152d2d36128823e8db709b423587090cda1b6a5a5c32d06620ccc1ff89fe87f309cc0f043f787ee0fe417643af865e0ebc1984b478b3643fa5a0c5a30a76191259ecaaf08d243c259cc53b0b3a19643214b3581c6074a596c011071a42a258fc75106c52c661ec8098911b0acc0a2888d12412c4620b833096170f2485986289613167428290c0960b0d0428085328f4b06443d24b018a2628aa39fc2eb024a0b7c09480bf0e7e030256ec51b0a2e2b7257ec6490ebd2bae27884e7123a13ec27e838095c72a8c2888a9a8e2f057438b47a1824a04a43d04ae18c2a175a56fcad50a362c6a56cc00f21d52b4e28b8aa295871b5c4c8410d858e0b24086807095830a443294abd89fe185429a46358c6a19ea55dc3b313092ade12c825102a92ace0fd9114955f11a41e54aad86960cb20e1c04300920eec0e14891803a0e24448869692a706dc1d58538885f093c22180cf12a601ea215c42f09b210aa54ec36706d21caa261c24f0c1d04562618114856f006c0088bee817b16b405e81e3219a0adc08b8415153902f62d682bd017a045c54ec4b707ad299e23483c8946b13e40ab815503be078c15a81bb04b207e4173444f889e111c1974a2988f211dc25984130661285626b84e3073127fe1e389f7a1460c124f9c2bf097617fc33e4435853e10d2118c23102ad277e20283c69383058c2818a4b028624bc4dec1550576094401249b584aa05524d6c6630cd2135c249867d0c8926ae4d5838d071e3e4a4d5cfa507123e624ccc4930ccd264e15f867a931f0594281814102fe292a4c6c50302ee05040cc81c4930f140c1bb4985837a02124bdc3df0ec524ae31f86450b3a19a217ac4b105e924a61b68302922f12f45ad491188ca266a487d0bd0ca50a6e0b1829a86ff125c176429b82820a6c0a1437b86fe138c1bd4909897e19ea483c4bf0cf9240e12f80be91db119447648fb8806215a224c16f02a50bd622482f491f30e341b148ed86c6239686283ca91c714f427d48918e960d7a446c253052902f615e80bd097a045240cc2bd0982061c1cc8115075e02f4197429583820a54173480b82ca14d23e7ca6713ba1e9e09581290f4d179609281290bc91e9e0b180428f47049c09490d28ec70c1c3a1d0a307911cce28d8ae48e4b41c418646c9824e04a404a46c78256049409488190f9e018c40546bf825604a4021456f8b5a0f4a2b6c56d0ade0a7c24e866486a3141c1f98317062a0f4c1ea835109620bd2359c4bd02251a3e2d581e08d1b16ac0ef468b84ae17d486e46898bf6095a268c4c9099e134431082ab165918ee20d85a507a5177e38581928bb30a8c2b486668b03149427d456b92fa19a22a3c423066104362ec80cc80e71bd43bb8073021913ce248849707a913be00c86bd0d9a01ac44180b489d705b41128154804b009455744e5804a277a26ec0251429133601289fe876b00944de42f5804a0ed2122c02504890bc6012874285db009427942e7804a0bd20c4c6d3119d042e070886881231ce43cd4087a1361e6a01fc71503a500e600784cd06090096048803f0072021c0858039007e0244012868f0d1a0bc417685310a5e0d2c570817a8217042c01f803921622c443b18581007e) (q (ReplayFast.packedGroup 6 0x199c2ce812b0fa20eac094880109be046c16f867d0c5e178427d85c10b8e20cc41d847d0ce50e4e0da816101ca049c09280e309be0b7c25184a708c2117c2528835087e0e4c41841618256049427882ef0ad61f740b083ab0b3222ba0b0c4f105de16640da880302c22dac221811b024a049c2b5882b090615141f2843f094e1ddc3c9812b0fba22bc2bb895287cb06d4401816116d60494093856b1056120c26f811b05be0f9433e85e10ce514e655080d087cb06d4092856b0946118422f84a51156229c26f82df072719f426f84f10726105c59941618a8a04942b581b5024e0f9429c81610946129c45586d9087d1516092856b0b0e049c17284e70d021a0c4ea843f214e22ca29cc1250ad6049c0da8803087a10dc22088a91156228c36c843f0a8a149c82f8125115e0f9409587dd0a5a2224016807d0e621e4c29c857d16ba229a2a2c12502561f74093882b09e2139c028906d11490f96092812b0fba0e061d583a9115e149c4514161836a0494093856b1056120c09587dd1006046c3bb872909aa1f0c38390bb21fa2a840b088af0a52149c44488a3049643c20b0c1b5024a049c2b5882b090604ac3ee88030b0e0b9427884e70b1206dc1f285b10cd2042c1f085430a8a2294108816111520e0444a824721e241b4451438185ca13c427382ef03360e04281813b061214ca0b0c12502561f7417282ef0b7222540cd812d02762224016824b02c10f96092812b0fba049c41582e509ce2b0445986690b92172c4548895048e0a2487883e48ad706d409382e509ce04a42b586690b162b0c5b5458b824e06d407090eb095204942c5843f0d02139c172856b0cd216c4333892b1006093c22184f50c1604ac09387d310ca0eac08d84f109ce14bc30987a90eee11fc23e885b20da217a2b5c12b024e06d407087d321d621941d581b7024a162c21f86810ad612a440185870236042c31f848116c6192c5b5824f08860e743bb864d0f52184a325c12b024e1f4c8588a01005e00b442c852d1081162e09381b501c213c4177858b0b3221922c5c56b036a038426f812705be19f433d85e10c962dac349848110d218bc2c54693836a200c095812701c21f4c1d584a9023619ca325c4df05be19f4095812701c21f4c1d581b70d0e12a4401812502360b94273812921fe1b6442880c510c202841218a77086e18543348a7b14e2042a2c5c12705ca139c240847d10d2217c2e086688ad7049c09282b121a506d60da84f105de15ac2cc896a8ad704a40da88130b1625b4221824f0ad6049c431812b0fd20494456811b05ca139c2f586d30cce19a42ce864b02120a2448d85d12181192e09288ad024e0ac443f843e821304241d581b7073a0b5c079873112721bdc07f80cc821306dc08445eb836e110c12782910bd60426084810305ae24e406645eb852212341d581b70886093c1ce81010111162e2b581b50252204c093886302561fa409288ad0b0e13b4175811b05ca139c5b8858b0496090c12388d9126e246c29490ff12d610fc1d584af0c9619a430d852d0da617844ac848d088217aa325c1291026049c4318125115a046c2d885cd0b9625a43698487087a243a2b5c1b5024a22b42c3812705ca139c340868313aa10fc369862f0ad5162e0da90ef16e2192c0948813024e218c09587e9024a22b42c3811b05ca139c17782d7221e264449c87cd2272162c4ac88cd11b200b434989690f9619a43698527091a0f840b0896b025a15140cd88e8919b06d48778b710c962332877c125115a049c15882ad087e43fc49b4b71824e06d44318125115a0b9427382890522246c5b886d2919b04a4409812b0fd2046c16b87cd0a5a25623e6c939088243c23e5c5b10b921b4c24686528c9704ac3f481b3036e2364294896a836b161c09581250236049c406864b01be0a143f081b5098e133c264843d086e110422188c7119222dc46682a70db210fc1cb870505e606cc0db888b0a56232a382c125049614b4445439789da0bac09287cd0f8a19c42f0861b0b6217241cb46d989be0b7c2fb867c854f049409382a70556227c137d0ff087d06d6092864b01be04ac3f08285101a046c093826f111600b40d9824b0f9610fc87588cb0d0e0eac44082a7113e43fc4668955049606cc0168125024e0b94177804f042203440cd86d9025a1c140da4881849622023e5c80d049604ac09280df0fc20a1408d868105562202137c1250c96037c09587e1101a161c08d812705ca139c877826f0592090c1278247113e233444c852911960eac87f843f0cde17842fd88c9095619c43e5877716ca2dc62e586688cdf049409380df21fe10fc09587e107560a14276811b04ba095c5b288cf0c7e16c45b886530f821f0c2ba87770cde254a87fc4df05be17e433e426f824a049c13782ab21a710fc869876789be0b7c3b350d385ca139c33390a790fe19a23b3c67d0cf6174e2d1906084df192c06f812b024a1f8427882ef04de06dc869426f8c96037c877812b024a1f84142880d0236264436b90f1116e09bc29688cc872f194c467426f8c96037c09290a71132203409587e1023643bc14289910dae0b5c87888b70a56232c37883970e3a0bcc3b387c505ca139c13786690b62174c463848707c9429e08d864b01be43bc14289910dae203485380d087cb034407b83e5004e) (ReplayFast.packedGroup 6 0xa240c485c312d6158c4ae80f10dde03da2e1c48d0d0603c409587e90252204c09288ad00c203d42a0811b024e17ac1d5845921de1c8c3c987950aea1cc417986d304862364201852d21fe256421f8441095e1cb2144c0f102561fa407a85610ad225ac4ae805109160a243778070851304ac3f483ab036e03d42a084df09e21aa43a985750dee0dcc2c6838d02670e644b140f180c204ac3f48129102603d417284e7059e0a340788289052223a448d896f0ac2155c4b585c3005a00bc09988d912b216c436e86650b5616022e1c12b0fd20eac07a854100fa1cc4847413391d203d42ab891b02561fa40948813005a00bc015802711b2256434e813b0dfa04cc2c085c3157d1c7e32b83a5217917f60db83ab0bf91c76093812b0fae218c03080f5035e06dc42385610ce51ba62af8b5e8d270eac3b787228c9f018437480f5167216c42a08125024e04a42c3843f15860494093882b056212a409587d3100604a40858b5f0902193c3dc87c10f8e15d433885e10e46219429485270d262102374c0f5167216c4030854102560494093812901c603943e888010b0e10fc31284a7055619e441e82870ca21ee43e087c70aea19c42f08723107214a42938693104119e60948127158507be092812700c203d459c8587087e20dc154880d0b62046c1338b6104da172c4278247221e43dc0f74673824a049c43e80df119500c6092812700c2137c16f8679087e203409581290a52149c02586e90ce600b401887ee8dd30494093884301be222a34fc6150d3d1b4e016824b00fa03c4179469f82561fa409488130a52149c46c8693809600b4339ca0113fa19b44fa445980c211644b6418980c2049409381888c9b0aac338460d833206322c5c0df109d1166092812716cd100e0308125024e24dc44d80e110a101860308a0a816f168c86e407383da1a7c1e3406181ea018427684df05d60b9427884e705de0b7c03983790a0e19342d585a90b462a245498aa30806116405b8429062a0494093812907b20f1c3b080bf01261c5459140b7824a04a405b80c114c902de09380f500c22ce454f80730c9a16ac54482df05ca0bac17785a91526168c55184ed0c36100c22c812b0252027410b823b129a24d442987e3101e252c49d824f0c1a0a1424180b688b313c4273845906f1100e27884e706f20ffc2018931151901ce030867309ee168c5518073062611661a08517151901ce17584ed01ea018459c8125024e2a4433985a30c360b7c17282ef0b522a4c54f861d139604ac08d84e702522a2c1fe836d0b16256c4bf87f110de22ec40a8981050a12a422c844300e519ce03090dd01e9193607a853b0c8619142b2c53b0aca236a325c6430c7e168c483458b85d60b9417782df07b20f7c54985a907a90df6316891c80c32b8c26f82df153619ec0308b5d14162a94548837d071a28ea1bec0f50256049c3fc89a912c621dc310804f00a2269c479856912f1018651d8aa509be0b7c33d8a9b00c203d4505853d05d604ac17284e705de069c2c58b471512199454f837d00de27843d38a85041a07b454884df09e20e341cc89270c4a2462030caa505d60b9417782df152228ec54d8b5d071a01842328a930b4a0f5c20b851315190186095812511821fe4030890c8ba7006485445c78b4a105c1eb458b8b4e15c611681e2872716840ff81e086fb0df4311861f0fd90df63f586250ffd09c6095812902ee010a0dac12b02520d4c022416182ee050207ac0f506fa049c0b08b5505ca139c5058271009e21c442d81b50c3a188c333887284e305841be812b16aa1f9c3f981b502560b94273861d0c46199c3fa41b582c22a5c5058191150a0e4c17284e704e103d61be8393024e058454b8a9116aa06d40958571154a4184323854f0f0641dc1b0835f0b161f543f38483055203d22c5c063147515c60b0837d16aa137c17284e705be1874333858b0cf615c44c48625132d162e30e84df05be257c33d857084e32a9429f90610f0219a207ac28501ea09c438e86e88ae315c430f862112b9161e26f82df0cf515f627f86150a5d15ae27f86150a61151629f86a686fb13c4273837c87cb23941b04073855201cc38f8270872705845488a9b07262a6c27882ef0b322a5c26f82eb05ca139c16f85a30b3616943338aa50cf62a7c549864908ca26ec2bb89be8727144455141b589ce0b940da8669072621fc1f241b587260f9426f82df03690e4e1c983e582c2049426f82df154a0f942a1c67b094b1294311862111a1129688888ac87cb04940b08aa509ce0b9433384df05be233c45986250cf623521c9c2e509ce12920dac5d30cf905861c98127036a0584072812b024a038c3e890eb10720eac0db8687025220042c382e509e2139c1f28669107a12041438545087e18fc1558b630a8620bc2b5843d088220cc836882c8ad704940948127100213b408d8727073a1f1c121824f0ce220a441d85e104ad151627382e50cd21d9a268c127024a04a44008437088620d436c883a87cb0e4c09381b502c20394095812501c61f448758839075606dc34381291002161c08d85b107ca20f424082870ca61f0c3bb843d086e110c41988351076173436c8827087e091c26843e589ce0b943338393024e06d40b080e5024a038c875883907ca129629f892a87cb049c09284e705ca))))) (q (q (q (ReplayFast.packedGroup 6 0xa04423884f0aae159c08485f109f506c6093803110c6018407a81250d0e1a044ea8673087e14ec316855b09f504ce094812700622014121824710aa213c87f8108821b03c4093803110c601840928837055204ac3eb8189021a1314244848505c221e406f8767087e18fc099828500f61b040d887c722150a160948127100a04ac3eb802f0056009c43689a504d70c2458741b181be049c018886303120a1c3418125106e0aa4094880501ea150427682eb02361b0c398913905ae194412785b10c361162099c125024e00c408fc83702561f5c26f84f100c60e6443b410d8312043406fc61d09be0b7c092812700c2062401880df10c50436093803110c60a1c34180f1024a20dc1548129100a018407a854109da0bac08d86550f721f0c3e287c705e6090c127824710aa116442790ff087e12bc33887770bc210f485b861a81e3049c0188863024a20dc1548129100a04ac3eb806101ea150408d84d309960e941d582e10ce6158c2af8189051e03c432a87c505e6092c127884301ef14a422c40f180c2137c092812705be187406fc62100f319ec21f403180c203d42a0812501e2203406f80f7023e00c4164826b054e1164221807903122d941f087bf0dae034403080f101be049409587e1101a03dc08f8031059203d42a0826b00f22d940c483e10f861f3445b87c10aea00b4445852b0e4619ca03cc06101e2203406f80f7023e00c415384590886049409382ab087e04ac3f0828501ea150426f811b09e204cc33983ab036208442b488bd00a2122c14487930e621d543bb807906e60e2c0864289825604943f083ab0b2106c61d5804f03261c2c3c585908267137c16f855b0cf60ddc33e411f8256049403080f101be1f8407a86870d0619cc467855f117a01444e440f78256049403080f101be1f8407a84df024e0b7c0d781b7042219cc2a9856101ee19ec33e81058b46190a07bc12b024a018407880df0fc206dc33980f5024e06bc1088563117a15845b28189050a150425283e10f861bc407b4031824a018407880df050a203408d812705ca139c01884c7099210dc21e8443088223244638459116e1b64382843f05e60e5c30e8b610b921992018c12500c203c406f880d01ea150409381050486093c123889f08b2226487f843f021206245b2863f16c20f843e187b90f8e047c25588c90bf600c43378672823f04ac092806101e2037c3f0811b0eee0eac33886730bc200c2084c0f509da0b94273825d0b962d0433241058256049403080f101be1f84142880d01ea150408d81270d22443c16b85750f9a04144408109023e0e745b2848b05c2157c2fe8672823f018407880df024a222c45b80f50a82047c2c6852b0ce5047e092806101e2037c26f84f1072204361cc88c08213046c0788285221e041417987c50d221aa4095812500c2037c3f080f50a82137c09382df051201e4262804f00a2084417085690312195430e8542820b04ac092806101e2037c3f0828501ea150409383a507560b8433985630422013c2ef40f180c203d409581250236049c09488ad10261fa4078810d023e04cc22c86850886041459c8587087e0ac408481b112d50a26348839d0d5203cc03c41058252204c099845908861a1408f80f102561fa409288ad00c203d408d812705ca139c144896b0bd606dc1d5810912de0ac408281010cca10fc217853b0c5a00b401788d90b022562144c125115a018407a84df024e0b7c14482b1087e0b4e33d80b70cf90a26094881302661164221811f021a03c409587e901ea046c0d8c6850a821db4309896f0f56158417981af11d104ce08f810d01e204ac3f481291026018407a8541023643bc09989d30bfa25ac294852711b2012c01689f882670184877811f021a03c409587e90252204c09288ad01ea150408d81271672161c21f8681026625ac0db810905e6132421e87c512d2195c2e4896e82670494093806101ea2ce42c3869f087d047e08680f102561fa40948813024a22b403080f50a82046c09382d30486093c123840308b2246c87f843f095e047c2e585cd031225a4246843d0cae1c643e1804f00a21ddc47482e10756158c4b5411f8252204c12784590486100c12588d905a203d427682e509ce14a4345896b0cca170c0c4410d8252204c07a84ed05ca139c2d8810d12de199408f8243049e100c3458458823f04ac3f4811f11d206bc07881291026018408d8133099e132422181b108b21bc487782d6826703d417284e70b6204344b786650a7604ac3f4811f11d2013c0d78129102601842768125024e173c4ac81330996122c243895505c225a4016830911b20ff42d48580826704ac3f481291026047c47485cf12b2013c0d780f1024a22b4030811b036204c437686f1005a1b5c46c80cd0a5a040422c868505ad043609587e9023e23a402781af0252204c09288ad00c2123409984590886093c3b58101021904ce09587e9023e23a40d785c312d61a0c07881291026018408d90ef0a52149c46c895904961f3416b411f81e204ac3f4812910260494456806101ea0a240c48683091a04cc16881b3036e23644b585290ac611644ae8443074a0144038811f0dda040c36b80cc82670a240c4812b0fd2049445680f509be13c42e1896b0ac625741d280510da61aa403c806302651b4e09587e901ea) (ReplayFast.packedGroup 6 0x1a1407a854102361a4a03cc1270062018404480e1095201f440184430d0a03d408d810700f2210407b84d5154204ac09387d31006093c22180d1005e033a07bc03100c20224070812700f2210409587d30752033e295885880f303d4030803101c2041c09581270fa612a403e8803049e110c34284df024a046c16f80f7074a216c2af810b019e187430f8078819f0384093812b0fa6046c40184a9020e03dc1d2885b0abe042c2b1828f005a06cc2a080a30caa04043df86d7019d041e093848108fe042c2af885a81ef00b40d980a7820e1354356807a814704ac09387d30a82046c26583a510b6158c2af828f02160bcc3e28654811301f403080311006093c22180f50256049409387dd1056120c0518889005a029c04483a50756229445780f18ac60844146804f0261029e09280a3111204ac3ee807d0062018407a84df05be029c1d283ab114a22bc33e867b0aa2157c08240a79006049409587dd005a049c4158483049e110c342854102360b9427385390f8a135423183e10216199431690dc814700c409281271056120c09587dd00fa0184401824f08861a1407a85410236028c21f84a701be0314451408980c200c40928127087e03c4253882b090601f440184430d0a03d42a084ed09be0bac08d82e509ce0b7c09487770f860f8408586650a762d0432285ab0b52022404e823b0852029a078c2e509ce18743328b5e818b049409587dd023614ac06240df805e0ea4065c53909a9028e05180f4818b1a4c45740a389be0b7c169407d8062018407a85410256049408d81270252028c070848301c61f7440388b100fa14b429488a3070222bc22086870e461e4c3e687770486129c137840280fb00c403080a301c2049407188b10252201c09587dd01ea049c444802d00fa2ce42c38679087e2d7c35f8a0080fb018401880a301c604a409280e1100e04ac3ee802d036622c407a854109da0bac093861b0702032c03e804f00a2084445285690ab22bac08585f10bea17cc2d184a5014e031454040cb824a04ac3ee83810252201c01681b304961b1439886d70f26164445785270212228a051c03100c203d42a0812b024e03c406f80a301ee200c3e980cb021e0eac1d488650a4e2162087c12b024e1f4c420802d0366043c03d40cb8256049c3e98841005a092c092882b0a8203fc031885d0266219439187931272032a099c4df025613c4094852700960e6c4ee811f88460cba087c12b024e1f4c420802d0366092c36287310dae1e4c2c888650a4e2164084c44101a103de01880df0bc201840958125024e04a407287d1100203dc410824b036600b408488390a4e012c41689f508820ea4087870702be047c03d86c50dae034208fc147024a049c17782df0342069c412410f824e04ac09287d1075204a4400844109be13c4398872100f60ce418c838f073620c2084c1250252049c030803101ca200409587d1005a03d42a087230f121e4c3e3810909a210fc312864c821324e412580d08147018401880f101ea1504051852d021204ac092811b024e200c3e9882b10ca21642548687036e0eac3918441005e1e4c39887210eee01ec03e833b08fe11f402e810d801a273a084c03100c203d42a0812b024a046c093812901ca1f444008839105a1a1c0db83ab0e46110401787930aea1cc4390807b00fa0ce419d801d001a1a8439d80f70e5a11fc4f440f7806201840928127094e128c21f86d9106903c6092812716d6039441d40df806213b4175864f0c35028e09380a30a52219a051c03100c2049409380e50a5220ea018c0610256049c01888630fae028c0d981b7108619cc07b80f50062028c030812710c604ac3eb81b70ce603c438e8189035e211c2b1887109120e942ae85530366210c0d5884b05a20b540928837025220142a0811b05be110c06f80cf013a028408188550eee1cbc3e187690212213a06fc03101461c740c4812702561f5c0d7884701ea018443181b70ce6158c4388489059e150436a913901be1952083c0ff020e1ef406740f1824e04ac3eb81b3108604a4402802f0a5621b2051c125024e00c408f810d024e00c44318061024a20dc1548129100a046c17284e70146187413386650b62161c21f868103de1164221824f14f22642051c1270062218c094880502561f5c051802d0056009c421869d0dfa03c41418281108e04d4427813b147d03c6094812700622014086812b0fae028c0168843005e21b42968459049e1a144318125106e0aa407a811b05ae264437a910101e214ec087862d0b01043e07a853b024e00c44318125106e0aa4094880500c20bac08d82df087e2d0432284af0b56043c4a0809d04762152078c129024e00c4402884310da14b422c824f08860b9427386650b62184a051c10d01e2049c0188863024a20dc154812b0fae03d427682eb023601ec39880a30362116430d813304ba2ce442789d505020b5a0d8c127025600c43eb80f100f61cc40868863024a20dc1548129100a03d4175811b05be1a14127842f05ae0274050828305022154423884f0476155c2b3810983b213ea051c127025600c43eb80f100f61b043e3873110c6049441b82a90252201403085e10212116421780a10146040c42a887b0ce217fc21f4109821a049c0188863024a20dc15480f5023604cc0d882d70506)) (q (ReplayFast.packedGroup 6 0x246c0708894872f103422783d28447088c481815487171cec1824381896e044a1b9c129024e024a179c32905e60ca44ce8536869310341a4832e86b7353c2888d4a867704dc47786fa8673144c6b84309858619ea179c1bf0a6d0b8628985171b6d0b5e3358602856f07b415b42d58d461c5416342b7801e28641b5873b056e1e32169c1ed058d0b460aa85230c090ade38a82b6859f119c1b042cb8dfa0b2638982c7856e04da162c7372132277a039c1ed001e0f1c0398757211241c409c854921410ade0ac8b0d03a10ac611681de855708ac0ef42a98a421812153c7610e760f1c18e830485470a8c6b042a5803e1a82147c28f1abd0a8e28a8db4851f144c6ab428d8c02264c3024289850634f2143c51b050b14546c742838a2a352a140c36b06b509be35087610ee109ae233836284cf14646c9425d83da2a62127c40f07a5092e13e807c84230e0c55641ef891e0bb20dbd0890e1e421a0c9c19303a106ce1a5832e8363105c1e941af88ce42020d5c1ed0b65069e3ae8a668327083c302418987fe083c305860482bf0d94850413b88ea009a099c1ed0261021e04385bc826309b4234909e8243433c229844d0655046e04990d5013104563ae83c88077048401d410f8a1a2232085c2910e31042600288d2820f14f43064105891a2b02080c50b07f60c5207bc5ad07ad03d600e82b681e3140c40540d18b5a2b9a067c2c50229032e3d389c0818b112c34440a7893a1762051c5ad03c50226287831280fb16b40f0407b89420a9203cc2a30932199a031c47b09ae11e2030c23502ad00c62d3822f03bd00ae25a867a804f137c092812705be03d40308063087e009c33d867d0a760412013c125024e0184031843f0062009c07280e301ea01e4015846102561f442c3853b0c5a159427d882f0ace08440298a1c80f318742c3402b824a049c0308063087e01f4018802701c604a40728801088604ac3e8868501ea150426f811b05be01e416380a3005620f432a87c30eee0e941d5839f105e20e441885510c9619ea015c0f500fa1a140308031004e038c07281250252049c400844300f20b1c031843f0146022438682cb02561f442a0811b00561cb42ba807b105e029c10885610e4620e2053c053032501ee2a08125024e157c03d88388147049409382e509ce120423f847d107a20bc41985550aca1704332407b824e04ac09287230fa101e6092812700c2018c21f807d0062009c071812901ca2004221868501ea137c16f807900f608441418089090211fc41e882f0aca19ea044c7c50a82049408d812709aa1954015883c80f7049c09581250fa2046c03d84d5074a0eac4178563107101ee0928127011101e603e80610062009c07181250252049c0728801049e04ac3e8868501ea046c03d821100f20226240847f107a15a4417407980c2049c0928031004e039408d807d0d0a038c09587d102522004127807b0422018c21f80f509be0b7c03c883d0aae159c46d867a80f70a0c0d782f280f301f40308031004e038c0928129024e0394400824f088604ac3e8868501ea150408d82870caa0bcc3e181b7035e1ddc41c8211074a158c417406380fa0184018802701c60494094812701ca2004127844302561f4434280f50a82046c31284a70556018c41e8481050e19543e187c50eee0bcc1d283ab035e20bc41c85630421018e01382ab006201f403080e3024a04a409380e51002093c09587d10d0a03d42a0811b00c611fc417855f0ad220e410882830bf9018e07a80610062009c07180e500560aac253862500fa049409481271002110c342811b0e4e1f1c859402b824e04ac09287d1074a0eac417855f1071009e03e86850062018407a812b024a046c09388030886093c0318b39004e038424187dd0b0e10fc25380df00620494093806101ea018c59c802701c2161c21f84a702561f7424185b100fa200c2218685023600ac1d287770f520222015c03100c2009c0708125024e03d40318b390b0e10fc253812b0fba120c03e8803049e110c3428541114a00ac078812502561f7408d88af0756032a016d0fd0da900ae09288a302561f742218685005a0314444402781ea018c59c80610062200c09581270fa601e4017802b004e216403d847f08fa117442d89a504d6217a03dc03100c20494093882b02561f4c40180f500c62ce42c3843f056212a42d8807d049e110c342811b00f6028c3d487ab0eee0bcc1d283ab10b621942b1855f051d028e22180898bc6130a03dc12702561f4c0308031100601e40178859005a21040db852b10c901e6092812700c203d40318b390b0e10fc018882b095204ac3e985b100fa200c12784430d0a150408d807900f6219404482cf035e21142b1856110b61c7c0854089824e046c401812b0fa6049441584a900f6219415880a7074a028c374885a80f706dc1d580a680f3018407a8063167200c422e845b01ba2d62031c12b024e00c4030808901c21f4c40180f505ca139c067848108fe11f422d810b10b6217c332855500c600b4068884080c703d4030803101120384093812b0fa601e4432854100f6018c5ae885c81a3049c42d812b0fa600bc015802710b226942c083090b522bfa03dc12b024e1f4c1d581b700f61cc484840cf8256049c0188061011203843e9807910ca12a403e88030886) (ReplayFast.packedGroup 6 0x1e2c37448a98a322292453c00900221a8437448a58a2a4132451c36d19fd13be07f84ee913f0db4657489b8db6220c89048999c72144471e48958a7a2d1a446c515187d212600488488f531ea4768488b8a2a30e2444c0ff01d922161b68a0e9103119c4ca82ce90ff007c00c8d5c8f2b007c3ca487da2060b3a385c013143e1a6489686e10e221c2a43dc38d1221216642c8b4a90f30f7c37442ff86da0bfa43bc46510e71a84896875111090e761b3839c89170f7c245440ba15a102a099c3df026521c630a86c08dd711941e586eb0eb61d2c2c1836290df1454823486d8a2a40f2434c5151d85218e3ae886290cf0ffc0f2819290cb00445fe486387be27dc325413b85be139c172827f027521860cc814490bf1194596485d88ce3d9242dc36d18f521662328383133510de21b81348c1f258430748558a3240da428cfa50a223ea2427c4bb0cf521363f5884b8a2a146481947eb8fd63d7a423c5191ec1211628c85152089210e4008f688fe71cec3a887f29083145481a47ff8a2a408a3f7c7ef0ffe3b0241ec5111f6120ee0f2906a907314447df40ab815603b241bc5151eb520ae00c80ff10561a6241ac1e505a91c1e234826d0d87006407f87070d31180636186008ad307942b448338c2a15f429a81c9133920c6006869c905b0f741ed839c90571b4405a42058c2a083c16b4197832e0812414c019080e44b2413c407085e09020b1c7a702c520962cd880e904309b40ea48158dea2f52409c5111e19203e30a85da8b9b00342e6480d935e396a405c59b0c2a1802403c5151e11201623583609007006c50748018a223db203cc615028a176c03c85d685370d142cc41b98b5643020b1c29b11ee058c4978155028606e415d8ab705cd1ffe28c8e6c8ff3146479747f386d627123f8ca4b02ca050c4de81408fdf14542888e708fdb03b405481d4804b2adc01247eb8a223d8a3c0c53f0f011fa6009801f17e11b0630286010d820cc23f3c2b90cf91f861c6835e8fbb004435047d786d625ca1c5c3d907151f561b690a08fa7006c2e647cd8a2a4012362c5030d891f2e233836b09551f1e60587c58a2230223e1cd750a2235c23e0ce290a2a37b23dfc01b09011ef616189088f73006c35047b78426237a0d0c1a100d51eae0068c9a8f5314547894795842628223c9c33307b20c123c6c4fd1cd51e2e351871505a51e2627e8cdc8617056418547778a2a1a2a398c4fd0e611dbe489830c8edb0dac179472f89fa1cba3b4c38d20091d9e1b58ace8ebb0ccc43545918b220752255c4ab060d1d4e23387528eab119c35087538ec21d444428770818b06cc27f80c48e6313fc6d740af83ca03bc1e1809b019202ba397c4ff201d1cb627e8ff88e4b3c24391c5151d9d1c8628a8ea88e3f004c5c945d18ba218f2262c4c5060d1c161b587048e3b03140d947199e5e1c3e28a8fa48e1b14547cc470b81da02b40ea47078dc603b2382c2cf10d61d1c19989b08df321ac009834b17f11bde5d286f5869621aa377c2cf10d61d1c19987248ddb03fc87946e98ec21cec24546dd8a223c0236cc5151cb11b5e2888e5c8dab006435046d389fe3ff2362c4ff1dfd1b0e30286c1857e242235fc3710d73064440e46ad88ce41d2354c38f1e111a7e1b5864c8d270e242af8b1e870313dc27a83808d2313fc7b0468b89fe40c2344c4f709ea27ba343ce0f0a0a384a2b1c5010ac5073e47881ce8d0310143b8464587121a921c0c381219a033c32246798712215a337c4fd0cdd182e281860a8ce7140c27f8e5a8ce313f4338466f8a0619ba338c4ff1ee519be27f8f1a8cd713f42818f068bbf13f42ef466589fa373232bc4fd09fe38ea328c4fd1c4d193e27e84ff2059193623390c70c970f7c01e463f801e003464c462d8d721bf2312c5132061187e07780e8874b269435083a48c1b144c72c460b89fe3c2a2e5c3df0b9517f627e8cf28beb13f427f8fb68be7064489745f189fe140466945eb89fe14047ef45e389fa13fc75c45df89fe40fa2ecc3710322016a2e7c5131f1917361b889ce8b970c9418f89fe895b010c25680488b93144c66845c389fa32ba2e0c1ed059516ce35e80668b2303b437287128b1b144c747458b8a263ac22c3c5131f5d15d628d8ed48ad3191c21f456580da011a2b1c4ff09fa3f9a2b0c21303a9157e00e86a08abb05bc2a8455b925a42822acc1e5026d155e28d85131e89154e2808ef080e70f7c0394437886e15322a8c23502a915262898d808a8705bc58645399dfa145476644d58e2a1eda269c021080a09ba268c33507be0b161628304899f0f7c265c4670229132623390a8898f101442b44c5a2521cd2261c513208d06f60de82e6896f144c7f544af80421d744ef44ab94be1cd21e2c4670eba0f12254c4d709c2109a253c4b320f90bce39c907713860c32062caad02de054c0aa80c505e5129639c909b0917294c182448988320cba23fc47f1ac5121e1ff81b28907146428a8db689030dac507447f8a22357a23dc0ef01d511e614980a288c308b40a8445982b204da221c46515f910fe09c854f086f1d1437c442fa1260f1a201c33500710f8650281d28757004c5d243a9866a26921d2c75106360d7a1cfc2c30c050e6e0b78154872f0d1c02240e389ee0e5a070c0e10736209c0718898873703942c540e1909a))) (q (q (ReplayFast.packedGroup 6 0x1dc41e483ff07b206cc407820b17d10a363ad874b08ce0a3217ec4ff08ce256217dc2050156047423385e10c961d6c3a5810305190b5e28184fd1e3d0a36004800d06c60e0c5568b8e8207192c3b0871504da158408140ad801a3434006846704da02b417e82cf0e9a1b8c388909901da24dc0ea40ad815a07c41098cb2823b064c2338863023a13fc2cd82d707b2203c3db81e50cd6082c76c411d813a047414683d91f023c9c00f866b0a0609bc0f28197012e02641ff814304be06cc0d4d0cf09c203ea0c9c467001e0bec0d484ff0b36185416b83d9101e1edc0f2866b06162ff40098849032609ba185c1b306960ffc29a830b0ee10b5e27f82d70996007c00986f517f90bee00788628353003c08e83dd07b60a345b78b6d1f02007c10987950cd609bc34e826904ca079c1ff84010dfa1c040d98c4f02ba225c0a681a9073a06ba146c46704da1e5438586f517f1047623383c909961d6c3b0801f0dc21c544ca8f808157081423385e1051a135c0a380ab0012156c13681030d8a189c2b2410388ce09b41ef864b0c9a2c2c056813121e61d5c17d86830b6a07c4375811d02060284222851d153902ae26b84670d161b14055859b114e0f6440787b704163c0a453c2d70996004c2ad468b88ce0f7c32584cb0eb61d8400986e10e2a26542ad44d788ce135c004868b09fe229c4acc2d707b21eda453c4ff12b23c0a345c00d0aca0f7c32587610e2a1a2c0ea826d19c91a2e109868b1eb115960068ce089af119c26b856507be192c265875b0ec2007c3708715132a3d623dbc4ff0f6d0a361028467001e229c4cb80ab09fe0274146419387fe1c4c0c94997801e0f7c09984cb00323652055d01d04da1c2c612816f02aa083c0f881d50e261b94055869c914f003c453856509af13fc2cd846709ae0f6440781e50cd63d643dbc26d133519ae00f87b689af0b5c335428d8c2a166c1e087e50a7a265c1ec880f12720a7c33384d709520a324cbc7cb05ae404a453c00f07be04cc335c4cb003e3d622b2d01d119a3d52102c2050b46265c2b2866b21ba0ddc28184ff0e3a182c5ee83df114e3512335c56506ee140c30583df0cd63b3c00f85cd193115962d1856521ba1e2c1bb864f09fe1c746188d9d0d7e33b2348caad069620ca2b2c37709fe003c2b283df0dd21c5436a81ab1ab11596348801f0c9e003c676883103220dc434b86fd112e41ec4d286b718620564199856500b1265e10285a3132e140c3698ef7001e362400c86d50d321d843ce87110311265e1bb820483130f7c0f685bd078e06240e8495b8a2a3fea3d8c00f03a22044389818f0e72057c2b946ed80323632360c1772229189e36082d78c2a166c136846914ce04c43ad876103ca1ec438a899103aa191c10782d70c4d1b061ec899a8d1709b42348a670eb61d84370871503aa084c65485218fda2532102c68b040a13f427f8503200240e4787902f00e60ffc27b832f0a421b02345c2050a061bb434581331e111bb610284ff0a0614544ad899704da11a427e84ff0dda0f7c4d346ed84da11a43768b0b1b3a19246cc49979dee04cc7fe495b8d2204cc7674205840a40d4102846904da256c1ec83df133640c24adcd9b0ddb09b423486ec840b08141ec83df1352265c5a490390b361854379880f127213ac4ad829f04660b9c0b48153037e15aa4d4c20507be0f64234826d0a2a266c7b08ffd134f33b4006870b186223c6556834b02de23c24cdc59b101e24e40f2864703a6135626a8628932f14547b24205840a0ffc0569001036630d400480130dd2264e4a68cf08ab73c0c0658c28815b11a41368a670ec21c540ea80ad21e508164c9820502ca265c5a487f0840b269c27c83c70eb61ec429e82051e1e40bc2ad837119e10816234826d03e218ac102899a934f0f1c3b0875b0f621f944cd8f0f001e1b546d0499b88d209b431585830b0a1b7c6ce81331a89265e58681f09327264c28a83c70ec224344c687e9129a32aa4cac26d0fd9264e28a8f651d9e11a4136813102662c2c0f28f610c8e26462cd8ae093031964876497f9ffe14447fd4979801e27fa22cc1e508b125ce36880e5016925be01088ac92db14647ff496b82c628043f8496982de011a4b1c53d1ff11d0e232874292c3145c2898fba92bf3c044aec5111df9256e27c830982ae180c30284bb0611166629a81c90b311d0e3a18a18856f0f7c15b4959841629f4614490f80421014487912c92af144c7be49558a2a40624a9c5131ebd253600686a09283144c7bc493b841629f249cc59b0c2a175249bc0ad155d24d671186c31b2524be2888e22925b255c4938f5691ab23540ea492b8a223e72493c5150a32405a48dce231233144470f4913a03e144480c490f88ce144c81a490d9ff614547a649098a2636da483c4692001240e75084cb1ffd23de6f285111bc51b5e36b8e5891e71444772485987be2162478c1531576011a477c4bb0ced21c62cd887091d33cd42888f3886170c2c3ab48e586da016a46dc4d50c55236600c869c91ab17b431548cf919e3c52469c8b72081233e2888f129197146446548cd84da1e52465c5151e41231e1c1835c917700245f3442f880e0f7c2178976916f167486048b38a223df2458c5111b7122b620382170d3244b43688711016a039412048ab803221da3c5c00f07be) (ReplayFast.packedGroup 6 0x13fc4c842658a36249a126c4ff127108162d282b08247167c4db40df8246037a0f4c515184502ce28c8ce2816302cc05881d0835b0f6404b4107833a041a038c6f100e102be0cc90aa815b006434c87110da20f6407f80ae81530d2c29a406b877229fa01dc0a90012003401d806b080a2e0c33c8b7280d702a4007800d015a00ec065816f0736083c2028153033a008462a80ff016a1b3c36690bf0eb201ac34086a88327144c82c40a9815200ec269896f02b7144c81940a98076056c48780e90151056e01d8021080a0392054c03b015200ec269862481cb11a489640ad8076039428d8009001e00340c984ff035a056c05641ad8a263b520c9c51b0012003c006819316f6140c0bb8141033232ac659869f195d064e76784c7070e3b52072c03b01ca134c4a940e5842600842028699225a25cc3ca40b183ca032404b40a987be12ba01dc09d078202a401d80b1001a003c00480e5023a263c5bc411d823a13fc0d640e5816200240078001007602a4072819309fe0994065895c8327101c10b819301fe02d43668759078e1dc41ef8ffc81cb3c040658c2681630394203821703e220ac05884ff116e22c2058c09d015200ec05880e5080e085c41583c1035a07a400988ac83d32e943c5898f172506b638e84fd023b2ab40d9834b02de12e429a844b085102be3618119015e074a072c0a9007602c40d684ff116e039408e8707207631442338b2d20b104766cf811d1b7d03960d9839b07fe083c07241ad815202c40d681e90daa1d4437483df206e119c1378d0b07fe0db4463833083d3367c2678dba835b00ec0548019002636ec5d3878b0196353a058c03b0162101c10b882b035a101c10b81f109fe22dc6ca41ad880e085c4158193002609bc6c441939b2210bc5cd80cb1a8502c6054809d0162406c27f8fff08ce22dc80f826d126902c605480b107be240a058c0191b2500ee054803b03260024007800d09fe22dc0588407042e07c428c8cb68163328410580b0832700ec05484ff116e064c203821703e21464459419389fe22dc0c98f8308d209b43618d62832713fc45b88cd0a2a4162081d069112d03960f8882b1b7d00ee054810300760034007800907be03942038217078e1d8438a81d103ca14644b285030286056e0bb8b7a81cb3284677864b0ec21c5405881e503a2084c65a40b18a06050c0bb8b8c8077056c08183df039a02a404e823d0782064c2038217104e0f1c3c387590eae1d8436690710e2a0c140e883a103d222b4199809d00260cbc196803b097202c421480e509c2111c239894683270f7c0c9801f0032358a0c9c4cb19de2534374415b82060f7c0e680a9013a08f40ad800d00020f0404e842b05ee338c2038217104e0f1c4a287590d9a02d4072894b091e0ff426c847282b7040c1ef80a902b6253c00f88ac82b73d5c00f8902820702a40ad8103001a342c28c8cb28207064c08188ad1efe40dc79286a10a0619ac3a881e50d5a21848284193801e064c203810304de211a081c01f02063d820c9c00f1efe40dc00f875482b702a480d85191ea902a605484ff02b502ae30a84ff02de054c2b5853507724172054c0a90156168c1028193001a003c004824d21ba1c740d6869f170d06b64fc8be5035a1fc2126c0b7049909964f587f117b5064e05480ab040a064c13280130ea909962d190dd0e3a099434f878b130e2f82132c70518810936126869f1dfe032c612424d9df6032c61041938156081405b819306d61a7c0d780191b21064e80783df0dda132a054c0ab0b460814054800f0012064c27f861504ca0934134836b0d5a22043a683d90e22426440788670ee109a627f82690d222fd2134c8f51029093627f85a3042609a42338213049a196427f86911119099613282131d9a0e745f7426589fe168c233824d0cb20994134c36b0d5a22043a683d90e222684407426589fe3bec49d8c20849b13fc49c899107b2079484e4193815202ac10281930012003c00683770a0613f40d6869f193906b628186f517c9064e054800f040a056c28184fd0d8a1a7c77d415b86ee02aa054c0ab015203a627f8376815b082c0a140a98156081405680a910c6040c35087510d5a19bc1bb40a988ce056c1ef864b03da132c3ad87570ec2427c3af86e1211241c43a0871504d204dc09c90a10b7a074412681ad06da02a43b580e882b71d54081c01f0df102b60558205015a040c1ef864b09961d5c00f9071060e05361b68ca882071b141bb40ad88ce02b41ef864b03da132c3ab909f0cd6004c844874104d209945648acd026e04e42de824d035a1b2a056cf55164a2c9c00f82130f2a19ac29f826f09961a5c131826904ca07940f3840107b21adc056819d031a063c04c8ce101de2392056c69d0e02132c0a6815b035e0d9c41640ab840a02ac0568193051a0034004810309fe0bf417d4103815602b4102828d001200340c981031a1a1a7c16b82fb92d6328a081c20501560a34004800d0bc2040c435834b17150a3608e886b0ea60d2c35086d500262ea20c9c00f023a064c27f86f310d61d4c199834b0d4221f4009836b0a7a31120c9c00f023a1e2c686836d11e2313c009826f149e269208ec46704da1d4c37387150fda1a82056c0ab040a064c08e800905f602b417e828d06150e7610588e686170bf42cd84ff08ce)) (q (ReplayFast.packedGroup 6 0x1a843a88457143a0d8c4ac8a02808701dc00c8013003e04ac0948a4313b629443d38a3f008601140ac833314060db4186873b06e61a8c2ac40a5928a109441180a50882037a22eca5108d6298a220c0771466287423583010d86280a180c00f12d504665808a1a81bf282c052c823084a251426f84e708ee003403b80a506da2a44528801901fe090c08c85ad07ae01541ff882b0f46083c55881df03ca21f2052c4df09ce11dc006807705d60b9417782df01be02945488aa514762a4c232893a814b04a41218a5114c602942358816848701dc1218b3312ca2d62121c0770d860c2c2338b48814b01dc5288a55080202940d740df89be139c23b800d00ee04ac09281290b5a0f5c26c83ff07b2223c4e68b491522294407f86c30daa20ac40487df08c6117439d82430602110406f488f89be139c23b84d907b2003403b81250252223c47a8a3b08d622f440b809f210123d600688f492cb11ac361488f801a01dc4478a6291eb01dc447c019139d208e2128945142e25945458b0f15f611ac47a47db82560494093888f104601443ed4965801625924b5c7a3141925963d18aaa884b098c212802692bb0794898874692b30e34515494f803203fc5634475804e137c2738474928f0e0c854406980d21a5a4a2c4df05ca139c16f827f08ee009a31cc2e505de18e24a1c3d9095524ee00c90809273007434e49378a0a238a49ac53b21a1239e2d088e28f9f14f43534077879a281c1e68a3711ce1b241b981e5079a01dc5358937126a0f3400887ce926f0f340958129126e00444ee8043008a05641998038926f0f3449ac935139d01de47386c9079a01dc4908a7514ca132c53948e7879a04ac094800d000a002c47346c987b21b223fac6490fe9239e4738a6a926b0db4539487d8016419a03bc3cd025604a4008801d13ba01dc53747cf8f9e21f2473c9dd0f9e01dc4738a68924f168c30248f5879a2a2c52486c314d51bae0cc86ea914f16ac13e81e28f4309f4051403791ea00da2f2c27d004d0f3649a83cd0bca1e8456588a7124d1e860948125079a02fc3d084df09ce11cc39f8026926b0f3449a88a7079919f61ec8114879b0f34574812502522a240608a4707fe19f43d08aed0ee21d6c3a58af10e670e34135467d825204941e68733158a02fc11a867c8e670f340a387328e7f075c1b947338e7e1cca49ac5e515b9249e28c8b2a9207003c09b467d92062b92212c4df09ce11da1e6c4250cfa04940938129079a0252344c53f030a27ea33ec1cd05ca0b7c013827f084a26cc20d85a90a7e137c27382df218243744be867d0d110f361e680c09243049c09483f30129243e2d4891c91cb001c0ae906a88070f7c20148c7a10e001c502413b86ee04ea363c51716ad10963638319084a049409480bf046a137c2738473004e098c094812501820ffc05f820f0d8e239428d88c72129109627684df024a04a4212490789fe22da363c6c7024e04a404a837307b207940928129017e030410783ff0b891b1e58d86c716ae14445a8413b89be04ea482c341023d23960928129017e030411a842315bd229e092812911c91b1e092812908460302204c40508122d5a1cac4df09e20e5409288a70d8e250c05088be9207145c57a48f58d621a52473c51b14dd239611780be914f239458a88a7164123961c4838f167523362d490dc918f2b4456a8467150d229e1c3838d149922361c68b06908f0bac17282ef05be211a43ec01b003229a2433c00f025604a44d280030666422486f804a82070054081485d880a44b2423ca55103a288a416c20b06e5206622b8263004d0ea600b83a8902b426c83b8904901f169c0ef47f18b4229723dbc5010a691e1e25c8428858306ec0ab82c105cd1dae1b684aa8ebf2aec0254479845a11e41024759896a03da3a0c22d037519a6331866908da126426c41bb82aa06ec0ab470b8a7627ea33fc66313320fb433344518cfa19fc25d80f6889b113422883d28e0b0d1c02342b18b4e0ac2380cd591abe0e1c6ab41618a06058215ec2bd0186044a13ac2750d1d1be63788e97120e3fda378c6ed201611ac74c46ed88ce119475146eb8a1205020dec2bb037914de159823e877b143c0a0408589c602120e5c537077a072a087c5a103fa043a367c01b0d391156069809287db0fb422a46cb8cb214ec59c863d096a123c23946c5844207cc0ef41c381a6070a217c4ff07ea11542cf83d3104a12c4217842c8d57024c04b849b01f51aa61168a348d2316840f0407f80fe05e41aa804a8d172cd41e446819a6a365c2358daa8c4f189c33cc67908ce11a47ec46799fc611ac7e746279d2a3a2c2328e888bb7176c72f8e5508ca394a2edd0f908d611a478245b5903213045ad81568acb3c8c72c846b1e1115867ae8f3f06e232aa2adc4f703c1147628e8f6f1cd211ac7ad451d8a3a11a42328e668a3b217473944d98b5a0f5226bc41b045e031a267c0a3169a01f2263c5ad03bd12be2d381e28943128407d4151845605420e5c1cb0109043e08781e088ab167c1ea444587660cb217ac2f5062910be22a85da88570db41b044018ee2431416742f5862e0bd41ea43b989720e621bfc3150626111c1bf439d868a29b4297430b88d21b0a034d0bf00d10bf627f86aa85f705dc55942d784162482146c4ff0d21042e341810a84d3) (q (ReplayFast.packedGroup 6 0x185427f859b0c020ca441944998c2a166c41284990bad07be15981450286094c0f744a182a60d4c1d38047076e26121f4c36d0edd0a56498864106820a52127c3e9049d0a662d0850b0bba1a4404c8299094108361c6836d06bd0766128823905b208320ebc1d703b227ea114c22904f2076a0e0c197028605140e081188ae3071c0404559846a01845ad80c689e31bf4481443f86e2064421f44ed86d6216a273c4fd1a0112ae22b84aa89cb0f4c22b894289bf0dc40c88ad889bb410c0f68f12814313dc20d80a089af068c08c44d189a238b420c8ffe89a3105c20d8e18899b0a7404a40ad89ee02b41eb44af89ee13d40eb85d0894f001434c4475817a135a218c5b7086111ce259839888c70e342e942618a02425c5828261124624c222ec2b303dd009e01387f08883167c1fa83d28863092430944298c320492204c5f712450ad614982b50231090e11584ff0b42090c27d43bd8e2242643d981d3079216e4314402582a6055488b83bd05760092138c271017d06b60f281ac87ef13d449243cf801200345bc43cd9ef207b479a43b597c60ed460443c59c5637740f68dfe876b07b462342bd8a2a390a08bc2bd022d0e5e0078a18872b0d2c08f437f9d563acc2328ec68117128c1e1843101161caa160c3f305810de6069809305421aaa1b9d127083205fc1784313846a108c18943518a7e19ea189c331065e055c0aa852d124e1ef4303416b81a603020b3c16702d60462180c5a50ae10bd61d6834d06250a5625c8313075a0a52178c3d3094e0f5a177c59f07e20b02176c34b008d0bae17182590d550b9e78a85191da10b961a38445072d0b7e1c488ec85830b041e942d183c6077c87a82930231043e27b9063083202b2013c027021d0b0601382f4804b009c01241bd804e06f214ac02706fd09fe01386a884e3009c1604245804e0fda121c027146908de013835083df009c14a41b5804e13920bfc02709b904ee01384cc8257009c1da4129804e0912093c02705e1049601382ec8233009c17340f187be12aa073c3df219102b6013833109660ebc1e980e303dd028611a82d0813f0024268407788ca0f92032c22f095d01363168108805f1a8439e8326804f013403b83cd09da137c17284e705be04a403280e7085a00bc23b802704c609fc07b80a116562a3459786f91636101c59e912d013e206a050c06515a6137c273802f08ee019427683cd01ce10b416f82e5004e09fc07b80770812049409480ad10362324050873f129502b607384df09ce00bc23b806509da0f3421682df05ca009c13f80f704c60134121845c814b0e241af402f805e248405283d901ce019427683cd09be10b40268077024a139c0948473015a2cac58d8a8d162a101c1e284671036027c46440ad80ca01dc2048021009a1a6484c83c70d8d0296073806509da0f3426f842d00ee0bac16f80a5004e098c09381190b5608ec056802108120e54078411982324302056c07701ce01940268b2b15ca2c6c5468a4d015a209a093c5a9079d029626f80a5005d03c6032804d00ee291c5308a3b115a2952073c4df079a13b403280e7085203c2032c0e7024e019426f84e708e61792093c0650232039c23a818b215d0466280802e80cb019401740f1926200ba073c921005d037e86580b4814b139c490847280cf105c498404d805e0134033800b000a06d44f14067809a00bc5068007036a275a026c02f0a0224843d1804d00ce040409d84ed05d628c430d851901e22842033c02f009a0d0408c404d84e21e8c017892100ce00144f689e700ee0f3427684df05d60b7c11d842913fa101c10b804c80cf00bc3d180659242140409d404d8256049c429804d0fc5015635288871055014628288e6809f004c463402f89ce13c41bc802e808716b41fa81ff0bb900be027802f0302009a017c02f151601dc0278a49025603fc09280430fbe285c093882f009a1b543a88afb08ae0d74032817f1125010e03b802f009e292454580ff00322bec50b836f16060664555800b0d2a1af4021805100a9010e03b80190d321b8c021404f805e285c027802f00ee292407f8a8a80ab2234033402f80ee0f34175812505be00bc007800d00120c0450e8a0d13ae284c3d38a11046e084c0b08199144e280c1b5889d01fe282a029c405004244b2017c02f141601dc0178a3b0032014c548404f809e1f6a021c0ff01ce20644a7402f8086037c017805386da014a017c0a50086037c017807709da049c2738129167e294407f804f0fb6014c1b88b3703322ac483381e503da026c574824b07f9014e36489ce809f04ac092812700a620bc02787de80a704ac092812700aa014c3e8402f80ee00bc52880ff05de0dcc85587db166e064455842ef905a063c2ce8077024e0b94177812903362ac483381e501360fd459986cb007609f4574402f86da00bc0c78639105a11c403b84df09ce11cc013826304fa110401d84670d86291a220cab5108e219c4f6402f86da167441886fd129a1cec3a8812702520dcc85589cf134a0f6404d81e5005e2ae43568b1d156900be1998077025604940949067026e06440ac8a59009603fc4f88809005e1f7a212c36d139d0dce282898081bf037c0218077014a287450186a10d861d4439d8467144216a486e837281bf010c06f4373963a289a06fc263004e) (ReplayFast.packedGroup 6 0x337436487750b8d11361ab801f0ac6003c2fa8cff144a0f7c67486a1139e1d8439d879d06d22ca41e4879f224a2bbc251843304910d5e1ab801b18c50d5e2fa8cff06ae33cc1ef8563001e146c66e844d0bea33fc1ab8cf307be158c007833311fa1982226c32f07fe25d21abc51b0bc5087e27b844d06ae01220d8c5f519fe13dc1ec83df036233ca0fcc1f9043d17d62d882d08bc731ec0878cdc8bbf0e5c1b587ac8b7b006c0118c5c805700ac1eb42758cd20a7c13a429983fe0a6205ac0ff080a02d22ddc4170159158e28184fd1939123628b8d00859b13f46604249891a0d9c54e8729220244e42b18611059a092432a85be8ac716f42dd828b0ca9123634186850b750fe62f482f9054d0b464a2864f0ac60db4398866f001e0b44338801b07f2283c39743f98c9e158c1b6848c85a3193c2b1836d05a2123439742d18ac6193c3a4836d0cde158c4a686fd20f6063c38987310c9e003c27a82d102ae0634107826303aa17d44a1894e85a30fe416885df0be90fe60d181a50cde158c007894d0dfa04dc0f284f70bbe17d410e83f90231177e3378563001e253437e813703ca193c39885df0c9e1cc43378563001e178c23386c700761d8c3a8865707b21f7404b80d312951d26327856306da12343a4872e891b193c398866f091a158a3a4c64f0ac60db4398866f001e1d242efc5df021e253e56786568e93193c2b1836d02b2054c0ce8155041e1cc4337800f0bc61b1c3a487470ea213bc83886a10cae0c0c0088333122a252a363c46706ba1b1c1c1873706624264882494d8c9e19bc2b1800f09ee1ce483b90a107b2253439786c708ae0f542ef84670bc52536398801d0cde158c007869c929713fc27e8c40928b13f427f8cfe928708ac168493b89ee248e00787418d2e1a843a585dd8e762c722bfc4070afd15ce3a081de856b096415a450584a60964263415f8a0a17742b983d902bd24861b88191009a1e9247ac16702a5239e27b825504b6077a362c2790d8a046246dcddf1caa1b0c6a3468d845a0b460dd84f705a22adc0ef421f84ea1a3410e811883e71e1c08c81f3043e1a32464c33307060caa0bcc179023122f6003800b16f9223e447888d803e2232447c88f1a2a00545c8488f8036006444746b3803e006c68e41138d66044c2608330915b097c4da489d912e3ecc2358fa0912f119c2348faa91270044164488f80222eb2446c01900262e5201fc75304da00fa443c21710550b26001869d21120b22062c4fd0189219e7f785111fe9216e7f585051fc9214e0058c5a909f145479f48478a323e3a419cfe10a223f72418c5111b0920be7f885111fd520b60c8887c904f145460b48258a2a3bc2411c3651101207e27b816f0736112415d81a3095a034c06c823b023207dc1fc460586d6286418183d906661e5a015c6151016181415f802a901f0dc44d247418526078a2d9c20702ea05cc08c445d8a0607ec0a2c62d1566203c22e8144887b002c3a0402d887a00b21d4c009075110fe006843e852300142d941058522041214cc3fb0531126627f84988cc3003c18245d589fe209222ec25308b912f630a859b09fe175414f88248977181425d8602840f081c33082688953144c73f444b8a263aa2213c6090c0612a421384bd0896049240dc5131cd90eee1dd80829033064444b459986de1194840452f8b3214ba246c00f11211046208812482fb146c66e4105820a12340be47f79cda144c73247e78a2a378a393c12b1365102e2058726892f125c6ad447d89761f9a045c47d0115125e6968d531a2a00ec6aa4485890a125a3cbc24d0f2e15f2364c41706551a460f68191210e002c3fb404b86a628f4360817700950816102822d0d9110b6258842d09c211da298c22f0b4e019429884fa8bd31a8439e87510bd20a9a14bc467165908961198225023107e60fa81f90231026e0ff869107ea037404d8495052d18be46d824086fb18bc1be48178e72426c24541718b4a0f5a025c08f009504fe0b8813e90130dac07347e386da03c23efc20b01311f6e2d5827d03c11f46069804485df142c17743e3800e2382123c6b520e2016c18380ef163103360c8836f021100b612383e3005a03322aac49d0aaa199a274c5ad04561b240ef442789b613a421341c9a0de07ec0f7868c82f7185427a857d0a6a07240bd47bd8b4a0dca3d3c4c70d930a4c05142b98c0a180c15c884e85270a4c87a81bb0d911e8e28082c08f0f07dc13a476f8a0607ba3a0c37103221eb4183473f87ae0f541f5c41307d60492368c36b22060d82365c50f03f607bc0ef46c9956e0462363c303103e0d72354c20f10551a96197878706590a5628082948ca716b416043158a160fc418a4327866a002400b832706c60ffc22b830507b20f4231cc0d3017d18d60f688de84e31a8443c420381a6025c104820304e1126e0ff803087fb126c1fe462d83f6441a30cc98f079f003c1e7461381fe43ea303c513181117de1b5846501cd12860b784a08b67004403785b30d29031e07e83ff018d17a619383c306c517962d386c5056208b43a081e3056a055a2e9c4170ba30f5c247c3d306620ebc259848f089e0492298c4f90662182425f82b90c69125e2f48652853714d414d8530888f140417ac1b3147a1d945568447092e12e417a812481631b4438880b08b6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145474742c586ca4472071c0e30832124489342b58a0e238a09dc3ad02750ac6069908b0fa10a6e2eb8191192109fe1c4832684f7449c852841909822bda12ac18f0dfd08f620c848e846711c42d48373047a09f427b853f06e6133c38582bb0ace0632103c5171d3107ce199810c82cb11c413e827b099d04360ac89148197183c45b40bf87fe240204fc36d0219024e06983790126025c841818c80cb02fc48b80c2804b09540f9816504aa07cc01281f304aa103c744827f00ca3aac1038e97019605945e48551013e3722103ce8900ca3aac13f81f304aa032c1898bc90c323724009859480cb3a2413f81f300ca081c74b406584aa09fc03281f281630f64058420784aa14340b18bc9066a18642078165098e15441628dc880cb059457c84eb037e08cc10340318aa20184018806502d20ad20f9c29b052a07ca122c6150b36140449882b1073a13ac20e8169044a091425e42b18c8224c425c83410a16054c5828535145a0ec4214824506ea0c3a14dce531d1209fc14d8eab03e60d340ac837c853707cc744829b056209542cd8ea7001e103c30a84eb037e05a411284bd07b2129437e87a5191108961128119073e055a14dc2b103e609540ac81bf82a615ac30a84ff037e0a6a158c255081e0d3c0ac88951d560df474b816f1792100c0f281ed056239e21bec255081e0b6c2f28e78869f225475581f3069b103c12a800f02aa205c11686fd0e260b4c73c42db87be003c0f684a509e109660f6835084a7166c30a87e502f61edc16d825304b212ec301826906fa19ea114c10107f61f941a7834d223a093425e849d0aaa04941be8421101507060fd8229038116ce19989148b2b09c42074207840e16cc08c85950ad5131e1ec820b0ba912d60f2844b87b21752050c5a50c7608d405081710c1213ec25a863320f907be0fd81ee885f0cd4330440f898e07ce2258e9680ff103c09581f301a601fa04dc09b03fe10ba247c59f091e18da390c5ad06e513d620b83ea84ff09fc75644c79d4a09fc1618eac86a3001c0ae8213067509563908e6683df131c0f7807c8093131c03e82b3047e094c12a8048858716942e9427f8a223aa20a7c28d1782185427c860f073a1cc42978e4f066600242e9827f1caa393439f8169029e055c1078225097a0f6425283050e261cdc0e8909903ca0f1c27a83ff10e1053e27c8615029e180c25d82c306a11cfe0a9905d0ad51a16146871c8ce7003440743ed88da0fb2307c5b10ce50ca61b5832885270a4c0ef449f9ce6370413e806481f7127c07d44bf88320f42259cb87182a0db461644279646025a1e9c4bf0ced0d0e34281ed03d6183a19ec11701810ca62d284268223027407f811111690bd631382f50df1074e1b283d906c243148924129926219041ff838311d9048e28583f1024604a4187412184da074a071c3f307a60c441a180e307e6104c20c8311062e0cf419484f70e7e049424a812087a70fcc18b84f707a50fae2d685d0867f0fac39382f10655038e1f3833f01c60c3a248c74907e61244259910c8c5f19b431740a7814e199c14f88dc8e930fcc1e844f3a0324034324901480eb0fcc1a1874912e20c4403a84f709e50eb619e83ad061d1d2619e8311075b0eb44b3447d93de11f44dc4411883a1042398c3410a0214ba23dc47b013117766fe8d6901fe39da18ac3410629171e27e8593124910560cc88dc825716a4092812b082a0f5a04dc0d3013512ae31d841b07b212ac0b8431b8ea21cec1af831b060513963a885dc884f105c27285c6819f033c21347298b4a0b02042c0d3122a1e64022829d038e0212081c00702051b261a181008d8f371400c8d308d0714646c241218132048404a46718032007c696466f801e1eaa334c5191b51086610c882a8caf195c005800517b1195e64a800716fd096e007800917bd048612d81208cab0044895461182ba240a2fec3cf060515a62ea85690499175e1b5854e8b9738841ef8e1a854f172c35082a689eb167432d85d6895f13d42d584af014509ee27a85ab04f6028c03e82bf095f12bc4f245f59dbe394c782803b1bb90a06140817d06da0d722f1cea71c4e3e8c01d90208b87006449d45058a0a146428a8d068a0b170c65a40b38a0a146c0594505996a145c654413f832a04fa0bcc50502f1170e2888cb08ac733542888cd089cf31a42888c64891b068c1398118810f0f7c043879e889f191c55343fd81a60ff2226ca530cc10b360f2809882fb13f40be8ce883630ffc415417d89fa113c166817d091a34040d8844c891b1464166c4fd05990d5e1ef840712e90b361ab82cd195e1a34273851119f905f60be848d0bfa1e2427e82d1089e0d5c166894318f6027c5c3839b045a145c273444f89fa113a246c48d09ce13f428b8cdc891b05f41028357059905f62e184fd02f90d5e27e8563091a2e1c2f185f5195e0b440f6815d0676084c1ab45f585a2158c0f682c9091a2e1c0088c628bc712345c380070ac5123624685f5195d12362b18501199e003c2f1866b091917d62b18501199e003c2f1848d05a216c438e839b19ba083c01088de891b0b442fa8c7b0b621c740b78cdd0aa212322faccaf06af0d5c227c501199d0ff604b8093089e0ff22f1c56303da0b42226c44d0bfa0d5c00f8563001e1a843a8873b060a0ccc28c8d010a36) (ReplayFast.packedGroup 6 0x6ec0d28065115a046432d820904d10a6e18980250a7e053c007878b08f225f414d414f801e370c73e87671a5d032e02181b9078201cc0128e510196176c2498e5706d6039c0a744939cbe225472d8859001a3202065c043004a09d472b836b0195053e72d860f029e1bca13ac0b7037309d40dc43a5803a0e9213ac51704e907e619a85e8824f14ec2d5827d114e439c347821d024d06e636b81b903f23a820dcc1b9092514ce00888728927124c74944ed83da12ce003889288f305bc224871d06962ab427f8a388373010c0dc800f00e6009423c8ec91a763b04232838d165a23b42438bd088f3003c2888d3711e232345e6836d1529118623284628853268c11587d903760694246811903ee076a1abc407002644b20dcc04300e614fc007897d08521c740dc829b0f163a0c2888e7e8537009475c8d3915522f3a0dcc53f12fa003c012829304fa06e434781e508c20f7c23c835705362a0c75d435786ae15fc009836b096511e633284ed18da11b60c8913488c33ae469c8bcf191e0dac35c44298a7e25f413d84290a221182214c27b0a7e25f42148ebe88c33b143c58e8288531e2c73f40cb8196203213dc5ab21b9010e02184291d1601cc72a802508c2003c1898dcb0bca39ec13d8eaf06d61a145e58013141d09ee44a8eb304f634d2230c58b1d3110a62148555008510a602180730586009421080a10b4a11b4230800f08f200843a0842888f33734299874088c3003c74d8dc70e82006469942b9845a11e405182b904f2185c08c848d02d211822b4c58d1d0d155674782c30a263a1a29ac1ed059114ce010801d1a2114c611688a68143106c050446d85860fb63068e50852716ac11582930f5d0e5e23689c684f707b446c82ca824f09ec0a98127031909ee0d186890cba0462021c043040f075c1cb41cf8dfa1c4c0e7890283f3144474e41d78a22145c74e404383f201cc0eb86d7040e3a4c764800f04f63aec0218e8307da167c762864903da10fc64843ed804a0dcc6e987410537006469d404384f63aec0128ec90eda1e0c0218ec50c920a6a13dc00f09e23b142988e8303da34ec13d820f0a660fb46e945339a760094760838d09120ccc1f48c9084f713c476285311d0607b40aa827b073605646e98bd11206212437e45318b5a4362054c16f015113c62cf90d8840f081c249c5111d1d081e03981d70dae009410384930a223afc75b8ec30c921db43c185d703223232249c00f004a167c1b985111b9e3adc3a0801311e22f32021c4ff0085100e2cf87ba840f1b5c00790d90b3e16b42888ebf1cfe34dc0f682071cfe373c10b83ed8032237a103c025224e12241c1833307d23232021c0dd0086124c51441d783ae081c0eb86d7004a23341f68e931d763a84007836b112234ea1f6c6d703ae0fb428b8e8687db2334012800f0a220fb41b58402883b00443a044039d3a224469b43ed8a2e3a6a103c2071d690e5e75082758a263b020ebc6d700e6009448381d703f33ad42888eb083af23340bf871d03ae3a4c75d8dd317a2004c49d847083af14447478511119a06d40078ebf1cfe3adc0f6836b05e60b2a0dac53f04ea092c0eb87a081d30d2427f90e707d606d41f68413065a04941d8853302d207e2039c02500e603a420183971ce604a43fb440380e6392c731802501d21fbc1cb8e7308ca003c2018e6f01e20db464144038b364364735834f0322320a1d6c33315dd0e5e03980e90fde39a420e87f681230e5c04885be8313105c43840e98fde01cc07484c71cc503a603987ef0b46392c012800f075a03a473783df0806398405b8e6b072e1cec39b87152132062224fc5a321b5100e30e81b9093e1e341b58671139d0eb603987ef1cd20ddc2dd87f684a70644081407380e61fbc201851509e2131c72c82530759074e51e81d3074d143600a88e484a70094482844704a604a47428dd517a6096476344f18a2a100c03987ef004a169c2638e59056a0eb475b8ec3120a111c6e78bcd003e001c2cc8c8c898f14041bb44a5831e21f2248c7e507460fec25e8555049910a62898eb6880701cc3f78515075a019c7584253888e0d0412942b98b4e0ae40f1430f8a021ca2039c073061d0aa630a859b085101ce03982a90fde009436c800f0806129443484650922146c74f80f1096b0db46434491804a14542488ebf07be44943b087151cfe06ac6e744a5875a18542cd800f21b20a3421488690a2a3adc73f8bcd1b9e1d0c25a83508923108c0d98ebf179a39fc0ae82da8853151c211860088071b640128429001e124443484650a2a3afc2018eb6892321a400785151d6e1d0c1ec81ff0ba910a627e85a711c5100e1b580f0855310a4201422f8b4e08bc211811f055214c2214c07308521fba015c5a5083600aa214c41d075910862d290d8883b169420b82f1162101ce039830e881f1624199857c873f002c64241898e9e0622039c39f0db201cc1d642a787be0a9a039c7ef016e009428a840f0a7e25f475f8eb71cfe0f7c1b5807303da0ffc87181b302ba2f32207c7ef016e168c29f827d114e25f488389e50bfe19d41d7893c829305240a5833a873f0e7c201c5151d610e7e1cf83ad8a36145474e439f8fde0df62d185d286eb09d43e4434f86d6003c2b483d90bbe44d432381e504d10d3627f90e107ea0374318824c861f)) (q (ReplayFast.packedGroup 6 0x3f0c6668fcf1afa3f6c1b7804d1826064400d86cf00061bf435a87a500b2056403682ec86770cec6658cc918b6006c3aa433b867635ec6bf836f032210241678103003e1d1c5cc8d190d6a422402d813901de079422a433b80361a6435090990ea20cec1d08467081211347c58907087207b47f3444d8d3242642d5827d03c2079421cc3cb07fe06cc2868c1488130dbc0d743a180363f440c8906703ca14fc4be8fd503da1f6c7c3433b9f823f14233836f06c10a2e086853b051635f400d8b091fbe09ec7c481ed11be085424f8fe085170434145853b09fa4384341428b821a006c14587550d9e1c4c00d827b1f0e2c247ea81ed035609744728e0b1fae0e54608428b80361a843a88fc104a31ccc7e3410d87420434128828b18c2339c3df8cf285170a2c62f8c630d3e241c633428b80361a843a8828b0d5a1ccc67e428b80361a6484c800320e2122c2f442518b7e0944233828b04f63164252833b09960f2400a876116e61c541ca8c69120e0974633433b87be2c24633428b80362c2434c86a121321d4432587331a09094628a8cea821b0e84226836d0676117c0868da30322040c5cf81c7003e347c1ca8668838f12d4001410d88be071c1b6861d00361b3c07889a50dfa1c4c3c183330a7e25f4128810d0322175c2dc882c821b3eb40f681ab11ca240c718810d186d094681f836d134a10e40c885d720ce0a2c24241c78b561e1c2048da30322040c5cf853f04fa229c0f0839313ca09440f282bf023221f426f801f0666347c3e881c7122910262d5836d00361a844d283330a7e09f445381e10726279412881e50fe60cbc472906b081230dc0ac81ca88bf0db4233897b035e006c00a853f12fa1bda19dc36d08be09ec2de8d6d141e005400f8b9f1a3e0e546d48907042a369c47f81ed0e260cec39c81590b660c322dec36d1005117e0a3846712f609ec22f81af002a007c3b183d9161235cc5d28d25072a034c3cc8dbb012e133407c870301f608540ec893e88bf006c0d7444d8ffe0e84226801b002a1acc5ce8395089f14646cf444d8742000c34c86b520e24264226848b1b3a2c242e6444d80061ad422681910b7a1f4a226c6992132000c838844d0a7e25f422f444d8d3242640019071089a0f7c58488550b46113a2e6cd99032217342dec5d920ce0f64166c0ef0599117e245902c889f150429d864f09f50826350820887430e8400d8015003e16f46c48d8b1736346c1b6846701a625ec6c8876307b2133458484e31b1a1b4419982b087431a843a883a1089e336c2158ff6889f1a6435087512132113c66c864b0d5a338422dcb0919b9113e350875108561a6484c869d0f361bf422f8f9308b6113a22fc03b1c320f240f983df1ff22c247fe445b8d3242643c3870307920f641ef8ffd03fe02621d0c6a10ea20e8466d8d8b1fee102e10690048743115c34c9099000641c434e879b0e261bf4233845f08b62c5c5898cd9089e3e4c01d8e1903e63fe45848ffd07be1e7c12e8aef21420e84219840a83e720643d2880f03e63072227c5ab0a7e09f40f083930c8607942278ffc8bd3241c67645df842620aa2dfc51519e9165628d87cc809b064402688188b1b3bac01d8dda8b1735040068c548aff3bcc0068ca08afb30ec3f28c3c8ad334943f28d2687870f641e1847a8aab079428644b5a0ce079412341cb8396011a259c01500362e62252cc590076314a249c51507db14647f6415f8cb2057a1dcc1ed0a190c6e00a8b9a836f06dc09c42c98a2a3f1a15bc519203506fe80a8b09201903c600d89ce819707b4416407383da1292021c0f1019601cc0218295056e128401283ed077206fc2c584650a262f346e78007002e2172065c0430a021ca406541b9808601cc06582950bca06e215bc04300e6128406580f1004a028418982c9077212842898bcd1d62001c15b42c980e6032c05080f106360b245e043b9978e3a743788d33000e2cb218dc0250bb62f0472c8b2d1a55075e280865281e303c4263804281e30e9418d804300e60ee429f86a7094203c40f681d71a7612cc5e840f181e23b121dcc3b90a7e24ca1dcce770a2e3a0a1d2c043098e010c29f839f8d4e0984498864107620ee218dc0430a7e1b5c184c5a312390b260028c80840f166c30a8308837f3a8c2898ec2837312a473b40cb8196081a078c5171d3d032e14a804380e6009402183c10372032c07886270ad20c4c72786c7073e21ca078c0cb037201cc2b4853f0b46393c18984fb0d8e1a3473a80f1059207b43f28e9081e30e7c72740cb808606fc078800f0196009428982b79a6e3b0c14dc389003a09d623290a8837f03c40658275004a003c2898eb71a6e06ee1b583a4829f0dac18d40f18c1a032e02181b9004a032c00781bb0536053c74d86ed06d603c474f836b06c21d1c838877f0c09053e01281bb053601cc02181b90782032c00783130bca053c3c582b70b3613ac2db88710c2a06fc19683ff02d20ccc112897906ff0f6425e429b80e6010c0dc81bb0196009414d86ed06fe225474f437f896a039a14dc00f0782009418988950bca0a6c3c582b79ba20dfc69c801910e50a6e74288591d0108263a8842a8377032c02181b900e6009413a85e50536179473b8e9b03760adc74f41bb9a663a6c00781bb1b8e0064350873b0f0a18120ddc23500c2) (ReplayFast.packedGroup 6 0xcfe19f8f8c86d319d4405406b957a01ac2b54355a1c208da1a6c1470a36243219fc5111f1d0cf681e860520890bb6350875106da274421542dd83da05220dbc1ed036d0b66199877f0f2d0b260c88371038d0b062638d92857f1e8c80242a5802a2e7a142c97d1749041600186b50d421e141b781910a9e419c02d81ed0209093e03980428497145428d8fc684930da412442378a3214547dd421f845e21320f9cf8d02571fcc7da4103928e2ab203fc519174d01ce28d810300e601fc1428007002a16a404d88cd06e604ac0f9821f0d42254437e87130a3208dc6b38d8503560d346c14237800e16a427286111ade36c40f6834d1b5d087e68c87411a4107ce081807300fe0a140958d6b0a1a14640f68d9f069a3672095c5a906e623340a3816480ff01cc03f800b16e601cc081800f0b5204ac04d81b3082e1a0a095c7a31af101fe039810300fe2e6c0a38b9d0b52026c466837317322e84447874081970fd46c8407f80fe040c1cb80730b52032c08b834b155a06cc46683830826103420b812507660ec417681591096241c1fb847d08ae0d8c3a3875121120a9409b8d1703da3492065c5a90f4635a46c48d790196346c00f869d0e821c4c6c681ab16123642065c5a90f4635e46c4839701a6093c266812b18ba0f641fa835506da364448a81ed02b2438a03fc103017a01cc0a3807f019623340b240cb817a01fc2d487a31af2362468d801f0e8223346c64073819601cc081800f000e16a43d188268197146c11b801b00e6040c2d487a3043e146406581f30a7e11c43dd850d03da0b443a085bb1fe107ce00d85a90a7e11c44be850d03da07ca065c01b043e146434e86fd0d321c442d4824b06e614fc23887bb019606ac2dd9036849716a43d18fff1f820d3430881ed1ff9087e2d487a300361a64388824b03d2233410f84708503310c3a08c18843f16ec10f424b983a0dcc5da85df03560ffc2208c30846f146c0818073003616a43d18281046e092c38688cd08e216ec15f8741108d0afe28c8fb885773e343a08fb48497155412542378b521e8c140801b046e2ffc4668741180d08de2d48147046e07a2140c70f00360a0434e86fd067618440f2824a850316a40a38c1d180608de466837302cb0df40b2421f8036146409dc8a50e82066a04dc8cd0b521404033834102760fc41f38261067e165c4ce864080e7040c039851b0b521e8c0078519013606cc20b819b8a2a3fb204dc5a90f460b22039c103013601cc28d85190b521e8c00d86990e221ee439d821f03361d0411b81b307fe105c2ef8e14846f16a43d18e091f9606ac1a68fc8833714642d487a3033623340d984171149066e00d86990e2216a423888cd0e5e06ac0cd421f8b521e8c1cb837301a6093c266812b07b2136c19e841b1f961f5467141f39f921d04168419b9c121d0470e4073820601cc007800b0b521e8c66540738136040c28d8072819707341e28651105a31da039c01b0d321c4429f81cd033601cc70c81b3080613441e28a9880e716a43d1801b0d3a1bf43dc873b072e07341b980d3049e3f04266812b19b20f641fa81f32142032c7fe872d06ca164c03990e4833714542ef83ff03663fea04dc51b0206026c007800b046e066c03a8cb8833714fc2d48147017a09f4453821f0432133c16c82dd05760afc0c6863d0336159c160851919a908de65d853f0b52229c66482ef07e608dc2b789f306e9087e2dd90ae822f16a4831841901a608642378116843310640b5409b8206026c0e5c50108e105e6257807c8137040c10c85a9028e14fc04d8373119a2ab40d9840309f60e0c20b841302ca0e5c23e845702f20a0447c8f8c82f3006c83f409b8206086400d809b1f0a05e42ee86950d7a26ac0d08f9882f30e5c2d480d3049e04ac266835519760f6448a87d106da0c1c0ac806d0e6a438c35b81e521d2015a04dc53f0b52051c05e824b04fa229c04d878700fe23344f282bf099e05e485785f90bfe087c0e583550e4d01fe1cb85a900fd08664ad85a9028e0dcc46681b307fe105c0b28dff04323ea203fc0d30b1e01fc0b543978b520e5a081c51b02050a2e1d3828b1479040e081853f0016003c0a3851519a21404870829512590cee28a8fd284cf14647eb41038a36040a12ec4670d25094e3b2828b12e1043626583d9062e0d940d74103821a097408182671b16368c1298447173d094e1298c6084cf040c12e810d0f9a111c43685bf0ffe0dbc026888a8207097408682670206111c1a0833b002a21ac5ce433b8d3242641d0833b18bd0e8634c909907421024226c5151b350e8619d8d988207362462e8d8d06de06442048103003e0b3c5cd8d1b0e8e1ad484480590f4a01b40ac88ea84cf0974086826700361a6484c869d0dfa14541d0833b19d50e86223833b20562064617426784ba099a065ccd91ff23e4c0658ffc84cf006c28a8cdf1ff61024806425d84ba043415b884484bb043412e8267074210e61a0886a87430adc227426784ba043429d830904cd0a2e1ec882284bb043400d869921320a2c12e833b92921dc212ec6cf0e2609ec12e42b78b4624d212ec5070a7625f487085151f4a40cc12e90308517256c00d86a10ea21ccc36787130a0e14ec870828b09960f6451e8b09056e3e6412e81ed0a1a309a145c53b12650436086828b0676))) (q (q (ReplayFast.packedGroup 6 0x41e083856b1f05041e10b824109de098c08340e9910a320a056cf771aba15ac735404f809e04e44668479013605fc2d480ad01d206c40da8d1305022eaa0dac0ad01d206c404d8043036a35041428eda836323340bf8d491bc23b8c14281b881d302b40d88375119a026c0bf81b501d237ea1bac8cd02fe380c1028898836302b44668479013606c40da804306fa006452b837486fb23346b380e9840a03a21bac28517fe033465c41b58b520b0c3a088cd08f205fc1d880e981d206d20d8c0ad119a0df41f385b1036206d46b741b187ce16c4466804306fa026c00c82851f7214440d8428587d61e9c1ff86a8836316a40da82ba815b233423c809b02fe16a405681b11a262eac6f08281883a37620d8c0ad119a11e404d817f036234645d8853f09da0dd20d8c17f119a11e40d885a905861db43a086fd0e26117c163851103da0a0469284ff21810a060bf85a909b506c65db84851a4102b64668479013605fc2d48281008606c414284710b7602b477983ff042e14ea142c36b09ca283c36a871e836335241be8f1d08e2085c0d880ac85030b0c483845500860a144668479013616a423880ad07fe133c00c882b042e3fc42768280850b233423c85a905861db41b584e50e26283c36a8013174e14fc4bb828488ab233423c809b06fa11546bf8c15090b11c427682d088ab241c22a84851b62310c2769050890b085c16588df109200645d0445583da0f9e1688470827304e402788cd013605fc2d4816507ce3cac3a08f328273013c466809b02fe16a409c8dd71da63b2c2de8d3c8273013c04d817f119a16a422a853f12fa04e222ac8cd013616a429f847112fa11542dd8f491eea16f46b14455842e115446f81d1003221fc38a84e51aa911560e68511079904e66fa8de91be207b427286a30272064463840798b3601e221dc00d0bb1049e2988126868b0d142e3443184e61b12175c25f05d510960d2848c814f127405343cf879e195a1fbc43b08610d26096824e848f003412340798a0601e2182cbf70a222fea12bc36321521d3437187110fd9048e136877b0e11013e027825700ce048a12bc931009d04ae23590a8809f1214027825708320dcc198832f075e123c0d985a507060ccc2398399008612fc26083d9214a030406a820f03b2023411c82b301c223a40958ed903da3e02095c305025634f2182c46b04da1c24854874d00221c445ea908717f10246324809084af1214027804304ae354c6b28d3d1abe09b42888d63082e06240d98d61111e231c5ca425784ae105c0d9888f060a37e47be846302e3115c0b8430588d60c141368965095e42a2182cde708c63cd212bc54f11d209b44b283f6809f11f4021804f08320cc419783af062606cc1c183330b6a11cc12b90a5097e083c1ec83051a7e35446a786db1a950c160958d8707d231aa12bc419065e0ccc1988383091e0ebc2da8473214a12fc10783d904ae0c1477a8be91946004421243058e121d1c3a89071060a1f745ec42578256164c18287350e761d2c38a82570fba23fc62742579f7a0834663412b8e121d1c3a690710e221984410833e809f013c161812b1a7e344c6a88d4f1a9609b4235862e8257013c1a4812b09ee167c12b80a9089e11ac2c7859704da25946f18b2d175504ae86c84790256113e2b38f288257163c095856b11ed013e1a4844f08aa13dc2d2859f04ae02a40278d771b7e34a45d48dbd042e004c31a404f8f8609b425a84fb0a222e9c0278dba89f72e8c0278db488ab436423c85d3099e12d4283851109f5113e1a4845509ee16942cf8257015216e42d985cd089e1b5400c87510d3a1bf438982c703da415c1068d0c8b9b20e47de45b388d6165c13689650b662ee42768e408b2f11ac1d8859708c6283c2dfc36d198516e62c7859398363e442768ff288ab436423c85d30b2616e422a86d50fe6413c288905288ab115472245bd8daa13922dcc46b025609b44b284db0b6714445968bbc89b72ee420e84da825711ac2cb86d508c604aa2cbce070a2238122c9c8670b1f11ac2c7826d12ca2ec45968e108b1f3e342318dfa8ad709b44b245678a223c8a242c1d70909155623584628a9f22cc7c144858b5a174c242847f0b5a0dcc25285ad07ee00642a7851121b21d047ba454f8b5a43643a08f70890b16b41b983eb05861e9c1ff820f04c21214021835b105623da29dcdd910563502242c2c30b5a0dcc0218485096a0b0c2d684cf0a76144486c847909f736c427d8ba68a7716b486c84790a0f36b45d184fb80261d02267c8311b0112163d3820f07d60ffc16185ad06e620ac283832d0706285451484d907b2133c2428e1721b238fc1b58a1920e61f82267c7090e8e41c42678a1909f5141e1f583ff0f4e083c41582c30b5a0dcc199834b0a0e2efc70b90d900221d0471f450788d6133c36884fb89b6144486c8e3c89b7436471c44cf9c22144470a44b59a46144469344af871a37ca1fbc3f71be512967a485111e891216722882b1b7111f6033826088df006438f445f977a004469344558a22392212bc61b04ae4192227cbbf09da391a20dc98317610fde2888df687e323cc77343e79aa600646f343b187622e5c00c8bae876300440098d1684c324c4091c6410826285452283990762048c13043a197be001464d437592fa384a1aac53f06a9) (ReplayFast.packedGroup 6 0x83c10b832d02aa055c819903b0a5606940c2826d022215dc457417f8ba2167c2e08165a06e144481840958e2a1a8c3ee82c703da0f1410c8c30811f3f4c2888fd68093011c0b2804902fe023a024c043008e03a416180950e4a01241ff809500321a74389824f1ec63cbc22089771ec1059602382c302ca01d20b3c5111b3505962d483730ba2011c0748319008605942d4853f0ba20ffc4158055041e0e0c0aa85810659059626881178a2238a2074c63f1996002c77640959ab20d246a2408f9bba093c6f64049905601247b182171e5d01d66cd804f8a22367a024c3490a323c32023c47d034201d42d685d1009e01d41e780e9017a0864023841300920e6455640498586138c1a384770092136404782e4808f01d42d683eb0ae610342098227043a011c1cc8125065a271c1f78495012a026402081f709ae054a023c5ad0ae6089c271834714520cb426c83b3008a011c04781b502cd03a603a804f079e0b0c3c3839701d2045c0b241a1827201d209dc1a1183103a62d683eb0ae6439c2068413043a23d40b38125037a1c12071c237027501d6161807481373bc40048be280eb01d404d80e3131a038c03a83970b5203a42e8840d082604941a3832d076625a2074c075009e03a40f78349104907be765800b194d03a6006850481c707bc0744075858601d412a80e3131a09540f7c98f009e07bc1404283838a00146424281809e09860b88bed000a329a12ac25500ea10640d9425580ea038c074c3cf009d0236046800f00122f5a046cedb000e2ffa03fc90b01d101d614a8075131a01d4046804f131e0954341800900fd09565ca80091aa901d612a8075009e02342c5800f10a50956046804f08fa09061208b93001e2e62120c0070012350211cc239000e002c5b942399726001462a4237801200345be413b97fe001465c408d811a263409d42338466306c0068b8e846700140048cd68277013c09d829503df14640cd41c5978a00345bb419b833630640068b8c82770a5409d4171801205c209dc08d131a04ea0dccf49001a32d209dc13b0119066e002800919a904ee09d819a8343144460b419b809e05c44c78bec82e3003430c8b7a8277013c0048005131e329a046c04f011a04ec14a8dd9001a31ba09dc00f000e002c639807516e9043e45d8ef2811b02341f8804f011a043c003813b00ea302a09dc04f011a043c00380750f89043e1f8800f067d02360278261011903562888b88811b023406a8ef5001a328a074ca411d9503562bf821700ce010a068c5111fdd0236007800b0ac5019e07f826d08d61642027c0d100ce013c2d283730336348a033c04f0b4a0234861804f0b4a034404681c500ce0902027c04f0906034604680d1130e034446681b908fa03442d4804f003604ea068c0d509ea0354046804f028e16b40f781fb01a2043c0ef82b3047e0b8c47381fb0d55035606a80e9009e006c0d08233071a105c0b890a8846716941b980671c210686027851505ee035407485a506e6023486182bc81d303a4027801b0d421d440a385190a2a449c82c83830e121fba074c2bb01ab03a402780d5011a169403390c300360a02074c0d5009e023420b85a501d2006c34e8713042614540338fef03aa09b474740e980361d04861801b0a2a1a84074836d19f9035606a804f0a2a068423e83ec83b3142443041a18a3214543ca905904da06820d8c2012229068600d8519110a32420c4c36b06da3402046c04f011a0d240c48282833714540274189809e02341a4819b02fe1f9c021801b069203fc34b90bf034206240338ef08343006c1c681a083130d242d488cd0311066e027808d0692232a0c4c01b0e82145478c408d8586023418140e183ca0952060c2f10361023623e808d0b5a013c06090d91151030628c819b003616b43a0408d8182062404640d5846e013a060c303011a167c02783150036146428a8fed0e824364826408d858608cc20c81b30086013c0a3912708320ebc1cc84c1214a076423984bf0182023406a823905660384064838309120ccc241801b0a2a1a841da87510caa1c240ae8f22846708cc15dc2bb009d0c0e241804e857b38e41948e108577146415e42818a2a0aea120c04f0a2a141c6c04233809e090428c801f046509061098236846714547dd90550c6a3c820dcc519009d06d6139807c82cb059411988a6836315bc3c9832a820f16b417640ad8c920dbc2a5404f809e263c05640e98ea21cec1af88c9060502b60748107009e04e405682951e55041e083804f0272013c056898d1aa62fac79d8de70022449c35083831cc21d443844107809e263444680ad020e04e628181ee820f221465240ad809e263c027850308e202b2074c04f0a0611c2056c04f01d202b44c68295123e3552056c0ad01d21a843a881070912449c1a083831cc61c247a54107852a37a2074c04f131a041c3de888f01d1041e027898d01d2223c893838309120ccc08380111aca34b43848c570e8e0db44d84107870626345fd8bfd17861b6c5fb40e98d421d4405680e918ae359409c8d2c81d31a8439d875101d2041c6fc8cb709120db441f41078e120e0c1c691271be502b605682951e9635542b58e62815b013c4c6888d0902027402780ad0332058444784210d321c4435087510d2a013c07481071aca315c09cc36d1009)) (q (ReplayFast.packedGroup 6 0xb41ff838300a9058e023820d0a2233dc44a8cf8826b011c679903f06da201416888d280bf011c12d8b851872011c02f8c370a7a08343a8851105aa07b42be405f86da011c3f9876d0322283c35d86a305aa1e0c02c854d026a07b402f858902b230ec1f484ff166101c602387d70fe61a84288801300e23db20a5cda50a2236a20a4c0430092011c6098f411dde35f4023800709da1f747ef85eb0ea222dc33c88f91fb902c610b840700321a64058897482671444811410ba0ee0b2a042c00d041101260248084818b342c5848d00817711941b68237149e01da047c4651029021e0238cf4810b26340214049888e012404387190092021c6b58049010e3e1c0428cbd001a023c1898dff0daa1d8439d848b04223e9a047c049010e3ea405d87f8810f012404280c5011e021c0d583770366108c0748103912a0a32074c03b1c5e04cc71540bf841e02fa043c08f010e0124042810301d206cc4c6816707fe3c3c10a81f081d301240428087011e040c29f898d12fa03a478541038692003c0d983ff0a3240ec23481f1029644b2047c087018a0214024808f06ee3f640858213090e07c2047c04904ce021e06280850092023c01d808703d60e5406280870092040c0b190d6810f023c0628049010a05241ef81ed02621e2c7b2808706ee3d8a043c1ed07be06cc1ff85c50bce021a0a4c085011e00ec024814904360e546f6421b862608447154149809202ec426408f818a012402383191e7e052410d8fd503da08c417a8fd904da0484047871306261b9470588891af508c606283770175086e79f808f0423225423c41eb9bda058c6ee41ab931a012402383950be9059e4c68f0c82933cfc0b18eec823b03bc3cc40e987be03a437487b91a8903160628049023a14544c68f08823b0124062833b001e0d240248085023a0f7c0f686e9029204c44c9411d80921dda085c3951c15040e4c68ece818b021402480c51e7e00ec6f680f18366108c4264085869601240239023106e01240239023010a0cba054c119034a08c2042c0470a220e6c05485fb204d0126223804880e700344944071884637ba024c98d008e01cc1428049113a01c437a80471dc23cc46b6800f01e101c60398049050a1bd4023889d1dc235b400780bb062638042318fae80930a1403980710dea011c0428ed11a8e3c5c0338ddf00920e5478a4049808e19bc0244085801e0474042846b04da040c2a3811f08460e0c19987d706c6059c3a686e30e221ecc0759087021618a2081c26d001e011c0818d5b0f2a347a081c46b001e011c4b28def01e3006c0814085801e011c6d58f6f0d9e1ee4389873b0fe6410467d889506da4124078830d03560f6419980851c6d0476023811d03d619a46ad41eb84da11ac0078047155a0e0c1b190a90e9a006c38887b311aa3db208ec0471ede14648254071850a01cc08e8467007601c405d831318de21ac0e7c00d0666059a038c03b08ce051c007878b0176178418981cf04da21ac3a983330dce1c54368816701d603b409081d503d6079c156810b04362c2c38d83dd00e1073e2338c7f0eba059a08ec047023a351c6d58681001e09b405d83131a3e084412b411d808e04742ed8f1704da02ec189866f11b5047615980bb0626003c023811d04da259463c836d085606f4179874d07b2073c37181e508f504760238e3700320472159c04708d602ec1898e37001e00642358047023b283c1b68cfa8177011c0d9834b155a04741cd816f089202ec3af428580e60a1437a80471fc635f47c48f410a323f8403383951c19019e1098066850b01cc02386790dea011c7f18d7d1f1209b414283131c1a03fc34d838d1fb90a160238fe31fc23f7406fc38d0db501ce37a82b30b46011c0d98aad21ba0ffc211838308f20a140398ee11a8e3c446ef8ed106d603fc00c821301be0d7a039c047050a01cc0078f671bde1d9c24b42b38dea0acc02388ce856701cc55682b30366107c0238399058611e442142c396120d1215ec00d0fc50aee17584ac8567011c08e81b307fe2ab41c186f505660b9c039800f1bde3db424b88871e610ace42b82859e820d24777428186de1f8212ac00f001a324a0e2c0090389093e547889e83eb07d40ef423d8a22312a11bc00d02cd087647783d30661086600682ec837b00343b540a9818a02a20bfc42b0e9a1d4437187110a41059e1b6907908550446641881d1785012613681bc808f011c024898f02210306004800d1705012623e8048812b23bc3ac8676809301243908049008e010c04a8f091a8a377439180e9050902560218049008e059c10c817f012a1f0400786d50e7608740608417206614547b140c18b5a030210ec34905863d8a10cc167008e178442641678092011c18c820507d6059c6cf84d11fae003c1424167808e059c02483eb0b5a15cc10783ff008e05e4007882b022d05e62888fd2824f11c4093827d02f106f600d8a05211906d60f68649087d0686288903a82ff11346ac4049808e0124088c2c3109902564278fd28093011c0248f09008e0b0c4094049808e03a402482c310a2010c16180470222023c03a82c3008e05fc04a8e2c82ff011c08b8095808e10641d78489224e08f42da847306660f4404a838a82230b0c02380750586011c00c869d02fe03fc04e811307fe23bc02a882b0706) (q (ReplayFast.packedGroup 6 0x2c4016878b141e1eec1d540b186da2b3a036c03306260ddc016800b0c3a01b468c8e111762106c14b84ed020a1a1a036c033062600b429f878b00da00cc2f0856880db14fc1d2802d0f160db401985a300160c4c0368087177101b60198313005a0a5c3dd8bba80bb016c005805d00da035c6bc8fc301623f2a08cc03b008501b602e823d00860db402e800b00da362c6c98467057a36445848d8d0d5a06443a384010bde20440f2824680db0db4005891b00da046461184ed0d7206fa08cc20d0ea21f74173406d86da002c0698045200a119c15e8763202a0f645848203012e403410781e506290116069836d00160e3410683e90e8e0ccc35a9071008a0c1c03683d9023a015a02ec00b00ba035c6bc8fc300321a5c3a582510085035e00580430076362c36a87510815017602e8d8b1af2346c1b680430c9a10046c883ff06d2156202ec00b00ba3f0c7048061046a3f1c021829700ca034c607405d80860ddc2d1800b00ba018411a8551030e06940d1806504be034c06b81190ae2148c13b80b70a3e149425d892706f60ffc1df81250cbe418422b842b0e9a1d4484c87dd0796307a02ec53f1c36119c15e897d1c41016e2d487a300b601740238cd880bb016c02e80471b123f04023847105023fe40c88371103a207c60e4281808e1504396405d808e0ddc0508d891c32006400585350da5016e2d487a305e6016c023805d0197363c2888d9280bb002c023823d008e11c42d482ed0022207c178405b839602842388381001616a4023818700b6346c70f8e09071a08341b682ed0e8e1ad4466837b1c3a22e40c8805d00b1016e2d488cd0016011c1408d791b1a0db40c884e50d761a8c02d86ff01de07940f680cb01310a0602386d500321d441768fc705023f121a2c01900262e6a179c04705e6028463a85a90f46011c2388cc918ba170c0be42f3808e0bca19fc5131c090b2600582c8867b0cd403940eb81d63bf219dc193203d0cae0ad897e86533f3c0168f88864f002c0038b808557002c0038b8482a30aac22c81508643144c28b8fec862b0644408426f800e005c137830d86421322182c5131fc90c0e2898fb4860340a40168fb285eb144c7f7407786da01da179ccdf0a22338a178cc2305cf1444613423d847a3f1a109c2131dc10b9628b8fb085bf004c082425784ae144c495425784ae3e62165c5131f49056e28b815a8587144c71942b38a26408a133c51304cd0ab62889004850b144c822425b8a26096a133c5171c85096e28b904484af145c7dd423d8a223f2a118c6490879088614b8be6843731bc1898ca0842f2f9c1898baa842700b47824069802201a2108c539026b144c2ba8513042604d4108421584aa3b2a109c513042a084c10b8ef0842b144c10880eb1e1216a46a5801d04263bc43a090d91e31084e10881cb01d7084c2898ee51e463c241088e590aca09b46a583890e121a6c3a680fd01fe1b8c3888de301d604840ea80ef03ca083c31c90850135084e2898f090aca084a108c5130422085c2898f090a2e3c8410a8d4b003a0844350814f016e3c6210ac5130422085410bc00d193d08562898f131e123c8c23282138d26352a054c061034602a2108c5131e263c241088de3080a352c16f8f230aa6145c1bb8f208423144c7848d4b003a0e2428b8f210aea327c6a58061046a0674032806901a62f8a054c9a3015108260028c98840f001485441f5870e13220f5c73d0ea21cec19341cf84da22220d9c263060106ae1ac852e826b081409a416786ca0cda063c20f018d01a6002806882c70ef43a64149846a081a09ac5171e4104be11081f4821335443368d4e81ab0a5c02140c59732006420d407f8d421d843a88341126219041ff8383078e0d7c1ec8365062100ce14a8033069200b428c807f001e031400a88770a3214541a49058818b07340248c5101762e3203fc49300670314019802d00fe03542888f83017632d206ac02d1efa02ec282407f818a0734024803300fe00b406a81090a22010c14b8d62821314fc4be85051ef203ce1ef82fe81ab07340248304818b00cc252405f84da226a019c02d039a012402f800f0066031406a8465017614cc27340d581aa1444687836d010e36fa06acd0906da021c6dc40c5818a02ec06a8b8c818b08f4628407188ca14ca019c02d00be1e2c0e680490a7e25f401980c50a2236d40388086818b03140438dba818b0db41b580c4810f003c54a407186da0dac6828b0919f9017e01681cd0092017c09d800710ce119429984ce80bf14fc4be805f099e13b4417405f839a012409d4033989a1444623402d852a011c0198f130a2a00b2019c2950066017c0238da50a2a00ca02fc047039a01244458047039a012402f88450bc21e0c00d80070a2a0ee43508fdd20861cec44a833c80bf1b3c1f1800f18250156280853f06ee0e7a019c295005b073402380490292096c021802d17e632b47b4804706da283c0098def00e23d9c28884fd1eda0ddc08f851d039d00b6023804904b600b45ef8c9b1a8e011c3ee8751041a3c4a016c04704b600b40198c6106da36940238a0f0026144468f83131b5100ce0238b9e805b011c12d805f09da0f8c00887dd0dfa1c4c34a80030ea21cec3f982c70d621ad409a8163010e0db403780730212273c02b8333025e03cc197832d0066) (ReplayFast.packedGroup 6 0x12401a88bd007e00d402488bd068224c432083ff0972291418883d9131601240948c02809f012460180bb16f900fe7c3807117fd00e601a805500923034003801100723e446638049181a004400388851f5500e67d5804700fe3eca01ac055006a012401c803f01da03146cd80bb18c900fe01c8db91b3600cc0628d81048a00fa01cc09901da031406484ff009e13ac2cd88950c2a21c42db839d08220cb439f8499066605640b481e500720dfc11240c98f160bdc06480bb18cd03b6062878b001e36845d48dbd00660c4c44a8c6b1a5236cc01d82de81330264062c047005a365a04cc099007e13fc02782450c2a21c46bd8241073a0ffc20890b9093220d43b0404f8066013a01fc2951b0635ec0f6803f0085026614a8d8680d34264063403580aa031400780690132004401a802d006613b41f186a10dfa1c4c37482c707b207942ea807120ad00d60238035204503a63b087130dc6031a01acceb0022003c03783e30d421a5c00186fd0e261ba435b86af058e079401a40c784da11a455780c703a90266007804901da30bc016803308ca0c4c05d887300322dd2041c3ff03e101a6062800f052a015404c810500d2217c016406980aa031414a8099008e01a42889027008e13b4812889520421afc67340698132012403483130022003c1f186a10dfa1c4c37482c707b207942ea80e9008501a610e8011001e0f8c35086fd0e26144437482c716862d141ee83db19de01a404183bb088901a6037806907060e141c885830af20cb439587fb2202149c1fb87fc820b0044023800f06021e2c082803311c2283c35086fd0e260db437482c707b207942ea8d0c820b1e2c008800f20720f8c35086fd0e261ba416383d903ca17540d04099801e01240768099005a00cc1c684650f160c4c476846307fe21c45dd4099813213fc5c1851118660c4c44a8615176a30b41ce852f003203ba076c047001e01241808c350f1600cc6278313112a2efc5c78c45003200ec08240c580920a5402380550652031460b80071fde01c47e940c5852a011c194804900aa031400380ed10be001c02383290a223f5c1898e0b0e0e010a076c007008e0ca406a8fd8818b304460d803308ca178406283cf10e500de008803680d3079c0378069052206741578585033e15ec0a983430ff614a43fe40c7818e03b2077c3330ce503160628313183100de03780368187003c0058cc880b711bc689405580b6015406180ef1f2a35a476e8f850232300465d8f931f32003c10680450ea21b546fe41199f2632ec2d4800f119a3e5c27286bb019903be76e8f851cee03bc7c98cbb001e0db45848f9703221ab43a390890ee6091a077cf931f3639dc23382bd1975030e02d80550186072c7ca40c380b6015476e84a11802001c73b8d691f260a5c7cc405580b601540618d67008e35b429f897d1ae60f7c6b582ff18b1030e02480470186084c7d08faf008e30147c4883d016e3eb41b587e10e8e32fc35a80cc818714fc4be8049011a030c18980b7076203bc02140c38a7e25f40218049018600443e340c38092023406186a107fe1d4439d8331065e0e0c199811908ce1ccc1ae85bf1f19046676f8fa716d23e1a077c0c30d420ffc39d80ef065e3e9c1d68f8681df1d4439981f281871a843b08771078e3e9c1ef8f8680b7016c07781191dd63bdc0618ef91dfa325c0068d43041a1d4436a8ddb01421b72061c0ef02323bac6a1811d1dee3bf4021838d0b1a119c399885701a61d341ff80c30e22426410783c9035a074208ecd4317b618644cf86a10ea23bf477b820d192d0466077853f0232243c77c411981de128477b8d4317b6325c7288005052e3bf2077c05501de31546a289071a82011c6a380f31a9903be02a8047042601241e7853f008603bc3ee87610e761d4c776848b1e16182c45b40ef80862f745bc8bd908ce0af44be8be481af08245ee40c9808e36746bd878b1b2d02660238c1118561e2c618406d8ed2362a02ec00b0be6139202dc05d052a016c02e84a10a7e03243538ce080b7017414a805d0942016c29f8d89183a13b43538ffc80b7017402d84a10a7e032404c804300da128429f800b12fa309414b9014819314fc0648d8f0a220b02064c4ed06120bc2058cbb3052e387a04cc6a71b2101b66c584a1183e3fdc008800b0d2e1adc06690030f9e13b4803405d80b60174036408786d6021a036c06d009202640588c5b16fe332c01984ed0be20dda058c78b120e319c5c58ced00660ddc043836b05a102660168ce680db01b466d8cc9001e336462e8b8100221a5c3a584ed19c2010c356845a80db332466d811918ea337c288855d19c5017629f805b00ba01b4024809901ae14fc06480490162006404e82c9074a178c01d8b092049026629f809901af35ec60884ed12fa3f5204cc53f013203266cb878b12fa367204cc53f016225f4715831302c900d61ec8099012e03bc064805705f200d2058c78b09da30aa036c06d1f8204647fb406d9f823624195853f00da168c0058e19183a154400883e309da056400186fd1ffa2484835907b20e23fe40f2818f02bd01b62ae8e1880bb14fc005861d00ba0124016803306ee168c03680b101ae2e6400985350f76360a06bc00b00321a5c29a874b01ae041416840d78e66102442d40b18066168c29f800b06da))))) (q (q (q (ReplayFast.packedGroup 6 0x3ef2032c55f0a2e1d4400e8fa90712119c265835d07b20b12030c55f0ea23e9c1c4826a80b340c402d905680ab348c6d284d31b3500be014802f0a26001c0058b88805f010c014802f04da0154289805900ca00a417780610e261a7400b8ba280c3421c6da405584da187400e89390abe1a6438987610ea21b8c090908700b60794289903100aa408c22080dd0962145c23b84992065015638380c71c5100be014802f00aa00bc01480610396144c032cd9b1746005c00190711b020cf463240618a2601666cd8ba304de3692017c0290abe1cf43a8873b005e144c02c8061189640d413f82f480c30bbc62584ed20ad016600e8059206a0e24625904703f23fba02cc05907f6142c18b8365112240d202cc9390e261bf4169903904ba4122017c0290abe1cec3a8873d12721c4c37e805f005e072c48382d300b100be01489390e261bf4169802900be00bc29f89390e261bf435382d3206209748214059a0623fac13f8c46805f01842af873b003a01648118c39169e2d4c7ee8389066a0ea4217802f06ce022c85440598abe0074038803b00ca1cec6178e29085e145c1ec8059206501c600e8fd300cb0e242644061803a40c47f59043188e0e240fc405f8a2600a202dc3890e1101562898db88073007405a4029805200e402d8055192e00342508eea80ab00a401c8edd00aa3c0c728826d00b6350c77b89651bb6034c0308f0101be03aa02dc03900523bdc02a8f031ca211ac5ed899f1a86325c103838d01d500e6014804700723b8402a8ee91dbe119469f804917ae14cc094808c808b00d47844039809200e4014805500ca00b404787b50e261194021826d0ea618ac0ea820f02ae0674022805f1a9608e408488770626016a02fc6e7008609b401684650fba2224002821b00be327a022cb9317c60e3402240658072011c01482131a8a2f7406b804300221c1c3ee869d0d3203a46ee4045808e2f7c5c98be3178211a413686df0a22085a01cc02900aa35446518be91e4600140238f1701aa3c3a01acf231a9601c45f14029806a00a402a80391ad232ec0058f931f3e39dc2358f9908c637f40508256807300d40148f951ad201547cf8f9308ca00e42508f85001e3e642318dfd0aba095a01ccf931f2a35a47cf8c01000e217c7cc402980ca00d402a80451b2a36240148c5d008609b423580391b220bbc06e83f5088235e4258817f08ee346c24a879880731a4401c4029806a01140328055008636246ca8b9b18ba00a401cc0991b1900a6136800706de1a444028d910e8e1d4417786b521121a846bc803900521e9204cc4210195019601a80450132362c0218d8f094235e401d85111a3615746c9406180c208d403240698dc61c44034409980aa00d40228d891b2a010c62e8d8f04da362c5cd80070a22364c04c80a91a3615440ac80c304523642061c46503da0ef437d8136815309b400383450b32043446382d08133362c23285111b2635e40de803b057a0f6468d8d9100b312f40544045806a015402c80c30086031402280cd0132002c66f40998086031402280cd08d609b44b280990b62421c01f871309e6337c83b84a1084210ac11e4099a02a387c1fa80dd01a61e6426680f90e0501166729019001601140f680ed01310116005901d0192167c02282ed00323892062d0011ff63364005826d01de3ff40db8691018a0cac39685a511c503be06e844108ae1b0c28884d081db042c10640cd871a150c09140c9a03a0bbc7e640c380b200d408c80c3064e032400886990dc623843da8713008611ac13681d5165a073c31585ed202e028470f40c9864e010c13689651766028417840c38232016401a805518523394003801100061ad4066901309e213b480e405980aa00d407780c90186336c0059005094205bc2248fc303460834256875101a6016435040c3806a03bc07684a1018503b602a803501de0324082846501da337c250816f073611247e381a503460af411b84ad202a0ccc06c80d3157a08ea076c465071a23e423189110ea214441ec82d503ca07b4076809701a6246c2ea85ca81db03b425085d51f95041602a803501de03246729019001612847e6820d008a1d4436a8e24819340047fb8cd9001604147fe81ed023a3fe44b182d501921cb43ce8aa707be0e6c323820f0f610476324843f019104160828ff9112a0caa082ccd900160644064837102de11240e381a3003212b40698e1881df015401a810502321be419380ef183e2cb480240ef864e1194077801110be1a8466f87610ea21664892842b06c240341ec81671f8d03be2328c2305e203bc1c681e503da24442258c248233015401a8c1d1ff614447ff81190a7a13b43f28ffc8233336400880071ff2031435f90671f8207b42488ffc820b402c6149001000e010c14b901881df308c08588f881db12847e440c989423f02062ccd903223fe204cc4a11f99016600c8e1a809f1a5c3708469034e0f0c896403f89aa421a01cc19106e2016201ac0350072316401a803900aa35dc6b58047007e359c05d8d6c807f00d401c80551ad6011c6b681291aed00e601c8049008e00d46028011000e3e8465f8295110a0ca201cc039007e00d40278fa50176330a027c035009e0044007885f0d4232f428887610e763ea42458fa709fe185444a839d0a5e03bc7d1403f8072) (ReplayFast.packedGroup 6 0x339202ac029005e011c02a805f001e00e4014802f0a220064023810719bd017e017802900be0184038408d9c3e11d480b4071840a01c2045c047203e11d4712406180c2017e01c802f005201d404580470086017c102901680bf011c1c6808d0016017c3098263014608b4671405f808e017a046c0470aaa0ae480f408b805e011c01485111f8e16b402383c1057d01d6014802f0bca00c2038c04709d2388a02ac4e9123100e6014802f008e00e402a406d8bca388a030c02f008e2464274802880ab08147ff4039805e011c2f0832a8063439c2288126805f01640178031029500be014802f00aa00e4018808a805f018401c8031005e003c159804307120074854846b0985018602a803100c200e4017800f005209f429f80430c8a24e40ce86fd0fb603840c64061805214c481340558a2e00e601485e5006200e402a8e35085200a202ac029005e00c401c8055003201b400780710b4e08b40ab815509d605640304071a08a412c2aa804280db17948134039805200c401c8511085238ca01cc031055a00e4018802f001e0064507836d0a2233d201cc133006301b403880390052145c48480310a26348a036c06d00e200bc00784d3008501c601c8075005201c468d8031019501d601780290bca00e4038805500ea003c0468d271b7e08ac2b985a110b236ea046c03900aa00bc014807100ea003c45888590a2236d41218d2280eb362468e822f00e901c601485e500aa01b401c802f00e2364c6df80bb18d101c601c805500da00bc20385111b7201dc632406d807200a42f28074807300bc0078039011a01640ad8039807201c4014802f0bca003c04788f100da388a047c5e5003223c480b8fff071a13240214071807200bc007802900e2023c04c80a1006202c402140a18132405c06a8c26813338640188ffe811f00bc00780290bca014c2148e2d08be21dc7244071807200bc007802900e2023c04c90171ffe118480f40998b4e08b40f1826300861be4361408f8a62405c61380d51ffd01c60148053005e179400c800f011e22ac507869900060dac84c9071091601c2047c02f00521794029821d0032023c107800f206640ec00c809d0086044c03180ff08d21a54468858509dd00e604c802f001e00a4478839b0456178401c891a813302642f08029014210a448d40a1805e003c01484290086045c23385110a662ee204cc02f013200a201cc407007102662038019001e00e4047c00f02ae05540ac816d084a20ec0ed408b858600c4142406d84560e6a02fc5e5203d00be02c805f005e0c82032c5131fd900be02f802f094201640038064805f00bc02f80290bca096a017c0290bca017c036802f121101c6829805120b500be014802f0632056c14d833a80db145c02fc02900be01b403885e5047901c6250832680db0a5402f800711e2016409d405f80be01b402c80ca805f14fc2d58935005d01b602f829500b2133a017c6a7005d017e02f818700aa00a403890051fee01b428890090b4e00c41168e1b019e010c03186f90f1d01c602f8055005217944898071202e3f1c7fd84a108ca308c1ab84291c3d01c64898071085224ba038c4610655017e01485e500bd0186212883b03b9017e14a883300aa23c414a805f02f2034423285110a66305a02fcfed1fae3fd442f8c1880b3179401440558052014e298827b0a7e0bf401740398d52010a017c5ab04fa14fc45389fb044e26b414f868e805300a409a8029005e022c007800b0b9100be01c805f0052010c029802f014200e402a808b0a92144c6dc8d231b363194136846b02fd0156014808b007200bc2a4847100a6028428980611a46366c010893a80a700e41708028805f00e401780290086144c28b80550aba36da01cc02900e2014c01c83190842095a01cc053005200bc0218449033a0e6c107801d0d2a1b344b0855d0072191419f405380a601c4014853d0086100c00e86a10ea21a7438986fd0a2623341698058811b0e240474053811a01c401489390dfa1c4c1698053112a056c1c4808f04b5014e02986250a26410c047c01d0d420fe4448408d80e200a4045808d0a7a2d1c190408d92721bf438982d3096d01c6038802901160234047801d0d421d4402185132056016c82785a905da33f2047c01d0a260b240dd8cea811b0c142898fd319a20dbc44840718052022c046801d0d4201c41818029029e0b2a046c02f0052023c49c86fd0e26144c12d808d058d023e014802f003a022c49c86a10dfa1c4c3a8851305a6023c1c480a507f20c840558fea811f144c18c832b015640c2046c0ab09b9022e250802e80e3173c01440658a26145c62440618a2623346d64053871e0e24818402f805e014c0038607005100e67d080391bfd014e0178053095200a2029c053005e017e19c802880a700bc014805f00a601c400e82cb071201842898f8d03f23eba030c25d1809014e029855f0a261d4403240538abe1d44029805b0a8a09747d940539f42142c28b8fa906ee225c0a480531bfd017e014802f00c2017c038c513059630241c4855f03d63e3202fc061005e00a42af875100be01967d2805b03963ef2030c02f005201942c3855f0ec2144c0308fa50c963e32032c02f0052157c3a880651f42016c7d9850106ee0b92032c029005e157c28980650ea200a47d2805b098e)) (q (ReplayFast.packedGroup 6 0x13e28a851b011a028406780c920323e6474e826d2032013c74e40cf8a36145404681e50416015c1ef9014819b0b8c06c86aa8197117413240c9801a00245c04079841601e2062c4650379030e1b68ada817b06a408d408d8a0611c404640b987ea1f7a046c0ab0a0602341aa40ab8a060722046c08d130e211204cc01b054902560068009170902360468095130e02640e680490c3a000c28c87810116066c05c8541015502e60e68099130e012400185190336022c3c0809c816b0dac1b6817c8133261c04c40ab941e14641b680ab1a1502c65078519031102ae350879d0e761d841ef8aef0f3e027c18383c9094610cc5178248813b1a8439d8761141e122c1b588a2813700340048b888133000c2494095828e261c426408d930e099203fc24b0007000c03f83490139022e00d8015174d01fe14a82650006143c1bb40558b3a0152036c1c30281015628783fb02020b5c1058af2806f056401b4035900a1de409040038006011c280872904c9000e01a8003015e0232001c0350096000c14a80a10a2a408c67a8c39208e001404d4003806a143c02a80030dd614f420a819903ca0a542b6852b01720f6428d851500af3a747cc81312031000e01a812d00fe000c1b2879113b20f6428d8ff92026363443d900c800700d40258055025a01fc036851b000640bc6228db3209e3af400282968007012c001818f00ae207404540579b3204a46c640038096143c0a088dd02b2079414a80a11b1a3084002803700de1b3c00186a106661c4c35a87610172145402b83d91f6a1a2c75b408b984204a4616406d99d233fc6608d0319160b3c232826d02c501360ca8173028100d601a8295015500d601a8095013a1ffc0268447069901360268515206238a461782591f49013628a8c2f000e38a400f9035009a3fec20280e5004901366cd8c2f0a3240cc4ec85a7056a0d94815804d19d500d604e8095006a01b404580490b29022e28a80b11f5d01b628a803500da111c04c406d813a00d44378095028e223c045806d0a2a026e6d290051d620e24095408b8a2a369461c850113b20d9428c90450b4e238c81e804d19e900d601a809d012a030c04585150252146c065408b8a2a415c7de8c4b04b2391201ac08b006a022c28a84470a364062045c095013a022c04d85150a3604a4611409b800e051c44785010179022e04585150a3241640628042812b026c04a80c90a3602d414a809d0a2a032e7cc8c2307724052064c09d0a360a5413280b5052a010c06281e8818f006c00a8b9c818b119c00a80070a1a132c34b912d03ca1b8488382630785030e14580428143006c05040bd821a010a05ac353074e0ac41db87d0816330e426e83511c6502ae24882648153146c4b640a783be14dc0f040a58a32146c80840a383f6028a045c515189501fe03f808b0139028e36581e08117022c04ac2950b29022e04582950096028428d80951b110286011831a813b0a540a3821080ab143c0cb804b00aa07ec0e0811b0d5603ec229808880ff00bc03f809b852a0d3204cc51b200901fe03f801b0a36145414a9005012b145428d804b1846337c047c0050b3101fe420801b0a36145403f901880970e9c0b08a5b009501fe823898d00fe312c0028d08811b0fec08082d70746082c29680a70279022e28d829512a901de17b824e80eb011c3374071808e1a92036c2ab074100de002803680cb0a0c17b81c480c309540f7405f8b4e10c2019c12d0065016e2cd812e80b300a4768405582ea06c2018c04707f900be0178029051100be018802f00521ea2018c059120e00a40188ecf006200a476b80551d96010c233805a80b300a40188ecf005200c402c8ed9026a3b34232805f042a01840248bd5002244b4441827480c304d401880590726010c13181ff00523b64232805f1d96324c1b68077085622043a686e30785017e76683a30d920d945ea836100221d4435080051925016601880291d9e00c40148ed71db2119402c8ecb00b70af46494059805200c409a8ecd02523b6202ac031005204d414a8ecc80a709f41c94045a0fe1f82018c1350062201c14a801b00861d5437a83ce806b11940e94031805214e2017c047042200a602c802900b200bc0238054805300bc1ad802f026a257c478802f026a257c01788cf005e010c0188029008a0a4c0298f09013600d2029c5111e1a043c1104045805e010c018802900a6176c1e7844f008a016c23088291e19016e6ee82971755015609a895e806300bc09a829512bd00be014802f040a00c201cc5ad056900c6018802f05c2011c0654031805200bc1028029005e00c401c84e904cd00c6014802f040a00bc023818700aa00e401480bd0086016c0078031008e018202dc0ff00be025403283ff0ade03dc22b805b0016064c67783890d362314131862100fa10d4461405b812a03fc36a86c30ea2098c03e843500da016c819838f118a1884461406da076118c82c406581fe027402380610016064c677838908d622fc21688c080c31b540ad833b0ea2016a02fc1cb00c9015628b803980aa01d402f8039005e011c014806100da0e34046406d805200bc0458047017a010c3848747211201b400785ad0456088c0a884250145018602a807500be003c01c802f008e00a402180612032405c0d9896480c300640238555020e) (ReplayFast.packedGroup 6 0x644654408d80663b3a043c2e901b20aea03fc01d003237aa019c12d005200cc0158f3500de011c798804917d6001c03f8f2b1e5e021c79982b71e76217c6a9408780563cbc652806f00922fac1b786b91aa501fe015803300de011c7988f2f194a021c799889500fd021e0238f3103220d3c03fc0f31e6d01be0158f350a263cb2015c0330056011c043806f1ed23d7c0248bf7000e01fc7a282b71efa21dc00989051be501fe00388951ef23d7c0238f69016e21647be406f80560a540198087016e00ac024890b025a01fc0198087112a0234047806f1aaa3d2c42f8f3e80df04b403f83df01223d94037809f196d0246096807f07be07b40988042811f023c6b0408d97da2fc45fe885917f1021e043802b00923dc47af80471ed200cc048853f0b46023429f87e51ef21a7c736409197ee001c7af80471ed23df423285331abd021e04382950055023e7b0885f1f01021e0158033009204b403f890b010e3cfc5f680d51aa9021e096807f1216023c29f897d010e3d746ae80d517e9021e096807f012202546b0808717f10246096809100fd0256096869f008502467b08cab0ac207b41ef846c811f04b403f890b011e3ddc7ae8d5d10be2fd2047c12d00fe023c03b80910b6e21c41a7832d07fe06441998cb70bfa428c85c4091812202ec0798f80812332dc2fb8cb2811f3d9465581b51ec216dc30a84ff10e20cb41ce8411066612640f284de80ff011c0168f5a805700ac7af802b007f144c7a6402b805600fc29f849f006500fe01f8f53006600ac2d1853f00fe023648e8f4480ff3dc4019807f1ed239b41b5846708020c74368407f9ee20dac007853f095637cc010893b21c100fe019802b016e144c29f85a3123a3d4479e803f1e7a3d442d1853f0fca3d540f6805d195100fe7a7812d00860dac00786ad0d3e119c3e587471eaa1b441ec82d8805700cc015803f1ea60234210807e811b37cc7be80331ee202347a2830f1ed212441e68f7908860f6451e808f000e2fda047c4d31cd902367b88f7d001e02347b48465080a202485c8f790eb61d5c3a290710c09023601085a5043232c201fc02b006600fc2898f591bd610847a78ca9001611846ab403f806604b404685131ea23d642488f550c92010c235826d007d0236015807b001e144c7a88deb06d6355c022c019008901ee2ab8f3c805701ec7a9802b011a01fe7b48f7d1962002c03f408d884200ca045c237063e0212015c07b1ea600cc0158f4501023da47b88f7d006612441e68f7908860f6451e8bf7000e01fa040c3f30c7500ae03d8f711efa3d4c019800f00563da403fc29b1abd00ae7be863b00560f641e680911ef101ee019807b0a263d64045807b1eb23cf40078d5708ca0e3442f88f911da24445f7874d07fe0f6406989010e22109a03dc07b0a2610847a7407b810201fc2898f5900f6022e045874d213244941ec8a3d17de001c42f8d568117119428988f91aad01ee7ac84651e7a003c3a1880907b23d5425e824d0c2a13fc333807b09c2138c3cc81aa80ff01fc040c5131ea101fe2898f591e9e00ac2d2863b1eaa0f640f680910f463cf2019c12d005223a4096802900fe00cc426407f825a00a403cc0711ea6145c7bd40718a2624b2037c8651ac901b6199817b05f901ae0238fdc80cf119415e40658b5a1fc40fe85fb10e901360bb806b02c100c601881390a06146c28a8031008e3e64026851b0a3200c4023808d00ca05840c1804f01523a847118d9300ce407a032c04d02ee01b202fc04706990136281803100ca011c050804d00bd019601880470842099202fc51b0a3200c402380031af2364c032804e809b00c404681970cfe017c02380a100060134040824b00060dec28d85190062011c046814700ca013c05480b3014a407c80d8c2706da01bc3fa40658a36145402384f91ff6086466f405fa156037405c82a10e05013e2d28ad68063000c0a3804f03f6009c03280cf008204fc066803109ee078402f81de80cb032c027c503009e0124032404f809e14540018fdd009e14547d7804f0132065c046809500e2032405e81e50cd60f8471b826d1b9501c6027809500ca145428c808d0116408c822903d08461f5a032c595009f01944c6806500fe012402740658a2a000c03280711f1a145404680031c223a3c7f78d8100ce3f4a038c07100ca013c0a3888f032e145400180c901c602f410586a1018e1d4c73f407180ca065c06480bd041607940278147111e145404680710182009433583e104da38ba038c09b0d421d440388d0910b23412038c09f08560f7c232905680cb145428c808d000601e4259807f01163e34047823300ca066c03885470e9a0e0c1358c11000a332a03cc515011a013c04d80790117066429e80af0dd60764471856d0b5e14ac08f40798a320234058809d00f233147dc808b1f521024741409d813a031e06382711f4d02c628a8519011a034403c808b01621a64012806920690346068809d81ae027400d80151751035e05d846510e6216400a8b8a81a3031c06080250d421a64374806907be40e202fc27900be08fa047c69900e23fa474a8cd708123f62038c069178a3214746808f004901060fd80cd028a065c0a181c10d56036c0208070819f140c0fd81970192070405ec0bd0d55032610082eb0285013e02780cf0d81))) (q (q (ReplayFast.packedGroup 6 0x82c855818f048d008684486b51ea2023c21d82cd0dfd00360058f4f000a0a6479683a306ca0094732805511021004167803f0e9a014413686e303ca0f0a002c00b1e9e399401280171952003402e800506de3d441b2833707b200f43ad874b00c609aa002c02500163d3c00b8ca9001a0174002802500163d3c01083d91cca119c0d78401059e0ffc3a686e3011603d4030816b0f3203f430f402180163d3c01288811cc900361ef805a8017011c0108ca9001a00840238035000b00140058bef00963b3201ac00d006a16b405180350b5a00940068021008e0f0402c80391ea2023c1b790b500fa115c381836112ba421201cc00d007200d60108047006a16947ab85a9007e3cb4012808b1cca037c7a940358116011c0108025006a1a843a8804f1ea2018c3be404f856a003201ac047001a01840408036801b0094045804700423cf4654800d0b5a00d40308218806b011c034800d808e008479e8ca9001a00941b6808b1e5a01cc1ec8e65009e00d45f787dd0ea2019201ac79901a60a7404b839703ca00d401f404f9cca0094038846b009d01ce006802506da0084023830720e60192038c0610109008602380250a2601c403980370aae16942108f7106d601dc01084ab1be501de3a0802480e701c42898557001a32c2038c047061e00da02ec0131e7900fe4ab8f59008e3dbc01f8f4b003200cc7ac80471ede39cc02e80170b4201060208ed9196e017400b89371eee0dc4377802480830bdc020405d87820bdc04882a700b901be014806e80c70264380400180020b72030c01b00fd01767ac8f6f196e03cc0124041825a006201fc295007d0066009802f0032017406781fb0082021c1bc818109ee18b4053405d8116063c0cc8049004a01dc088817100ee06bc167864d00221d1c00b8b7b0416091a00cc02f011600640048011004a42ac00b83df0996018200cc02500ba0062030c0f31905017602380cf015642ac020851d002e02d4073401980922dec07990ab002d004e01280471e82004c6f4805d009200642338e62803309845f680471e8214cc04540138026009400c8e6300e2018c0308f4303f60762038c0470eaa3d02009c04917da004c0238f41004a09843aa8e6280c7018c036c02700c1018e0368f41002e01840fd80ab1cc63d2c234864900c609cc2ad819680c702ac2a08663004a018c1bd8a8f131101b6023807a80bb08bc252402d808e00b4798402b9e9e00ac7a6805b818a013a015cf4f07b20f7c7aa802b03fe016a015cf4f07be3d54057802a80b7175401b404f9eb2016c03287471eb214fc01b85a3001a0db4838830707b201cc199877f1ea21e5c00b83df1e9e013c766808f11ae0172032c02506da01940368f4e80cb01942d2803680cb00941b6800d06c2115c1af90d91ea201b47a783d507ae139458e83d90e2a1cd43a2807121823d647a980370af202b4262854b1eaa064432386231d9a019413488a11e5901c67a880710322140c766407186da00341b0845706be3d440368f4f07aa0f6426285791ea501b61678e6480d311d401b402b9d9a00ac796405980b2011c766405b9ea602dc03840519e5a00d4732403f92ae3d6201dc02506da32b201bc26500f1005e00b89411eaa01245fc8037000a32ca01bc9411eaa011c7b5802501163de41c68037004a132473740378116005c00e80111eaa01245fc40179cde00dc00b8f47004a011c7b5846719660db411b8a4f07c9005e65981d7007e2fe401d8ed7001600947b580511eaa005c0fa8f7880a3009421c8f6a807f00ec76b800b004a022c28086531ed609741298f5480770bec067403792823d52012c03f013a02c401d809d006e00947b04037813a00ec01b8ecf00a2016c034403b811a00de0508f3f00763d844a98f4d131a00da01dc03f00760272028c04700a23d6a01dc02507be01245f880090dd21f74045402580da3b3c0fd80250076077c3b781e080db213411780b91bd901a610f8dec807700ec0448f648077020c5f880b31e5e00ec6f6806900da129c655406d810601b45f8408381063d34024805105f63b3a041c3c1014a3d9428e80a91e5e00ec1368ded017a03f431c816b041e020a05ecb3d017e1642052c5a3014902262d58089017a2fc2044c59d1ec2168c7b1806d1956129c00290990d421cec044848b016101b6008808a8077028479f803b0049016e3f4800f0fd6016c350873b03fe112c096806d0cc102f6024809c807f00fc7ad4051809201447b080f1017a37b2028c051051a213205ec09d0173028479f800f10f21b5404540b38b4e213201bcbf1041642ac0578cab031e00dc04540b1852a3cfa01bc0371039015614c805500dd02a62d380a58a2e3d8a01fcf5f008e00fa050cf5f0a260a547a64099814202647a640a1871e0e247af406f80de04d4766409d92a63d3204cc38d1ea5006600c801f0117022c27f809d1aaa02646ac408b98ae02746aa8d59011635946af851106ee358a04ec295051d026623f809d0142359404c8d5b016e357434f8d2c811702646ad8465011602ec6ab40a18132356c1ef80c518ad027e0238286813b0a8c04dc98f00510266023828e812b00c41a4802e8113145c7a6403786ca15840449117066600da03ec27303ee01f2048ccb7001a3d2a011c0230036363c0238da480570734015408f9ea2) (ReplayFast.packedGroup 4 0x3f1c2ca82111c3e1754007801f0cf9002628d851519bd000e002809f000a011c1328005000610842d28009000a006c018802f0a2a146c023824b12464032005c0030009002602f80058012263c00240098052001600283190fee002c0028025002e002c0028319004a0024045806300310026012800b001a00240028319015e098403188fb009a06e2004c011001a009c00980090015005e12e808a8027004c036800c80270a640064011800a0c64037400d801a002e00580111ed10036002831900c6022c00b80250026119c006801988ce00742898cb10516081c5fb401390360012008c513000900362898cb1057a3d12004c005004a010c233800910ae0c8c8964009864a0c32002c025000a00440048043001a004c00c800f10c6005c00280110032002402180330042022c0068013001e00941c9805303fe1684131818b030a01041858093017631c2010c019002200240218005001a004c012808b001e119c377853306da2dea00cc009005d00460068005004a00240168013001601d4008808b1ed201146f7822f10010046005803a80130014006800b002604b400c803b004a022c4c68bf30022002434b874b0fc23da2006c295000b00940068f3d029a0094732800b001a3cf40028ca91e9e0b3c3a38467037a0f6401580211d9a)) (q (ReplayFast.packedGroup 3 0x34675884d20622254081902b185e0dc40c8815d0e2e103c21b400d800200241ef800506921454675884d206a08c481584fd0a7a42bc0248c2f02ba145416d8fa480130014018802e800300140188211000200141a4800d0a361454004800b1f8e3e6480a83df03da015a000c001000a146c28a8037112a40340c88cde80030014005824b000a146c28a80091f3200141a4800d0a36145401b90191ff611940009015069e166c49b900c8003003c00083df0229003600185950009002600280030016145428d8009001a02547e38595069a40540339018801b000c005851b006e07fc24d80530df2000c018851b0a2a) (q (ReplayFast.packedGroup 2 0x119437a8c17002a001c43940038006003400080050a2a33d401180c3204500360008009001e0014018800d0022218c0214011801a0004004800f000a0d2428a80111a0a342428282a90206225463e8b8919fa1d0c1ec85d503ca07fc1a88cc280230014004803106da1bbc021400d8002002400780050a2a) (ReplayFast.packedGroup 1 0x9b0002002c0028515000601ac00280090a2a00c40058fd300860d2400585151fde)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31912 : (runProg 6 (evenMask 217) (s31912,get4 s31912 0) p31912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h67 h69 h74 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s31912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4904,(R Z7775 u101 101),(R u1 Z3 1)⟩,⟨(R u74 Z1347 74),Z6026,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2202,Z6830,Z2202,Z2202⟩,⟨(R Z3046 u115 115),Z7346,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z5185,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u32 Z1520 32),Z6290,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2351 48),(R (R Z6932 u70 70) u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7441 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z736,Z5531,Z736,Z736⟩,⟨(R Z1734 u33 33),Z6544,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7029 u70 70),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3505,Z7537,Z3505,Z3505⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5799,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R Z1976 u70 70),(R Z6722 u70 70),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2797,(R (R Z7133 u71 71) u119 119),Z2797,Z2797⟩,⟨Z3813,Z7631,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5057,(R Z7798 u101 101),(R u1 Z103 1)⟩,⟨Z1390,(R Z6074 u70 70),Z1390,Z1390⟩,⟨Z2234,Z6851,Z2234,Z2234⟩,⟨Z3109,Z7367,Z3109,Z3109⟩⟩,⟨⟨Z518,Z5257,Z518,Z518⟩,⟨(R u96 Z1559 96),(R Z6340 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),(R Z6957 u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,(R Z7459 u77 77),Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5624,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u51 Z1782 51),(R Z6586 u119 119),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u116 Z2668 116),(R Z7063 u71 71),(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3613,(R Z7562 u119 119),Z3613,Z3613⟩⟩,⟨⟨Z1167,Z5827,Z1167,Z1167⟩,⟨(R u48 Z2041 48),(R Z6743 u71 71),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2928 113),(R (R Z7151 u71 71) u101 101),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3859,(R Z7705 u101 101),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z187,Z5077,Z7826,Z187⟩,⟨Z1412,(R Z6116 u71 71),Z1412,Z1412⟩,⟨(R u48 Z2260 48),Z6875,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3155,(R Z7392 u119 119),Z3155,Z3155⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5287,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),Z6396,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),(R Z6987 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3392,(R (R Z7484 u77 77) u119 119),Z3392,Z3392⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5679,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u116 Z1847 116),(R Z6620 u101 101),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2734,(R Z7085 u71 71),Z2734,Z2734⟩,⟨Z3656,Z7590,Z3656,Z3656⟩⟩,⟨⟨(R u96 Z1238 96),Z5869,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,(R Z6779 u77 77),Z2083,Z2083⟩,⟨Z2978,(R Z7294 u77 77),Z2978,Z2978⟩,⟨Z3877,(R Z7733 u101 101),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z308,Z5142,Z308,Z308⟩,⟨(R u96 Z1457 96),(R Z6162 u71 71),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2310,(R (R Z6894 u70 70) u71 71),Z2310,Z2310⟩,⟨Z3202,(R Z7412 u77 77),Z3202,Z3202⟩⟩,⟨⟨Z622,Z5427,Z622,Z622⟩,⟨(R u96 Z1647 96),Z6448,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2477 112),(R Z7006 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3445,Z7515,Z3445,Z3445⟩⟩,⟨⟨(R Z1015 u52 52),Z5724,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6684,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2775,(R Z7104 u71 71),Z2775,Z2775⟩,⟨Z3706,(R Z7609 u101 101),Z3706,Z3706⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z5970 u77 77),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R Z2158 u10 10),Z6801,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2999,Z7315,Z2999,Z2999⟩,⟨Z4779,Z7752,Z4779,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4928,Z7780,(R u1 Z39 1)⟩,⟨(R u74 Z1352 74),(R Z6040 u70 70),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2209,(R Z6835 u119 119),Z2209,Z2209⟩,⟨(R Z3051 u115 115),Z7353,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z405 u70 70),Z5197,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1531 32),(R Z6306 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z6938 u70 70) u77 77) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7445 u77 77) u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z740,Z5558,Z740,Z740⟩,⟨Z1749,(R Z6556 u119 119),Z1749,Z1749⟩,⟨(R u113 Z2555 113),(R (R Z7033 u70 70) u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3515,(R (R Z7542 u101 101) u119 119),Z3515,Z3515⟩⟩,⟨⟨(R u85 (R u69 Z1084 69) 85),Z5809,(R u85 (R u69 Z1084 69) 85),(R u85 (R u69 Z1084 69) 85)⟩,⟨Z1990,(R (R Z6727 u70 70) u119 119),Z1990,Z1990⟩,⟨Z2840,(R (R Z7137 u71 71) u101 101),Z2840,Z2840⟩,⟨Z3826,Z7690,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z147,Z5061,(R Z7802 u101 101),Z147⟩,⟨Z1398,(R Z6084 u70 70),Z1398,Z1398⟩,⟨Z2238,Z6855,Z2238,Z2238⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7373 u101 101) u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z529,Z5261,Z529,Z529⟩,⟨(R u32 Z1575 32),Z6360,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),(R Z6962 u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,(R (R (R Z7464 u77 77) u101 101) u119 119),Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5636,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z6592,Z1796,Z1796⟩,⟨(R u116 Z2672 116),(R Z7067 u71 71),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3617,Z7566,Z3617,Z3617⟩⟩,⟨⟨(R u32 Z1203 32),Z5831,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),(R Z6747 u71 71),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),(R Z7156 u71 71),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3863,(R Z7710 u101 101),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5100,Z7831,(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1426 32),(R Z6130 u71 71),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2273 112),(R Z6879 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3163,Z7397,Z3163,Z3163⟩⟩,⟨⟨Z565,Z5298,Z565,Z565⟩,⟨(R u32 Z1628 32),Z6413,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2461 48),(R Z6992 u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3397,(R Z7488 u77 77),Z3397,Z3397⟩⟩,⟨⟨(R u51 Z946 51),Z5692,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u116 Z1852 116),(R Z6626 u101 101),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2754,(R Z7090 u71 71),Z2754,Z2754⟩,⟨Z3663,Z7595,Z3663,Z3663⟩⟩,⟨⟨(R u96 Z1245 96),(R Z5879 u70 70),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6785 u77 77) u101 101),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R (R Z7299 u77 77) u101 101),Z2984,Z2984⟩,⟨Z3881,Z7738,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z323 u5 5),Z5146,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1478,Z6242,Z1478,Z1478⟩,⟨Z2314,(R (R Z6899 u70 70) u71 71),Z2314,Z2314⟩,⟨Z3210,(R Z7416 u77 77),Z3210,Z3210⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5459,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1652 96),(R Z6502 u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),(R (R Z7011 u70 70) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3451,Z7521,Z3451,Z3451⟩⟩,⟨⟨(R u116 Z1022 116),Z5733,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1929,(R Z6696 u119 119),Z1929,Z1929⟩,⟨Z2780,(R Z7119 u71 71),Z2780,Z2780⟩,⟨Z3716,(R Z7614 u119 119),Z3716,Z3716⟩⟩,⟨⟨Z1311,Z5992,Z1311,Z1311⟩,⟨(R u74 Z2166 74),Z6805,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3009,Z7322,Z3009,Z3009⟩,⟨Z4854,Z7762,Z4854,Z4854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5001,Z7789,(R u1 Z89 1)⟩,⟨Z1371,(R Z6050 u70 70),Z1371,Z1371⟩,⟨Z2223,(R Z6840 u101 101),Z2223,Z2223⟩,⟨(R Z3077 u52 52),(R Z7358 u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u74 Z504 74),Z5217,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1535 32),(R (R Z6318 u77 77) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),(R (R Z6944 u70 70) u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3317,(R Z7450 u77 77),Z3317,Z3317⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5582,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6568,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R Z7053 u71 71) u77 77),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3559,Z7547,Z3559,Z3559⟩⟩,⟨⟨Z1114,Z5813,Z1114,Z1114⟩,⟨Z1997,(R Z6732 u71 71),Z1997,Z1997⟩,⟨(R Z2866 u52 52),(R Z7142 u71 71),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3830,Z7696,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z161,Z5065,(R (R Z7812 u101 101) u119 119),Z161⟩,⟨Z1403,(R Z6094 u70 70),Z1403,Z1403⟩,⟨(R u48 Z2243 48),(R Z6860 u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3139,Z7378,Z3139,Z3139⟩⟩,⟨⟨(R Z535 u9 9),Z5265,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1582 32),(R Z6370 u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),(R (R Z6967 u70 70) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3352,(R (R Z7470 u77 77) u119 119),Z3352,Z3352⟩⟩,⟨⟨(R Z904 u17 17),Z5649,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6600,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z7072 u71 71) u77 77),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,⟨Z3632,Z7581,Z3632,Z3632⟩⟩,⟨⟨(R u32 Z1216 32),Z5849,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),Z6769,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,(R Z7165 u71 71),Z2946,Z2946⟩,⟨Z3869,Z7716,Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z262,Z5127,Z7846,Z262⟩,⟨(R u96 Z1440 96),(R (R Z6138 u71 71) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),Z6883,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3180,(R Z7402 u77 77),Z3180,Z3180⟩⟩,⟨⟨(R Z591 u10 10),Z5306,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1636 32),(R Z6418 u101 101),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2467 48),(R (R Z6997 u70 70) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3427,Z7494,Z3427,Z3427⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5701,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1859,(R Z6638 u119 119),Z1859,Z1859⟩,⟨Z2763,(R Z7094 u71 71),Z2763,Z2763⟩,⟨Z3670,Z7600,Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5934,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6791 u77 77),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2990,(R Z7304 u77 77),Z2990,Z2990⟩,⟨Z4751,(R Z7743 u101 101),Z4751,Z4751⟩⟩⟩,⟨⟨⟨Z356,Z5160,Z356,Z356⟩,⟨(R Z1490 u21 21),Z6260,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R Z2342 u101 101),(R Z6919 u70 70),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3234,(R Z7421 u77 77),Z3234,Z3234⟩⟩,⟨⟨Z679,Z5480,Z679,Z679⟩,⟨(R u96 Z1656 96),(R Z6518 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),(R (R Z7015 u70 70) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3456,(R Z7527 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z1027,Z5746,Z1027,Z1027⟩,⟨Z1943,Z6710,Z1943,Z1943⟩,⟨Z2784,(R (R Z7124 u71 71) u119 119),Z2784,Z2784⟩,⟨Z3759,(R Z7623 u119 119),Z3759,Z3759⟩⟩,⟨⟨(R Z1333 u10 10),Z6010,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2170,(R Z6810 u101 101),Z2170,Z2170⟩,⟨Z3026,Z7327,Z3026,Z3026⟩,⟨Z4869,Z7766,Z4869,Z4869⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5030,(R Z7793 u119 119),(R u1 Z99 1)⟩,⟨Z1380,(R Z6064 u70 70),Z1380,Z1380⟩,⟨Z2230,Z6846,Z2230,Z2230⟩,⟨(R u116 Z3092 116),(R Z7362 u101 101),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5242,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1549 96),(R Z6332 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2386 112),(R (R Z6951 u70 70) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,(R Z7454 u77 77),Z3323,Z3323⟩⟩,⟨⟨(R Z775 u71 71),Z5600,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1765,(R Z6572 u101 101),Z1765,Z1765⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7058 u71 71),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3566,(R Z7557 u119 119),Z3566,Z3566⟩⟩,⟨⟨(R u85 Z1128 85),Z5819,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R (R Z2027 u71 71) u101 101) u119 119),(R Z6738 u71 71),(R (R (R Z2027 u71 71) u101 101) u119 119),(R (R (R Z2027 u71 71) u101 101) u119 119)⟩,⟨(R Z2890 u119 119),(R (R Z7147 u71 71) u101 101),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3847,(R Z7701 u119 119),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z165,Z5069,(R Z7816 u101 101),Z165⟩,⟨Z1408,(R Z6108 u71 71),Z1408,Z1408⟩,⟨(R u48 Z2253 48),(R Z6865 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3151,(R Z7388 u119 119),Z3151,Z3151⟩⟩,⟨⟨Z545,Z5277,Z545,Z545⟩,⟨(R u96 Z1602 96),Z6382,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),(R Z6982 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3378,(R Z7480 u77 77),Z3378,Z3378⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5662,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1843 u52 52),(R Z6612 u101 101),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2680 116),(R (R Z7079 u71 71) u77 77),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3639,Z7586,Z3639,Z3639⟩⟩,⟨⟨(R u96 Z1229 96),Z5862,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),(R Z6775 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,(R (R Z7169 u71 71) u119 119),Z2965,Z2965⟩,⟨Z3873,Z7725,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5138,(R Z7851 u119 119),(R Z270 u5 5)⟩,⟨(R u96 Z1450 96),(R Z6150 u71 71),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2300,(R (R Z6890 u70 70) u71 71),Z2300,Z2300⟩,⟨Z3189,(R (R Z7407 u77 77) u119 119),Z3189,Z3189⟩⟩,⟨⟨(R u74 Z605 74),Z5368,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1643 96),(R Z6436 u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2473 112),(R (R Z7001 u70 70) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3436,Z7500,Z3436,Z3436⟩⟩,⟨⟨Z989,Z5712,Z989,Z989⟩,⟨Z1866,Z6650,Z1866,Z1866⟩,⟨Z2770,(R (R Z7099 u71 71) u101 101),Z2770,Z2770⟩,⟨Z3699,Z7604,Z3699,Z3699⟩⟩,⟨⟨Z1284,(R Z5956 u70 70),Z1284,Z1284⟩,⟨Z2136,Z6796,Z2136,Z2136⟩,⟨Z2995,Z7310,Z2995,Z2995⟩,⟨Z4767,(R Z7747 u101 101),Z4767,Z4767⟩⟩⟩,⟨⟨⟨Z377,Z5173,Z377,Z377⟩,⟨(R u85 Z1503 85),(R Z6280 u119 119),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6925 u70 70),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3260,(R (R Z7436 u77 77) u101 101),Z3260,Z3260⟩⟩,⟨⟨(R u74 Z716 74),Z5499,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1723,Z6536,Z1723,Z1723⟩,⟨(R u113 Z2515 113),(R Z7020 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,Z7532,Z3491,Z3491⟩⟩,⟨⟨(R u116 Z1034 116),Z5791,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z6717 u70 70),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u51 Z2793 51),(R Z7128 u71 71),(R u51 Z2793 51),(R u51 Z2793 51)⟩,⟨Z3763,(R Z7627 u119 119),Z3763,Z3763⟩⟩,⟨⟨Z1340,Z6018,Z1340,Z1340⟩,⟨Z2179,Z6815,Z2179,Z2179⟩,⟨Z3032,Z7331,Z3032,Z3032⟩,⟨Z4878,(R Z7771 u101 101),Z4878,Z4878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4910,Z7777,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u74 Z1349 74),(R (R Z6030 u70 70) u71 71),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2203,(R Z6831 u101 101),Z2203,Z2203⟩,⟨(R Z3047 u115 115),Z7348,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),Z5186,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u32 Z1521 32),Z6292,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2352 48),(R (R Z6933 u70 70) u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7442 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z737,Z5554,Z737,Z737⟩,⟨(R (R Z1735 u33 33) u50 50),Z6550,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7030 u70 70),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3510,Z7538,Z3510,Z3510⟩⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z5801,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨Z1977,(R (R Z6723 u70 70) u101 101),Z1977,Z1977⟩,⟨(R u51 Z2804 51),(R Z7134 u71 71),(R u51 Z2804 51),(R u51 Z2804 51)⟩,⟨Z3816,Z7632,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5058,(R (R Z7799 u101 101) u119 119),(R u1 Z104 1)⟩,⟨Z1394,(R Z6076 u70 70),Z1394,Z1394⟩,⟨Z2235,(R Z6852 u119 119),Z2235,Z2235⟩,⟨Z3115,Z7368,Z3115,Z3115⟩⟩,⟨⟨Z519,Z5258,Z519,Z519⟩,⟨(R u96 Z1560 96),(R Z6342 u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2402 48),(R Z6958 u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3328,(R Z7460 u77 77),Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5627,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u51 Z1784 51),(R Z6588 u119 119),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u116 Z2669 116),(R (R Z7064 u71 71) u119 119),(R u116 Z2669 116),(R u116 Z2669 116)⟩,⟨Z3614,(R Z7563 u119 119),Z3614,Z3614⟩⟩,⟨⟨(R u85 Z1175 85),Z5828,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2044 48),(R (R Z6744 u71 71) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),(R Z7153 u71 71),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3860,(R Z7707 u101 101),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5083,(R Z7827 u119 119),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),(R Z6118 u71 71),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),Z6876,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3156,(R Z7393 u119 119),Z3156,Z3156⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5290,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1607 96),Z6400,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),(R (R Z6988 u70 70) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3393,(R (R Z7485 u77 77) u119 119),Z3393,Z3393⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5681,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1848,(R Z6621 u101 101),Z1848,Z1848⟩,⟨Z2748,(R Z7086 u71 71),Z2748,Z2748⟩,⟨Z3658,Z7592,Z3658,Z3658⟩⟩,⟨⟨(R u96 Z1241 96),Z5870,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,(R Z6780 u77 77),Z2084,Z2084⟩,⟨Z2979,(R Z7296 u77 77),Z2979,Z2979⟩,⟨Z3878,Z7734,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z309,Z5143,Z309,Z309⟩,⟨Z1466,(R Z6166 u71 71),Z1466,Z1466⟩,⟨Z2311,(R (R Z6896 u70 70) u71 71),Z2311,Z2311⟩,⟨Z3206,(R Z7413 u77 77),Z3206,Z3206⟩⟩,⟨⟨Z628,Z5429,Z628,Z628⟩,⟨(R u96 Z1648 96),Z6496,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2478 112),(R Z7007 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3446,Z7517,Z3446,Z3446⟩⟩,⟨⟨Z1018,Z5727,Z1018,Z1018⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6686,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2776,(R Z7105 u71 71),Z2776,Z2776⟩,⟨Z3708,(R Z7610 u101 101),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5974,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2159 u10 10),(R Z6802 u119 119),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u51 Z3004 51),(R Z7316 u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩,⟨Z4843,Z7753,Z4843,Z4843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4931,Z7781,(R u1 Z41 1)⟩,⟨(R u74 Z1353 74),(R (R Z6042 u70 70) u77 77),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2214,Z6837,Z2214,Z2214⟩,⟨Z3052,(R Z7354 u101 101),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z497 74),Z5203,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1532 32),(R Z6310 u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2363 48),(R (R Z6941 u70 70) u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7446 u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z743,Z5560,Z743,Z743⟩,⟨Z1750,Z6560,Z1750,Z1750⟩,⟨(R u113 Z2556 113),(R Z7034 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3528,(R Z7543 u101 101),Z3528,Z3528⟩⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z5810,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨Z1992,(R Z6728 u70 70),Z1992,Z1992⟩,⟨Z2843,(R Z7138 u71 71),Z2843,Z2843⟩,⟨Z3827,Z7692,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z152,Z5062,(R (R Z7808 u101 101) u119 119),Z152⟩,⟨Z1400,(R (R Z6086 u70 70) u119 119),Z1400,Z1400⟩,⟨Z2239,(R Z6856 u101 101),Z2239,Z2239⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7374 u101 101),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z530,Z5262,Z530,Z530⟩,⟨(R u32 Z1576 32),Z6362,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2407 48),(R (R Z6963 u70 70) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,(R (R Z7465 u77 77) u101 101),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5644,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6594,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u116 Z2673 116),(R (R Z7068 u71 71) u77 77),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3618,Z7578,Z3618,Z3618⟩⟩,⟨⟨(R u32 Z1209 32),Z5832,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),Z6765,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2937 113),(R Z7157 u71 71),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z3864,(R Z7711 u101 101),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5110,Z7832,(R Z192 u67 67)⟩,⟨(R u32 Z1430 32),(R Z6132 u71 71),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),(R Z6880 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3175,(R Z7398 u77 77),Z3175,Z3175⟩⟩,⟨⟨(R Z586 u10 10),Z5303,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1629 32),Z6414,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2462 48),(R (R Z6993 u70 70) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3399,Z7491,Z3399,Z3399⟩⟩,⟨⟨(R u51 Z956 51),Z5693,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u116 Z1854 116),(R Z6628 u101 101),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7091 u71 71) u119 119),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3665,Z7596,Z3665,Z3665⟩⟩,⟨⟨(R u96 Z1247 96),(R Z5895 u77 77),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6786 u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2985,(R Z7300 u77 77),Z2985,Z2985⟩,⟨Z3885,Z7739,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5147,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1482,Z6254,Z1482,Z1482⟩,⟨Z2315,(R (R Z6900 u70 70) u71 71),Z2315,Z2315⟩,⟨Z3211,(R Z7418 u77 77),Z3211,Z3211⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5473,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1653 96),(R Z6504 u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z7012 u70 70) u101 101) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3452,Z7522,Z3452,Z3452⟩⟩,⟨⟨Z1023,Z5743,Z1023,Z1023⟩,⟨Z1930,(R Z6700 u119 119),Z1930,Z1930⟩,⟨Z2781,(R (R Z7120 u71 71) u101 101),Z2781,Z2781⟩,⟨Z3725,Z7615,Z3725,Z3725⟩⟩,⟨⟨Z1312,Z5994,Z1312,Z1312⟩,⟨Z2167,Z6807,Z2167,Z2167⟩,⟨(R u51 Z3016 51),Z7323,(R u51 Z3016 51),(R u51 Z3016 51)⟩,⟨Z4857,(R Z7763 u119 119),Z4857,Z4857⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5007,Z7790,(R u1 Z90 1)⟩,⟨Z1374,(R Z6058 u70 70),Z1374,Z1374⟩,⟨Z2226,Z6841,Z2226,Z2226⟩,⟨(R Z3078 u52 52),Z7359,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5226,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1546 96),(R Z6322 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2377 112),(R Z6946 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3318,(R Z7451 u77 77),Z3318,Z3318⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5583,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6569 u101 101),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7054 u71 71),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3560,(R Z7548 u119 119),Z3560,Z3560⟩⟩,⟨⟨(R Z1119 u21 21),Z5814,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z2024 u101 101) u119 119),(R Z6734 u71 71),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u116 Z2878 116),(R Z7143 u71 71),(R u116 Z2878 116),(R u116 Z2878 116)⟩,⟨Z3831,(R Z7697 u101 101),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z162,Z5066,(R (R Z7813 u101 101) u119 119),Z162⟩,⟨Z1404,(R Z6098 u70 70),Z1404,Z1404⟩,⟨(R u48 Z2247 48),(R Z6861 u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3145,(R Z7379 u119 119),Z3145,Z3145⟩⟩,⟨⟨(R Z536 u9 9),Z5266,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1599 96),(R Z6372 u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),(R Z6968 u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3359,(R Z7471 u77 77),Z3359,Z3359⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5652,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1818,(R Z6602 u101 101),Z1818,Z1818⟩,⟨(R u116 (R Z2677 u115 115) 116),(R (R Z7073 u71 71) u77 77),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,⟨Z3633,Z7583,Z3633,Z3633⟩⟩,⟨⟨(R u32 Z1218 32),Z5852,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),Z6770,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,(R Z7166 u71 71),Z2958,Z2958⟩,⟨Z3870,Z7717,Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z263,Z5132,Z7848,Z263⟩,⟨(R u96 Z1444 96),(R (R Z6140 u71 71) u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),(R (R Z6885 u70 70) u71 71),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3181,(R (R Z7403 u77 77) u101 101),Z3181,Z3181⟩⟩,⟨⟨(R u74 Z593 74),Z5309,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1638 32),(R Z6420 u101 101),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2468 48),(R Z6998 u70 70),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3432,Z7496,Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5704,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1860 116),(R Z6639 u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2764,(R Z7096 u71 71),Z2764,Z2764⟩,⟨Z3675,(R Z7601 u119 119),Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5943,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6792 u77 77),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2991,(R Z7305 u77 77),Z2991,Z2991⟩,⟨Z4757,(R (R Z7744 u101 101) u119 119),Z4757,Z4757⟩⟩⟩,⟨⟨⟨Z357,Z5163,Z357,Z357⟩,⟨(R u85 Z1497 85),(R Z6262 u101 101),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z6922 u70 70),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3236,(R Z7422 u77 77),Z3236,Z3236⟩⟩,⟨⟨Z680,Z5483,Z680,Z680⟩,⟨(R u96 Z1657 96),(R Z6520 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),(R Z7017 u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3462,Z7529,Z3462,Z3462⟩⟩,⟨⟨(R u116 Z1028 116),Z5749,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1948,(R (R Z6713 u70 70) u71 71),Z1948,Z1948⟩,⟨Z2785,(R Z7125 u71 71),Z2785,Z2785⟩,⟨Z3760,Z7624,Z3760,Z3760⟩⟩,⟨⟨(R u74 Z1336 74),Z6012,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u74 Z2171 74),Z6811,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3028,(R Z7328 u119 119),Z3028,Z3028⟩,⟨Z4871,Z7767,Z4871,Z4871⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5042,Z7794,(R u1 Z100 1)⟩,⟨Z1385,(R Z6066 u70 70),Z1385,Z1385⟩,⟨Z2231,Z6847,Z2231,Z2231⟩,⟨Z3101,Z7363,Z3101,Z3101⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5247,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1556 96),(R (R Z6334 u77 77) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),(R Z6952 u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,(R Z7456 u77 77),Z3324,Z3324⟩⟩,⟨⟨Z777,Z5603,Z777,Z777⟩,⟨(R u51 Z1771 51),Z6574,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7059 u71 71),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3578,Z7558,Z3578,Z3578⟩⟩,⟨⟨(R Z1147 u70 70),Z5823,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R Z2028 u71 71) u119 119),(R Z6739 u71 71),(R (R Z2028 u71 71) u119 119),(R (R Z2028 u71 71) u119 119)⟩,⟨(R u113 Z2921 113),(R (R (R Z7148 u71 71) u101 101) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3848,Z7702,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z184,Z5070,(R Z7817 u101 101),Z184⟩,⟨Z1409,(R (R Z6110 u71 71) u77 77),Z1409,Z1409⟩,⟨(R u48 Z2254 48),Z6866,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3152,Z7389,Z3152,Z3152⟩⟩,⟨⟨Z548,Z5278,Z548,Z548⟩,⟨(R u96 Z1603 96),Z6384,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),(R Z6983 u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3380,(R Z7481 u77 77),Z3380,Z3380⟩⟩,⟨⟨Z920,Z5666,Z920,Z920⟩,⟨(R Z1844 u52 52),(R (R Z6614 u101 101) u119 119),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2712 113),(R (R Z7080 u71 71) u77 77),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3641,Z7587,Z3641,Z3641⟩⟩,⟨⟨(R u96 Z1232 96),Z5864,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),Z6776,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7170 u71 71),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3874,(R Z7728 u119 119),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5139,Z7852,(R Z272 u5 5)⟩,⟨(R u96 Z1451 96),(R Z6152 u71 71),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2302,(R (R Z6891 u70 70) u71 71),Z2302,Z2302⟩,⟨Z3191,(R Z7408 u77 77),Z3191,Z3191⟩⟩,⟨⟨(R u74 Z606 74),Z5414,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1644 96),Z6440,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2474 112),(R Z7002 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3437,Z7512,Z3437,Z3437⟩⟩,⟨⟨Z990,Z5718,Z990,Z990⟩,⟨(R (R Z1892 u33 33) u53 53),Z6652,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2771,(R Z7100 u71 71),Z2771,Z2771⟩,⟨Z3701,(R Z7605 u101 101),Z3701,Z3701⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z5958 u71 71),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2138,Z6797,Z2138,Z2138⟩,⟨Z2996,Z7311,Z2996,Z2996⟩,⟨Z4769,Z7749,Z4769,Z4769⟩⟩⟩,⟨⟨⟨Z378,Z5178,Z378,Z378⟩,⟨Z1505,Z6282,Z1505,Z1505⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6927 u70 70),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R Z3261 u119 119),(R Z7437 u77 77),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5501,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨Z1725,(R Z6538 u101 101),Z1725,Z1725⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7021 u70 70),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3493,Z7534,Z3493,Z3493⟩⟩,⟨⟨Z1036,Z5792,Z1036,Z1036⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z6718 u70 70),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u51 Z2794 51),(R (R Z7129 u71 71) u101 101),(R u51 Z2794 51),(R u51 Z2794 51)⟩,⟨Z3764,(R Z7628 u119 119),Z3764,Z3764⟩⟩,⟨⟨(R u74 Z1341 74),Z6020,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u74 Z2182 74),Z6816,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3035,Z7343,Z3035,Z3035⟩,⟨Z4900,(R (R Z7772 u101 101) u119 119),Z4900,Z4900⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4916,(R Z7778 u119 119),(R u1 Z36 1)⟩,⟨(R u74 Z1350 74),(R (R Z6032 u70 70) u71 71),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2204,Z6832,Z2204,Z2204⟩,⟨(R Z3049 u115 115),(R Z7349 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z5189,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1522 32),(R Z6294 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2360 48),(R (R Z6936 u70 70) u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7443 u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z738,Z5555,Z738,Z738⟩,⟨(R (R Z1736 u33 33) u50 50),Z6552,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2553 113),(R (R Z7031 u70 70) u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3512,(R Z7539 u101 101),Z3512,Z3512⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5804,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1987,(R Z6724 u70 70),Z1987,Z1987⟩,⟨(R u51 Z2805 51),(R Z7135 u71 71),(R u51 Z2805 51),(R u51 Z2805 51)⟩,⟨Z3817,Z7688,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z141,Z5059,(R Z7800 u101 101),Z141⟩,⟨Z1395,(R Z6081 u70 70),Z1395,Z1395⟩,⟨Z2236,Z6853,Z2236,Z2236⟩,⟨Z3121,Z7369,Z3121,Z3121⟩⟩,⟨⟨Z521,Z5259,Z521,Z521⟩,⟨(R u96 Z1561 96),(R Z6346 u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2403 48),(R Z6960 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,(R (R Z7461 u77 77) u101 101),Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5630,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1785 51),Z6589,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u116 Z2670 116),(R Z7065 u71 71),(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3615,Z7564,Z3615,Z3615⟩⟩,⟨⟨(R u85 Z1185 85),Z5829,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2045 48),(R Z6745 u71 71),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2933 113),(R (R Z7154 u71 71) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3861,(R (R Z7708 u101 101) u119 119),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5091,(R Z7828 u119 119),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1420 32),(R Z6120 u71 71),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2266,Z6877,Z2266,Z2266⟩,⟨Z3157,(R Z7394 u119 119),Z3157,Z3157⟩⟩,⟨⟨(R Z563 u67 67),Z5291,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1608 96),Z6406,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2456 48),(R Z6990 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3394,(R Z7486 u77 77),Z3394,Z3394⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5687,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u116 Z1850 116),(R Z6623 u101 101),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2749,(R (R Z7087 u71 71) u101 101),Z2749,Z2749⟩,⟨Z3660,(R Z7593 u119 119),Z3660,Z3660⟩⟩,⟨⟨(R u96 Z1242 96),Z5871,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6783 u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2982,(R Z7297 u77 77),Z2982,Z2982⟩,⟨Z3879,Z7736,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z310,Z5144,Z310,Z310⟩,⟨Z1472,(R Z6234 u77 77),Z1472,Z1472⟩,⟨Z2312,(R (R (R Z6897 u70 70) u71 71) u119 119),Z2312,Z2312⟩,⟨Z3207,(R Z7414 u77 77),Z3207,Z3207⟩⟩,⟨⟨Z634,Z5430,Z634,Z634⟩,⟨(R u96 Z1650 96),Z6498,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),(R Z7008 u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3447,(R Z7518 u119 119),Z3447,Z3447⟩⟩,⟨⟨(R u116 Z1019 116),Z5730,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1924,Z6688,Z1924,Z1924⟩,⟨Z2777,(R Z7106 u71 71),Z2777,Z2777⟩,⟨Z3710,(R Z7611 u101 101),Z3710,Z3710⟩⟩,⟨⟨Z1307,Z5980,Z1307,Z1307⟩,⟨(R Z2162 u10 10),Z6803,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3005,Z7318,Z3005,Z3005⟩,⟨Z4848,(R Z7759 u119 119),Z4848,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4932,(R Z7787 u119 119),(R u1 Z42 1)⟩,⟨Z1355,(R Z6046 u70 70),Z1355,Z1355⟩,⟨Z2217,Z6838,Z2217,Z2217⟩,⟨Z3055,Z7355,Z3055,Z3055⟩⟩,⟨⟨(R u74 Z498 74),Z5211,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1533 32),(R Z6314 u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z6942 u70 70) u77 77) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7448 u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z748,Z5561,Z748,Z748⟩,⟨Z1755,Z6564,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z7035 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3534,(R Z7544 u101 101),Z3534,Z3534⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5811,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1993,(R Z6729 u70 70),Z1993,Z1993⟩,⟨Z2864,(R Z7140 u71 71),Z2864,Z2864⟩,⟨Z3828,(R Z7693 u119 119),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z158,Z5063,(R Z7809 u101 101),Z158⟩,⟨Z1401,(R Z6092 u70 70),Z1401,Z1401⟩,⟨Z2240,(R Z6858 u101 101),Z2240,Z2240⟩,⟨Z3132,(R Z7375 u101 101),Z3132,Z3132⟩⟩,⟨⟨Z531,Z5263,Z531,Z531⟩,⟨(R u32 Z1578 32),Z6364,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),(R Z6964 u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,(R (R Z7466 u77 77) u101 101),Z3339,Z3339⟩⟩,⟨⟨Z883,Z5645,Z883,Z883⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6596,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u116 Z2674 116),(R (R Z7069 u71 71) u77 77),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3619,Z7579,Z3619,Z3619⟩⟩,⟨⟨(R u32 Z1212 32),Z5833,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),Z6766,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2939 113),(R (R Z7163 u71 71) u119 119),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3866,Z7713,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z258,Z5116,(R Z7844 u119 119),Z258⟩,⟨(R u32 Z1431 32),(R Z6134 u71 71),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),Z6881,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3176,(R Z7400 u77 77),Z3176,Z3176⟩⟩,⟨⟨(R Z588 u10 10),Z5304,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1632 32),Z6415,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2465 48),(R Z6994 u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3424,Z7492,Z3424,Z3424⟩⟩,⟨⟨(R Z957 u17 17),Z5695,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u116 Z1856 116),Z6636,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7092 u71 71),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3666,(R Z7597 u101 101),Z3666,Z3666⟩⟩,⟨⟨Z1254,(R Z5923 u101 101),Z1254,Z1254⟩,⟨Z2110,(R (R Z6789 u77 77) u119 119),Z2110,Z2110⟩,⟨Z2988,(R Z7302 u77 77),Z2988,Z2988⟩,⟨Z3886,Z7740,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z353,Z5152,Z353,Z353⟩,⟨Z1485,Z6256,Z1485,Z1485⟩,⟨Z2327,(R (R Z6917 u70 70) u77 77),Z2327,Z2327⟩,⟨Z3222,(R (R Z7419 u77 77) u119 119),Z3222,Z3222⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5476,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1654 96),Z6506,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),(R (R Z7013 u70 70) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3454,(R Z7523 u101 101),Z3454,Z3454⟩⟩,⟨⟨(R u116 Z1024 116),Z5744,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1931,Z6705,Z1931,Z1931⟩,⟨Z2782,(R Z7121 u71 71),Z2782,Z2782⟩,⟨Z3756,Z7616,Z3756,Z3756⟩⟩,⟨⟨Z1316,Z6002,Z1316,Z1316⟩,⟨Z2168,Z6808,Z2168,Z2168⟩,⟨(R u51 Z3017 51),(R Z7324 u101 101),(R u51 Z3017 51),(R u51 Z3017 51)⟩,⟨Z4858,(R Z7764 u119 119),Z4858,Z4858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5022,(R Z7791 u119 119),(R u1 Z91 1)⟩,⟨Z1375,(R Z6060 u70 70),Z1375,Z1375⟩,⟨Z2228,Z6843,Z2228,Z2228⟩,⟨(R u116 Z3080 116),Z7360,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5236,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),(R Z6324 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2378 112),(R Z6949 u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3319,(R Z7452 u77 77),Z3319,Z3319⟩⟩,⟨⟨(R Z773 u77 77),Z5586,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6570 u101 101),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7055 u71 71),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3561,Z7550,Z3561,Z3561⟩⟩,⟨⟨(R u85 Z1122 85),Z5815,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z6735 u71 71),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R u116 Z2879 116),(R Z7144 u71 71),(R u116 Z2879 116),(R u116 Z2879 116)⟩,⟨Z3832,Z7698,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z163,Z5067,(R (R Z7814 u101 101) u119 119),Z163⟩,⟨Z1406,(R Z6100 u70 70),Z1406,Z1406⟩,⟨(R u48 Z2248 48),(R Z6862 u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3146,Z7381,Z3146,Z3146⟩⟩,⟨⟨(R Z538 u9 9),Z5267,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1600 96),Z6374,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),(R Z6969 u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3372,(R Z7472 u77 77),Z3372,Z3372⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5657,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1822,(R Z6604 u101 101),Z1822,Z1822⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R Z7075 u71 71) u77 77),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,⟨Z3635,(R Z7584 u119 119),Z3635,Z3635⟩⟩,⟨⟨(R u32 Z1219 32),Z5858,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),(R Z6771 u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,(R (R Z7167 u71 71) u119 119),Z2959,Z2959⟩,⟨Z3871,(R Z7723 u119 119),Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z267,Z5133,(R Z7849 u119 119),Z267⟩,⟨(R u96 Z1445 96),(R Z6142 u71 71),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),(R (R Z6887 u70 70) u71 71),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3182,(R Z7404 u77 77),Z3182,Z3182⟩⟩,⟨⟨(R u74 Z594 74),Z5312,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1640 32),Z6422,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2471 48),(R Z6999 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3433,(R Z7497 u119 119),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5706,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1863 116),(R Z6640 u119 119),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2768,(R Z7097 u71 71),Z2768,Z2768⟩,⟨Z3677,Z7602,Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5951,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6793,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2993,(R Z7306 u77 77),Z2993,Z2993⟩,⟨Z4759,(R Z7745 u101 101),Z4759,Z4759⟩⟩⟩,⟨⟨⟨Z359,Z5164,Z359,Z359⟩,⟨Z1499,Z6266,Z1499,Z1499⟩,⟨(R Z2344 u77 77),(R Z6923 u70 70),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3249,(R Z7434 u77 77),Z3249,Z3249⟩⟩,⟨⟨(R Z694 u10 10),Z5484,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1658 96),Z6526,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2507 113),(R (R Z7018 u70 70) u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,Z7530,Z3465,Z3465⟩⟩,⟨⟨(R u116 Z1030 116),Z5785,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1967,(R Z6715 u70 70),Z1967,Z1967⟩,⟨Z2786,(R Z7126 u71 71),Z2786,Z2786⟩,⟨Z3761,Z7625,Z3761,Z3761⟩⟩,⟨⟨Z1337,(R Z6014 u119 119),Z1337,Z1337⟩,⟨(R u74 Z2172 74),Z6813,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3029,Z7329,Z3029,Z3029⟩,⟨Z4874,Z7768,Z4874,Z4874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5053,Z7795,(R u1 Z101 1)⟩,⟨Z1388,(R (R Z6070 u70 70) u101 101),Z1388,Z1388⟩,⟨Z2232,(R Z6848 u101 101),Z2232,Z2232⟩,⟨Z3105,Z7365,Z3105,Z3105⟩⟩,⟨⟨Z512,Z5249,Z512,Z512⟩,⟨(R u96 Z1557 96),(R (R Z6336 u77 77) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),(R Z6954 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,(R (R Z7457 u77 77) u119 119),Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5617,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u51 Z1773 51),Z6576,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R (R u51 Z2600 51) u52 52),(R (R Z7060 u71 71) u101 101),(R (R u51 Z2600 51) u52 52),(R (R u51 Z2600 51) u52 52)⟩,⟨Z3589,Z7559,Z3589,Z3589⟩⟩,⟨⟨Z1148,Z5824,Z1148,Z1148⟩,⟨(R (R (R Z2029 u71 71) u101 101) u119 119),(R (R Z6740 u71 71) u101 101),(R (R (R Z2029 u71 71) u101 101) u119 119),(R (R (R Z2029 u71 71) u101 101) u119 119)⟩,⟨(R u113 Z2924 113),(R (R Z7149 u71 71) u101 101),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3849,Z7703,Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z185,Z5071,(R Z7823 u119 119),Z185⟩,⟨Z1410,(R (R Z6112 u71 71) u77 77),Z1410,Z1410⟩,⟨(R u48 Z2255 48),Z6867,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3153,Z7390,Z3153,Z3153⟩⟩,⟨⟨Z557,Z5280,Z557,Z557⟩,⟨(R u96 Z1604 96),(R Z6388 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),(R (R Z6984 u70 70) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3384,(R Z7482 u77 77),Z3384,Z3384⟩⟩,⟨⟨Z927,Z5671,Z927,Z927⟩,⟨Z1845,(R (R Z6616 u101 101) u119 119),Z1845,Z1845⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z7082 u71 71),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,⟨Z3651,Z7588,Z3651,Z3651⟩⟩,⟨⟨(R u96 Z1235 96),Z5865,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),Z6777,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7171 u71 71),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3875,(R Z7729 u119 119),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z305,Z5140,Z305,Z305⟩,⟨(R u96 Z1452 96),(R (R Z6156 u71 71) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2305,(R (R Z6892 u70 70) u71 71),Z2305,Z2305⟩,⟨Z3193,(R Z7409 u77 77),Z3193,Z3193⟩⟩,⟨⟨Z616,Z5417,Z616,Z616⟩,⟨(R u96 Z1645 96),Z6442,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2475 112),(R Z7004 u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3439,Z7513,Z3439,Z3439⟩⟩,⟨⟨Z992,Z5720,Z992,Z992⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6676 u119 119),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2773,(R Z7102 u71 71),Z2773,Z2773⟩,⟨Z3703,(R Z7607 u101 101),Z3703,Z3703⟩⟩,⟨⟨(R Z1302 u81 81),Z5966,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2141,(R Z6798 u101 101),Z2141,Z2141⟩,⟨Z2997,(R Z7312 u101 101),Z2997,Z2997⟩,⟨Z4773,(R Z7750 u119 119),Z4773,Z4773⟩⟩⟩,⟨⟨⟨Z379,Z5183,Z379,Z379⟩,⟨(R u85 Z1510 85),Z6284,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2349 48),(R (R Z6928 u70 70) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3262 u119 119),(R Z7439 u77 77),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z724,Z5505,Z724,Z724⟩,⟨Z1730,(R Z6540 u101 101),Z1730,Z1730⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z7027 u70 70) u119 119),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3495,(R Z7535 u119 119),Z3495,Z3495⟩⟩,⟨⟨(R u85 Z1070 85),Z5794,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z6720 u70 70),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2795,(R Z7130 u71 71),Z2795,Z2795⟩,⟨Z3787,(R Z7629 u119 119),Z3787,Z3787⟩⟩,⟨⟨Z1342,Z6022,Z1342,Z1342⟩,⟨Z2183,Z6817,Z2183,Z2183⟩,⟨Z3041,Z7344,Z3041,Z3041⟩,⟨Z4902,(R Z7773 u101 101),Z4902,Z4902⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4926,Z7779,(R u1 Z38 1)⟩,⟨Z1351,(R Z6038 u70 70),Z1351,Z1351⟩,⟨Z2205,Z6834,Z2205,Z2205⟩,⟨(R Z3050 u115 115),Z7351,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z404 u71 71),Z5192,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u32 Z1523 32),(R Z6298 u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2361 48),(R (R Z6937 u70 70) u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7444 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z739,Z5557,Z739,Z739⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6554 u119 119),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2554 113),(R (R Z7032 u70 70) u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3514,(R Z7541 u101 101),Z3514,Z3514⟩⟩,⟨⟨(R u85 Z1083 85),Z5807,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1989,(R Z6726 u70 70),Z1989,Z1989⟩,⟨Z2807,(R Z7136 u71 71),Z2807,Z2807⟩,⟨Z3823,(R Z7689 u101 101),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z146,Z5060,(R Z7801 u101 101),Z146⟩,⟨Z1397,(R Z6082 u70 70),Z1397,Z1397⟩,⟨Z2237,Z6854,Z2237,Z2237⟩,⟨(R Z3128 u57 57),(R Z7372 u101 101),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z522,Z5260,Z522,Z522⟩,⟨(R u32 Z1573 32),Z6352,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),(R Z6961 u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,(R (R Z7463 u77 77) u101 101),Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5631,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1787 u33 33),Z6591,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u116 Z2671 116),(R Z7066 u71 71),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3616,Z7565,Z3616,Z3616⟩⟩,⟨⟨(R (R Z1199 u71 71) u119 119),Z5830,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R u48 Z2047 48),(R Z6746 u71 71),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2934 113),(R Z7155 u71 71),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3862,(R Z7709 u101 101),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5097,(R Z7829 u119 119),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1425 32),(R Z6126 u71 71),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2269 112),(R Z6878 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,Z7396,Z3158,Z3158⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5293,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1627 32),Z6412,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2457 48),(R Z6991 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3395,(R Z7487 u77 77),Z3395,Z3395⟩⟩,⟨⟨Z936,Z5688,Z936,Z936⟩,⟨Z1851,(R Z6624 u101 101),Z1851,Z1851⟩,⟨Z2750,(R Z7088 u71 71),Z2750,Z2750⟩,⟨Z3661,Z7594,Z3661,Z3661⟩⟩,⟨⟨(R u96 Z1244 96),Z5872,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6784 u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2983,(R Z7298 u77 77),Z2983,Z2983⟩,⟨Z3880,(R Z7737 u119 119),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z322 u5 5),Z5145,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1476,Z6238,Z1476,Z1476⟩,⟨Z2313,(R (R Z6898 u70 70) u71 71),Z2313,Z2313⟩,⟨Z3208,(R (R Z7415 u77 77) u101 101),Z3208,Z3208⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5453,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1651 96),Z6500,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2480 112),(R (R Z7009 u70 70) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3449,Z7520,Z3449,Z3449⟩⟩,⟨⟨Z1021,Z5731,Z1021,Z1021⟩,⟨Z1925,(R Z6692 u119 119),Z1925,Z1925⟩,⟨Z2778,(R Z7118 u71 71),Z2778,Z2778⟩,⟨Z3715,Z7613,Z3715,Z3715⟩⟩,⟨⟨Z1309,Z5986,Z1309,Z1309⟩,⟨Z2164,Z6804,Z2164,Z2164⟩,⟨(R u51 Z3008 51),Z7321,(R u51 Z3008 51),(R u51 Z3008 51)⟩,⟨Z4850,Z7760,Z4850,Z4850⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4996,Z7788,(R u1 Z45 1)⟩,⟨Z1360,(R Z6048 u70 70),Z1360,Z1360⟩,⟨Z2219,Z6839,Z2219,Z2219⟩,⟨Z3075,Z7357,Z3075,Z3075⟩⟩,⟨⟨(R u74 Z501 74),Z5213,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1534 32),(R Z6316 u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2375 112),(R (R Z6943 u70 70) u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7449 u77 77) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z749,Z5562,Z749,Z749⟩,⟨(R Z1759 u97 97),Z6566,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2558 113),(R Z7036 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3553,(R Z7545 u101 101),Z3553,Z3553⟩⟩,⟨⟨Z1095,Z5812,Z1095,Z1095⟩,⟨Z1996,(R Z6730 u70 70),Z1996,Z1996⟩,⟨(R Z2865 u52 52),(R (R Z7141 u71 71) u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3829,Z7695,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z159,Z5064,(R Z7811 u101 101),Z159⟩,⟨Z1402,(R Z6093 u70 70),Z1402,Z1402⟩,⟨Z2241,(R (R Z6859 u101 101) u119 119),Z2241,Z2241⟩,⟨Z3133,(R Z7376 u101 101),Z3133,Z3133⟩⟩,⟨⟨(R Z534 u9 9),Z5264,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1580 32),Z6368,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2411 48),(R Z6966 u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3351,(R Z7469 u77 77),Z3351,Z3351⟩⟩,⟨⟨Z894,Z5646,Z894,Z894⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6598,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z7071 u71 71) u77 77),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,⟨Z3620,(R Z7580 u101 101),Z3620,Z3620⟩⟩,⟨⟨(R u32 Z1215 32),Z5837,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),Z6768,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2942,(R Z7164 u71 71),Z2942,Z2942⟩,⟨Z3868,(R Z7714 u119 119),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z261,Z5122,(R Z7845 u119 119),Z261⟩,⟨(R u32 Z1432 32),(R Z6136 u71 71),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),Z6882,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3179,(R Z7401 u77 77),Z3179,Z3179⟩⟩,⟨⟨Z590,Z5305,Z590,Z590⟩,⟨(R u32 Z1633 32),Z6416,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2466 48),(R Z6996 u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3425,(R Z7493 u101 101),Z3425,Z3425⟩⟩,⟨⟨Z967,Z5697,Z967,Z967⟩,⟨(R u116 Z1858 116),(R Z6637 u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7093 u71 71),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3668,Z7598,Z3668,Z3668⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5926,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2130 u97 97),(R Z6790 u77 77),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2989,(R (R Z7303 u77 77) u119 119),Z2989,Z2989⟩,⟨Z4745,(R Z7741 u101 101),Z4745,Z4745⟩⟩⟩,⟨⟨⟨Z354,Z5158,Z354,Z354⟩,⟨(R Z1488 u21 21),Z6258,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2333,(R Z6918 u70 70),Z2333,Z2333⟩,⟨Z3228,(R Z7420 u77 77),Z3228,Z3228⟩⟩,⟨⟨Z671,Z5478,Z671,Z671⟩,⟨(R u96 Z1655 96),Z6516,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),(R (R Z7014 u70 70) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3455,Z7524,Z3455,Z3455⟩⟩,⟨⟨(R u116 Z1025 116),Z5745,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1934,Z6707,Z1934,Z1934⟩,⟨Z2783,(R Z7123 u71 71),Z2783,Z2783⟩,⟨Z3758,Z7617,Z3758,Z3758⟩⟩,⟨⟨(R Z1330 u10 10),Z6004,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2169 74),Z6809,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u51 Z3019 51),Z7325,(R u51 Z3019 51),(R u51 Z3019 51)⟩,⟨Z4863,(R Z7765 u119 119),Z4863,Z4863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5024,(R Z7792 u119 119),(R u1 Z92 1)⟩,⟨Z1376,(R Z6062 u70 70),Z1376,Z1376⟩,⟨Z2229,(R Z6844 u119 119),Z2229,Z2229⟩,⟨(R u116 Z3087 116),Z7361,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5239,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1548 96),(R Z6330 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2385 112),(R Z6950 u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3321,(R (R Z7453 u77 77) u101 101),Z3321,Z3321⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5597,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6571 u101 101),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7057 u71 71),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3564,Z7551,Z3564,Z3564⟩⟩,⟨⟨(R u85 Z1126 85),Z5816,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R (R Z2026 u71 71) u101 101) u119 119),(R Z6737 u71 71),(R (R (R Z2026 u71 71) u101 101) u119 119),(R (R (R Z2026 u71 71) u101 101) u119 119)⟩,⟨(R u116 Z2885 116),(R (R Z7145 u71 71) u101 101),(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3842,Z7700,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z164,Z5068,(R Z7815 u101 101),Z164⟩,⟨Z1407,(R Z6106 u71 71),Z1407,Z1407⟩,⟨(R u48 Z2249 48),Z6864,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3150,Z7382,Z3150,Z3150⟩⟩,⟨⟨Z544,Z5272,Z544,Z544⟩,⟨(R u96 Z1601 96),Z6376,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),(R Z6970 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3375,(R (R Z7479 u77 77) u119 119),Z3375,Z3375⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5658,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1839 u52 52),(R Z6610 u101 101),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R (R Z7078 u71 71) u77 77) u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3637,Z7585,Z3637,Z3637⟩⟩,⟨⟨(R u32 Z1221 32),Z5859,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),Z6774,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,(R (R Z7168 u71 71) u119 119),Z2962,Z2962⟩,⟨Z3872,Z7724,Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5137,(R Z7850 u119 119),(R Z269 u5 5)⟩,⟨(R u96 Z1446 96),(R Z6144 u71 71),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,(R (R Z6888 u70 70) u71 71),Z2295,Z2295⟩,⟨Z3184,(R Z7406 u77 77),Z3184,Z3184⟩⟩,⟨⟨(R u74 Z595 74),Z5362,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1642 32),Z6432,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2472 112),(R Z7000 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3434,Z7498,Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5707,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1864 116),Z6646,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2769,(R Z7098 u71 71),Z2769,Z2769⟩,⟨Z3697,Z7603,Z3697,Z3697⟩⟩,⟨⟨Z1281,(R Z5954 u70 70),Z1281,Z1281⟩,⟨(R (R Z2135 u73 73) u97 97),Z6795,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2994,Z7307,Z2994,Z2994⟩,⟨Z4763,(R Z7746 u101 101),Z4763,Z4763⟩⟩⟩,⟨⟨⟨Z360,Z5167,Z360,Z360⟩,⟨(R u85 Z1501 85),Z6274,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z6924 u70 70) u101 101),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R Z3258 u119 119),(R Z7435 u77 77),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z697 u10 10),Z5487,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1712,Z6528,Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R Z7019 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R Z7531 u101 101),Z3488,Z3488⟩⟩,⟨⟨(R u116 Z1031 116),Z5788,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1971 u101 101),(R (R Z6716 u70 70) u77 77),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u51 Z2792 51),(R Z7127 u71 71),(R u51 Z2792 51),(R u51 Z2792 51)⟩,⟨Z3762,Z7626,Z3762,Z3762⟩⟩,⟨⟨(R u74 Z1339 74),(R Z6016 u119 119),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2176,(R Z6814 u119 119),Z2176,Z2176⟩,⟨Z3031,Z7330,Z3031,Z3031⟩,⟨Z4875,(R Z7769 u101 101),Z4875,Z4875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5056,Z7796,(R u1 Z102 1)⟩,⟨Z1389,(R (R Z6072 u70 70) u101 101),Z1389,Z1389⟩,⟨Z2233,Z6849,Z2233,Z2233⟩,⟨Z3108,(R Z7366 u119 119),Z3108,Z3108⟩⟩,⟨⟨Z517,Z5253,Z517,Z517⟩,⟨(R u96 Z1558 96),(R Z6338 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),(R (R Z6955 u70 70) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,(R Z7458 u77 77),Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5623,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u51 Z1775 51),Z6584,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u116 Z2667 116),(R Z7061 u71 71),(R u116 Z2667 116),(R u116 Z2667 116)⟩,⟨Z3595,Z7560,Z3595,Z3595⟩⟩,⟨⟨Z1158,Z5826,Z1158,Z1158⟩,⟨(R u48 Z2039 48),(R Z6741 u71 71),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),(R (R Z7150 u71 71) u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3854,Z7704,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z186,Z5072,Z7824,Z186⟩,⟨Z1411,(R Z6114 u71 71),Z1411,Z1411⟩,⟨(R u48 Z2259 48),(R Z6874 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3154,Z7391,Z3154,Z3154⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5286,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1605 96),Z6390,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),(R Z6985 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3385,(R (R Z7483 u77 77) u119 119),Z3385,Z3385⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5675,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1846,(R Z6618 u101 101),Z1846,Z1846⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7084 u71 71),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,⟨Z3653,(R Z7589 u101 101),Z3653,Z3653⟩⟩,⟨⟨(R u96 Z1236 96),Z5868,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2079,Z6778,Z2079,Z2079⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7172 u71 71),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3876,Z7732,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z307,Z5141,Z307,Z307⟩,⟨(R u96 Z1456 96),(R Z6160 u71 71),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2308,(R (R (R Z6893 u70 70) u71 71) u101 101),Z2308,Z2308⟩,⟨Z3194,(R Z7410 u77 77),Z3194,Z3194⟩⟩,⟨⟨Z621,Z5423,Z621,Z621⟩,⟨(R u96 Z1646 96),Z6444,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2476 112),(R (R Z7005 u70 70) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3443,(R Z7514 u101 101),Z3443,Z3443⟩⟩,⟨⟨(R Z1014 u52 52),Z5723,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6680,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2774,(R (R Z7103 u71 71) u119 119),Z2774,Z2774⟩,⟨Z3704,(R (R Z7608 u101 101) u119 119),Z3704,Z3704⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5968,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2144,Z6799,Z2144,Z2144⟩,⟨Z2998,Z7313,Z2998,Z2998⟩,⟨Z4775,Z7751,Z4775,Z4775⟩⟩⟩,⟨⟨⟨Z398,Z5184,Z398,Z398⟩,⟨(R Z1515 u77 77),Z6288,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2350 48),(R Z6931 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,(R (R Z7440 u77 77) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z735,Z5508,Z735,Z735⟩,⟨(R (R Z1733 u33 33) u50 50),Z6542,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7028 u70 70),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3496,Z7536,Z3496,Z3496⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5797,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z6721 u70 70),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2796,(R Z7132 u71 71),Z2796,Z2796⟩,⟨Z3810,Z7630,Z3810,Z3810⟩⟩,⟨⟨(R u74 Z1343 74),Z6024,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2189,Z6829,Z2189,Z2189⟩,⟨Z3044,(R Z7345 u101 101),Z3044,Z3044⟩,⟨Z4903,(R Z7774 u101 101),Z4903,Z4903⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31912 ok31912)
