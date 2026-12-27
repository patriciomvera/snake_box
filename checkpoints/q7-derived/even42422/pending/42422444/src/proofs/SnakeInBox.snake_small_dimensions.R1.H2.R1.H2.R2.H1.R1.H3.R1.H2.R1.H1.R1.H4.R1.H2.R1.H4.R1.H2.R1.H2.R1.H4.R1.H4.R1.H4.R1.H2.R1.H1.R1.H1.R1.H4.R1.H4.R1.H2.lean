import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s35046 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3211639) (lf 1098962979259219994) (lf 1138821)) (node (lf 101166882300068) (lf 8855419032465845207080) (lf 101166882300068) (lf 101166882300068)) (node (lf 14027399365) (lf 90166933094433) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 7453250294686092181516) (lf 7584194605) (lf 7584194605))) (node (node (lf 95118293049477) (lf 9371864802941729341456) (lf 882803388063301670) (lf 95118293049477)) (node (lf 11879686289) (lf 8043744286519220420662) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 141299190513714) (lf 5436465169) (lf 5436465169)) (node (lf 140754200461496) (lf 90167872618516) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 87421443301523) (lf 9371909843336049639448) (lf 93466408058922) (lf 87421443301523)) (node (lf 12416639129) (lf 9298239996915272777818) (lf 12416639129) (lf 12416639129)) (node (lf 14967038103) (lf 1126034055449444385) (lf 14967038103) (lf 14967038103)) (node (lf 3195149) (lf 6272586621870053474326) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663781805736230924) (lf 9372062967922403770396) (lf 1062960570653573194) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 107756703195156) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 9002776794681489833992) (lf 16980353237) (lf 16980353237)) (node (lf 3359035) (lf 8707809041183276679190) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899151881) (lf 3506557) (lf 6567806592340562624548) (lf 4899151881)) (node (lf 24741897609229) (lf 9298122878036193493036) (lf 24741897609229) (lf 24741897609229)) (node (lf 113263389532298) (lf 111055640772641) (lf 113263389532298) (lf 113263389532298)) (node (lf 8523751535) (lf 909804097522712588) (lf 8523751535) (lf 8523751535))) (node (node (lf 11745353867) (lf 7600761203478323494936) (lf 111057654333478) (lf 11745353867)) (node (lf 100067639189650) (lf 8043744288718243676218) (lf 100067639189650) (lf 100067639189650)) (node (lf 16174948497) (lf 111057654333473) (lf 16174948497) (lf 16174948497)) (node (lf 2072701) (lf 945849385739436052) (lf 2072701) (lf 2072701))) (node (node (lf 48929945346069) (lf 8043492070646436053020) (lf 9002920932959310135346) (lf 48929945346069)) (node (lf 94905178124558541550665754) (lf 765686706262515720) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 945830694041583624) (lf 14564368537) (lf 14564368537)) (node (lf 3211543) (lf 738672809240461334) (lf 3211543) (lf 3211543))) (node (node (lf 10551960982613844549654) (lf 7379481342685233922078) (lf 1126015363751723090) (lf 10551960982613844549654)) (node (lf 499761) (lf 88520752676886) (lf 499761) (lf 499761)) (node (lf 17114587351) (lf 7748542312855034740744) (lf 17114587351) (lf 17114587351)) (node (lf 3342661) (lf 6567779565245240213530) (lf 3342661) (lf 3342661)))) (node (node (node (lf 900803498022609028) (lf 7895891089861657165840) (lf 882795693897973796) (lf 900803498022609028)) (node (lf 130304007577741) (lf 9372026949020989390894) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 1157522972178006058) (lf 114912724082885) (lf 114912724082885)) (node (lf 140753663525040) (lf 765694402843820052) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 82209907429036952849055752) (lf 8043492068447412797464) (lf 134148204118054) (lf 82209907429036952849055752)) (node (lf 134702322573477) (lf 9372081006510169096264) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 1157562556744679498) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345131196) (lf 945863679390810132) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1270046982769180699) (lf 6862999529118679597084) (lf 8707773037675025088580) (lf 1270046982769180699)) (node (lf 138001260109979) (lf 1157515273583230988) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439131) (lf 9224047651573859532808) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490079) (lf 7231889371298733047830) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 8855274911780210950174) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 1125982378402258966) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 1062924286232985608) (lf 1827025) (lf 1827025)) (node (lf 3277139) (lf 1098962979258679322) (lf 3277139) (lf 3277139)))) (node (node (node (lf 42333143965709) (lf 7379409277394614468624) (lf 945846089620799524) (lf 42333143965709)) (node (lf 12819226795) (lf 9372080995515052818484) (lf 12819226795) (lf 12819226795)) (node (lf 8707854109071898132620) (lf 1157559256062263338) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355885252788) (lf 909811792090447892) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 46732801155093) (lf 9371720692151699734552) (lf 9224254835848416624682) (lf 46732801155093)) (node (lf 101717107957911) (lf 9150566961834990714964) (lf 101717107957911) (lf 101717107957911)) (node (lf 990910679573217476) (lf 137449758998632) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1056881) (lf 129749620686868) (lf 1056881) (lf 1056881))) (node (node (lf 120409073868947) (lf 9371783744745506291740) (lf 1098986069003452484) (lf 120409073868947)) (node (lf 8389107741) (lf 141296640311308) (lf 8389107741) (lf 8389107741)) (node (lf 9224362949183415074970) (lf 801715503818391560) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391789) (lf 7453367393773962166294) (lf 3391789) (lf 3391789))) (node (node (lf 3691323431) (lf 9372062969021915398174) (lf 3691323431) (lf 3691323431)) (node (lf 116561924391109) (lf 88521021702170) (lf 116561924391109) (lf 116561924391109)) (node (lf 66527500509225) (lf 675616916899020812) (lf 66527500509225) (lf 66527500509225)) (node (lf 3514795) (lf 8707745992987516633114) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 9463472261) (lf 3424633) (lf 1125984577426145306) (lf 9463472261)) (node (lf 32438747504683) (lf 9372026945722454507560) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564270217) (lf 141298250924068) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930605) (lf 7231925394598193938444) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6346382602072256233604) (lf 9371909838938003128336) (lf 97863917256742) (lf 6346382602072256233604)) (node (lf 1466419) (lf 9150566945342316298294) (lf 1466419) (lf 1466419)) (node (lf 7583965257) (lf 107759119400993) (lf 7583965257) (lf 7583965257)) (node (lf 69827377979483) (lf 107756703236116) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118208171548823) (lf 9372080980121890029592) (lf 93466408108074) (lf 118208171548823)) (node (lf 16711622837) (lf 9298276037806919712880) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 5534653800828964536328) (lf 8120901719) (lf 8120901719)) (node (lf 3375377) (lf 7748326147769501958166) (lf 3375377) (lf 3375377))) (node (node (lf 990895282853224602) (lf 8855193846986918133790) (lf 1126010965705211978) (lf 990895282853224602)) (node (lf 12819325103) (lf 141301337702420) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 7453286321284087955464) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 9224317875248083648534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 765702103586127908) (lf 40134926082057)) (node (lf 90673421238059478307651620) (lf 9372026947921477763116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921925) (lf 115459526115366) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574767) (lf 9224281840953506480140) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95668115996810) (lf 9150287705672744402968) (lf 111058593857574) (lf 95668115996810)) (node (lf 31339638579221) (lf 9150566947541339553850) (lf 31339638579221) (lf 31339638579221)) (node (lf 185823237144659) (lf 1062960573539254346) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727329235005) (lf 1098971775351734292) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101715094462601) (lf 9371657643955939688476) (lf 945853785665323058) (lf 101715094462601)) (node (lf 103916399648923) (lf 1157540562082611208) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 1098953083653881864) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 738672810179985430) (lf 3490073) (lf 3490073))) (node (node (lf 12819095703) (lf 6715425577628246376478) (lf 7919747176) (lf 12819095703)) (node (lf 401441) (lf 1157522970835828758) (lf 401441) (lf 401441)) (node (lf 17114587295) (lf 9002920909869565952008) (lf 17114587295) (lf 17114587295)) (node (lf 3457353) (lf 738675008263716890) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1155211) (lf 9297843639466133225488) (lf 9224254832549881741348) (lf 1155211)) (node (lf 130304812884109) (lf 7896026217641687826484) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 909820594022334506) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727597867093) (lf 945838390622994452) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14026940553) (lf 9371657641756916432920) (lf 7231925411090868355114) (lf 14026940553)) (node (lf 9002857885867424759972) (lf 9371900864724097204300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 141301337931858) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089087) (lf 945866977925742612) (lf 2089087) (lf 2089087))) (node (node (lf 87421711769747) (lf 7527091322972686172188) (lf 9224281871739832057924) (lf 87421711769747)) (node (lf 9224227824150620029082) (lf 1157518572118163468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003676356819) (lf 7453178234893030866952) (lf 138003676356819) (lf 138003676356819)) (node (lf 3227941) (lf 8707628897198181531670) (lf 3227941) (lf 3227941))) (node (node (lf 160531650773029) (lf 8043699237328807100446) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105505) (lf 765696601867165722) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 74774710435848) (lf 1810641) (lf 1810641)) (node (lf 3424597) (lf 7231889373497756303386) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1207006483456327693) (lf 7895918111459421437968) (lf 9224434976534976888868) (lf 1207006483456327693)) (node (lf 7583703087) (lf 8043681236124437119030) (lf 7583703087) (lf 7583703087)) (node (lf 61029271330891) (lf 1157562554597195818) (lf 61029271330891) (lf 61029271330891)) (node (lf 69827109511223) (lf 1098962979258581012) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1243039680132481045) (lf 6715425574329711493144) (lf 909820590599782442) (lf 1243039680132481045)) (node (lf 855785096552530070) (lf 9372026969911710318676) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1098999269854716100) (lf 1157559260491448428) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2105585) (lf 137447141605396) (lf 2105585) (lf 2105585))) (node (node (lf 8043618172539944263826) (lf 9371873816738053865500) (lf 1126007667170394180) (lf 8043618172539944263826)) (node (lf 16980091067) (lf 141297310679060) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 1062924286098194440) (lf 8389369947) (lf 8389369947)) (node (lf 3359023) (lf 882787997719232534) (lf 3359023) (lf 3359023))) (node (node (lf 26940786663461) (lf 8043600163634562908200) (lf 26940786663461) (lf 26940786663461)) (node (lf 116561924366468) (lf 84671053348890) (lf 116561924366468) (lf 116561924366468)) (node (lf 909421) (lf 693631310979350540) (lf 909421) (lf 909421)) (node (lf 3285391) (lf 7748542322750639390746) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 13221601413) (lf 3539321) (lf 909817289648685092) (lf 13221601413)) (node (lf 96218878664843) (lf 9371765739143089799212) (lf 96218878664843) (lf 96218878664843)) (node (lf 1663051) (lf 1125990074983677985) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 801717706868277260) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7527046286980775231620) (lf 5829873772398985314328) (lf 909834881834975270) (lf 7527046286980775231620)) (node (lf 168229171789875) (lf 9372062982216054931510) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448521) (lf 141300398407748) (lf 14027448521) (lf 14027448521)) (node (lf 140204713140443) (lf 129749620146196) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 118209782210711) (lf 6641539521041959993372) (lf 882803390479368242) (lf 118209782210711)) (node (lf 9150418326558640242840) (lf 88520082333708) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973286937) (lf 8707493781512778776584) (lf 5973286937) (lf 5973286937)) (node (lf 3490065) (lf 9002704744784033169430) (lf 3490065) (lf 3490065))) (node (node (lf 34636696870935) (lf 7527046288075924013086) (lf 1098993765584797778) (lf 34636696870935)) (node (lf 12819292319) (lf 10805428244) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 801715507845021704) (lf 6376087583) (lf 6376087583)) (node (lf 3473729) (lf 1062931983351250966) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92919001325701) (lf 6198790635077291409424) (lf 9224137738959569895460) (lf 92919001325701)) (node (lf 130304007577771) (lf 6863008546213539004462) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710733) (lf 10805428262) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 76973196771340) (lf 7449731119) (lf 7449731119))) (node (node (lf 113261375897738) (lf 6346391613663047041048) (lf 115456103563302) (lf 113261375897738)) (node (lf 64324987412501) (lf 9372062984415078187066) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211795902611) (lf 111061479833674) (lf 118211795902611) (lf 118211795902611)) (node (lf 114852675792889672121417788) (lf 909824986230177812) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 972878685320454294) (lf 9371702679952213475356) (lf 97864454570034) (lf 972878685320454294)) (node (lf 138001394393243) (lf 1157559253780561928) (lf 138001394393243) (lf 138001394393243)) (node (lf 50033349713947) (lf 6272568599774962565128) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 882787994900414486) (lf 3277083) (lf 3277083))) (node (node (lf 270367) (lf 8043591150937750011934) (lf 1126029657402884204) (lf 270367)) (node (lf 1564849) (lf 1062938032812687382) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 8707809033486695284744) (lf 761937) (lf 761937)) (node (lf 3391821) (lf 738675009203240986) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1269899) (lf 7822122127965194256400) (lf 909817292064899108) (lf 1269899)) (node (lf 8707709976289488486540) (lf 9371864822732938641460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 945849391041364010) (lf 130305886871693) (lf 130305886871693)) (node (lf 1675407239156768820) (lf 1098960780235292692) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 12013723795) (lf 6641602569237720039448) (lf 8707664936990316838954) (lf 12013723795)) (node (lf 1098981675520925860) (lf 9372081008709192351820) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311307530437) (lf 1126015363751493665) (lf 119311307530437) (lf 119311307530437)) (node (lf 115457138711704186097745982) (lf 1098989367538040852) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 120407060603027) (lf 9371765730346996776988) (lf 1062957271447568452) (lf 120407060603027)) (node (lf 4094124077) (lf 882794047046451212) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855819) (lf 6567779555349635563528) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162407) (lf 9224137731262988501014) (lf 3162407) (lf 3162407))) (node (node (lf 99517145063557) (lf 8855392005370522796062) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459212463857270853) (lf 1157522971104264218) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105561) (lf 76968364245004) (lf 2105561) (lf 2105561)) (node (lf 3391835) (lf 7231925402294775332890) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112710479093899) (lf 9371657637358869921808) (lf 882798990016725030) (lf 112710479093899)) (node (lf 3288670225) (lf 8855355989767643299894) (lf 3288670225) (lf 3288670225)) (node (lf 14027448523) (lf 945853789087875122) (lf 14027448523) (lf 14027448523)) (node (lf 1684412239320891446) (lf 801730896981164052) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 30238650343447) (lf 7527109335172172431384) (lf 945849387216158762) (lf 30238650343447)) (node (lf 3825655833) (lf 9150566962934502342742) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907479) (lf 1157562559026380908) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 1126029657402867732) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 9371900838335818137628) (lf 945866980341727306) (lf 1286173)) (node (lf 12684992669) (lf 141298250317844) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 1125974681820905480) (lf 8389369933) (lf 8389369933)) (node (lf 3195187) (lf 7748542320551616135190) (lf 3195187) (lf 3195187))) (node (node (lf 57727112241161) (lf 8043618178033072422952) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761487) (lf 90162503909409) (lf 1761487) (lf 1761487)) (node (lf 1007727) (lf 738667312084975628) (lf 1007727) (lf 1007727)) (node (lf 3457393) (lf 9002920919765170602010) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 319497) (lf 3391869) (lf 90167335764004) (lf 319497)) (node (lf 95669055742090) (lf 7600977387255553949740) (lf 95669055742090) (lf 95669055742090)) (node (lf 120410416455883) (lf 93469293232166) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554573168812) (lf 882782500161093644) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 13892722827) (lf 6641530511643681980440) (lf 107759522054182) (lf 13892722827)) (node (lf 102816485367955) (lf 9371873833230728282170) (lf 102816485367955) (lf 102816485367955)) (node (lf 16174948557) (lf 141300398473284) (lf 16174948557) (lf 16174948557)) (node (lf 139654890217658) (lf 137447141064724) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 963870386419859607) (lf 7526983236581629083676) (lf 7748542335944778924082) (lf 963870386419859607)) (node (lf 67623924949035) (lf 725162012505718792) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711885015) (lf 74769340989448) (lf 16711885015) (lf 16711885015)) (node (lf 3227925) (lf 6567779563046216957974) (lf 3227925) (lf 3227925))) (node (node (lf 10551816850933027127318) (lf 9297933719155262193694) (lf 9003074072938827055186) (lf 10551816850933027127318)) (node (lf 17114325151) (lf 17247944724) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 882780300735184904) (lf 14967070927) (lf 14967070927)) (node (lf 3178821) (lf 1125982378402889750) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110511187435657) (lf 6862873421732043227152) (lf 801730900605157412) (lf 110511187435657)) (node (lf 130304812884139) (lf 8855355985369596788782) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114947140) (lf 137447141064737) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 111225898279995991998988336) (lf 1125976880844750860) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10035244966473436856328) (lf 7379409281792660979736) (lf 7382827046) (lf 10035244966473436856328)) (node (lf 101716973740197) (lf 9371909869724328706120) (lf 101716973740197) (lf 101716973740197)) (node (lf 981902380739747986) (lf 1157559258209747018) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139105067245757) (lf 97863917256724) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 32437673631771) (lf 9297933718055750565916) (lf 1098976173398802482) (lf 32437673631771)) (node (lf 138001528610987) (lf 1157507577001721868) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608357357961242) (lf 675614717875765256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440925) (lf 82470754369558) (lf 3440925) (lf 3440925))) (node (node (lf 1319071) (lf 7527109338470707314718) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 1157559254720086038) (lf 1548465) (lf 1548465)) (node (lf 663585) (lf 1062924286098735112) (lf 663585) (lf 663585)) (node (lf 3490127) (lf 909811792090546202) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13624369291) (lf 6346391609265000529936) (lf 945846088681275428) (lf 13624369291)) (node (lf 34637770743847) (lf 9150666023434607001652) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886822541) (lf 1062942977795899425) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905641074869) (lf 84664945688596) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14161436819) (lf 7822194189957278826520) (lf 882798992432857130) (lf 14161436819)) (node (lf 65424633258023) (lf 9372062995410194464846) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 17247879272) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105473) (lf 1062964968028782612) (lf 2105473) (lf 2105473))) (node (node (lf 102815008776339) (lf 8043618171436002656284) (lf 1062957271581818948) (lf 102815008776339)) (node (lf 4094074909) (lf 1157540562351046668) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029675210) (lf 8707601867903835865096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457321) (lf 801723204023762966) (lf 3457321) (lf 3457321))) (node (node (lf 94569275629700) (lf 9150566932148176764958) (lf 94569275629700) (lf 94569275629700)) (node (lf 117111747322053) (lf 1157540563290570778) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445732885817342951584) (lf 76973196083212) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408225) (lf 801725403449671706) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112709673787525) (lf 9371765723749927010320) (lf 93465870680102) (lf 112709673787525)) (node (lf 11879702697) (lf 8855364996966898057270) (lf 11879702697) (lf 11879702697)) (node (lf 14966972619) (lf 1157554858552557618) (lf 14966972619) (lf 14966972619)) (node (lf 113643749955258445950943320) (lf 90166933094420) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5838725143) (lf 7896107267041817853976) (lf 945849388155682858) (lf 5838725143)) (node (lf 8120639529) (lf 9372026971011221946454) (lf 8120639529) (lf 8120639529)) (node (lf 14564384919) (lf 137447141654561) (lf 14564384919) (lf 14564384919)) (node (lf 3514795) (lf 134148338384916) (lf 3514795) (lf 3514795))) (node (node (lf 33537051025421) (lf 9150566931048665137180) (lf 1098989367538286666) (lf 33537051025421)) (node (lf 4228341791) (lf 93469293232148) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 7748398197666958622728) (lf 14832853197) (lf 14832853197)) (node (lf 3326259) (lf 9002920917566147346454) (lf 3326259) (lf 3326259))) (node (node (lf 89464347826477860678565896) (lf 9371873823335123632168) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57730333745221) (lf 801730896981164065) (lf 57730333745221) (lf 57730333745221)) (node (lf 1007659) (lf 945832893064986636) (lf 1007659) (lf 1007659)) (node (lf 3178869) (lf 8707809043382299934746) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 1204357) (lf 3252619) (lf 1062934181837635610) (lf 1204357)) (node (lf 101166882300040) (lf 9150566937645734903848) (lf 101166882300040) (lf 101166882300040)) (node (lf 14564270277) (lf 141298250874916) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 765688909446594572) (lf 8389501005) (lf 8389501005))) (node (node (lf 112710479093893) (lf 8855391997673941401616) (lf 909824986230177830) (lf 112710479093893)) (node (lf 16174686381) (lf 8855401025763917086774) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 1157562555134066738) (lf 5436448841) (lf 5436448841)) (node (lf 1153058410180837560) (lf 1125990074983677972) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 100615582834835) (lf 8855419023669752184856) (lf 1062942977930657834) (lf 100615582834835)) (node (lf 16711622839) (lf 9372026973210245202010) (lf 16711622839) (lf 16711622839)) (node (lf 999917878962176150) (lf 1157562559563251828) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244301) (lf 6567734527049943171094) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730843) (lf 9372080982320913285148) (lf 9224434997425697816650) (lf 121508719730843)) (node (lf 8523341871) (lf 141300398063636) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 765686711362863112) (lf 14832803997) (lf 14832803997)) (node (lf 3473723) (lf 945838392502534166) (lf 3473723) (lf 3473723)))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 7231889378995314442276) (lf 22541666230281)) (node (lf 59926403964965) (lf 9371909854331165917228) (lf 59926403964965) (lf 59926403964965)) (node (lf 119860459298954) (lf 111061479538726) (lf 119860459298954) (lf 119860459298954)) (node (lf 7584211023) (lf 8707773006888699510796) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892837515) (lf 7895909108658213191704) (lf 1062960569982205990) (lf 13892837515)) (node (lf 102266662445202) (lf 9298122885732774887482) (lf 102266662445202) (lf 102266662445202)) (node (lf 1728595) (lf 111059332300874) (lf 1728595) (lf 1728595)) (node (lf 68727732084845) (lf 93465468026900) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107210772) (lf 8855148809891132719132) (lf 909824989183164466) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 801729253485199368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885001) (lf 74773770174472) (lf 16711885001) (lf 16711885001)) (node (lf 3408153) (lf 8707601875600417259542) (lf 3408153) (lf 3408153))) (node (node (lf 10671579287) (lf 7527055295275178770462) (lf 1098993765719113810) (lf 10671579287)) (node (lf 499745) (lf 141297310810134) (lf 499745) (lf 499745)) (node (lf 14967038111) (lf 909801898499457032) (lf 14967038111) (lf 14967038111)) (node (lf 3375433) (lf 7231862351899992031258) (lf 3375433) (lf 3375433)))) (node (node (node (lf 900812294115631236) (lf 8043465042451602014224) (lf 882795694300626980) (lf 900812294115631236)) (node (lf 103915460010125) (lf 9372062977818008420398) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 882798990016725025) (lf 130306155323595) (lf 130306155323595)) (node (lf 140753663295664) (lf 801723200399654932) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 9731940489) (lf 8855148807692109463576) (lf 7919747110) (lf 9731940489)) (node (lf 134702591025317) (lf 8855365009061525962828) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 141301337882706) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445872513900345000124) (lf 1062957271447273492) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1270064574955225115) (lf 7822230220953321111580) (lf 909834884250943556) (lf 1270064574955225115)) (node (lf 138001260044443) (lf 76968364351500) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139083) (lf 6272586614173472079880) (lf 138003542139083) (lf 138003542139083)) (node (lf 3522847) (lf 7453250300183650320406) (lf 3522847) (lf 3522847))) (node (node (lf 29140078370853) (lf 9150422816960100646942) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105529) (lf 1157562553255018518) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 1062924286769856520) (lf 2105567) (lf 2105567)) (node (lf 3293523) (lf 84670314496026) (lf 3293523) (lf 3293523)))) (node (node (node (lf 42334217707533) (lf 7526983229984559317008) (lf 9224317882944665042980) (lf 42334217707533)) (node (lf 104465417232554) (lf 8043618185729653817398) (lf 104465417232554) (lf 104465417232554)) (node (lf 8707854107422429315212) (lf 93466407551009) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 138554908508340) (lf 84669374873620) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 46732801187861) (lf 7379481339386699038744) (lf 7748542331546732412970) (lf 46732801187861)) (node (lf 105015642841239) (lf 9371927890719907987540) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269854716114) (lf 141304022384744) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2105599) (lf 7382827028) (lf 2105599) (lf 2105599))) (node (node (lf 120409073868939) (lf 8043699236229295472668) (lf 107760059269188) (lf 120409073868939)) (node (lf 12685107381) (lf 1157559254048997388) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 882780298319020040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440941) (lf 7748515298953851863062) (lf 3440941) (lf 3440941))) (node (node (lf 3691372583) (lf 9372080983420424912926) (lf 3691372583) (lf 3691372583)) (node (lf 954875284611965060) (lf 141297579835418) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1621361844068098088) (lf 8707538819708075819020) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3539297) (lf 882790196742488090) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 11074084997) (lf 3449251) (lf 765702099425345572) (lf 11074084997)) (node (lf 3154485291) (lf 9372062974519473537064) (lf 3154485291) (lf 3154485291)) (node (lf 114912455598217) (lf 1098968476816801825) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 7453286323483111211020) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7526974222789667537028) (lf 9372026932528314974224) (lf 1098976173398310950) (lf 7526974222789667537028)) (node (lf 32439284441139) (lf 9298140897932261146678) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416017) (lf 141300398358596) (lf 5436416017) (lf 5436416017)) (node (lf 69827377979451) (lf 111055640772628) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782161559) (lf 6198817663272125448220) (lf 1125993373519167530) (lf 118209782161559)) (node (lf 12416524441) (lf 9372063014101892137072) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 6272523563778688778248) (lf 8120901717) (lf 8120901717)) (node (lf 3408145) (lf 693636812966674454) (lf 3408145) (lf 3408145))) (node (node (lf 8117414157133615939724) (lf 9297915704756752678942) (lf 1126010965705277514) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 6979592212) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 7748434226463977652232) (lf 6376087639) (lf 6376087639)) (node (lf 3375425) (lf 82470754910230) (lf 3375425) (lf 3375425)))) (node (node (node (lf 84122371432581) (lf 3539327) (lf 765702103988781092) (lf 84122371432581)) (node (lf 90673421238059478307651596) (lf 9372062976718496792620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132458688581) (lf 141301337702438) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856700463) (lf 945832894541742092) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113260302041226) (lf 9297861658262689251352) (lf 1126010965704917030) (lf 113260302041226)) (node (lf 33538661834773) (lf 9298140900131284402234) (lf 33538661834773) (lf 33538661834773)) (node (lf 185823505580115) (lf 1062960571391770698) (lf 185823505580115) (lf 185823505580115)) (node (lf 114852675792889672658419804) (lf 93466407550996) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 119307280507017) (lf 7822176177757792567324) (lf 9002956961756329164850) (lf 119307280507017)) (node (lf 138001394393267) (lf 141296371826696) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398278171) (lf 1125974681820758024) (lf 51133398278171) (lf 51133398278171)) (node (lf 3522841) (lf 9224110709665224228886) (lf 3522841) (lf 3522841))) (node (node (lf 14966579351) (lf 6862999530218191224862) (lf 137447141654632) (lf 14966579351)) (node (lf 96718788214909369626001440) (lf 882787994900373526) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 909801899438981128) (lf 778333) (lf 778333)) (node (lf 3490121) (lf 8707601877799440515098) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10403029131) (lf 9371630615761105649680) (lf 7748542328248197529636) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 8043600170231632674868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 909820591874850858) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867061) (lf 82470351585300) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 97316510998665) (lf 6715371531134182948888) (lf 7453286339975785627690) (lf 97316510998665)) (node (lf 1098981675520925874) (lf 9371927886321861476428) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327135043605) (lf 1098993765584617505) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827243729007) (lf 111057654333460) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 102815008792731) (lf 7822239228152575868956) (lf 8707809066472044118084) (lf 102815008792731)) (node (lf 9224227824150619963546) (lf 801729253753634828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 693629117324804104) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260709) (lf 765694407407386646) (lf 3260709) (lf 3260709))) (node (node (lf 160532187643941) (lf 9371864810638310735902) (lf 160532187643941) (lf 160532187643941)) (node (lf 9445588753034933305504) (lf 765700457674129434) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 1125974681821495304) (lf 2105565) (lf 2105565)) (node (lf 3359063) (lf 7453250302382673575962) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1207006484530167821) (lf 8043492064049366286352) (lf 1098968476817408036) (lf 1207006484530167821)) (node (lf 3288703017) (lf 8855337975369133785142) (lf 3288703017) (lf 3288703017)) (node (lf 1504253957957607498) (lf 882803394304573490) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 66528440148023) (lf 1125984577425457172) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1243039680132513813) (lf 7896017195049270280216) (lf 9002920928561263624234) (lf 1243039680132513813)) (node (lf 101167352135830) (lf 9372062998708729348180) (lf 101167352135830) (lf 101167352135830)) (node (lf 1761367) (lf 141303082827884) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 129749754937364) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539944263818) (lf 7896161312436369653788) (lf 945866979402203210) (lf 8043618172539944263818)) (node (lf 12685058221) (lf 141297579147284) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 74774172975112) (lf 6241869853) (lf 6241869853)) (node (lf 3457327) (lf 9002893895968383074326) (lf 3457327) (lf 3457327))) (node (node (lf 31338833174565) (lf 8855256902879259574312) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430101705) (lf 141297579900954) (lf 14430101705) (lf 14430101705)) (node (lf 1007725) (lf 693631315811188748) (lf 1007725) (lf 1007725)) (node (lf 3375473) (lf 909811794104107034) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 13221798021) (lf 3187075) (lf 945846087204519972) (lf 13221798021)) (node (lf 102815948431499) (lf 8043618180232095678508) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033081294923) (lf 1125990077601628196) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057627309) (lf 9002812825677532119052) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7527046286980976582788) (lf 6198808653873847435288) (lf 945863679390810150) (lf 7527046286980976582788)) (node (lf 168229171806259) (lf 9372080996614564446262) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948559) (lf 1098986069003108385) (lf 16174948559) (lf 16174948559)) (node (lf 139105067032763) (lf 7382286356) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 819742003801809042) (lf 6715326497336932417564) (lf 8707746006181656166450) (lf 819742003801809042)) (node (lf 1531963) (lf 141303082745889) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 630578722004631560) (lf 8120901657) (lf 8120901657)) (node (lf 3522833) (lf 693636813906198550) (lf 3522833) (lf 3522833))) (node (node (lf 52228882915351) (lf 7822194193255813709854) (lf 115456640614482) (lf 52228882915351)) (node (lf 17114325175) (lf 17247879188) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 9224173752363426136072) (lf 6376054815) (lf 6376054815)) (node (lf 3506497) (lf 9224434968838395494422) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110511187370117) (lf 6346364587667236257808) (lf 7231925407792333471780) (lf 110511187370117)) (node (lf 103915460059301) (lf 8043618181331607306286) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 17247879206) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 76973733642252) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1187857) (lf 6420178589958019465240) (lf 1098993765584617510) (lf 1187857)) (node (lf 64324987297813) (lf 9372080998813587701818) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410819158163) (lf 111059332350026) (lf 120410819158163) (lf 120410819158163)) (node (lf 114852675792886373586534460) (lf 945853783786012692) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7969822190145161576584) (lf 6862963500321660567580) (lf 1125997771565629490) (lf 7969822190145161576584)) (node (lf 105015911276715) (lf 141296371941384) (lf 105015911276715) (lf 105015911276715)) (node (lf 67626072694811) (lf 6567716504954852261896) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293467) (lf 909809593067290646) (lf 3293467) (lf 3293467))) (node (node (lf 270365) (lf 6863008537417445982238) (lf 1126029657402949740) (lf 270365)) (node (lf 1564833) (lf 1157554856673509398) (lf 1564833) (lf 1564833)) (node (lf 761889) (lf 945830695921139720) (lf 761889) (lf 761889)) (node (lf 3457357) (lf 9224110711864247484442) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1400971) (lf 8043483056850111528976) (lf 9002920925262728740900) (lf 1400971)) (node (lf 8707709974640019669132) (lf 9371900851529957670964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 1157540564364312618) (lf 130306155323589) (lf 130306155323589)) (node (lf 1675405039931916340) (lf 82471291109396) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14161207443) (lf 7379472332187444281368) (lf 801734199542693930) (lf 14161207443)) (node (lf 1499191) (lf 9371927887421373104206) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 1157562557281550418) (lf 134704738771155) (lf 134704738771155)) (node (lf 140754603163838) (lf 111058593857556) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 102814874558603) (lf 7379535384781250838556) (lf 107759522349124) (lf 102814874558603)) (node (lf 4094124061) (lf 1157532865769537548) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 7231862342004387381256) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 7231925400095752077334) (lf 3211559) (lf 3211559))) (node (node (lf 99517413499013) (lf 9371900839435329765406) (lf 99517413499013) (lf 99517413499013)) (node (lf 178125984563269) (lf 1157532866709061658) (lf 178125984563269) (lf 178125984563269)) (node (lf 1777825) (lf 765688905285664780) (lf 1777825) (lf 1777825)) (node (lf 3490139) (lf 7453286331179692605466) (lf 3490139) (lf 3490139)))) (node (node (node (lf 112711552835723) (lf 9371702673355143708688) (lf 909820588183601190) (lf 112711552835723)) (node (lf 7583703081) (lf 9371864823832450269238) (lf 7583703081) (lf 7583703081)) (node (lf 1712335) (lf 1157540564901183538) (lf 1712335) (lf 1712335)) (node (lf 1684415537855774774) (lf 882795691481792532) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 47830836387863) (lf 7822257240352062128152) (lf 8707809052178392956970) (lf 47830836387863)) (node (lf 8120639543) (lf 9298140915524447191126) (lf 8120639543) (lf 8120639543)) (node (lf 12618104422856315822102) (lf 141303619682414) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3416479) (lf 134148204118036) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 9298122869240100470812) (lf 9224317903835385970762) (lf 15944730714125)) (node (lf 16980091053) (lf 10804838420) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 6567806576947399835656) (lf 6241755165) (lf 6241755165)) (node (lf 3227955) (lf 909809595080851478) (lf 3227955) (lf 3227955))) (node (node (lf 57727112224777) (lf 9371783751342576058408) (lf 57727112224777) (lf 57727112224777)) (node (lf 14362984648) (lf 141298250334244) (lf 14362984648) (lf 14362984648)) (node (lf 909387) (lf 765688905285812236) (lf 909387) (lf 909387)) (node (lf 3482023) (lf 909811795043631130) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 319511) (lf 3416479) (lf 1098968476816818212) (lf 319511)) (node (lf 102266125508746) (lf 9371864818334892130348) (lf 102266125508746) (lf 102266125508746)) (node (lf 120410282221707) (lf 141298653020198) (lf 120410282221707) (lf 120410282221707)) (node (lf 131957301805228) (lf 882782500697964556) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 11745353873) (lf 6862891440528599253016) (lf 1098986069003108390) (lf 11745353873)) (node (lf 102816619585683) (lf 8043735281518988918842) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027432081) (lf 1157562556342026308) (lf 14027432081) (lf 14027432081)) (node (lf 1144052860663316666) (lf 801734195516096532) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 963870386419851410) (lf 7600770212876601507868) (lf 909824988243640370) (lf 963870386419851410)) (node (lf 67623924949019) (lf 1157507576733286408) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 765686706262409224) (lf 14564384921) (lf 14564384921)) (node (lf 3277077) (lf 7231862349700968775702) (lf 3277077) (lf 3277077))) (node (node (lf 10551960966121102983190) (lf 9371720695450234617886) (lf 1062964968700084306) (lf 10551960966121102983190)) (node (lf 516153) (lf 1157509776696098838) (lf 516153) (lf 516153)) (node (lf 17114587355) (lf 8707745983091911983112) (lf 17114587355) (lf 17114587355)) (node (lf 3195205) (lf 1098960780370280470) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110512261177481) (lf 7526956208386795044880) (lf 801730901007810596) (lf 110512261177481)) (node (lf 130303739125901) (lf 7896161322331974303790) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 141304022384678) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 111225898279995991730552880) (lf 693636807732150292) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10035389081661512712200) (lf 7526983234382605828120) (lf 129749754937382) (lf 10035389081661512712200)) (node (lf 134702591025331) (lf 9150566955237920948296) (lf 134702591025331) (lf 134702591025331)) (node (lf 117661972979858) (lf 111058593857569) (lf 117661972979858) (lf 117661972979858)) (node (lf 139105067180253) (lf 1098976173398310932) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 50029859676187) (lf 9371720694350722990108) (lf 97864454619186) (lf 50029859676187)) (node (lf 138001528610971) (lf 1157509776025010188) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357895706) (lf 8707538817509052563464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490077) (lf 1098960780235423766) (lf 3490077) (lf 3490077))) (node (node (lf 1319069) (lf 7600896314765679738910) (lf 1319069) (lf 1319069)) (node (lf 1548449) (lf 82471291199510) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 74774173515784) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162451) (lf 945840589646381082) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13624500363) (lf 6420178585559972954128) (lf 8707809048879858073636) (lf 13624500363)) (node (lf 61026049810471) (lf 9298239976024551850036) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132676) (lf 1157554858015686698) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664330421) (lf 765696601867108372) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 945853788618670227) (lf 7895981166252251250712) (lf 8707746001783609655338) (lf 945853788618670227)) (node (lf 65424633258007) (lf 9298122900026426048596) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771141) (lf 134148204068897) (lf 134704738771141) (lf 134704738771141)) (node (lf 1056895) (lf 115456103563284) (lf 1056895) (lf 1056895))) (node (node (lf 120407194820755) (lf 8855274910680699322396) (lf 9003074065242245660740) (lf 120407194820755)) (node (lf 8389107765) (lf 141296640262156) (lf 8389107765) (lf 8389107765)) (node (lf 8191345281055680184474) (lf 738665113061720072) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522857) (lf 8707664925995200561174) (lf 3522857) (lf 3522857))) (node (node (lf 98967322140804) (lf 9298140884738121613342) (lf 98967322140804) (lf 98967322140804)) (node (lf 112713432342661) (lf 141297579786266) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528037642313) (lf 675616912469835788) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440993) (lf 7453367395972985421850) (lf 3440993) (lf 3440993)))) (node (node (node (lf 95118293082253) (lf 8043618164838932889616) (lf 1098971775351734310) (lf 95118293082253)) (node (lf 11879702673) (lf 9150512902146787754038) (lf 11879702673) (lf 11879702673)) (node (lf 1827023) (lf 97867340300338) (lf 1827023) (lf 1827023)) (node (lf 113643749955258445950812216) (lf 1062939679260966932) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47832447049751) (lf 9371864807339775852568) (lf 9224317886243199926314) (lf 47832447049751)) (node (lf 8120639513) (lf 9372062999808240975958) (lf 8120639513) (lf 8120639513)) (node (lf 14967038163) (lf 137449758998638) (lf 14967038163) (lf 14967038163)) (node (lf 3547567) (lf 137447141720084) (lf 3547567) (lf 3547567))) (node (node (lf 51129237069837) (lf 9298140883638609985564) (lf 111058594103370) (lf 51129237069837)) (node (lf 8523341883) (lf 141298653020180) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 765686710423339016) (lf 16980353243) (lf 16980353243)) (node (lf 3391797) (lf 909809596020375574) (lf 3391797) (lf 3391797))) (node (node (lf 97318121808009) (lf 7896161319033439420456) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 882795691481792545) (lf 57729259970569) (lf 57729259970569)) (node (lf 614443) (lf 1062926485121449996) (lf 614443) (lf 614443)) (node (lf 3277173) (lf 945840591525789722) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 1204363) (lf 3309943) (lf 1098962979259269146) (lf 1204363)) (node (lf 828759099802157192) (lf 9371927866530652176424) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13490495625) (lf 1062939679260966945) (lf 13490495625) (lf 13490495625)) (node (lf 7315497005) (lf 765688909849247756) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552835717) (lf 9371900831738748370960) (lf 945853783786012710) (lf 112711552835717)) (node (lf 16174686377) (lf 9371909859828724056118) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 945863679390810145) (lf 7583965261) (lf 7583965261)) (node (lf 140754200232120) (lf 93461307244564) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 118207768879251) (lf 9372026936926361485336) (lf 9224434979833511772202) (lf 118207768879251)) (node (lf 12416622761) (lf 9372063002007264231514) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 141304022384758) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 7231817313704694988822) (lf 3293453) (lf 3293453))) (node (node (lf 846764701413228684) (lf 6862945487022662680606) (lf 1098989367538335818) (lf 846764701413228684)) (node (lf 8523341855) (lf 111055640731668) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 9224137723566407106568) (lf 16980353229) (lf 16980353229)) (node (lf 3506491) (lf 9002956946363166375958) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 7453250307880231714852) (lf 40133852274697)) (node (lf 59926403964941) (lf 9298140892434703007788) (lf 59926403964941) (lf 59926403964941)) (node (lf 119860593516682) (lf 111059332055078) (lf 119860593516682) (lf 119860593516682)) (node (lf 7584210991) (lf 909804097925365772) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968587) (lf 8043483061248158040088) (lf 111058056986662) (lf 13892968587)) (node (lf 102266796662930) (lf 9371909862027747311674) (lf 102266796662930) (lf 102266796662930)) (node (lf 50033618231379) (lf 141300801011786) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727732084797) (lf 1062942977795899412) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 84628054252200188107210760) (lf 9150296715071022415900) (lf 9224281861844227407922) (lf 84628054252200188107210760)) (node (lf 94905178115550791936065562) (lf 1157522969896304648) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564270233) (lf 1062924286098046984) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 738672809643114518) (lf 3424537) (lf 3424537))) (node (node (lf 122606218076311) (lf 7822203200455068467230) (lf 1126015363751788626) (lf 122606218076311)) (node (lf 466993) (lf 765694402843910166) (lf 466993) (lf 466993)) (node (lf 17114587343) (lf 8707773004689676255240) (lf 17114587343) (lf 17114587343)) (node (lf 3408201) (lf 7453223280784909303834) (lf 3408201) (lf 3408201)))) (node (node (node (lf 900812294652502148) (lf 8855121781696298680336) (lf 9002893903664964468772) (lf 900812294652502148)) (node (lf 130304812884133) (lf 9372080992216517935150) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 1157532867782803498) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153054011597390000) (lf 882787994900283412) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 11879456909) (lf 9150296712871999160344) (lf 137447141654566) (lf 11879456909)) (node (lf 134702859460773) (lf 9298086866831360507980) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 1062964968028782625) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445872513899808129212) (lf 107759522054164) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1270064576834273307) (lf 9371756723147742019612) (lf 9002920942854914785348) (lf 1270064576834273307)) (node (lf 7010609527555859234970) (lf 141296639721484) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733373595) (lf 6567734519353361776648) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178789) (lf 7748398205363540017174) (lf 3178789) (lf 3178789))) (node (node (lf 1315079681447624741) (lf 9297996769550045495326) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1450145) (lf 1157515274522755098) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 9224434961141814099976) (lf 1826977) (lf 1826977)) (node (lf 3342675) (lf 1125984577425555482) (lf 3342675) (lf 3342675)))) (node (node (node (lf 42334217805837) (lf 7600770206279531741200) (lf 90167336304676) (lf 42334217805837)) (node (lf 1450033) (lf 9297996782744185028662) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 141298653642794) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135043461982617780) (lf 1062934181702746132) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1243022086335823893) (lf 7527055291976643887128) (lf 909820590197129258) (lf 1243022086335823893)) (node (lf 855785096552530070) (lf 9150666041026793046100) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1098997070630109380) (lf 129753177505900) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105597) (lf 134148204068884) (lf 2105597) (lf 2105597))) (node (node (lf 6862900449933387776138) (lf 9371864809538799108124) (lf 1126007667170328644) (lf 6862900449933387776138)) (node (lf 12685107373) (lf 141296640376844) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 909801896485896200) (lf 6241869909) (lf 6241869909)) (node (lf 3457325) (lf 882787997316579350) (lf 3457325) (lf 3457325))) (node (node (lf 1324087980348211239) (lf 9371729708147047514152) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 112163609419908) (lf 1157559254988521498) (lf 112163609419908) (lf 112163609419908)) (node (lf 1621357445551554600) (lf 675616917301673996) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3211625) (lf 882790197279359002) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 13221568645) (lf 3473785) (lf 801730896981180452) (lf 13221568645)) (node (lf 1342104577880981547) (lf 9372080988917983051816) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 119310502109321) (lf 1157559255659610148) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792233005) (lf 801717706465624076) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046280383705464964) (lf 9372062961325334003728) (lf 97864454127654) (lf 7527046280383705464964)) (node (lf 1378133375436881971) (lf 9150666024534118629430) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965201) (lf 1062957271447273505) (lf 7583965201) (lf 7583965201)) (node (lf 68727731871803) (lf 115454224154644) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 100615985488019) (lf 6346391615862070296604) (lf 7453367409167124955186) (lf 100615985488019)) (node (lf 16711622825) (lf 9372081028500401651824) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 7231754255613330292744) (lf 5973385241) (lf 5973385241)) (node (lf 3440913) (lf 8707556839604143472662) (lf 3440913) (lf 3440913))) (node (node (lf 990895282853224588) (lf 6862963501421172195358) (lf 1062964968028962898) (lf 990895282853224588)) (node (lf 17114325179) (lf 17247830036) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 801715507442368520) (lf 6376087631) (lf 6376087631)) (node (lf 3408193) (lf 82471291781142) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92918464454789) (lf 5756068777307456864272) (lf 9002776810074652622884) (lf 92918464454789)) (node (lf 90673421238059478307602444) (lf 9372080991117006307372) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710789) (lf 17247830054) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523735119) (lf 945832894944395276) (lf 8523735119) (lf 8523735119))) (node (node (lf 113261375783050) (lf 9371648634557661675544) (lf 115455700910118) (lf 113261375783050)) (node (lf 29140480991253) (lf 9371927876426256826426) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823505596499) (lf 1157554860163170378) (lf 185823505596499) (lf 185823505596499)) (node (lf 114852675792889672658419772) (lf 1125993373518610452) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 119309428007049) (lf 7895963154052764991516) (lf 9224317890641246437426) (lf 119309428007049)) (node (lf 103916399583387) (lf 1157554855733985288) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909905947) (lf 5682272789415183171592) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162395) (lf 765694402843951126) (lf 3162395) (lf 3162395))) (node (node (lf 8191210140627843104918) (lf 7822230222052832739358) (lf 1099008059236008044) (lf 8191210140627843104918)) (node (lf 1564861) (lf 909809593067249686) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 9224281838754483224584) (lf 778329) (lf 778329)) (node (lf 3539273) (lf 738675008666370074) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11476770955) (lf 5829873768000938803216) (lf 909817291662245924) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 9371765743541136310324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629963) (lf 1157536166317735978) (lf 130306960629963) (lf 130306960629963)) (node (lf 66528305913909) (lf 1062931982679457812) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252833928) (lf 7895963151853741735960) (lf 7748434245155675324458) (lf 7674638256168252833928)) (node (lf 1098979476296319140) (lf 9372026965513663807564) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 102762974726248130400632852) (lf 1157559258746617938) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975227999) (lf 1062960569982205972) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120407194837147) (lf 8043600157037493141532) (lf 945863681269973060) (lf 120407194837147)) (node (lf 9224218816401005428890) (lf 1157522970164740108) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003676356811) (lf 738665108229881864) (lf 138003676356811) (lf 138003676356811)) (node (lf 3309861) (lf 9002776802378071228438) (lf 3309861) (lf 3309861))) (node (node (lf 160532187676709) (lf 8855364983772758523934) (lf 160532187676709) (lf 160532187676709)) (node (lf 1613893) (lf 1157518573057687578) (lf 1613893) (lf 1613893)) (node (lf 1810593) (lf 9224470989938833129480) (lf 1810593) (lf 1810593)) (node (lf 3424599) (lf 7748398207562563272730) (lf 3424599) (lf 3424599)))) (node (node (node (lf 95117487743115) (lf 8855148803294062952464) (lf 90167873224740) (lf 95117487743115)) (node (lf 3288702993) (lf 9150485880549023481910) (lf 3288702993) (lf 3288702993)) (node (lf 12322920488879407095882) (lf 909824992068845618) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 69826975031351) (lf 90162503909396) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 9371765728147973521432) (lf 909820591136653354) (lf 1237015)) (node (lf 104465954168982) (lf 9372081013107238862932) (lf 104465954168982) (lf 104465954168982)) (node (lf 65427317907539) (lf 1126029657402867745) (lf 65427317907539) (lf 65427317907539)) (node (lf 3219847) (lf 1099008059235991572) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 8855392004271011168284) (lf 8707809069770579001418) (lf 8043618171440365453450)) (node (lf 12685058205) (lf 90162369667092) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 1098953083654029320) (lf 8389369941) (lf 8389369941)) (node (lf 3506479) (lf 882787998256103446) (lf 3506479) (lf 3506479))) (node (node (lf 22542605918217) (lf 9150404808059149271080) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695945) (lf 1125988427864424474) (lf 1695945) (lf 1695945)) (node (lf 893003) (lf 738667307253137420) (lf 893003) (lf 893003)) (node (lf 3408241) (lf 8707773014585280905242) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 882795696314450053) (lf 3219847) (lf 90166933110820) (lf 882795696314450053)) (node (lf 837765199746654346) (lf 9371783753541599313964) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6107537483) (lf 1157562554194542628) (lf 6107537483) (lf 6107537483)) (node (lf 139104127393965) (lf 801717707405148172) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671497355) (lf 6346382606463792283672) (lf 107759119400998) (lf 10671497355)) (node (lf 102816619602099) (lf 8043699252721969889338) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448465) (lf 1157559257807093828) (lf 14027448465) (lf 14027448465)) (node (lf 140204578660539) (lf 134148203528212) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 963857191877664914) (lf 6862900449926877265948) (lf 882803390882021426) (lf 963857191877664914)) (node (lf 67624193450011) (lf 1157502079175065608) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384981) (lf 675614712372822024) (lf 14564384981) (lf 14564384981)) (node (lf 3178773) (lf 738672804811276310) (lf 3178773) (lf 3178773))) (node (node (lf 52231030431771) (lf 7895981169550786134046) (lf 1126015363751673938) (lf 52231030431771)) (node (lf 12819226783) (lf 134148203487252) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 7453367386077380771848) (lf 8523603999) (lf 8523603999)) (node (lf 3522881) (lf 1098960780236013590) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110512261111941) (lf 6420151563962208682000) (lf 7453286336677250744356) (lf 110512261111941)) (node (lf 95119232770189) (lf 9297996778346138517550) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458639373) (lf 141303619682342) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 1062926485256241164) (lf 1974385) (lf 1974385))) (node (node (lf 26939175837705) (lf 6641539518842936737816) (lf 115456640434214) (lf 26939175837705)) (node (lf 93091568025198314593337380) (lf 9371864833728054919240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120410953375891) (lf 141300801060938) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105067245805) (lf 97863514603540) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 972878685320454280) (lf 7895981168451274506268) (lf 1062947375977168946) (lf 972878685320454280)) (node (lf 138001528610995) (lf 141296639574028) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072629275) (lf 7231799291609604079624) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326235) (lf 945838390623125526) (lf 3326235) (lf 3326235))) (node (node (lf 270361) (lf 9371765731446508404766) (lf 137447141720174) (lf 270361)) (node (lf 2105535) (lf 88520753266710) (lf 2105535) (lf 2105535)) (node (lf 729169) (lf 945830696458010632) (lf 729169) (lf 729169)) (node (lf 3490125) (lf 765696601867206682) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1663115) (lf 9371648630159615164432) (lf 909817292601770020) (lf 1663115)) (node (lf 8707709976289488437388) (lf 9371909858729212428340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 93465468026913) (lf 114912724033677) (lf 114912724033677)) (node (lf 1675407238955171892) (lf 1125982378402168852) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12013756563) (lf 7527046284777389129752) (lf 7453367404769078444074) (lf 12013756563)) (node (lf 34638307680295) (lf 9150666037728258162766) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330785989) (lf 141303082745960) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153061709118423230) (lf 1126010965704917012) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 120407060603019) (lf 7527109337371195686940) (lf 107760059220036) (lf 120407060603019)) (node (lf 8389107771) (lf 1157536164304470028) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 7453223270889304653832) (lf 138003407855771) (lf 138003407855771)) (node (lf 3309863) (lf 7453286328980669349910) (lf 3309863) (lf 3309863))) (node (node (lf 810742502202318980) (lf 9371909846634584522782) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 178126521434181) (lf 909815645750247450) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105553) (lf 801717702841499660) (lf 2105553) (lf 2105553)) (node (lf 3318163) (lf 7748434236359582302234) (lf 3318163) (lf 3318163)))) (node (node (node (lf 86321394720901) (lf 9371720687753653223440) (lf 945849385739436070) (lf 86321394720901)) (node (lf 7583703057) (lf 7896134305132256542774) (lf 7583703057) (lf 7583703057)) (node (lf 14966972619) (lf 97863514603553) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 909817289648668692) (lf 2039929) (lf 2039929))) (node (node (lf 47832447000599) (lf 8043618169236979400728) (lf 945849387618811946) (lf 47832447000599)) (node (lf 8120639541) (lf 9371927891819419615318) (lf 8120639541) (lf 8120639541)) (node (lf 14564384979) (lf 10805493870) (lf 14564384979) (lf 14564384979)) (node (lf 3449251) (lf 7919747092) (lf 3449251) (lf 3449251))) (node (node (lf 33537051025429) (lf 9371909845535072895004) (lf 1062960569982451786) (lf 33537051025429)) (node (lf 16980091037) (lf 17247289364) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 7231889363602151653384) (lf 8389369885) (lf 8389369885)) (node (lf 3277107) (lf 8707773012386257649686) (lf 3277107) (lf 3277107))) (node (node (lf 57727649128457) (lf 9371846801737359360040) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 765702099425329185) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 882782497342275596) (lf 909355) (lf 909355)) (node (lf 3506545) (lf 9224281848650087874586) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1122313) (lf 3441021) (lf 90167872634916) (lf 1122313)) (node (lf 102266259726474) (lf 7896161321232462676012) (lf 102266259726474) (lf 102266259726474)) (node (lf 119860593524939) (lf 141299189956646) (lf 119860593524939) (lf 119860593524939)) (node (lf 138554371571884) (lf 9224254819355742208012) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 13892837521) (lf 7379400274593406222360) (lf 1126007667169984550) (lf 13892837521)) (node (lf 837769598330101906) (lf 8855392020763685584954) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16174948553) (lf 945866977925742625) (lf 16174948553) (lf 16174948553)) (node (lf 138555311210682) (lf 882798990016725012) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1253401) (lf 7822131141761518780444) (lf 8707773027779420438578) (lf 1253401)) (node (lf 67623924883483) (lf 88519813152776) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368585) (lf 882780298318872584) (lf 14564368585) (lf 14564368585)) (node (lf 3293461) (lf 7453223278585886048278) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614550798358) (lf 6641611579735509680158) (lf 9224435001823744327762) (lf 86441664369572614550798358)) (node (lf 516129) (lf 738672804677034006) (lf 516129) (lf 516129)) (node (lf 14967070879) (lf 882780301137838088) (lf 14967070879) (lf 14967070879)) (node (lf 3260741) (lf 738675003834531866) (lf 3260741) (lf 3260741)))) (node (node (node (lf 110512261243017) (lf 7600743184681767469072) (lf 7453367401470543560740) (lf 110512261243017)) (node (lf 97318390243469) (lf 9371927869829187059758) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 801734195516096545) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111225898279994892218925104) (lf 738672804676943892) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10035389090458612408332) (lf 7600770210677578252312) (lf 129750291808294) (lf 10035389090458612408332)) (node (lf 103915996995749) (lf 9372026963314640552008) (lf 103915996995749) (lf 103915996995749)) (node (lf 119860996235410) (lf 111059332415562) (lf 119860996235410) (lf 119860996235410)) (node (lf 139105067180221) (lf 1125997771565187092) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 50031738724379) (lf 7895990175650529263644) (lf 1125997771565678642) (lf 50031738724379)) (node (lf 102816351084699) (lf 738667307118895116) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 675614718278418440) (lf 121510733439179) (lf 121510733439179)) (node (lf 3359007) (lf 1125982378402299926) (lf 3359007) (lf 3359007))) (node (node (lf 1319065) (lf 7822257243650597011486) (lf 1319065) (lf 1319065)) (node (lf 2105533) (lf 82472030093334) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 74774710386696) (lf 1827037) (lf 1827037)) (node (lf 3195219) (lf 1062934181702844442) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1155085) (lf 6641539514444890226704) (lf 945846089083928612) (lf 1155085)) (node (lf 11142328850567662002218) (lf 9372026952319524274228) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 8117504253868195217548) (lf 141298653577258) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138555110105300) (lf 801725399422943252) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 29139004497941) (lf 8043555118842196099096) (lf 882798992835510314) (lf 29139004497941)) (node (lf 65424633159703) (lf 9371909876321398472788) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 141303619682408) (lf 134705007206597) (lf 134705007206597)) (node (lf 1056893) (lf 115456640434196) (lf 1056893) (lf 1056893))) (node (node (lf 120407194820747) (lf 9150422815860589019164) (lf 1062957272118689860) (lf 120407194820747)) (node (lf 4094009373) (lf 1062926485121409036) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675162) (lf 9224110701968642834440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244331) (lf 801723204426416150) (lf 3244331) (lf 3244331))) (node (node (lf 98967590576260) (lf 9371927861033094037534) (lf 98967590576260) (lf 98967590576260)) (node (lf 117111478853765) (lf 1062938033081122842) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642281) (lf 6567716507153875517452) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473761) (lf 7748515301152875118618) (lf 3473761) (lf 3473761)))) (node (node (node (lf 112710479126669) (lf 9297996761853464100880) (lf 93466407551014) (lf 112710479126669)) (node (lf 16174686383) (lf 9371873831031705026614) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 141299190448178) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445145505848) (lf 90167335747604) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838921751) (lf 7896161310237346398232) (lf 1062942977796407338) (lf 5838921751)) (node (lf 12416639157) (lf 9372081014206750490710) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 141304022384750) (lf 122609976631447) (lf 122609976631447)) (node (lf 3383707) (lf 6051225692985136201750) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280084) (lf 9371927859933582409756) (lf 1126010965705162826) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 97867339808788) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 8707628889501600137224) (lf 14832853149) (lf 14832853149)) (node (lf 3424565) (lf 9224281846451064619030) (lf 3424565) (lf 3424565))) (node (node (lf 101716168319113) (lf 9298122875837170237480) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101532535098593320968) (lf 1157536165915082788) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1941613) (lf 76973196230668) (lf 1941613) (lf 1941613)) (node (lf 3309941) (lf 945840592062660634) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 9799024772) (lf 3408249) (lf 84670315085850) (lf 9799024772)) (node (lf 1400875) (lf 9298239969427482083368) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 1157554857613033508) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930637) (lf 765688910386118668) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552966797) (lf 9298122862643030704144) (lf 1062947375842476070) (lf 112711552966797)) (node (lf 16174686353) (lf 8855419040162426601526) (lf 16174686353) (lf 16174686353)) (node (lf 5436448785) (lf 1157540566109143108) (lf 5436448785) (lf 5436448785)) (node (lf 2056315) (lf 97859890626580) (lf 2056315) (lf 2056315))) (node (node (lf 100615985504407) (lf 9372062965723380514840) (lf 1098971775352291370) (lf 100615985504407)) (node (lf 12416622745) (lf 9372081016405773746266) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 630578715964833800) (lf 5973401673) (lf 5973401673)) (node (lf 3326221) (lf 7453178242589612261398) (lf 3326221) (lf 3326221))) (node (node (lf 990879889489084556) (lf 8043537107742221467678) (lf 111058594152522) (lf 990879889489084556)) (node (lf 12819325111) (lf 115454224113684) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 7231925392399170682888) (lf 14832738461) (lf 14832738461)) (node (lf 3522875) (lf 945838393039405078) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 7748398213060121411620) (lf 40134926016521)) (node (lf 59926403915789) (lf 9371927868729675431980) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 141300800765990) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 909804098462236684) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892968607) (lf 8855139800492854706200) (lf 1098989367538040870) (lf 13892968607)) (node (lf 1482805) (lf 8855419042361449857082) (lf 1482805) (lf 1482805)) (node (lf 1522266157846528083) (lf 1062960569982205985) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727329366109) (lf 93465870680084) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054252200188107194376) (lf 9297870667660967264284) (lf 8707809056576439468082) (lf 84628054252200188107194376)) (node (lf 103916399648939) (lf 1157532865501102088) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711884953) (lf 74774172827656) (lf 16711884953) (lf 16711884953)) (node (lf 3473689) (lf 9002749780780306956310) (lf 3473689) (lf 3473689))) (node (node (lf 14966579355) (lf 9371729702649489375262) (lf 1126029657402867816) (lf 14966579355)) (node (lf 466977) (lf 1157518572789252118) (lf 466977) (lf 466977)) (node (lf 14966972575) (lf 909801898902110216) (lf 14966972575) (lf 14966972575)) (node (lf 3424585) (lf 7748371185964799000602) (lf 3424585) (lf 3424585)))) (node (node (node (lf 900812294652559497) (lf 9150269686876188377104) (lf 882795694837497892) (lf 900812294652559497)) (node (lf 130303739076749) (lf 7822239241346715402292) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 909820588183601185) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 909809593067159572) (lf 2007157) (lf 2007157))) (node (node (lf 11879456905) (lf 9297870665461944008728) (lf 137447141720102) (lf 11879456905)) (node (lf 846777897163571364) (lf 8855392030659290234956) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 64327135158293) (lf 1157554860700041298) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445872510601273245884) (lf 1126007667169984532) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1270064576834289691) (lf 6863008536317934354460) (lf 909834884787814468) (lf 1270064576834289691)) (node (lf 9224227824150620029098) (lf 765688905285771276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066955) (lf 7231817306008113594376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 765694407004733462) (lf 3195173) (lf 3195173))) (node (node (lf 1315079681447624741) (lf 9371783745845017919518) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105521) (lf 141297579245594) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 1098953083654619144) (lf 1810649) (lf 1810649)) (node (lf 3391829) (lf 6567806586843004485658) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1206988891270283277) (lf 7822131135164449013776) (lf 1062939679395774500) (lf 1206988891270283277)) (node (lf 3288719377) (lf 9371783759039157452854) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 1125993373518610465) (lf 1695823) (lf 1695823)) (node (lf 69827109511255) (lf 84669777526804) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1243039678521868309) (lf 7822203197156533583896) (lf 8707773023381373927466) (lf 1243039678521868309)) (node (lf 104465954169010) (lf 9298239993616737894484) (lf 104465954169010) (lf 104465954169010)) (node (lf 1098999269653364932) (lf 141303082762348) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105593) (lf 7919697940) (lf 2105593) (lf 2105593))) (node (node (lf 8043492070650799079562) (lf 8043708243428550230044) (lf 9224471022924181962820) (lf 8043492070650799079562)) (node (lf 12685107357) (lf 1157562552583929868) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 945830694041731080) (lf 6241869901) (lf 6241869901)) (node (lf 3506477) (lf 8707745990788493377558) (lf 3506477) (lf 3506477))) (node (node (lf 1384489) (lf 7379517376979811090472) (lf 1384489) (lf 1384489)) (node (lf 116561655931012) (lf 84670314455066) (lf 116561655931012) (lf 116561655931012)) (node (lf 1621361843598065704) (lf 675616917838544908) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3309929) (lf 9224254827052323602458) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 11074117765) (lf 3506553) (lf 882795691481808932) (lf 11074117765)) (node (lf 102816082665643) (lf 9371729710346070769708) (lf 102816082665643) (lf 102816082665643)) (node (lf 972891882211803272) (lf 141298250989604) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 139104396091597) (lf 8707664920497642422284) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7527046286980976582794) (lf 9372080975723843518480) (lf 1125997771565187110) (lf 7527046286980976582794)) (node (lf 168228903354419) (lf 9372026953419035902006) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448525) (lf 1157554859760517188) (lf 14027448525) (lf 14027448525)) (node (lf 69827243499579) (lf 6979633172) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 118208171532435) (lf 6420178592157042720796) (lf 7748515314347014651954) (lf 118208171532435)) (node (lf 16711622809) (lf 9372081032898448162936) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 630578721601978376) (lf 8120901705) (lf 8120901705)) (node (lf 3457297) (lf 693636813369327638) (lf 3457297) (lf 3457297))) (node (node (lf 1302559) (lf 7379472335485979164702) (lf 115456103743570) (lf 1302559)) (node (lf 12819292335) (lf 141303082745876) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 8707664918298619166728) (lf 8523604059) (lf 8523604059)) (node (lf 3440961) (lf 1062931982814380054) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110510650499205) (lf 5829855753602429288464) (lf 765702104525652004) (lf 110510650499205)) (node (lf 97318390292645) (lf 9371756733043346669614) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 141303082745894) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 945832895481266188) (lf 8523735087) (lf 8523735087))) (node (node (lf 113261375897744) (lf 6198817661073102192664) (lf 1062964968028782630) (lf 113261375897744)) (node (lf 64324987412517) (lf 9372026955618059157562) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 111058056986657) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792889672658288700) (lf 882803388063301652) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 828750302635278472) (lf 8043537106642709839900) (lf 97863917699122) (lf 828750302635278472)) (node (lf 138001394393259) (lf 88519813742600) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072694859) (lf 6051207670890045292552) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244315) (lf 801723200399786006) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 7896017198347805163550) (lf 129750291824748) (lf 1318945)) (node (lf 1564857) (lf 141297311350806) (lf 1564857) (lf 1564857)) (node (lf 778273) (lf 945830695518486536) (lf 778273) (lf 778273)) (node (lf 3244363) (lf 9002749782979330211866) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13624254603) (lf 6862891436130552741904) (lf 8707773020082839044132) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 8043618184630142189620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 945849385739436065) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727329169461) (lf 82470754238484) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10403111059) (lf 8855193843688383250456) (lf 801734199140040746) (lf 10403111059)) (node (lf 1098981675319574692) (lf 9372062994310682837068) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 102762974726248130400518164) (lf 141301337997394) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 115457138711704186634616894) (lf 111058056986644) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 102814874558611) (lf 8855256896282189807644) (lf 945863681806843972) (lf 102814874558611)) (node (lf 9224227823600260169882) (lf 882782497342234636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245001371) (lf 6272631650169745866760) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326245) (lf 765694407944257558) (lf 3326245) (lf 3326245))) (node (node (lf 99517413531813) (lf 8043735266125826129950) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 801729254693158938) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777873) (lf 1125974681821560840) (lf 1777873) (lf 1777873)) (node (lf 3359067) (lf 765696606430642202) (lf 3359067) (lf 3359067)))) (node (node (node (lf 95118293049483) (lf 9297870661063897497616) (lf 1125990074984284196) (lf 95118293049483)) (node (lf 7583703085) (lf 9371846809433940754486) (lf 7583703085) (lf 7583703085)) (node (lf 14027448523) (lf 1157536166854606898) (lf 14027448523) (lf 14027448523)) (node (lf 1684415537923153974) (lf 765702099425329172) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 2080579607) (lf 7379535382582227583000) (lf 9224281857446180896810) (lf 2080579607)) (node (lf 104465887019158) (lf 8855419057754612645974) (lf 104465887019158) (lf 104465887019158)) (node (lf 65426781003799) (lf 1126029660020228204) (lf 65426781003799) (lf 65426781003799)) (node (lf 3318163) (lf 129750291808276) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 9150539909450900865052) (lf 945866979804856394) (lf 8043618172539877081226)) (node (lf 16980091061) (lf 90170758299668) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 74774709846024) (lf 6241820701) (lf 6241820701)) (node (lf 3162419) (lf 9224254824853300346902) (lf 3162419) (lf 3162419))) (node (node (lf 57727112241189) (lf 9371765736944066543656) (lf 57727112241189) (lf 57727112241189)) (node (lf 1761481) (lf 1157562553523453978) (lf 1761481) (lf 1761481)) (node (lf 892971) (lf 7748371178268217606156) (lf 892971) (lf 892971)) (node (lf 3441009) (lf 909811794506760218) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 188425) (lf 3375485) (lf 1062939679260983332) (lf 188425)) (node (lf 102266259734699) (lf 9371846803936382615596) (lf 102266259734699) (lf 102266259734699)) (node (lf 1486237360290627659) (lf 93461307244577) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 138554573168844) (lf 882782499758440460) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 11745239179) (lf 6420169582758764707864) (lf 1062957271447273510) (lf 11745239179)) (node (lf 100617462112403) (lf 9371864826031473524794) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027432137) (lf 107760058925089) (lf 14027432137) (lf 14027432137)) (node (lf 139654890217690) (lf 7919157268) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 963870386017198226) (lf 7379409283991684235292) (lf 9224254840246463135794) (lf 963870386017198226)) (node (lf 32439015923739) (lf 141296371138568) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384969) (lf 738665108095533064) (lf 14564384969) (lf 14564384969)) (node (lf 3195157) (lf 6272631657866327261206) (lf 3195157) (lf 3195157))) (node (node (lf 52231030431767) (lf 8043555122140730982430) (lf 1062964968163213394) (lf 52231030431767)) (node (lf 17114325167) (lf 141303619682324) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 7748515291257270468616) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 82471291830294) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001391241) (lf 6641512492847125954576) (lf 7748434241857140441124) (lf 92919001391241)) (node (lf 130303739125925) (lf 9371783754641110941742) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 17247944742) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 1098955282677874700) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361882121) (lf 6862900447727854010392) (lf 1126015363751493670) (lf 44531361882121)) (node (lf 93091568025198314593222676) (lf 9298122893429356281928) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119861130461395) (lf 1098989367538040865) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067245789) (lf 1062947375842476052) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269787) (lf 8043555121041219354652) (lf 9224434984231558283314) (lf 1269787)) (node (lf 105015911211163) (lf 675616912134291468) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961290) (lf 7453160220494521352200) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3391773) (lf 1062931982679588886) (lf 3391773) (lf 3391773))) (node (node (lf 270353) (lf 7379535385880762466334) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 141297311399958) (lf 1548473) (lf 1548473)) (node (lf 729121) (lf 9224317867551502254088) (lf 729121) (lf 729121)) (node (lf 3359055) (lf 882790193923670042) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11476885643) (lf 6198817656675055681552) (lf 9224281854147646013476) (lf 11476885643)) (node (lf 1433647) (lf 8855419039062914973748) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 141298653528106) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104933028021) (lf 738675003700232212) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161240211) (lf 7600833261072361553944) (lf 7748515309948968140842) (lf 14161240211)) (node (lf 30239992635415) (lf 9372026966613175435342) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206611) (lf 10805428328) (lf 134705007206611) (lf 134705007206611)) (node (lf 140754602934462) (lf 115455700910100) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 120409073885339) (lf 7822257242551085383708) (lf 1126007667170279492) (lf 120409073885339)) (node (lf 4094074925) (lf 945832893064945676) (lf 4094074925) (lf 4094074925)) (node (lf 138003407790235) (lf 7748371176069194350600) (lf 138003407790235) (lf 138003407790235)) (node (lf 3424553) (lf 7748434234160559046678) (lf 3424553) (lf 3424553))) (node (node (lf 98967590600869) (lf 8855419026968287068190) (lf 98967590600869) (lf 98967590600869)) (node (lf 178126521466949) (lf 1157536165243994138) (lf 178126521466949) (lf 178126521466949)) (node (lf 1712289) (lf 909804095509004300) (lf 1712289) (lf 1712289)) (node (lf 3375457) (lf 801725403047018522) (lf 3375457) (lf 3375457)))) (node (node (node (lf 95117487743109) (lf 9371756716550672252944) (lf 1062942977795899430) (lf 95117487743109)) (node (lf 11879702701) (lf 8043708257722201391158) (lf 11879702701) (lf 11879702701)) (node (lf 1695947) (lf 141299190399026) (lf 1695947) (lf 1695947)) (node (lf 66528440393833) (lf 945846087204503572) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691241495) (lf 9371783742546483036184) (lf 9002956957358282653738) (lf 3691241495)) (node (lf 3825541145) (lf 9150666042126304673878) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 17247944814) (lf 119311441748119) (lf 119311441748119)) (node (lf 3482023) (lf 137447141654548) (lf 3482023) (lf 3482023))) (node (node (lf 51129237069845) (lf 8855419025868775440412) (lf 111058057232458) (lf 51129237069845)) (node (lf 4228341807) (lf 93461307203604) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 7453250292487068925960) (lf 14832853205) (lf 14832853205)) (node (lf 3309875) (lf 909809595483504662) (lf 3309875) (lf 3309875))) (node (node (lf 89464347826477860678582280) (lf 9371864816135868874792) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729796874309) (lf 1157518573728776228) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007691) (lf 909804095509151756) (lf 1007691) (lf 1007691)) (node (lf 3539313) (lf 945840591123136538) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1677860873) (lf 3473789) (lf 1125990074983694372) (lf 1677860873)) (node (lf 1417261) (lf 9371900847131911159852) (lf 1417261) (lf 1417261)) (node (lf 981897982156300426) (lf 141300398063654) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1135039063399170220) (lf 7748542315054057996300) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 13892968593) (lf 7526974227183351070744) (lf 945866977925742630) (lf 13892968593)) (node (lf 102266796671155) (lf 9371900854828492554298) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027399313) (lf 1157540566511796298) (lf 14027399313) (lf 14027399313)) (node (lf 139654822838458) (lf 909820588183601172) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 13745439023113) (lf 7895918118056491204636) (lf 909824988646293554) (lf 13745439023113)) (node (lf 94905178124558541550665770) (lf 141296371286024) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885013) (lf 909801896485748744) (lf 16711885013) (lf 16711885013)) (node (lf 3326229) (lf 7748371183765775745046) (lf 3326229) (lf 3326229))) (node (node (lf 10551960982613844549658) (lf 6862972508620426952734) (lf 115456640663634) (lf 10551960982613844549658)) (node (lf 499769) (lf 1157515274254319638) (lf 499769) (lf 499769)) (node (lf 14967038159) (lf 9224254817156718952456) (lf 14967038159) (lf 14967038159)) (node (lf 3293509) (lf 6272631660065350516762) (lf 3293509) (lf 3293509)))) (node (node (node (lf 756688309946753156) (lf 7822104113566684741648) (lf 7748515306650433257508) (lf 756688309946753156)) (node (lf 130304007577765) (lf 9150666020136072118318) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 801734202965245994) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140753663525072) (lf 82465922400276) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 10035389090458612408328) (lf 7822131139562495524888) (lf 1126029657402867750) (lf 10035389090458612408328)) (node (lf 134702859460787) (lf 9372062992111659581512) (lf 134702859460787) (lf 134702859460787)) (node (lf 119861130453138) (lf 141300801126474) (lf 119861130453138) (lf 119861130453138)) (node (lf 139104664527037) (lf 909834881834975252) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 50031738740763) (lf 9371729701549977747484) (lf 909834883848290372) (lf 50031738740763)) (node (lf 138001260109995) (lf 738678858970333196) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139091) (lf 675614718815289352) (lf 138003542139091) (lf 138003542139091)) (node (lf 3408159) (lf 6567806584643981230102) (lf 3408159) (lf 3408159))) (node (node (lf 1319057) (lf 8043618172535514284062) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 141297311465494) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 1125974681821446152) (lf 1827033) (lf 1827033)) (node (lf 3227987) (lf 84669777625114) (lf 3227987) (lf 3227987)))) (node (node (node (lf 24740957921293) (lf 6862900443329807499280) (lf 9002956954059747770404) (lf 24740957921293)) (node (lf 11879702699) (lf 9372062981116543303732) (lf 11879702699) (lf 11879702699)) (node (lf 8707800064226900869260) (lf 1098971775351734305) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 138555110105268) (lf 882790193923571732) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 46731190542357) (lf 9150359763266782461976) (lf 9002893906963499352106) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 8855419056655101018196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 17247944808) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1056889) (lf 1126015363751493652) (lf 1056889) (lf 1056889))) (node (node (lf 120409073901723) (lf 9297996768450533867548) (lf 9224434994127162933316) (lf 120409073901723)) (node (lf 8389107757) (lf 1157554856002420748) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029609626) (lf 765686706262556680) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375405) (lf 801723204963287062) (lf 3375405) (lf 3375405))) (node (node (lf 30239724216359) (lf 9372026940224896368670) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289221) (lf 1157554856941944858) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129453998121) (lf 7453160222693544607756) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490145) (lf 882790196339834906) (lf 3490145) (lf 3490145)))) (node (node (node (lf 112711552868493) (lf 9371783738148436525072) (lf 1125993373518610470) (lf 112711552868493)) (node (lf 11879686313) (lf 9371900852629469298742) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 1157559256599134258) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955257345633878072) (lf 1098968476816801812) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10256777044239291973655) (lf 9298122867041077215256) (lf 93465871188010) (lf 10256777044239291973655)) (node (lf 12416639145) (lf 9150666044325327929434) (lf 12416639145) (lf 12416639145)) (node (lf 14430134423) (lf 141303619698804) (lf 14430134423) (lf 14430134423)) (node (lf 3178765) (lf 693636808537489430) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280076) (lf 9372026939125384740892) (lf 1062960570116702282) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 141299189956628) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 765686710825992200) (lf 14832804045) (lf 14832804045)) (node (lf 3522871) (lf 945838392099880982) (lf 3522871) (lf 3522871))) (node (node (lf 828759099802157192) (lf 9371909852132142661672) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 99135754527527676485861384) (lf 945846087204503585) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8389533805) (lf 76973733101580) (lf 8389533805) (lf 8389533805)) (node (lf 3342709) (lf 84669778165786) (lf 3342709) (lf 3342709)))))))
set_option maxRecDepth 524288 in
private def p35046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1916374864496e315dc2bc83e896df2dc45b783caa47f1e341d5523d8922100c2ec5233a4660eaa91dc1cf040948e637d87e2a46f1bd440447df90361d823dac6f90fbe16ea3b3c5710c1a08b421f87670fc21ed291ac7650fe6207a919c78b104b209c41252318832156a390c8150e4148be40d877aa45b148c342522b8f7e1cbe401872e9683231c32588c4967f2d0459f83ca982b09fc1b581cf0495304e6098c15079504ce0de81330ba20f2a914c181056e1ce4405877ca44f073c1b582c8a44b0dac13f83ca825f06f4097522387b2103a5b9cb7316ea0f2a910c59d0ab5487e2c286c6987f310461f83ca9833306460d83caa43b0e1c1a24b7b8bf617b47524b7996f22dec1e54133837a04ca90dc8270f01486619f821ca42f206c39b521587561fc43f98790a427206c3f65211809a08d404447cb904e1f2a907c5cb0b860f241da815b0aba034c0d6520d8b96170c06c80d50ab9482e2ea85cb000e00340048464a4130f1c1de801300220952903c7450ea11bc637887a0a3cf13fc08d51e183ce07c40f78b33181e46e600581d8990f00341f24c6f801a001a546c6e90dce177c2f08a8c8f5f200c3d746238dca1b8c311869698a71e64409876e97fb31bc2988bd0969b072c592c6f10e9d29e621383d68c472ff437286e30d32188c19f8a79199217d46294b098dd21b949024ad58022112c1f44a798dca1b8c34c8623067e172c2e18bfd0ab61ba437385d107920f1c1de8a790cba475c0c484e1079a2b54584824b0c320cfc8dc4b098dd21b941e383bd009e00442258617049a024256cc7bf09552b5662e85ef241129e62948a7919e6317456a84ab0f761bac3cc85ef240e339a53cca790bea318253cc52923721ba43728617084e11242fa8c450ea7130c37fc4ab0c4b0f5c8e787ba8c47188c2e585c317fa156c294862518e631f45e88c7f0dd21b945bf84c709561eec37586ff0bd231e430b861908a2109c10f91c716991c5623b83f28ddb1ba4372920a8c4b2ff431185290dca1b9c32f865d077a31cc2e885cb07862dfc2708625058d05160b9814501d61cb4337c8130e29189637286e70cba13045e884ab00261b94373865f054e197426087bb0dd61c5400c80e901d62c9408e8173080a01040618b4c8c47172c2e18bfd0ab614a437286e3077a0ed4144869906260d14312866f0c46333437682d9199d1bbe0b981448ddb1b94373865f054e197402d82890dd20f0c1da828d0ede1dc437586ed0f321d4c40082e7199e1bbc2758cc30ce619c41f883ef14b607942ee85e114d5296e319862914f11bbe260847708420fcc21383f507b20f44643462385121b9c37286ef095a12ac260865d14b61ba437183c3076a0b9c67f847714f6199c547862314f9296e16c8cfe8ddf1b9c37287c30dde1ddc149829105b20a9c32f8cfe8cdf1b9c3728cc919e6197432f84c1054e28fa312c5290c4a0c4c3378a5b15ab131c5c94a5b89561f0c377877705260b6467b4a598c96192451fc29123fe12aa316c7d50f8518962e585c30ab60c4c14483bd076a0d1433786470a521ba437386e50dc60f0c51f87770dde1f0c25584c30bd218b452c8b0b161e188c312864f15b2290c52f8419041e027c1648617159e479c515888d00c62d7a52cc62d0c8e1b9437183c3077a193432482cb14c118b62f486470dd21b941e183bd0c4218b452c864d0c920b2c52d4a598982191c37486e70dca0f0c1de8b0915aa193c20c8a590c2e0b24647801307d128fe14483bd076a0d14189829123c228fa3e0c7e90f8128fe15386470dd21b9c37286e30bd228fc5728625241e290c587820f0c9e18649068aeaa41f191c37286e30ba2172c326864b09c62bb2572c6e90dce1b943718b0b0c962c3251fc5e90c8e1ba437285d10b9618843178a3f0c9a192c2718ae6947f0a9c32386e90dce1b9451f8b09041e193c30c8ae5241b301c8fb81dc8cdf19bc664520b846e1862337c2890dd21b9c1e183b505ce333c16c82930ee21bb44008cc30cee19bc3108a8c94f71ba437386e315222a343138a7a94eb189c53a52098dd21b9467392051921481e37486e50c2e109c2248c9109860f5a902c4490c2d480e20d8006a40312b414991ff8f861f543bb51df83de072a8ecc2d923dd2ff637286e30d3215448ec833f23be2ff42f98c6e97fb154437286e30d32476419f8bfca3fb05cc4a451fb81c22e5a8fcc053000d47de2e885cb002613a28fac01303b52ff68ef85e917f947ce0b980eaa3e3014c10c51ef85ae2efa8f6c4d90cb932e616c829297fb0c4c37486e50be632b430c821f046e2ff48f28cb9055e47848f5c1cd23d31dbc3a2c8130e89479e2e583c9077a01340078235031202428f2c6e70dca0f0c1de91e3858e197a8f0c2af0521477e8ec83130a521ba43728be3196a477c2138b930bda339c30c821f04762d840b9814500d61cb440986fea3bf1ba437286170bda339a3bac7e90ee947668ec8c5d0bf632d28eec0490159476e0248090a3b317cc2fa8c4ca3af1b9c37282c10cbd475600891c2a3a71bb48e8c75303c9473e4098798a39b012406180aca397034400351c9844e10c48e3c17300d5471600491c38092001a3aec8030eb947065f18cb50a6233228dfc4ff097d46f640a8752a3772edc12d8ba6a37317a42fa8c5aa36f122413985df0c75) (ReplayFast.packedGroup 6 0x4a640e385d50b96053c9458464936b0164003414f8dc61ba4547848d0dce2a4428981b5038e1b9454986d90b960f241de805d01821c2c386870f0de61bd437b87370ec2206439287910fba04940cb8951010e01c40c48a11000e035c06a814f0c120d7c115927918f2299c18c86ac832f03b437286e315261b642e183c9076a15d41b085bb02fe0eac0cb8137035a26d2941c1c70dc61b9c54886e9151e1b9454985d50ba2172c94e86090c0e28445399283253e4a5422d8465009e017403f808710f225440db82750aea0d8426f870b0de61cdc0bf8181252213842848513150a23b4258920b252d4a0e37186e7152217441e483c305f64a6c941529f8dc61b9c5488a7f0dca2a4c324929f0cba2cc294fc6e30dce2a4453f850b0dca2a4c32486d90cfe203437b875910121bd438686e9151e4a743038a730c1228440e383c7077a4a6426f8255038233740fc8665039e27ba26fc05d00fe21e40db84dea53b071c66a529b85f20bec4f7803d11d94a66139827513de00ec43c52978ba20f241e18134a52b071c37186e9151e1b9454983d9252729cc3038cd4a52304dc0e386e30dce2a443748a8f0dca2a4c36c85d50ba2172c1e483bd09d2062432389510cfe49cc0b988090c12181c37a8a1114e61c34232807f10f209d426fc48d0181071e37186e715221ba437285d10b96185c0e384df0a16143c53f8a6f07b21382947c535193d4a3613a848d0c794a1e1ad86b289bf071c37486e50c2e186437185cb07920ef493c84df12a2021c0c644df89be17f437186e715221ba454786e515261b642e883c9078615d41b086b324e620641d282f905f61bcc4f788ed0fda04d431e803d091229ba93cc6e30dce2a443728a930ba2172c323864909c629fa939c3610aea19fc3598ccd900e16d640d8818838f1ba437286170c32137c2fe86e30dce2a445478a930db2172c1e483bd038e27bc17c8273250e16d433f880710121bcc37a88190fde18f42d8848d0d6621e41b0807f199916d62da81c10dd21b9430b86190dc61b9c54885d10b960f241e185090a16143c2898a8514fe29bc47684b107b204d42748033000e479403982a5042649ca2dad2870dc61ba454781c713de09cc3738a9105f2137c2fe86d90ba20f241e192790cfe16d4289863d11da1fbc09a86f5003a1d5c0fc52878dd21b9430b84df0dc61b9c5488a930ba2172c1e183bd0c8e19243258a7f149a13a416884490dda315c2fd8ca4a50b49a443c8023250704d447652698baa0f241e39268a4f31b8c3748a8f04e61b9c54882f90dca185c30c84df0bfa1b642ea83c9078e202440686f50dee1fbc3ac863d03f2123400e887924d301fc066474f8e9e0f5a933c3d10e9f1e8459281cc838f1ba43728617084e186410f84df0dce079c3a7865d0cbe130426c82a7039e071a3cfc74d0efb1f543cf474f8dc61ba4372861907860ef43be86f1a51229320e3cc031916071c3a786f107ad1df637186e715221b9426f8a930c96337226fc6e30dce2a443748a8f0dca17744f792830efa1b8c3738a910dca2a4c3748a8f0bba27bc1e18619244e29343258c7f09be499c3768c3524d2496493c8a66a4cf1b8c3738a910dca2a4c526864b24ce30323bec4df0dc61ba454786e71522176c53785dd13de036415282a10dd21b941e383c30c32185c0e78205006a001c10980731829137e37186e9151e1b9c54885db14de17744f785fd0dca2a4c36c83c707864a1494382890c32185c26f83d914fe19242b6928b040a07040e78a4d06b60bd415a86b30efa202c40e528b8dc61b9c54886e9151e176c2028a6e89bf1b8c3748a8f0dce2a442ee89ef07860ef426f9289839e0b42395c6fb0e554a1e94286e30dd22a3c3738a910bb629bc2ee89ef0bfa1b9454986d90b960f241e183bd0c32185c9138a4d0c960d6c26f83cd08b20f6453f850b0ada1acc40e86f50f92133c0718ccd831a254226fc6e30dce2a443728a93149a192c66685d10b96137c64a8a7f098a2e5a942c6e30dd22a3c3738a910bba27bc37292838c324a0637386e5078e0f0c32f81cf040149fe1ec865ca4fb2e6433b8b8ca4f704f43468beea4f3340c630831918fd49de0c4927581aa001a939c6e50dd20f1c1de824b0c3149c662d8b5f0442301a5f2c6e90dca186214ec6e3077a172c1e4818d12a22d8c5cb8173053a2f92937c5cb07920ef40c6429d8dc6172c1e483c3077a2e5c0c6895100a2001c9388c0d05a249bc52682ad18fe0cf414e52718dc617441e483c323ee002c53f813501be23b2937cc6116c61b8c1e383bd181a092c1108a10a4d330d4934925724d549b606b8006a4d70ef41da8623069149a637185d10b960f241e183bd24d2002c8fb800f026a2e5c0c68a7f11da037c4a8526998fe1b8c1e183bd181a0b245269267855a2e5a932c34101aa0a92931c05102dd498637286e30d31497e1a08164a4bb068c0b3525b8baa17440088009081d496637286e30d2e1554311525781ae49560288006a4a70acc0e652518dd21b9430b524f8dc616942ec4939a49e0d541a88938a49f24cc1af895e82a7054c0a78006a49b0db40dd81510311492e0dd8367070e0f2a924c2a305c9491e25d855aa48b012c003416b8a3a138a0b4c16b000a05a291ec59916e248f2921c51d07d12d465a88b53079549061ec857f08b9)) (q (ReplayFast.packedGroup 6 0x1ba437386e50dc6278c4ef89e113a6176c3248cdc853b01cc07680f101ea11a40a786e30b860f241e183bd076a06b414e80d502920b2c352897101ba294a352c0e101be251214ec3b50b8603b41e481ad00a20f0c1de829d05a2001c31cc1d300162f94596429d80e603b407880f508d2053c1da85c3079206b431c86e70dc60a7457580e114bd0a7636c85db19ba0a7431e83fd8fde1bd43d383fc8c73014437486e30b960f241e183bd15d2038406f8a5d12fe0b440c68149001e001a234c6e90dc61224245847d13be222c04e8ad6829f17442e584e909c60bc4234814e8b1b002400344698ba2172c27484e30dd21b8c2ea83c9078e11a44ea89df096209a413a89a710e2025c00391d5001a0332234c5d10b9613a41e684e30dd21b9c37185c307920ed40d6805101ae071c1ff87a90dee20342348b0b04d209d4521809b111911a62e885cb09c60ed42e183c9035a035c02886e90dc61b641e183bd0cfe0a745728a5d05a247dc003429d8dca1b8c134826f04e609d414e864b111e026c522429d8dc60f0c1de829d013621dc43a928910e50a7637183c3077a28bc507928913c9053e1e6814f0dd21b9c37186d913be27842ed83ff0c7a1e9c40587ee829f128c1e682f1036a1ba437386e50dc61b642e183c9076a06b409b805101ae071c1ff87a30f4e1ea437e86f50dee1f3c38687ef101a02fc31e888b161a2c2c57c814f013a19fc25786a50d522b5c581858d0a71071e37486e3078e0f0c14e85db0bc2071c504429d8dd21b9c37183c707862c2c2ef8a0b038f001c009800d0409065e1e383c30402080c0058006829f0bc40da86e90dc61b64386878f017e0eac445837d01362902039c6e90dce1b9437186d90ba2172c5498a8f1522053c53784890a1e176c23486f1032e284413786090c7a1fbc37a87a700e60a741ff4073838e0174371807311da053c53785d507920f1c00e8025019a21e20e3c6e30dd22a3c0a78a6f09121b9c54885db0dca2a4c0cb8a110c121b64137863d0fda1bcc3b086f1038e33a43258a4d06be0f0c1de822d09bf070416841978dc61ba454786e71522053c53785db038e1b94549819725250a761e684e8832f1b8c3738a9100e623b417d81b5029e29bc28786e9151e122414e863900ba021c03f895110f209d426f870b0e1a1c3c37986f50dee1cdc39287910fba065c0924639853a1b8c3738a910dca2a4c31c864b149a01cc47682fb0dd22a3c0a78a6f0bb6143c24481c70baa172c1e383bd08ca09541e681c1039e0ffc4f787ad04e607e43adc6fb0eb518e637186e7152201cc47682fb0de21ba4547814f14de176c2878489038e1b9454986d90baa172c674867f0c0e203453986f70f520a741ff8639079a119214ec6e300e623b40a78a6f003a0094934887880e71b8c3748a8f0dca2a4c37881c724f233a43038a7314fe11a42e885cb07920f0c27484e302624824069800700e60a7293cca7f0de211a40a781c70dc61b9c54886e5152617442e583c707860ef43258a4d09d249e4165920901b2299c15283e500e6084c1284a7f8dc61ba454786e71522053c53785db038e1b945498a110c12335231cc05d0dc61ba454786e71522053c53785db0a1e122436c82fb0cfe202437a8639036a1c344a8807b10f209d4060463980ba1b8c3748a8f0dce2a440a78a6f0bb6143c3728a930db249cc31c860710f201fc5394a678ba20f241e191cb02611bc637186e9151e1b9454981c70dce2a440a78a6f0bb633543038a730c122844323850f0ba20f241e183bd0de2017403f807310f218e432f82f905f627bc47681cf026a04c416380d124151bc637186e9151e1b9c548814f14de176c5c686e51526071c66a860714e6182450885d50ba2172c1e483c707860ef412a825116b611840c6805b12a205cc5ed86f111da04d409880cf24151bc60e086e30dd22a3c3738a91029e29bc2ed850f0db20bec06e867f149a20340e786f713de1d64139802903f111a637186e71522053c3728a9314fe192423483e700060044941829c88d31b943718a930dce2a4453f86490dd22a3c0a78a6f0bb6071c2ea85cb07860ef42348a7308ca01749418ce90c12284403f887914ce0be417a86f113dd11a630383cf191d053e0e386e30dd22a3c3728a9308d229cc303814f003a1b9c54883c7078633542ee820313dd11a60a7801d0baa174491186e30dd22a3c23489ef029e00743728a930ba20f241e192910c124a1450852918dca1b8c54986e7152229fc32481c7250633a2945c0cf000d4a0e37386e50cb92a1602780068c731b8c3748a8f091a09d40db86e715221b6431c4a678dca1b8c54986e9151e123413a81b70dce2a4436c86490a1618e633f88090dea1c3405e4469829e00741e383c30405053e0e386e30dce2a443748a8f0dca2a4c2ea85d1078e0f0c94185dd13de053c596840f040a18243038a1114e6073c1ec8a4d0cca192c598414f8dc61ba454786e715224a0c2ee89ef038e1b9454986d925324a6c01e803b11da21e40da8513091a053c53985710c0e299c02e80c10e161c3438787110de61bd437b86f90f621c943ee87f5087a04942dd863908d229f41f58a8509e233aa533c6e30dd22a3c3728a930c0e071c5af806124de25420a7c6e30dd22a3c3738a91250617744f7803b10f200f447680352536) (ReplayFast.packedGroup 6 0x30d41e183b517720b9411649cb8dd21b8c4e585db13c1272e37486e313962af2528c3c7078648ea2ffc5dd0bfd293652687d68e1f16ec392880b0fb51bde37b870e949b209c39e4a2f824e21c40c04a1b8ee2200640a8800942312a48ff828e93ef2ecc63c83c3076a0ba467589f585b601ca3afc5d10b86140c3af87608fdb0f0c1da82e68ebf1ba437386e30fd9182e37486e50dc61d7c3058b0c8f3f016c12841c5838a1e7c1ea499b98f233ac1e183b5133527be066888a93c3178450449cb8bba27d24b2c027165523ee483866b120121ce37286e30dce2c3c3748b0d0baa17442078ac10bb6009459547ed8f52181c585866b15f11ea637386e50dc62c3c3358afc8c17182c516475f8dd21b8c3af47818dd21b9c3718b0b120a282455e85e100522caa3b0cc8123de30da3afc6070c1a28a2389c64b23f51ab613783d2864b0f0c1de82c685170f5c137c79f039508b616b807281171bec3894077845a494437386e3159e1ba456683c7077a09bc12a828b13ee1774045925b001201dc55a8b2b004e2202045c08b045a494413787a9000d022e04583248bff008c59543258dce1b8c56786e9159a0a2c4fb85dd18ee08b460183c3077a2e3416383248117000c37386e3159e1ba4566828b13ee1774116925104de1ea41de83c704aa172c1e480d501a2299c5c68189175e23ec045811f01862caa145c22d24a209bc3d483bd078e095437186e7159e1ba456683c3040a00241458ab50bb617fc63b8a670c7117fe11683c3077a0a2416385fe8c73030c02045ff845a0f1c13783c3040a1b9c3718acf0dd22b341458ab50bb6300c52882ad17190c961568a50851749441de83c7045a095400487a90dc6001c02e801d049a081c3738acf0dca2b443748acd0b960f241e183b5007600f4440808b11f606dc13a848d0182144c17d87090e1a1bf437a87810e4a04940768189026e03540a98151058e0ba454b8acb14a201cc1aa828b0d1a0c92137c22d24a21b8c3738acf0dca2b443748acd078e0f0c50d860919aa176c2ee8ab513ee081400e803b006a220431c896524de1ba43718acd1102123492886e515a2286c3048b1306be09bc11686d900ba023443980c1009a013c025870b0fda1bcc40c86ac845b17fc007822d03b217fc11a86e70dc62b3c3748acd045a27dc2ee925118ae17bc66a422d8bfe01740e086e30dce2b3c3728ad10dd22b3436c875f156a12242ed822d1436073c528864b053a3372116c26f0c120d7c116863d24261d823afc5ff00ba070437186e515a21ba4566875f003a00ec44081b704ea1234060870b0de61d844e58a51039e286c304835f0459272e371875f007a23ec01d88810dce2b3c3728ad10c9627823afc5ff001e1b8c3738acf0dca2b442e885cb07920f0c1de875f0c8e192c3248a511592073c8ed818909c60b2c02589a781b2001a3afc5ff001e01740e086e70dc62b3c3728ad10ba20f241e189ef110201243af8965012215d41b081cf14a20bd44e580dd134d272e0d992288ebf0f242ff805d0382494437186e515a21ba456686d90ba2172c1e183bd00f6286c137860906be2c4c596822d0ebe1d9437e86f70e7a207c09a8b8f03121acc47d811f026e16ac5d9819b0346272a4f7c5ff001e172c1e483bd016627bc0e78093011a012c0c449ef8dc617441e483c314a2269c4f0c6e70dc62b3c17a86e515a20d6c2ff800f0382172c1e483c3077a0ed44f080dd12ca062402589ef0de61dec15a828902a6001c54b80cf0516283e174807293df1b9c3718acf05ea1b94568835b0dd22b3413a81b70db21e341d58153000e2a5c0a483791395278637386e3159e0bd43728ad106b61ba4566848d04ea06dc2ff805d03820adc3bd86f30e1602f22ffc1c10dce1b8c56786e515a21ba456685cb07920f1c1e183bd0bfe176c2ee8ab513ee275444089ef036e27840e78a5106b606344b2820305ea007401e88fb0a26037409382b7245e1c8a4f0c6e30dce2b3c3748acd0bfe176c55a85dd13ee275444092510dca2b442e583c9077a286c3048b5f00be27824f7c6e30dce2b3c3748acd0bfe176c55a85dd13ee275444092510dca2b442e583c9077a192c52881cf03a2286c31c89e1831a25924eac5d507920f1c01d80cc934f04d447d499b985e254617382d900e517fe92886e30dd22b343728ad10bfe33524a2c5090cfd23b606b84e290f30f4c43bc79f039121ce37386e3159e1b9456883c3077a191c32582d114a121c639b881b0e451fc637b87f08fdb1a1c37186e515a2172c2e183bd076a0d2c2af8a970d1a2b2a3eec51324e51eb61e383bd0f5a074c00482548f5b0f1c1de80070f52073c021806d00a609423d4c3c7077a0954026824c8c7305c410f860900be024c5af414f80e603c423482f10dd21b9c37286e30db2172c1e483bd029e191c31c89e313be27842ed92730cfe24a4404818d0dea1fbc31e826f04ea266c03d88708c73053c32380ed00e603c423480f505e2170c1e483b5035a0144941829d0c72475c06a82a5067a001c3d48b3305ba2c7a3d4c3c7077a002412586f18dd21b9430c8ceb05ba30ba31cc0ed07860ef4163863900a249b437486e70dc61b642e885cb0b86138428183cd15f22bec2ed86a98cfe0ffc40687f30f510a7637386e50cbd053e076807301e211a407a814f053a))) (q (q (ReplayFast.packedGroup 6 0xd842ba86d90ba20f0c35985fd0b5a04d448280dd14ba19f420783d900ee0184385c60b162a073c0118a088cfb1b8c37483c90786174409a890501ba29742ea83c7017203344458abd0f02066c0e7805f145116b637186e90baa0f1c1e480b9019a222c3728b0d0aea06cc2e5818100c201dc23283d90b272af4133c6e30dd217541e383c90172033444585d1078604d458b80251209084637186e90baa0f1c1e480b9019a222c40c87c70e6e1b9458683610aea06cc3738b0b0db2172c324850b0d6617f40cc8181099e01841e6846500ed066637486e30ba20f241e180df0331066e37186e90baa0f1c1e480b9019a222c2e883c3162a00940ccc135120902ee37286e30dd22c341b081b301721b9c58585d50ba20f241e38723017629740cc89050a260bec0928123003a037c0668ae91116008c0128a09157a066c0e081cf1452017c207826d079a0f6403b84870ecd066e1e383c3040906662e883c9078604c440380b90dc61b9c3748b0b0db217541e483c703322be42848211111603348f7803714120be45ad8b8d0cfa05cc0cd42118dc61b9c3748b0b03322be439f81b304220e6c1798073020e277c2c981a084231b8c37480bb14ba066457c878d03661b9437186e9161a0d8436c88070dce2c2c284821107561f642e883c907860ef409a82670b5a002c58f82d10c8e19fa2d6c3c90786174409a80b30dc61b9c3748b0b0a121b641de80430b5a001c5338c7f0596191c33d45ad8dc61b9c3748b0b0a121b945868575036602e436c85ad13be164c2dd848700ee101454745ad8dd21b8c083807306fa0284520426787920f0c2e88135003a1b8c374870b036600f455e848b017d084605c86e90dc617441e483c3077a09c41368267141228a452081cf182a084409a82c70062299a0ccc6e30dd21e343728b0d06c206cc3738b0b0db20424082810b13be01cc179837f07561b8c37480bb14ba1cfc0d980b90dce2c2c2e883c9078604d42d6888b23de2e345ad8173033116b605c86e90dc609c41368267141228a45208031182a084400340bb8e7e1c8c37186e903661b9c5858b13120a02ec2d6850915f22a44084810b13be01cc1bf81a081771b8c37486e716161c8c589890505ea1b94586864b100e1c2c0d986d90ba20f241e1867b0cfe46ec071813502622ba400e8b1f18fe001c8f691ef111647dc05d80c0a3ef02e437486e3090e122c03b8abd07b22a3a05dc01d0dd21b8c1388a09007a2af424580baa3df00dc01c89caa3db0f241e186e30dd21b9c5858723162624142e891bb02620bd43728b0d0c961b64403867b0e7e06cc0b9819b15f2042408589df00e60dfc0cc419b8e7e1b8c37481b30dce2c2c3358073020e277c2c9819a98ff1b8c37386e918fe2c2a8ddc6e30dce1ba458586e5161a192c153829d172d31fe082810315f219ac0394b1f806600c44e54b1385ea06cc28980dd02452b960da857501ba0602567d27d172d29be3f98758945f06d451749e18dce1b948f6478f819e4912392c3ab024a1e3c389c80b0e491a9637286e30dd22c343738b0b0ba2172c1e183bd0e250b7e2e183c9076a034406a81ac83ff1e3c1d541f58b960f241de8149031102e637486e30dce2c2c0ff80b90092001c06880cf03ea277c086810f00e62be43358beb186e3204311926b1a0a0c6c55741f58dca1b8c3748b0d077a02e40ff8049000e033c2e583c9031225fc1b082df120a1a9432380d101da1b9c58582fb0a2606d436c83c707860ed44f086f30e461e3440381250cfe007410182e7141201cc0fa8a6e93c31b9437186e9161a0ef405c81ff0092001c06785cb079206244bf83610aea0b7c48286a50c8e034c0da805d0db2170c39b881902fe1abc09d86870aba2c0a352c6e50dc61ba458686e7161617442e583c907860ef406880d3019e0b2c271818914ba2ba4352864b172d02e60ff86e30dd20b7c48285c307920f0c1de83b5017201240038ae513c22bac56782ca95d71ba437386e50dc617442e183c3076a475c172865d00e603d457c84b10a05278637486e70dca1b8c52e865f0dca1b8c3748b0d0dce2c2c32585cb07920ef44f04ae58dc61ba416f8905017201240ff80070dca2c343738b0b0b960f241de8ae514ba192c57589e1972e278406e80d5031225fa575c2df01721b8c3748905009207fc003829d15cb1ba437185c307920f0c1de83b5058e2b3e14b80d500e606b407889de95970f0c1de82d083ff0b7c1e383c3001e00240ff925b0f011c4e27482d115d21c4c52e40b9959e1b8c37386e916160b7c48282fb0a2606d402e83c707862b2c00e800901860494445803f0e4a1bd4100870d046a02e41368a2895972c6c5d186e90dc60f1c1e18baf04062b2a567cba30dd21b8c56691bb14812b361e383b504c52b2e0f88a08952f03641654a59836a049c060877f8e4a202c38642df95222b2c080c0ed0dd21b8c3728b0d0dce2c2c36c8101152e041408180d101a6033c4ef897f15f201cc284866b05e60dfc5f58ccf190204ec09c8a59155e19ec935881105be1bec3bf4acba3862ad62e883c90786002409a4a978b960f241de8a91019e0622548c3c9078617440984a8f8baa172c02a845c94ff1f843944a7380aa001a4b2c5df12c929be1bf83aa94bf1ba437284270c2d06061b0818094a7192c94349e198fe) (ReplayFast.packedGroup 6 0x1ba437286e30b860f241da81ad13be02d4581813b0b222cec2d6890501e201cc08080dd14ba060434b8bee83031b9437186e9161a0ef41da86870d1a2abc14a834882031b8c37386e916160bec28986e5161a0d842ba81b301721b642ea83c9078e05f439b86f30e461f6409385bb003a02dc4f740b5817603b437186e90ba20f241e184330dc61ba405a82b515d2037c5b540b58dc61ba41da85c3017603b41e481ad13be0ef40c98139155e040423e8ae90b5a241406f81810d0e0d2c02d80b5000d16b605d80ed152111f637186e9017603b41e485d1078610fe15a84338262241215ac6e30dd20ed42e180bb01da0f240d689df0ba203cc57c8267895e140a0cccccd0cf5040637186e9076a170c05d80ed079206b44ef8139155e0ef408083490aa2036a0c0c6e50dc61ba458683610aea06cc05c86e716161b642ea83c9078e192428586af1032207441086f30dea1be439187d90f921cec2dd84cf030210cc03b841915ae120423e888b157a03344ea8039003a282448282f9024d02d637186e9076a170c05d80ed079206b44ef8139155e064437286e70ba20f0c0cc826715d204c405a8905001a03c435280730cca0a5417442678dc61ba41da85c301da0f240d689df0dce1b942e885cb07860ef4098890501e62be4257855d09c60cfc8f14199817603b437486e30ba2172c1e483c30016004c098890501e62be405a8ae9095e138205ac6e30dce1ba458583c9078602ec07685d10262241417d85d5078e02e4066888b0dca2c341b081b30db208440cc86f3166a2c5c3c680b50755084e37486e3001a0f6c1ef8abd15d20664133410181da1ba437185d107920f0c14d8073026204020cdc3bd078e092c37486e500ee187c3059270820303c448240bb8dca1b8c3748b0d06c215d43738b0b0db20f0c1de80bb0de6206410981010bfa294c3598a5d0c8e0b42080c2b5042602ec37980b90dd21b8c2ea85cb078e0f0c1de83b504aa11942308a29087e16b459f82231692016c080920b0422066c57483d91579040637286e30dd22c3405d86f30e6e02e459c821307860ef408080d1120a0b1c5728a5c8b5b10fc37186e901720ef41e3821304aa28a42e585d5056a11841e4805f044a089c4458bf7173e033402d920b0436033c068926b17e510fe37186e9042602ec37988190dca2c341b085750dce2c2c36c8a530d6629743238aca856b084c05c86e90dc60f1c1de807724a20954514860b00ca2d7a109c6e50dd2084c30b86e90dc61b9458686e716160d8405d86f3103215d436c82130bfa1acc3248ae90c8e0ad42e885cb07b213a2109c2b5087e002c05d86f30f8e1b9437186e9161a15d405c86e7161617542e583c7077a084c2328461079a0f6457486490a16133c06f89050e7e00f4905879f03b10ade02d8006842702ec379843f056a0adc03b800b01721ba437186e5161a1b9c58585d10b960f1c1e183bd0b5a191c3258a5d09c60b2c06c870b16be1a8c305800716ce094410986988e1702e437486e3078e0ef40328a2923f209422d6c6e50dc61ba4586836101761bcc40c857505eb1b6435985eb0d5d0ade03b800b10321b9437186e9161a0d842ba80b90dce2c2c36c83c7077a2ba4324850b0d66182c12882f507d20ada17ac7c70e6e15d40d98181086e133a15bc0b90dd21b8c1e383c3077a0ed406f89050e7e00e4003888b00b601845aa842d16a10ad621f800b01761bcc40c87c70dca1b8c3748b0d06c215d405c86e716161b642ea85cb157a143c15a8ae90c921acc2fe83e708ca01dc1e7860b192a133c33281cf0e150ad621f800b038202ec37988190ef61b9437186e9161a0d842ba86e716161b6415b870b0b5a297432582f501ba1abc15a89050e7e001c02882890d0e1b9437186e9161a172c2e183bd076a0d24557868d06360c645818bcd00b6157a39fc3c90786174408081308e1710fc00580b90dd21b8c3738b0b13962ebc5ad817317b619f6028928a8b5b10fc00580bb0de6206437286e30dd22c341b0857501721b642ea85d10b960f241e183bd076a073c514867d0c8e475c35786b30d0e17f430580770b5a1194230800709b21c2c10c821b0692033c0b08131084a027c020470b8d0e02ec37987370dca1b8c3748b0d06c215d40d985cb0b860ef41da8347155e1a34581855d026e033c0bf8225174d19f62e885cb07860ef427482cb09c60f9406c81970b5b1b9437480b90baa172c02a861908c10ade37186e90dce2c2c93e86e30dd21b9458680bb0de61b9c58583610ef6070415b8a5d0b5a073c4e58b8c8b5b1b9437186e9161a0d8405d86f3103215d436c86b30bfa10fc0d9873702fa04dc0c0800b017217542e583c707860ef41da8a290c16089403b846100aa001c5ba8b6916f20344935821a8b271ba437180b300be164c51442b78c960bd415b45938016073c021443f81761bcc37286e30dd22c343738b0b0b5a191c3258a5d087e164c05c86e30dd217541e383c9019a222c3728b0d0aea06cc05d86f30e6e16b432386e71616192c52e843f0302018403b821115d21744911443f8dd21b8c1088ae90baa0f1c1e480b9019a222c3d886e5161a15d42e885cb078619f409a84e9120a0f341ec807700c2121c385843e8b5b1ba437180bb0de6084457485d5078e0f2405c80cd1116206439b86e5161a)) (q (ReplayFast.packedGroup 6 0x11f66348317190511a632386e30b960f241e383bd076a01440c5805500a61a8c128824b23ae0d1438587370df611a421980a108fa25f44b08929027e1baa23ec3bd078e0ed412591d7068a1c2c39b86e30dea2ab44e386a5027627845ed847d09e111a61de83b5068a172c1e4818b016a1b8c234873f153218ac5b0873917c51cfe2e583bd0792062c1da834508d21b8c05a86eb027a2b4c3158b610e7305cc5c944698dc602d4372898312d225f44b0862b08d11bee1de8053076a0d1402a870b0e6e1b9437180a3014a10cc37d8983125225f44b0868d027e2fba39bc6e50dc61a6a385c6e50dc6172c2e186990abd1bee1de83b5068a17f437286e30df61a6c37a46fb83661b9437186d915662ab44e3857506c21acc2c883810276208c0cf86fb0e851bd637184cf0dd72f345f7831917a11a963718aad138e04ec5eb8bd90a5e2fba351c05100aa014c2e583bd0792062c37185d517ca118403b837d0c16192404c8097127e02d43718ce70c5625a21bec6e90dca01dc30f860b06f919265ef8b5f02e62e3a2d6c5dd05f2164e90a863c8a1726042ee893089e302d437386e3156217744f944cf827a04e44ee447d8baa172c22e80b7039e0a7205bc3c7077a02da219c6e3086624fa234c68d19f910ce37286e3148a28f493d8a3686fb1b8c1e383bd16be094417ac21110aa019443a421180c2018c49d415d985a337c16c8c76826702d437386e3157e22344b28a0a817302d437386e3130224c442a85ff115902d637486e30b960f241de80b9016a06344bf40bb880a010205ac0b90dc61ba42ea83c9078e0f0c1de83b5017603b40ae80cd0266222c48280b500ee018458a811f1669071e30f860b16bd02de9288254816b1b8c37386e916160f1c1da83bd078602ec076815d026624142ea83c90172033444580b50dca2c3405b81c70c92192c5748a5d24822af43c08025162a017c9448a28838f02dc37186e9078e0ed41de83c3017603b40ae8133120a2cc408f8b96816f175405c80b50b96117423085fd0dc61b9c3748b0b078e0ed41de83c3017603b40ae8133120a0bec28983c9019a222c3728b0d06c215d40d986d90ba2170c32389e10d66206437987d9100e19ec2818af909de13c45ac8b29016e16ea0aec0b5017603b437286e30dd22c341b0857501721b9c58585d50b960f0c1da801d04222ba41be85ad120a144c17d843302ba01dc9208461157a17f4176814e82bb071c0d986e50dc61ba4586857506c200741088ae906fa05740bf85ad120a02ec07680b9078e0ef40328a2914be094412a805300162bac00341c783661b9437186e9161a15d41b0801d04222ba41be815d02fe16b448286e71616144c17d843301ba29742e885cb07860ef427184e90596003406c81c70a1601da0e3c6e50dc61ba4586857506c200741088ae906fa16b448286e71616144c17d84330ba2172c27180dd14ba0f0c1de82cb01b213a400682d1036605740bf80b5017602e42ea83d908c22af42c985fd029e222c14a8aaf000e01140288053012e073c5e68a41041228a20aec6e30dd200741088ae90b5a24143728b0d0aea0d841be86e71616144c17d843301ba297405a80bb01721b642ea85d10b96170c1e183bd0e6e1cec37986f90f4a208417a864709c613a416583cd01b211f403b83d908c22af42fe814f0d620a543438aaf0d1a2c0c2af84af15f203cc4ef846902ba071c1ff447d8dca1b8c3748b0d0aea0d8400e821115d20df42d689050dce2c2c28982fb086617442e582f50c8e138c06e8a5d07860ef416580d909d2003405c842708fa133c285d2510e15133e213925116bd11f637186e90dca2c342ba8361003a0844574837d0b5a24143738b0b0a260bec21985d10b96191c27483c301ba29741de800d09c60b2c06c80b501720f1c2fe86a30c1610fc385825116ce0cf42aa869a85eb1cec37c88210dc61ba43728b0d0aea0d8417a443f97ae10c459d4433836611f21bec0bb01da1ba437185d10b860f241e183b5026e06b44ef813b087e2c0a108c0b5017603b437286e30dd22c341b085750dce2c2c36c85d10b96170c1e483c3076a19242858211026e06b44ef813b1606157c2ad868709461abc40e86f50f92133406f843284231b8c37386e916161b9458680bb01da0d842ba85d107920f0c26740b5817603b437286e30dd22c341b085750dce2c2c2e883c9078602d409b8211003a0df457484cf8866142c0d982fb01be11f6093887102f90df610880b50dd21b8c1be8b030aa6016405d85d10b9611f463784e088fb155c07686e90dc617441e483c3241a483c09889df08fa2412108c0b50dd21b8c1be8b030aae02ec07683c707860ef41da8133120a0844906920f13be11f60788213820201ca108c6e90dc602d409b821104262ba2108c6e30dce1ba458583c7076a0ef41e180bb01da04cc48282fb0a2617541e480b9019a222c3728b0d06c215d40d985d10c92037c108817d0de61ce439186f5024e1f2401284cf157a0f342074213816a016400384c10dc61ba41e383b5077a0f0c05d80ed026624142ea83c90172033444580b506fa2c0c2a9847d157a009458a8b2900c212ac03b87bb04261bac593879907ad11f62e885cb07ba13821bec529016a016415ac47708490606179837d075504061e183b505c902d605d80ed0172) (q (ReplayFast.packedGroup 6 0x4c41de85cb031a1ba437286e30baa0f1c03b861f0c162e3c5d98b5f042205f40c080cd165a047c4254181801a10141f2417d8c16331c5c786e30ba2172c2708c8f098a25c40328a1e829f077c05b84690dd21b944f0819900ee187c3058b5f191e10bc6568553056904861e483c30ba204c40ef80b708d21b8c169817d01ae27840cc80770c16060447086e50dd2066430f8077077a172c1e4818d0dc606045c789f717662d7c8eb811f024208440038015029e21d40178a16833317542e58be508c9060637486e50c3e27dc8eb82a5067a066a0bec3c90786174409883bd0b9606340ef8647016a1b9c37185c30a060664109822d0c1205f44c0818112e908b637386e31456288c0c0c66b030105f62e885c30a06191c0ef83bd0b960f240c683c30262066410980b7026e1b9c371817d15f603d45f28bb284271b9437187a903022bf20bec51305e206d405a86e30db217442e5817d0aea0d8428580df0d6617742ed881910421bcc37c88070e7619ec0bf866b14462b744ff8ab900be019427089d507b222020ccc0b50dce1b9437186d911c222b44838909120210fc1af857505e6182428481990d65077e05b84690c8e1b9c37286e30db217442e585c307920f1c1e183bd03be094412585fd031a0c5400380cf01ae084c098822d115a241c484857506c21acc40c86f3100e16b403982f30a06240421f85090cf516b623480b7077a0f1c0ef824b062a001c06785ac842702dc23483bd078e077c1258315000e033c8eb8213077a0f1c12591d7175247645d1422d877a0f1c0ef824b23ae11a405b8315000e033c06b822d0b960f240c682510bfa191c05a86e70dca1b8c36c85d10b86192403980f50a062bf457d89750a1603742ee8a55182a27fa324c3bd078e092c2d6d1d7020108b65b48b7f0fda08b45ba417d8aea0d84359817d10421f8439d450b85f61f721bec5d50ba20a7620783f283bf02dc23485d50ba2172c2e183c9078602e48eb82370fda01cc4cd8315000e033c06b81df02621d84281807708ca0a740e7843f06fa133e202804486fb1b8c2ea83c9078e0334267837d1111133e37386e30cd603d4505888d00462c6a21fc6e70dc623ea1bec0b50dce1b8c57d85ff13fd0c560e9829c83bf033c06b875e830303d45df40b9877a172c1e4818d07860ed48f280d5067a059415281a305d902de23486470dce1b9437185cb07920f1c1e183bd076a062c05c831506fa0d2c1a491d70cbe197410082a7052a0a642608073000e10fc10f80b7041e095421383df0bfa06042678c2d0d46077c49f4181816a1b9c37286e30db2282c4988a0d13ca06cc2ba836104d2060435985b50f19133e05a86e70dc617742ef898114861bd40b981df16e910fe2ea85cb17ca10fc305807708fb0f7c232443f8b960ef41e4818b016a1b9c37186490a1633521bec0b50c460df4192c6e90dca1864192437d8c4630b405a86230dce0c542e583bd0792062c37183c707860ed49408b4516e605cc2854325986630b431b8c2e862b0c543118bc6862b02e41de83b50692475c18a8077016e49443058bde862b0ed41de80b90692475c5e284690dce1b94213865f0cba2f1c5ed82a7053213040f7800707be0a2c5e94133826625f44b0813f125104ce26789c702762ab205cc37d24c20c542e583bd0792062c23480b50dce1b9437185d50436197c32e9281056a02e48eb823708c2266c03b8607087e260c583813d156502e62e583bd0792062c2ea83c7016e117492083df064a299c02280cd017204cc4e586a2862b0df42e585c30abe11a42ae821b08d61064213821f077a0f240c58647016a1b9c37286e30db217542e883c70786197c32e89e1054e130425784b308ca0fcc00385fd046e08041fa840f006611f43758981130625a449888ad06aa11fc13985dd036a2f6c67183150b591bae37a86a30dd62f145e38bd303de071237ac3c707860ef41da8b5324ce2cfa375c3c707860ef41da817316de499c5c146a396b62f6c0b98b8c88fb1b9c37286e30db22acc5588961154a13c44f9850905f249ca235c47708410df62e583bd0792062c23486e70dca17542e183c708d61bd4930855d08fa1a8c32f865d0966001c00581d30dd603341be46f588d61b9437186990de91bee01780cc8deb0ef41e391d70496172c1e4818b0dd21b9437185c30aba1bac03b861f0336182c324893a8dd717542e58be513c21192351c3bd078e092c05a86e50dc62acc50a860917ca49c2235c5cb077a0f240c584690dc617442e183c7076a1cdc23591d704961a8c3758aad12c2285409d819b138e06b416f92830d4a001c1ef84e08dd70ef41e391d70496172c1e4818b08d21b8c2ea86eb12fa289c267819b05be0ad4003928307be1172375c3bd078e092c37286e307860ed409e898312761a346348b670442304a351c3bd078e092c37286e316762f345f78bc5044228b4513868d142911ae371847d155a172c1de83c903161a8c23485d10b860f0c1da846b17de0ad45eb852f17b21a9409881ad173623dc4e380f1141d11ae37186e515660d842ba8aad0c8e02d436c85c307920ed409d89c7035a1a943758cd30d5e14c4296881719821bf423b87b7153211fc23546eb8a6a14cc15a8c9e8d4b034c8df447d8dd611f418d831d18811a8e37286e3130625f44b0868d0dd6) (ReplayFast.packedGroup 6 0x2c533419f83a205f401286e50dc60f242e885cb077a13a4090818d05e1053e37186e5079217441e1814f026a24220a7c6e30dca17541e383c902420334447817d10e5018e03181218242012437286e3016a0f242e583bd029e00740618007111e08140db8275091a02fc4c187090312054c0fa8151104e04dc55989e3160e1cf41bc8591033d053e37286e3024201240a78983040a001a0a7c02507860ef437186e50ba205f42e584e915da1b9c587814f0c9a298416583c90242012493b414f8dc61b941e483c30ba204d4484802502fa172c2748aed02420ef45988b9701be047c4c18bb90f1e0622090c17d0012003c109406382fa009437286e3078e0ef4031814f0016092c0908a2d181a2d8c1108c60829f172c2ea817d029e117402a86e50dc6001c9378983040b05f401286e50dc617442e583c3077a13a4576820501c6037c530890914ce0b2a102c6e50dc600942e8817d0b9613a457686e7161e0f0c1de8b97170619342618a61152e2e220a7c6e50dc60f1c1de8ad124a20944516814f00ca49bc4c140638dca1b8c37483c90baa0f1c1de80cd111e0814031861704a1018e37186e515a228b4031814e840b17541e383c9019a05f42e583b508ba015423b8263015905f637286e30dce2c3c05a83c90b960ef41648ac10bb605f410291d5000e01440c586a3130508160be8205059200942e885cb01b2138c1f3417d801a004c0be4205816a1b9437186e7161e0b2456085db004a17442e58211040a004c1f3800711da02d437286e30dce2c3c56085db05e649ac61642f397b631dc37286e315660c6c671862318590bc657680df13050b2620286e50dc60f1c1e182c904062832102cc770dca1b8c1de83b500a2014c10242c982fa004c01286e50dc61b9c58780b5079217542e583c707860ef40f381db03b24a5c48485ff111e033403f91d507d22a5c0b54205868a2f6c62b8317156505f637286e30dce2c3c05a83c70786081450685dd02f908b643b83d48427009437286e3079217442e583c3077a0b4409a812109d229844848b9701c22bb2108c02519ba300c37286e307860ef41648c77055e29820bec02519ba300c37286e307860ef40be41df85f207e20e8c0250dca1b8c3738acf161d05f65c682d105662982090c0250dca1b8c3738b0f0ba2172c1e183bd05a213a4530864d15d904066748c0705662e3a036c7e10e2100d613a848d0179009637286e30dce2c3c05a83c90ba2172c1e183bd006a06240c6804b020204d4484806d1582176c5c68b2b004a047c4478baf00ea4a2a036c6e50dc60f242e88101077a172c01a818d0312012c2ea840f24b62784036800682030ef42e583c9006a06340c4804b0dca1b8c004800701ae01b60fa80cf01aa048201ac6e30dca077c53086e7161e02d41e485d50ba20f1c1e1806d006a04d420789091582176c5c6817d16560404014811f009228345d7820501a60744003403580da1b8c37281df14c2260c3738b0f016a17442e5801d04220bec28982130bb617745608a0d006a00ec080888f00ba09d42468a5901be2bb427091c307860ef400280d90112073c16342138dca1b8c3738b0f0422144c17d801d00da260c0d986470db20f242e183b5171a05f433f80df101e2bb43f08729024a03b408080090092001c06b84b3035a2f6c583813b13c5084600e806d0dca1b8c4c181b30c8e1b9c58780b50db20f242e883c3121204c41088039007a04044478a0d00ba09d424685dd05f203040be871109fe1f8457e880f128908461e483c30ba21b8c37289090262007403681df14c2260c32386e7161e02d436c85d50b962b0424485db0a1e05f40698211141a09cc17c867f1012203440587f30fde1d6431e81f90bfa1eb4516860b044e2b445ad845b009e482a108c6e30dca24245308031006e001c447821100921a8a108c6e50dc6012c02b8b5b182a017c516417d8dca1b8c2e885cb09c205f4576406d8dc61b940ef8a61130606cc32386e7161e02d436c83c90ba20f0c1e689e100da2b0424485db0a1e2e346618213003a08441ff839b074a0bcc17c82fb0f461eac3d38a93141a242441387e1101600dc098873d101e1c3444780ed0216041c33c80c115fa278c0b984ed0339084e05a86e50dc61b9c58785db19862e341e485d50ba2172c2e183c7078604d459589090052009408f8a0d111e2ebc1028a51019a07448ed91d50896033c652855b17b614c4583406d93c20f3437186e503be29844c181b30c8e1b9c58780b50db20f242e885cb0b860f0c20281351212040417d851300ba00441098ad123b612142b98a51141a17742ff8b8d1656330c33f888f023e201c404806d175e206c40580070f621f6c067843b0b762f6c208852d0ab62c1a109c6e70dca49fa108c4890bb6143c35441df8dce1b940e3c2a70cbd066e025926c82fb2e3464584c5198504864f186e50dc61b9c58785d10b860f0c1da850305d22bf4039866b01f62efa080c1df016e11a437486e50dc617542e583c9078e0ef40c68101019e048403b861f029e0bd406681a3000e1b8c17a800d005605f40ccc4ff022904860908198829f1ba437281c700ed048637386e507860ef4108800707be004c16386648203077c05b8469024201cc0a7819b03320404108c6e70dca035432e83df000d066e1e483c30ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c37283c90baa17442e583bd05f213c4284815d0c6e13b40c486170dda08ec163845d0cbe138c1f383ef0df2142c6408b9917d62d9418d817312b1142e37386e30d9619ac58245098dca01cc242868b15150be6012848505f20b645f58535197d0be65fe8c7285bf0ed41e182e7077a33f46198cf718fa32d416c81011992035c1a48be306361212080c0730dce1b942978a8b15121a2c333920081c3021406a920d01a203640808077056a0382080c5c30ba2140c3718c3b178e30cc61b8ba30dea30aa070c3bd0792172c06a818901b2034416f920d0dc6038408082f919c6337c2848bda85f3035490680d101b204041e183b505da0a7c2e185d10a060be42f88d0517861bcc66945098d9604ca278c6e90dca02d4580868b154d0be606a920d01a20364080807704361b9c37285d10b960be4323865d250213841e68729004a13c4365850b0a662faa17cc0d901aa2b2c376870a8203170c2e8850319fa33dc8e08bb7199213bc28440e181b2170c2e880d10a06483406a86e70dca1b8c14c865f0e1203846718cdf17b62ebc37a8cc281c3035490680d90dca1b9c14c865f0e1217442e584e3079203441e1813105be000c03b8101041e02c405483ed07ce0be438580e10c6e1c4467840e18dd21b9c57f8adf1206295c0708ace8e231b8c6478ceb19d22e3c26586cb15c51c2e39485d10b96138c37486e50e1618dc05a86cb0d122e646678cff098e2b9a17cc6e90dca17542e5861704760be493441018dca1b9c32f87090b86174428183c3076a0bb437483c703ba080438881010c6e02d45438a0115de19b48f041018dd21b9430c86e70cbe04043788a4a8e231c44394cbef19a614c466047118dd21b9430c870b0c6e02d4365868923c2281a385cbdf0a66331a378c6e90dca18643788bb28e1317442e584e30dce33dc8e08cd91726332467984c70cee2b8237ec6e70dca1ddc3ea87c30956130432e8c350bd2130c6178b09183d1bee10786188df31b943718509004a2a943448aa28deb1b2c29984ef15e91bce16e84ef150111f62ea85cb08f9142637286e30a122a8233ccab5079217541e386788dd72ad493746a99876338c2198c8305ae2f0a31dd1e509d10216042863b0dc61b9434b869900ee0f1c1e183bd076a3064311834102be058461f826318ae065c63282e701620b641f684328cf71ba43738af70cd22a0a31dc6e30dca021434b85290d3217d418983c3076a30cc67b862324b20d0466482e718fa0b6490084eb09de1b645db443f887e2e8c3b082db1839143e28786e70dc602d44e5863b0bbe2afa042c6a9010a01dc1e485d50ba2170c1e383b504c611dc21284210bfe02c40568553241e140c33d460b8c16337a36cc0cf0346046a354c3c7076a098c04286a380ee0f242ea85cb0b860f1c1da8477084a108405680b10aba06b490784ff0cf7001c1f980790df519e601580cc88671ba43738433151a29ac2ee8a6c8c93303c0058b32887f1d8416c82dd175110ce37486e713d627b42ed89e6810b10fc2198c6918ba01dc37486e50baa172c1e383bd18ca1b2c05a8c570c6e316c30b86190c920354003808508ba004c125464998ca0f1c1da83c3077a30644a88c3e886710fc2fd8cb5184e096c1e383b504c6330403b86e70dc632fc36580b51486329421985dd01aa065c4f2463b8dce1b8c4e58a0a8c1733645d78c770d9627d22ffc1a3016110ce1e383b504c601dc37386e30b96170c1e183bd068e0b9c2ff86cb016a290c21985dd0ab2279406b81968bff30cc63e82d9063228c22d6c01b177d15ce10f86188a1f0f0c1da82e702ba01ca285ccff199e278464c450995e61a2c57a418d80ee0f242e583c3077a0ed415282ed0346001c055816500ea0632276cc2f19d60b6463c44858dca01cc531868914c90096347868d004911a600781d8887f172c2e183c7077a0ed41a5855f08d210fc6348c5d04c61214632443f8b96170c2af83bd076a0d2c37285fb19822f5c18e8acd087e10ca242c6cb086511a62348c5d0be63132234c5fb196a096c613445b80220f92219c6e3004a28f43468a3680ef10cc02a805300ee17d465a443f94661a2451a443380a617ec03b43ff94261a2c51240779836172c1de83c9009201440c58bcd0dd21b9403b8c5b0c2e10fc2248c4d18ba170c1e383b50c46098c634834b0abe14d41ff80510dc602d421981330c56028c5694077809210fc000805500ed10ee1f683e480ef31741e383bd0bfa09445a485d50b963134230843107ca10ec1f680770dd21b9422d8ac2887710ec62b445b8c4e28643048ac4887f012462285d50b960f1c1e183bd076a2d2402a8c4d08ba10bc03b8c5d183231943658c6900a2188a21dc6e90dca185c62d8077078e0ed462e86370c66098c51c43ff8d9631921cdc371040909ce37082730bbe18f218ac5d30b8e0db40c642f988ba00341f342f58b361b5a179c3750d890bc600481868593125c2bc85d884271b8431d42118cb616043614205837606320fac28104a1074606c84be83430d8435840e382160c04071419f8b7a1704230417d8a2e167c24885d8829f16ec52681a082431b742b6864f0d65038e28d813080c7031c0fd8042804b0ef41e185cb0ba20f2437186e5004a05f40318053029e067c48484e902420744576818d1306038c53082d10596) (ReplayFast.packedGroup 6 0x1a0e40d87d08d03206c3d8467b904e1f3a33cc7e90ff519b63f487308c931fa438d464390061c0a320c8150fc918fe40987f88b771f8c2dd463b8fb616ea311c7d90b7512263eb85ba87571e4c1d5439b8f220eaa0cec1b1033902fe0db80be832f17c40cb4273891209ca178c1bb05e10206040839a85eb1b8c17a42118dca0842305c6e724590bce37282f286b7004c1f3412186b60482031c00b00c500d60db80348bff1b8494645d5801e48422e8c6e5243d172e1829226819b06fc0664189837606220c3c1bb030d06160dd8184831706ec0c541ad837206b22e1c6e90c8516b637486408ab31ba431f45358dc246da09ac1bd026904c60de81308a1f1b94363450b8dc61b5a284c6e70d0913c6373868289db1b9c34044cf8dc61b52242c6e30da511f637286c4887f1b9436144338dca1b02080c04d0201038e0de80e287bf15f492643dd80b610921e4c80b0ead0f1e350869c87870eac2dd92390f290ef63c583aa876b0eac3cb879486fb006c7914325834602aa17cc6730d921a7a16fc049018602320e3c01b1e49071606781a324c5065e2fa85e92209063602885fe82bb209c3b441018476086a070c053016102e6004878e816f112c21040b58cee19c2042c553084901de19e82a480e747a41484025810a1b9437180250d321a5c19f83430c4630cc03980770aa217cc61340778a52172c2e1855b0dfa30aa039cc1d06261b9c3728291054e197c61a82b116e9009604280770b96170c1e183b5004a02d41738197000e01cc05c84bb097e03841f980b708ee1b642af40b7876a0f0c17380b681c317442e583ed07ba0df4005863a81730ed41e182e707de13fc05bc43f0d5210cc305407380ee001c0cb83b507860b9c2e585c3016e11dc21284210aba01cc05c8c370b5a068c08040b9876a0f0c17386e901721b2c61d8ce319060b642198a7b07de199c53a8a828173109c1da83c305ce01dc37486e50baa172c6198c7d19b20b6421983f524b60f6c23286190dda087c05c8484816f01dc0038197076a0f0c17380b701c233dc61b84ed0db2068c1f88101815619e408940e1816e01cc2e585c30ab20ed41e182e701c230ec67e8ce319060b64276843307de1b62070c6cb01c101ce1da83c305ce143c03983ef0db210fa070cc3318fa332465a82d9020102de2e585c30ab21b9c1de83b5069202dc6828cdf19022fac28584f106362aa42ee89f0816f0ef41da83490b96170c2ac83c305ce02dc61d8ce317de334c6608c830a620b6417c40b7876a0f0c173850b0a12057407082de816b009404280770dd21b9c37285d50ba2172c2e183c707860ef41da84cf0cda06342af80b7016a30ec671819708ee1a8c0038421038e0bb427f84bb07e613041ef83f524b6103c64d847d001618640e28c12838f01dc0038ce30dd21b941e485d50b96170c1da82a5041e186433d81ad178602ac16e807908660f6c23240b7899e172c2e18085004a06342af85350cda01dc37486e70dca17542e883c3076a337c61b819708ee1a8c0038421016e0bb427f84bb07e613041ef83f524b6103c64c847d003a186432481c589d2087c0f781c7038902de03b800719be1ba437283c90b860ed4152820f0c324784675867b0c6e06b45df89eb131202ac0788679119d02d629a84cf0b96170c0428025031a157c33686cb031a01dc2e885cb07860ed423b86a3000e108405a82ed09fe12ec1f983df24b602dc27440b5816a1ba437282a500e6083c30c83250cf60b743788637175d14d60428025099e19b403b85cb0b860f0c1da8c3319b2001c0c6855f08ee1a8c2108257084e14d416982ed09fe12ec1f983df07ea32441be83d300161e6c604881503de474229ac077000e021437486e5054a083c30c867b0a6a0fbc92d847d097519ee03b83c90ba20f0c27f8117241604d20c6c077000e0f0c1da833d043a0a940c682ed07e2029c08a86eb02c919b62e585c30aba156419e8477031914d61e183b505da01dc6198cf719b22edc0cb82dd0865133e03b82b5099e14d42f98cc08a6b17c4267450b8a164a3c5ec450b8a6614bc5eb44cf99fa17dc65a42f98dd21b9c5448a870bba27a216fc6e70dc602d458285dd1409038637486e70cda19a45788aff14060fbc2ef8aba804b021403b86e70dca0f242e883c3077a0ed400180e105ce009490782df08ee108405584270a16035c06984b509660d2421f813107e6197410d807307ea0b2c10f807f24d2275426781db090a29ec56782f90cce29d433d42f99902326467f82f9181d142e03b82df0842109c1da83c305ce000c37386e5079217542e885cb0b8615740b080cf0262086c21f8503043e01fc93483f313aa133c1fa84e108ca1974376848514f617c46718d050cee340a242cc7d172632446798c0905f3132c158926685bf172c2e1855f01ae1562012c077056a0ed41e182e7077a0b7c06b80d3069210fc012850b1875009624280250a110b7e16f83b507860b9c17c80cf087e01cc2768c3b0d9630da276c3b507860b9c21f84ed0a17006c5e144ed80e61b2c2d642f985be1b8c1de83b506920be461d8c1d178e30dc615831b0d9614cc55642f9877a0ed41a482df07860b9c37486e705f2338c6828bef19a63304641853105b201cc5448a870c4e176c53b83ed14d10be603b821b076a0f0c17380030dd2)) (q (ReplayFast.packedGroup 6 0x802558c4ef24012abe0df81b901552ab60df81b9154b11dc0554199837206f406981989547087c0e64aa1852a0b1a547c4cb0bcd0086363877d01d200841ea45e787f619dc1ea8a8f0bcd2a66007824703b925862bb859712c12a5e29984ac8eff01440d181c5019e0594129c57d0409093e12783b904a518ee17e81da88570bec28981250efe02fa214c429085618ea54ac2ff04f2080a549c5330955116e225845a848b091411f834c847b08f4121834c8f2f0e4c3cb4a9186de0842547c77d0fcd11ae02a846a951b28f42e184a100852a2e36b87a09513013411a821a950f10cc28785bd0af6142c34f4a838af611f224ac49501992a0623e866293bf08d44ef4a7b8926156253bc2370c35277e10c821b13be290234ac59b0d2a133a53ac397071a2402536c5230a3e0d6a535c38f070e2402534c39714592976009805b149a07740ec821b06c62972533c05b08c6299600983e90846203c28e85990aee12441a74a298b2e28a252ac2370c392906007823508d2290452a81dc94c3095c10c4a57843608640ec81dd149a0d8c52b4a5586c6295252fc3430d392976481821914af0e2452ac2790699294e2c3820494a3160c1024a4d83ba0c140ec4a4b801607f40ec4a458956260e4c187609487002c0fe81da948308d40078469060a077251ec49d0b8528e61b78a06946f15fc1a74a35846628c6029821a88c7016c210445f88c6172422f45d584661754007836d03b928b62d2850a9457154425f4a298a2e0b22513c45d0c35289611c832f865e086a511c36702ae062250fc44708060d3a50cc2ff1429285e10e8219142b09fc1b2834c941f12ac36b87c4941b0e1c10e48cb85ba232a505c585087d2826249827d0b85281e30e8a058c32280e24c85c28b3f14542cf834e9403154421149ff871616740af81ac853f0b0414f49f7819a09ec8f849f580aa108a3efc5190a11099e28a8266863b0c34278417f8aea16d490b87df0d6205fc18e822a93e7041c09849ef8b420e4c26749ed889210824f5c01f00d127a61b9861508f9279e28b8525022d2796293813093c7002410249e188b2116a4efc04d04320e2410d47d38af215fc25e4025804a1f4a3c3c0250f0d0cee012833a85930094164417d804a05f2379c0252479176601286f287970094925434f804a17621a6c02507950b3e1a683ad069d0b3616783b7059927561b682cb01aa06224e5c009025618e22acc5c30ab209f44e3c231043124fe49f89da92bf04ec4af499b8efa1ff24c4c6550956260e31687fc93031cd4255426f84de0f524bfc529056925f6261870292d3258c4e48139152925964868997027a26324b0c4af0ab525461a1821a901b1fc4406494580260762192c051064924fe555813912f524ee026808c85bf002416f49318a6212aa484c775051d241e02a80b0920b1a244e3490380b6086a480c05b043902de02780b691f70cf40e24469846a11a247bc2570f9d23b6004819a91c30acc0e548cf8442494a446c02f0155222e23b884a9113087c0e448818e9a072243bc23b009a086243ac5b50c4521ce028816500ea02a2438c0570686087242ac33d0439212e02784510841209e18185089037171c2df85210a36491a40cc58306ce062a40ac5770abd204e02d821d014e1082407c01307c9202e00c8809803634d2403c55501ae12f2401c6770bc51fee05880ab0ff309ec06647f38032365a3f6c0191a8d1fa66b180171e611f962da923e8fc7130429484bc8fc300646ce47dd81a63d723edc01b21111f662aa80d7097d1f5e16d82928fab06b405847d386d609dc1e546518d4219423e8c65b0d391f3e16c81e48f9b0b6414746518cee19423e4c431085a38223e3c4c31d291f0e15e87588f73148409847b7850619123d9d2370cfd1ec600c8d8a8f5b48cc36847aba22a03447b447a9860a080a3d3c4eb07e51e9616082a08f470b0c0ed479f801e470a3ccc0d90549024e3be83d6811f024c000808e8f2f168428547958d3a1a641c982f48f271a7c34b83690a1d0bbe06c82a285d70bbc1d782ea8f230c5c65c478d862632e23c5c0191ab51e2626c83e88f0b1e1425e47878a7e15242ec478580060fa23c0c6c500d51dee26384a88ef31304255476b8032354a3b4c6d50f411d9e2608765801a10141f347078e0e2012373c6e70f091d8633b86528ebf068c054475986560a8a19dc33106751d5e158828e86770cec1e547438b121d061ba82048e7f201c2da86ae87a3473c1e8473d8ca61cee31f876e8e7310b426283d68e6f494c25487358c5a1d32399c2ad0e391cc626382b114211ca626287028e3f0abc38ed1eb051d1c6e160870a8e230a9c10f81dc8e170d04384c0d505451c1e31684a88e0b004c0ee47038c4a12a237ec00f0f1d1be629884ac810b016404241a18dba068237ac6df14a51bce18292248de30bfc172467f8dbe19fa0bfc1b302fd1b3e36d86ce8da31b6c36840c1836e030205ec1b7017918f6370863c824f06d40934123836a048a092c1b502491abe36e86ae8d671b7435946ab8dba1aaa358c6dd0d611bb63cb87868dd71f843e946e98fc21ee2373c7e10e811b963c487788dc71e2439a46d78f121c7a36ac7890e0d1b4e3ea87328d8f1f5438e46c58faa1c12361c7f30f651b063f9876a8d531fcc3b246a390161f32342c80b0f91) (ReplayFast.packedGroup 6 0x9d41ff86a6817b0c7c01a86db06b20c7c01a86db06c202f206ec69f087d02f60d7803506a648fc0ba83b510460e6c37b81bf03720c7c09c886b004617f42e281bb0766048c05e85ab00be01844b289690c2a195c358868701b905d60df81b9063e00d409c886b06a6008c2fe81bb090e12344b486a70c1e184c32b896500be05fa091c39b07861bdc0bd80bc806b06f447a8b310c96144c36f8b2902ea06fc43d81b9137e0c7c0d783ff154e09d4246803503220e041bf842b1466048c26f436185f605e21acc51302f32cc43254175863e008c1cf83a106ba05e41ac817506c2284c5278aab0c222a9c38981bf10f612340de88f50ba629642868513153613c43254713837e21ec0de801f11e91ace359848710e9164e13a848d0b251c360dd81bf10a6256418f802304da09d449b86110d4d1bb63078b168d4f06e40dd89770272275a325c31f0c962aa232bc31f037206ec49f4217846e085a325c1b903762c6a26fc31f037206ec53189b30276251a18fc31f09bd172e376882289bf06e40dd816917da17c45f043ff8bae0f142e143c78d9619ca1d5c04f08a2108a108c0d905de084425e437986f21a34344887e86f321f4347888e863f165434f4193884e108a011c023037206ec0b48193179617bc5ee41df8b8a0ecc2674195854e198a0c9c1b9037605a40118bdd032617b45ea419380b62ab206ec4cf01ba1a3434589dc81bb24144df40238b8a0ecc28581bb0046064c09f81b9027a2c7c49183ff0d3e03720c9c1bf0372175c1e2819310be077c2eb83c50c8a008c5938b3112ba144c0d781b90376064c48a856b032a1654099858f0b760bec0df885f165a007c0ffc72b011620420cac1b90326175c1e286e10329077e24681958c8a27020c9c3bb0b9a16541e381bb004604ec58f895b0b2a0ffc34d80dd99de33ec31b8ce0804703742eb83c500462caa093c73f0cfd008e0de80dd11ea2cc4554851305f6049c0dd8959037e21ec0dc89bf078206bc1e28275091a064c01a835906ba05d40bc8a4f1426296400e8023247627c20c9c1bd11ea06fc43d81b9137e06441c0837f085628cc5318123803a008c54a89f0806b048c246827507860eac0bd806d0069048e13a819503260eac0368a7f0245049e06e85d7078a1b8459540dd83721b6c1bc813901ba144c18f40dd83720de409c81bf10d61b6c1e083bb03fe261c011827105ee2c7c4eb848d166227642ee812714b2030406e870d136248dc1e4867f03be191c26f412785ee09c401181b903760eec1e2805d00be05cc4b2812704aa1c9c0e08a6f03bd07fe0dc837902721b6c0ff82fb063f2cc44ec41ff837206ec0ff831d86f609362ca813283ff0de409c81bf037221ac2eb83c503fe09d432289d683ff0de409c87ad03720d4c1ff85d3035e0ed441185cb136207fc4ec831d0c8e195c3db86af13b507fe1bc81390372172c4d886db037e21ac0d787ad06a607fc3898b1f13ae0ef490d83b510460eec2e6824d0a1e196c18f89ce8b9706bc1bc81390f5a0d4c0ff87130db603743538126863f037c00f8126849b0de41a9813907fe06e40dd83bb078a1edc4ed81a10d5e192c3048647136225942e581cf05120934103831e9023049c0b980c08f5b06e43708b1f13ad1a9e1bc81b902721b6c0df801f10d50de61bc85958b8a0ecc285437983760de44bd85cd07760f1e34f847c86f306e40dd892106f21b6c1aa8b3112f20bec28983c70dba06ec0df8853037224841ff85c5035e175c1e283b319de133c09985950d4e19144bb82750c6e1eb2353c1b9037624842ca86dd037e214c0d78b1f12ee09d424683b507862044353867e9663174c1e0850887ff17141d98687099e0ffa596c1bf0372217c13a89c092bb06e40dd89c3027625724afc1b90376257a593c1b9037606f444d813b116d048e01a817302452c6e4bc813913b11ede09c857513b51b6e0dc81bb037a230409c88a487ff17341dd868708fa06fc0dc81bb0bae04cc58d8b1710f61b6c136827507fe1edc55346db837625642e683bb0d0e11f4555857506c206e44df8595070a1b6c2eb83c516522c9c595c645154d2c9e0d781bd11ea06fc43d85d3078212341e18513164d2ca60de88f50ba60f0417d8b278a122aa258fc5d7078a191258dc1b903761a3c345893e962f06e40dd868912bf257c4e24b158896004405b84230de60f92589c2fd05d92c3e13b8254961b2c3473f84c520892c3626184c71ce52c2e06a832905452c2619382a3000a086a583c22103912c160d981b70362213401c8916960706cc0db80668e8316043a04b01829a2bfe2be818a95fb04442d181ac8cb3021c52944f1861219642784afb8502033257cc4db09ba0d3a57bc44908452bd6211848f08492bce35a869c95e300341f14aef8926170a576c13d05212bae001800124b927ae4f580e695d3130c3b04ae78582198a572c00b23f12b8e130825f06992b8606a82a305fa0a9214ec5bf0b820a7256fc2ad15af0734148821f0626086a50cc38703ba28640ed4ad3843a1a7c130850a95a3100c1f3459f891e1f4c25f859f09792b3e26284aa959b08848f981cd159719243a54ac593da16642114ac38d6a2b0634e8699072e0bd255fc0d524bd2af61898a3e9577098c0544ab9878206e41d981bd05ce044a55ac2c103b52ace02380410016))) (q (q (ReplayFast.packedGroup 6 0x143764093884e024a376c0c3239a02ac370c395035904be09781310a4a010a36fc51509c10236044808d0b0e062236dc59910291b3e0278445069e11bc21046c9884a10842cb85790ab91ace23a844484df0fec0f9826e8d4f06ec0df80888d2b03641664669a3fe12a2333c38f00490f7e1ef8090889f0e1c1a64445888a113a32cc3670311195e3498369087d192e0f985e68c770c5c14840f5851e03d407444e98b7a16fc27440fb8b92173c27440f3949226a407988e881e303ec4d780f111d518e6180813081f703ec07a88b48c5712ec25f857709d1184e0e585ff92121d2a124c24904820d322edc21f0626240a2ecc745239e18fc0e583d50bc2194a2e9c73b0ca916d62988317147d16c63728ade8b570364150459f86260bba2cac33f0201164e3a681ca8b2315dc2bf84228b1f0b6490044a78c4a129a2bac33f05dd15c610f8a608ad7154450085658b3e1092105c20b0391139e19e870889cb139c2e384e48ac70d0c34f45618cf21d2a286c31304ae0872278c31b0a664802227c44f069d137e18d8533147d12365148424890f108421284270a521bfa0c9c5290325037617f80dc8903014c56941918afe0642215c04f16290ffe1c48a408787100450f426994ca10820bac48f02e9022e134808a87770bfc31d43a588922b121d0cafb13ed0e7e0048638873701545524385860227ca133c59704cd0e0602b8854834315d40d0437f871e1bc21bdc39115f90d861b8865886b3147c278435780aa2ab21a9c05712a10c7e06c84ba863b0c3c4f242f3871a1a52174c58513d102062c1808084eb16241794271846e075c0ee80010006002c10c8a95054109b61fd83d4849b0764000821a8423001c02080cf03ff0c2c09841df80b6108a0c8c4e10b9e11920bfc3730b0211f20bdc449030105e616281d682eb12441f2413f89b212ec099c00307cd048e1d883bf05c903be1938ae281bb0e3c13c826305da0b9c1a6805301a20c9c15185d9043502fe06882a0817b158c2de8560811f003c12381d8811718ac109406d877e0ee4550403588820f94248842080470c7c0dd81b9049a023c18f803500da04f40dc81bd037604fc44882fb0a2606fc42686df004617f40d7868f0b1e0dec04589270ad20d54358882110461ed41da8487091a09b448c89230c262592045c06d06f600d42c7868f011e0c7c09e81b9037a06ec09f889105f606fc42686df004617f40d7808b0ace246430786151246259413a83510b260ed42ed882b122e1b4436786270cce246c1f5891e8117008c18f803500da04f409f80bd06f6163c34786c9011e06e40de81bb11220bec28981bf109a1b7c1e081af07760ecc24485bb104a1cac36786690cce244c48f80bf003e0494076808a817f06e40de81bb112206fc42685d30b8a140c076801f024902f60dd81bf03722134243848d1232183c491408b85d21a7c108406d806a0c7c045813b037206ec011806d15e6077c099858f0ad6023c59382fb0a261b7c2eb83c5017a170c0dc81bf10be06bc4e08b2d091a048a05ec1b9037e007c42f408b863e00d459381bf0376213c00f81b903760c7c011806d15e6077c0998035122a16440df884f0c8e023c59382fb0a261b7c2fe81af011602f44ad80bf074209b449986130c222554359895e817f06ec0d781bf109e06e448a8591017a256c1c28179090e03743768954817b09d42468178811706e40dd8915063e008c0368af303be04cc1c28035037e213c593808f0dbe06bc2b485670aca05ec4af895512ae256c30a865b04ea24cc4a0835701de05d2036c035063e02f409d8b27017e008c18f8035011602f409d81bb0ace25542b2895707fe256c04785fd00d902fe0dd81bf003e213a036c1bf0376213c24682750ba6173405f806d0fea17fc2ed84e907b2254a045c1bf037600d418f80bd0276213c1ff895b091a09d42c8808f164e144c36f81af0b76022c00f80be82f706ec2b4856712be183c4aa41798b76022c05f40dd837e06ec42785fd035e16c424389550c26183c49c895f076a208c35840bd8bae0f1405e8035037206ec48a856b037e217c047831f164e0bec36f80230bfa06bc2ca813302f20374243848d090226e44e089bb0c26183c504896512be267c1ae86b107061f9206ec31f006a06e40dd813302f2163c48a856b011e2c9c28986df004617f40d783bb0b9a1ed441081a101ba257a0bcc3bb0b9a1a1c21f8b16824707fc2dd40bd8b862cb2047c035063e023c09d81b9027a2cc44e1408f806a0c7c59881b90376257409f8924806b174c1e080350a12192a01ac035017a06ec0bc83a5037224840de88a507820ecc289808f02460492047c035017a1c3432b81bb037e214c136893700460c7c4ac82750d4e184c4b18571074217f439185b5011e1ac20bcc1bb037e214c138892f07820f1400e820282eb144c17d8724817b06ec01a81bd114a06fc429801f02f206ec0df803510a602f40dc8921037a22941e083b30856048e07680f105da2532047c6870b8a0ecc0dc81bb063e195c01a808f12b102f60dd803512b206fc429831f078a123424086a715de259a047c68b099e04ca01ac31f006a048c04780bd037206ec18e408f837e06e418f8035027221ac01181bb0dc21b7435389db0c1e18444e4808f00c22c42091c1bf03720c7c01a813910d6) (ReplayFast.packedGroup 6 0x11dc1ee4b759fde42940678b7493bb17bc2f5800513ba442c7e78bd70aae13bc21184270e51301e8619007019e006c7cb4c038bd239f243fc5e910fd2ff62f48ef497ef035472c4bf3979a3ae25d3c4ad07ea1e9a43fc87f174d2fbe7d880cf1e511c9e294872697db30c44ef8dfc97d7130c3834be5802e3ce25f1cf43019e3f2a5f0cf77019e3fba5efcf73019e3faa388c0030e2119a627786690fad2f767dc80d521052f6e7ce80d520192f6679580cf1f652f5e7e780cf1e952f5672a80d11d792f4e43f8e4e97a300144d780cf17c2277c6f549af976a277c6f24711935e1c440354bcd81aa399a246c35708ee12342354b5b9e02035479f4a6194c203445ad4bcb9d6203447234bc7a23e03547f74bc5803235e25e1c5ef0bda438a0bfc66102fe197a35bc6610cbe1adc2704bbf802e35aa5dcc0191a652ede00b801b1ac92ece00d90b0975f1a5c5d4c38d0a152e9e7278ba380363a4a5cfc58508c92e6e16281dc9713033c7fe4969803625a25c1cb83171217bc2f4905d216243d42fe83cd172e006c7c14b998a060fca5cbc00508ee0d5c23583dd13be15e4232849709360fcc087839a97270c243ef4b8d80363dc25c4cb830bd217b48b74b838bd22e0c06985fd000a0f342f585ef171a3c945da8f9917123d2a5c6cb8d171f006c83c4b8d8bfa00141e6801b218a40646188b89940215444ef842515ea0fc42328591096d2e0e2f480d316f12dfe00d8fbe96f317b44ed8b7580363dda25ac00508ee11ac2128427096a2dce1e983f507e52dbe78982d71f852dae794801b20392da6213846a96cf0dc40c24b65886e25225b1c76f0c7e1d82482c90501a2035471d4b618ffa1d825acce3d01a239c243ac87501a22d625afc0d51e1d2d6e78380d514c12d6677e80d510e92d563ee80d91f0528267aa80d91ee11c9e21381de8a232824793417782ee033c0698ffa82ef3c3c06b8f828043132c15882910eee1dbc363877d004218fc8f980e901d60f541eb865302ee144424182fb024a10f4361872696a73d2c06990f496a33dcc069916a96933d0c06990e2968b034c7274b3f86c60b2a59dc70d23392ce62f491a0966b0d9c0c24b338bea45fa598c2b309961c8e2178722965b17d48b74b2b899647ca594c4cb1d412c9e2f99106963f17b44ee4b1b869e1e1c26b84b6962f07cc49949db8bda276a58ac47b08e60d3a264c3f909920f52569c5570755176626182af0bb21dbc3dd8ad296230c4c8068ded062e04048054afd885e0f5a569c4a901fa0a3a108c21100852b162f985fb22052ab600d8e909557155c21146cf8036428a2b1ca690aae158a113c22700d710dc0b9806b07ad1ace359854d0a861b3a554c5ef0bd23a9a553c319052503d639483d70f421b5c37280f48e0f13bc16d870701692016316880493bb17bc4ee46b3884a1acc2114aa580363e72550c0050efa18b40c9c3d7032612aa54dc01b20212a562f490789517006c8504a7f8036406a537c67107a6087c2f081c894cb131c2554a639eaa034c88c4a619eaa033c7e94a59871606b2493ca5901a2249a52ccf53019e3f42527cf6101a244324b4c96901ae034c06c8f0294933cfc0678fc694833d640678fd694673ac406a8e609453446406a8fe8943f287c06b80d31df9287e7d380cf1e3d284e19c821c9413033c7d749f79e3a033c7d249f39c82034c75049f19c7e034c74649e99dae034c72549e59c82033c72d49dd8bd243a24edc5e92149276682580d31e39275e4eb80d701a63c2a4ebcff7019e3dfa4e7c9cf01ae034c78349cf9fd2033c7b840e5836606d407249c99d92034c72349c39c7a034c73b49c19db2034c72649bfa1e6034c7a4497792ee035c0698f0c9377006c85349b38b960c8a4d8ce61019e391a498c4c3126126be21b87238e4647ca4d4c5e91d9d267e3e5848892f7006c745494389ca0b340b984cb0562250a3b4c4cb0bb101ae3b4806a92f3449c0688f8092ef3e040678ff892d325a406780d11fa925a678480d51ead259e2d381ac92cb190c03549638d8e47ca4afc1ef160d25762c3818692271314261891292b705440c349579d6a03447254955a3e60a444a9c66f0edd25460c2894d86ce251e1b8821a928313144a04821898a130c77646eb8dd62082447c72b10451fde4478e4a8eb71d6c3fb494189863aa2384c0050e12109249fc20303a924e64448218926f155c2124933855a072a497c4d3096d16c659285b0924f035478249218bd217ac8b2491f923e436c2fa9158923f17a42f790dc922f44542f49112922b14a451f49139ca2034475d490981860222482ce43019e397247ac0cf1cd102ce059804090eb21d47d048eb9f52033c79048e99cca033c726488f819e398a43fc0cf1ccd21e67ec80cf1eb917961e9879b0c82179443c487d90f644d42fa90d090f717a42f790d290eb033c78c48559e4a033c7d6484f909e17a42f89068909f419c2f5906e905707bc47048258bd23a423eec7dd225120461fd81f310f103de07b92008feb1314156828a8f6f2b2c07447b5800a10640ad80aa8e6b1cd447047ad964a23822f2c6010bc907fe061800303fd1cfe10f839e8e4b132c8cc439f867e086a0ffc39f03fe010a391ca8b07ad1c2600287088e2717a42fa90f28e1b17ac2f891968e13030c376859d01551bc613d834c8ddb)) (q (ReplayFast.packedGroup 6 0x10942bc868108861cac2fa85f11d5a153400c834f1a36289e27c870e93cb3a942fa8eea900b0a24340813701b51cae2948ea71dea0c5c3ee82d9003215349008d27069e13ac387c40907e51a064f285f517a516ee35a8662887b3a142fa8e92855307040e382a9087a006c5de44c9a1da17d48c344899666439a21ec2a9038e17ec2f9801b17750aa60e081c7000a20145de843d0bae3b348c08ca7195632a45139175098a277c71181730032369424487770d8e1df431691f301ce0f541eb84c9159e0aa409283f70ace14b43874489800600143e68cb9054e0c4c0ee8a43043a08cc571443d838e2f5c2628be721ca2f8c87690e7188e312c5c18c130f8a1e84567826d07aa0f5c26485290a5614b41fb86230b761a04395843d02e612243bb86c723e6039c154812489130b6465c87570911304e87682d90dca00643e687571aee0a9c8758a430d6a198c32f8be98a3e14225f3c4c5038e17e42fa866b22fe461c8c480cf1fde1e4418b877700421df4316918507aa2b3c25486b507ea14a4275869715e60fcc1c68a2c97af3b3c2fa8e9e977b429485185f516f241ca402c1c7000a17ec2f98805098a2eec5de85d71f1e339406789df200638d4298842f0c4b18945674bbd898a17cc2fd9109158a2f5c2988acf0f761f148e786e507ae1f3421782a7153238125ddd0bb0bae41e2402c5f30bf63a9c2eb8804944f3dd40678fec900b071c77547cb85621c8a297c52f078e201425645d7800a21ec51385d70ab11a8e18d8a9323fe32e2244d0eb06262bca214c4f30f961a8c21480cf17d22f9c244442997762ef42144c0f9f72033c7994a27879a000c002887b046e17342eb86a7144d303683f85f120f1300e85f85f121752ff62f88d8492a7254c1474bf792a603a25f6cbd117bb43ec2f890f497a317e42fa91a0978f17e42fd91729787006c85b4b898bf217d48d84b83a1de17c48744b7f96fe17dc2f991b096ff460c2f8917e96f3308c43d901096a717cc2f88ff489bf0ab426284de94af00646d2487b8006001411b8a568a8b11342a281de8fcf3a642fb8e8a8fbb17d42fc8ef68fb710bc6f147b79caa17c472747398e7217dc39fc5f11eed1ce67be87298be63e62335c5f50bf63dda302c51f09c106560ca81ca8bcb13e41f945e38f6e072a25acf7b01a2448a0e3c5e9038e036425184b50fb61f720e3c5e916a612d439c85e5038e178c068873f1766179400d86008ae315c40e44601a18613bc5b487288bc700148449129227644bc26281ef15421d343aa87e710f6072410f86010c0a08642f1872904ae19ac0f2473f826e001406d8f8b16aa3ce40f784c50bd62a847cc874d0bde072439f8f4a96a717a45a9801b096a17b460d4b538bda4292514c01b1e8927765d98b54896b17940e382ad13ba034c51488f70f4212d42f48b7895af17a48c44a2993ba128c2f785e9171e2d4a4eec1c70bca0ab44ee88f70f8a1e842f48a290e4e42c48cf918f05b207bc2ff4727898a12ac39383d6945317a42f689db22de461c26282d907ae181439949dd8bca1ce409b828901b603b42f780050bda17a46098b5291ef001459286e515ad1ce639c80d701a628a42f48b7e8e731ce447b89dc96df0b6c5b74a298bd23c3a2edcb250dca07342ed829093bb17a40bb49cf97123e1a39cc739082217940e38005098a2a843a687770bd2273c56f887917a213bc394860503921f6c06a8fbf03de3ffa4e7c5e90bde17944ee91088e7317940e38739139e2e0c2f68a28970703b414480db16ea1ccc10f85eb0bda2f0c1a9917296eb0b5c16d90b48bff17fc49949cf8e72273c2f685e9178d292600d8bdc939f179426281c7055a03d42168b748e731ce42f689ce8e73292458f85e517061e8439c8b758bd22dd25c1c1c70bca00142d84b5b9e72033c7df4a498bda298243fca4901a22d6a2f2c87f0bca17a44144b459d3603447204905803624124d7cbf71d0d179643f85e49353006c74248f78bd22eca2f2c5e50bd223d65a28eda8e233b740698e528bcb17a40e38bfd0bde17b438889a905b200147538ee303de11ac23b842707ba179429483f507e613ac90084ad06261ef410e91bd11ed21fe00d87118bd23a4a240c8f51ca110de0678e6a838f10dc24087110bd240ec06881c68e2310dc43f44818e222e0c26285ed086e17f45f685ef10fe17a44279051205611dc23583dd084e15341eb87a10f3a1b943e08cb9159e0c4c294848090ff17a480c4711980610de2f48b83181e131421b8711181a21fc00d80050bde307406889af1e95307663d90d313be384260dd11f183303447bb487f800a17bc43f4c0f8bd2303a60ace8701a238fa607cc0d1d26006c414ce4f01a23ae2360c8290d8209725d3cba707a530362f48437026e2e0c2518289181a036c2f684c50e2217f400283cd0bde304c5cb8cb1181d304e26290e912ff25fc5b483d692ff1e743e0897f159d303e4ef8e24981b17a41448437026e2e0c2518c0d01da036a606c5fd0bde17b47538ecf1c9e301e1e68b96886f10dc2f48855003640625f6c5e920d92f4680380d5227510de2f4843696bf3fcc00d80cf1ef521fe5f6907890f321e40688b5e886f301c5c1887f000a17b44ee8bd109de1ca421b801b17d92f465c1887f098a17b46038b7513ba2f4421b83d70f3a1f045678c098a52) (q (ReplayFast.packedGroup 6 0x3a40028bed01ea2d2429587770efa11ac23b84270886113421283d30a9a0fd42f2834e8a570f340028757051e43dc279c2a709031ad4302443d8cbe290c5f4417782e203a403281c7000a17ec2fa916f02ee465c8cf83170f221ddc369846b08ee11442128e2d0a521bba1e3c4cb0ec10aa65b1875682e3019483a806502e103a6074801b0552019407483c71766071c85785f30be2427c85b8b75000a005c6b3847708d6137c1ee84432166156438f821f04361a4c30c4429847604041d584510d2618721e3c1c700ca03a4154801b02750aa607480650036065683a81718bea42c209dcc29215e21ec80940f58be617ec87a40e980ca1c4407489c311ea27c44f485f503de10dc4f940e980ca071c4e088f50bea27cc048cc1d0bad019607a801b01d2065426280f50006001409d82ad05520b643e687330eee087c363877d0c5a2a8421b80eb07ae2b3c0f7817100ca109c20a80911c410aa615684c5055223dc3e287a1159e12a439383d707aa14ac29685310a0e120c2798cbb197a267a154c2ad098a23dc3e287a1159e12a439383d707aa141c2c58567090610a4105cf7b019e3fca09dc19501ea0aa410582d9078e10f4144813701b613141e6864705621d5c27282cd0eee291c363862d021a03ac567813b135910f607a80e9032a131435182a9038e001421e897f038e0014829904f20ae30b435a831319721ddc3be862d07ae0f54254842707ea13ac30b8a7b07e510f626286a30a6217cc567906720d641bc3e28c2d0dca1e321e3c0f50552065410582d911d60f1c28882b10eae1cec57443c7855221540e38b99032a03a426280050be627dc31285f108ea24545ec420b800a41b42f9897f20a903a60ca80f50552006c2628003000a0f1c156820b05b21f3439987770ede087c363877d0e8a03ac07483d707aa24cc0b88065023a109c1fa81e703da07bc04880451a1d082e21e81ef0416440221ec4c50fea24cc3a6862d15422b3c20a84c8878f0014105902b0be625fc812420b977617ec5f3419581ea0f1c105843d003610dc0f781ed038e065424085f10be6348c7708ecb08ee11ac1ab83dd084e110c22685291dd2153426f834f1dca102426183f309d6129a26fc46b089a110c23b83dd06ae30b435a854d0df6289c1a74437800a10dc65c83130436087410f82570392481c3e74481800a3b8c59981ef1de63bac21b8cb906260c6c6168ef6886f1dc43b791bd0e8a15c43e74195800a2f4c3fb88e9166607bc24085f30be226c421b8c2d0d6a0c4c0ca8cb90f9e1dbc12b8745127110f607a83c71dea3b9c0f785f31da610f477c84c3055e2a842c9443d838e3bbc00280f5078e082c77a85f11df628942f98ed305520a241e686b508ee0f742a689150c0a130416383090cb9082e26f82d9087a0a242da8bd704163a9c75185f103de3ab43178ea909860abc5508b608c5f071c7528ea70b6a2f5c00286b5032a079412b8477016210942ce862e832b1d543a88aa10e8a13040ca462f800a095c317863101621a0434c89f914fa0e2c3ebc2ff05cd1a061cc850a84170b643c885f50ee21dbc77191bd0e8a07bc10581e48b6b17ec2d2c5f31d4d137e75585f51de910f600d8680878f03d415483c7038e39ec73e8e790be23a0c2f98e75087a13ac23b846b06ae0f741f9854d0592102400c8d16887b3a0416c8c091d0212b490087bd0626200461680b51cfd0f1e73785f51cf903d6154843d0b6a131426f83c7055a03d447b87c50f422b3c254872709de105485443c7898a071c80e901705b613bc25487310f7a1f1480d88010dca1f5c1898c2d203e0f1c80c44df8b6a131421e81c712c60ab447b87c50f422b3c254872707ae0f5429484eb082a0fd460790a9214642841f984df166642ac85386b516b6169434b49638b6a131421e82a90512071c0028bb1203a405c80c90150be2407c2f98b790c4a11d448a901b05621d8401087fd12c62c4248ac3cd000a1ad461683130c0a0a9c48a8b5a93ff29e430e45b5887a16d44ff8e9694df20043a291cf14dd27fe27782db038e3a447498e8f0be22fac74c8e95185a0c4c2f9920118263a2a37dc00508ee11ac1ee844313fe156437d80b0982714a460983dc985b0014561821c8b6b10f41548e6d1d2e3a4c74785f116663a542da8e988c0b198c32f85910c092cce26182af0ec223dc3ff45b5838e3a4435a85f31d1611dc23583dd088611342a68e3f06ae0d3c27c83f30a46147432e443d855216d421e8bbb1666309a615c5f320e52cce2628b33055a2014603c2db09de2842402c5f5218516d61548005087a201460382ad12fe13142da8c27a0e6308e2f990788b6b16d460fc5f52149301e8058b338bea4062402cb33019e20125d8cf15019e3e725cccf23019e3eaa395c5f31d2510de21b8e5485532e6400d82a9000a25fc154872b183a071c7484b9985521cac60e83cd180e17c45cb81c7079a00145d88f9313be11dc23583dd0af2153423285cf092e2e62603c1c7180e3e3a60ec35710f5306e618887b21751cae1548bbb0e56006c21e4c1388ea2d6a395c2a917761caa5decc530ead2eee002897e975f48ac3774b5b8d6a2ebc5794625898a18924bfc4c512fd18962358425084e14a43124b339f6a17d47df480596b617d4796472b855220140e389e5087a001423b835708d6) (ReplayFast.packedGroup 6 0x23ae57a858708c9020e0418a5290e7016402d8f9e8e2b000c439448988fe1222300c4110d9d123602a848c8bcb17bc5c4447f8bda2b12045c47f011502ee00680ba8bb30164555459380b224da278c0570b2503de2f284f101ee0c5c30084f1003603dc18d831301da024438a8773120a2fac2ec801711d62daa482c5f30bda014c10e90c1158642ea3b9c5f321891c5600d85f3217113c63b98a8b003642a483984ef05b62fac18b84f1137619a485585ef09821c54851477380364284854805309de0b6c5f584f1214e42ac3b98313043a2b0c402c9db21451dce33484c51d151be61b2834481fb005c6b240f98d6a1a5a07bc53101ee051c39787730f7e0a4c07e86f881ef03e407b45e580362414402847700aa10944bf85290bca0c5c7424805900a41f2482c47707ba14a42358427120a244c27782db095a005c3de87bb0f8a20048e786e50ce20a3c33a82a707ae024426084c30cc229fc5728d6c9227016c4bf8e96920b11dc1ee852908d6109c02d897f1d1e3a5c27782db0bca12b418987bd0f7629bc48147b78f6e47ca2edc4c30bb523de02689de91d72b946b7471d851e1c743bb821f0efa27fa2edc05b055e176c0c9c7c50f42064a1e8c3d10f7523a652080d101aa3c2a440d007019e3e5a43acf1d01a240d242ac52100890eae0018005075520ae56591f28fcf08dc3efc6b50c311ede32486c70e961d463bb8ade8e6f1a8439b473b8f8a1e8426181928e6f087c30e47158d6a198c32e82a70cea0a3c50d86708e231ad430e46fba4360c8a073c1b3036a039a318c5e92189179616d8ab08ac70c4c37740e98be245da048c4a301d22eec0484561a11e17c4844452f8ac621c20bbc6b50c2d03a601080e902ee03442b083df9d2617c474c417782ee006c5ea85f1105105de74985f1211d03a60108177012214bc0e3800507be0e7c19f821f01d230b42f2801b1d2e3a5427786fa8bcb2d6460a8957122607bc550888087bf00840bb8091038e0f7c2f2801b004205dc04881c707be179484684ef0c62422c37dc4c316d21c0a318c0ed02ee30b435a86fa8c17005c6b045e58a5e00145ac8c1512ae07bc2f28aa10e9a072410f821b08ee019434983dc8bcb130448986b50cc61974184860b0fbe1c52297c1c7183a03a655680e887bf0f7c074409180420244297863101a21c4439c87370be2179239bc01b21551c9e82b85f120a11c4601080910c6203442f987390bee006c86246e38d9e2d4c7f746cf96a617dc80446318c0a175e89285f1223d14be29780d10fce158600d87b68a5f181431840b389de14ba048c1770042071c1e68005012204dc38885d7016603441cf833f2432087c13b8561047630b44a884e5098a1b3c371872700363dcc6ef84b51ef207bc0b98677125625bc18682008e4f42a479990a709de1cda371ca9b1e391b3e2628531159e1eec8e783d7085e17cc6f2801b1bf9158636785f31f1e006c85d40b38bae04dc06d875101661b8c89190352242446c84182b303de072c2b08ae88dc721542f98b25227240ec844882b225d02ce0028a25098a30b435a831306721b8c81a911b210607bc0328c6d0006087c118823b039208b41a68e0b0e9a0fd41fd81730d8a3624033812901651b8e002853110aa17cc37186ef00ca08ec70845d78bae1d4406887270d9f1b3c7ba47278be63e3c00d8c1a8e230084388872712f51c463888bca8e4f17cc5d147118be620a2048c1770042071c002871101a203541cf833f043e1cec43a8091185a131439388e90f8a215425484ef1fe523a65928aa524a607247e081ef20011c9e5308727164a215243acfed0be6400a39dca330be62fca388c1770042071c39d875101221c443b8cfd90be63f4a388c0cf06860d4c616821f0ee2292442a8b250e21215626287c50f421fde567841507ad1dc67aa87558be63d723a8d11d0be644d239dc905135d1c9e43a92531e211c4600d908b24a62f6a318d1250c5f17c476746058be617dc89e459384720cb410d417782ee164c4d48601003600144bf90728c0317cc5c745938bf6164c2fa85e58036180485245938bea2e8a1efc01b210d0eae1d58451048e0f7c54c452f85ba14ba0bbc00502ee164c06885e51c8225fc7a145e581a20084002866b0bea25fc414459382ee008400285930bca25fc86545e5800a17d44bf911e8b272d142fa88288ae31ad4295caf30d32281c17ac3b105e905de0bb80d109bf17ec2f98f4a886f0b0454c4177804205c62fd85f321a504ee2fd85f71ea103a675b80d11c99008609d801b0041019610c825f140d00860748177027605c403281c7000a14ac16c84370e6607b40f7821f231a275c8c78daf043617cc2f8831316a2465426f8021232114ae0bb80e9055a05c409d8065038e466c4e7919f232617cc2f881ef22e2469449984290e9a38bc36391f30032132c6da84df234505de09d817101d2019414483cd000a00640bb8091143e41746ab85f30be22764831846b144a10a426f8a531bde250c82f4177838e01940b883cd1f02416c8cb85f3172e45b209dc1c700ca05c40748289079a001409d81c1055a23dc85a90af216242b43ff85f30be20f1c84f90b72166289461686b50626181414882c70ede0efc3a28aa3140d04ee0e38065027605c60b8801b02e201940bb90f905b23d1462881c7137e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc42fe85b907520e8c1ce85890c22062c46181370bba18f43c18322923306d40d88067035e00ec0d98891036e20bc486821b08d20dc44ef891185fa290a486c38f141923b6029821c9157181c3468cec8faf00141514741850209ec10c4469843a086c13d83710699019e01d8301035e019c1c88385020e16fc0d6846900a60b9419e83810546009410d4469872227c417240678602019c2908131020611a48fc4695813e0fca234c1b7036200340058009006200ac455885701021d042c1885910de278c178814306ce13c442e890308be070c431860d1809019e07181b70362019c019802b10d221840db81b110ce22ac006800308d215f425e807088d300044a689e280e306dc0d885870afa218c4358069879e12946424067836606c4033891d00d2014c1808007020604c42e38187040a26c41d682e480d306c403381b710ce06cc48e8301009a032c03d83cb0435019e033804d000e038c033804d00e2190c0d2926d063e0c040d981b70362040c09885c700d200dc1bf884d0cb206241b8821480d304c42e785c7063a06940d981b1025e11a434a806911da1f5c49248ed8b8e013432c807b04351f5e0d981b1160a244448c864d079e324a034c1b3036201a403f892512162444486864d0386302a321c30107ce00e401e812f052f040c003406780e20c0414b805724da06941f383e9007200f40338103025d0a5e03881b3036e06c414b81a5082a21345828037121647e4081831d124a17846448cdb09962e2a20ac0e30602061c2e3857d0262040c25c429787ce0fa41fa895d160906960d28c85170e132c66541a5834a2e042638c92834b130c2628b9480e301c4029800702060c74330836f0cb901c60d7807123f1048e11781fb03b101c6180800502060c74330829702460b94227838f043901a603e8a53030e13c42324067836606dc0d8884d000e161c02b8186807706dc0d88067189e01ac5d280690982105401d80e3020e2ddc2628c43001a0f9c1f483f500722c144348587000e1294038886b02aa061a01dc067189e01ac5d28069098210540da81b3035e2ddc2628c43001a0f9c1f4840b081a00ec08881a511461294452859d059106960d78587069e06948e28186807706d40d981b703622244417858700fa0d8401d814303b222c445788b503862fd220ac1b5036606dc0d880030122033c08681031886224441783e90b0e01f40c3406980d62e940da81b303621f5c03480cf021a040c45f88910b06061a034c7d7168e019c62788ed036606dc5bb80e70e3219bc32187bb0956001c034841500aa311a4abc2c1135d1f5e0358ba50fae30f406888ed23851f5e476806b174a1f5c08191c28faf0a2447680c30fad254e08680068faf06d40db81b1105e00fc1c887d68a970dc41a6827f0a9523b60338c4f000200340048b7718862d1c07386490dae1e741eb842f0326311a396c28103b11c5e0a583672439152e140803e8a8313041ad8bf480cf019c0b1cba500d7006c60b406782c6019c61e8b77055a2fd4005925702c6019c61e8b77055a2fd400580d3000e15041588c5f148607740ed81b5036606dc0d88bc900d601bc4268037112101be1b8806f030901ae10f80d3035e0e440888245047a12ec4ab8c59168e13040358c4282c70b4c0338163187915060338c3d05a60a9c0b1cb7712a603920abc1b503622d0445a414386da0812033c157054e2ddc06c81b5036606c416980e50e2e1c840a18067097627fc27580e30a8203fc3968ba502222242033cb7702ae0a9c072814311da2d1c38c8643036606bc0db81630aa6152c2a08555188e2a440338069043e109c21784311886316400684d10c3e0f9424e834e8e5b0db451b416382862ddc0ab82a701ca1c5c3908295036a06c416981d109d603fc5d280b9022205a41b68a5082872ddc0ab82a701ca1c6439781b5036606c45e481430a5207444ff837b01c622441b689be82af06cc0d882ef0626055c5e481410e5a19bc0b186590afa28ca0b1cb7702ae0364520837b02c529065bb80d9036a06cc0d8889101c6058e25d84c101cd055e17780d90e16319c0ab8a4102c6057c4558006948306d40d981af036e06c40e889ff13de038c28a882d11221a242d1858101920d3a0abc2ef1616055c4ff8583146f08144f1819a9467160c4ff44d789ae12f2455c1b5036606dc0d8889100562132344c1b50366229445586891159113e17e844e941f131c1588bf70ead23862638a0f23e5199e17e839f0cce4862135c6b515e61a642cd85770ab508ae26388e124a647cc075865504d60d7c11592350341287e0f88a8e81e700646d640f181e203ca50dcaed095527fe06c84bc93d3016c10c494793d202f23f8c79916260bba3c1c7f10f05059602b894702c927e63e390932136131c74447c793f21f1c74649f98996131485949f396e215724f8c0d501a206b24f4c55d0af2118a4efc28100f609524ecc0052431273e119821a92cf02a44b380ac938716240c549bf8b0606224ddc587031526c602b9274935f286415149ad871e09f41a649a98cc61974291899f861214224bdc61b0c2e0dcc4b1c581087d255e26c84ba8acb159421149438aee14542cb834e92732bd49278424926f0bf4181865e922b16641a7491387ce0f9428a8a368b27130c594452f8a5e164a482c4770b25) (ReplayFast.packedGroup 6 0x87c033836d031206142c382de80cf087c03781b5036e06c4033800901860b7c41780a9000e161c18081030f720c740c4812f10ce0dd41bf866501b2190c0d24067830e160c2e38067060201bc0db81b101c610540988103012e219c4348007001a00cc0388860812f00ac003406780de00ec0da81b7036220bc45a80c7166a22dc10488b3071e027c03381870b06161c45f88bb036206d41ba88c70c1a048440b881f0cf61b0c0c38427036206d41ba88c7117a16e42d985af0afa107c46084130d1a2e1429b84c50871019e0d881b5117a06dc41781af00ce2bfc0c5834d1176107c46085830b120c0c209866502ae32da037c03b036a06dc0d8804900de029441780971166082459a88b6814b01bc10f8049000200ec0d88301014a031c04b803700720f2c4ae810b030a061c1b6858303aa0f8c0ad815d079e08964db8209134105765a7822117f5056e4de82091349042e4d18209137103fe11182251679029602481b7036202944ae8862814b06c40db806f007601240c2836710be082442d80a510ca0154071818710d2160c2be8867082a21ac2528413193901be02481b7036201bc5b3885880df01bc04c8049036a06c4458803912ba06c40da88b100aa012400082d3132203fc0ad810b07e5056e59b8bad085e0f945d540ff803603fc5818b4281ff06d40d887010e421e9c07f40cb860206242e380ca824f187c2528cc481970a5c0984075841222ca033c07d137500ee01d805300ce00ec1d4839d036a06cc0db80750196049c416827502b6026c04e80c7019247e412a8871112e2284017802d13de227444988ad0c6609740ae87eb0a6a1914453415b84ea049c06580750722019c01d81b50366056c4528159113606dc416809b013a031c06481a710e2228432284cf114e22b4313868f19f109d60d981b5036e019c093882d019601d41c8803b0b720ea41ce85af018609d4086809d035a228404d859d0b52225c45283dd115a18cc0cf825d113e1db420986e908d909d603a837b00ce049c01d8255836606d40db882d013a08a48fc412780ea00ec093825504ea061404d8367043909d6061812684ab01d4093803b0296026c10e4127819601d4033803b036a06dc093814d108609d40a491f9238a003412a4275807609d4004895084eb019c0da81b7007601d41c88127029a210c41980cb035e00fc00382ff021a06b42e085a90b4e02b4571825f06ce0cbc1ba864510920de42348844829b0e440a6859d0afa06b4178895284ab06d40db883306a6052c13a88391206212422f868d10761834676412780ea0e4403381af024e002412a4127819601d41c88067007606bc0938255807e0bfc2a54127836a06dc1b88b011086002c4f18b0f04aa06141b0858910e20a0c0a5883b109221144558838819701d41c88067007606bc0658101043a086c13b8239069a0c0c17e812701362c040da81b71086211c41b8361040a20ec0ef85830b12199441f80a70c9a20f42098cb6824f06d40d981b7013620b2065c03b00ea019c0da81b3036e032c11d843f024e20b221fc14b12a1049e03a83910076032c11c820f00ce0ea41ce85af036a06cc44b812706f602744508229000e043414d81ad069216a434388ad0c661b043684229805e0fca093c1b3036a01d41c8803b019608c40d78239069a0bfc0338893060622a42278899046e056419e8007005e22742f08c0117160ab463a40cb807601d410c825f013617f4033803b0b660ea41d383a3036a06cc0d781b7003a20b4419814b06ce0f2c227830305fe20dc4238831038608a43b186a90792207c0fc86f50bba212442285890c1e278c49d818a80eb019c01d81b5036e06c4417812700ea1d0406585fd036a019c0d981b111220d9c01d81af0796113c18182ff116a231445784851162083c21f85e10bba22e451e88c2887f06d40d888c5116a17f42db85b3074e10fc46381570dea333433f443f8bfa06d40d981b1112216e42db83a9074e1624308818b118621c431e843f0fde191c3d94485836a06cc0d8889106ce06dc41785b307520e9c1d1801d038608a43b186a90792207c0fc86f50bc2231c45c8589005e054c0c540cb836a019c0d881b7018620ba03ac1b500ce06cc0d88891024e0d9c01d80750b1209d41a1818880eb06d403381b3036222440938367118e01d40658a531175032e0338127036206d40d9889106ce06dc41781af019622c414089df0796113c52140cb884e019c09381b1036a231c03a81b3112206dc417803b043e183410c809f08c612146534075836a06cc0d8889106ce06dc41781af00ea032c03e807b0796113c45d88b105fe22d40ea860d115e070c602448596ba10bc646800d07d2054c40c44698c1233b2093c9190d1606dc03381b1036a20bc0d7803b03662244486821d04f622dc2db85b3074e0e8c080821b08d20c0c17e82ff118a22bc24286870f06231c0ab81270bc2177445c88c3005e2a32345c1b700ce06c40da882f035e00ec0d98891121a22dc2dc85b707520e9c46489190bfa040410d846906e20c0c17e82ff118a22d4457891d0d161624308843f1186191c2ee863d101a19fa345c1b1036a0c0c17e88c702ae1a2c32f8d00923b06d40d981b111220dc42fe88b70b660e8c1ce86870f06231c34d86f515fe205c09b86fa8f0706d40d981b11122)) (q (ReplayFast.packedGroup 6 0xd34063806d009600c41b681b5036e00ec1038097072206bc17e834d007e152c03e4097852a1c5a036c04b006200f41b68b01036a06dc4218391035e0bf41a685b307460e7400589e300da0b4416381850b1220e43238289026e212434686af0b960c8203dc03d00620e4404b807b014a06140d1924880f7025c03d804b007a00c41c8803b036a06dc1b38375249204440d180e300fa02840a68007001a002c1788583097202e2071c031013a0254065c229000d02e60da81b7108620cc41c8841107e212403384a5034a1a345798cd0807f09e401f409780f6012c01e803100760edc18182ff030a02940d18096814b052c0c240979602025c04d809d012a001c0da800d0016278c0178a530b06162420f86650172057405288ef11e20f3c47940b991ba234446b88df11a6235446c84130c9a0f3c8a240a5836a057410488e511c60f3c4734097836a06dc41b8831106600fc0e1808780162fc400d8b9c80fb20d44198209107101ee0d7803b040e00c41c8803d00960dc40378371069a0a0c2a5800b13c6093c1b085890c2d01be1df89110495012e01e803100fa012c037814b00f501f618a838480f70e441808107249101d624c845c80df00c41c88107007a01a60d685bd030d019e07f8c0504422d7201ec031007a4714025c107072205241c285bf035900f600480310722030c024803f05fe001c08682ec806306d401881b1036e20bc06181b5036200c401e800b077606dc417804b11620a040d78371069a0e4c46483cb116e019c03e88c10d1e19f434f8c3900362f02025c03d001606c40da803100ce00ec0258153116e025c03a404b843e00f4005803b077606dc0d881b5006220bc03381af03aa0db403488b30412054c45b403d836206d401880670076081c03d8071116203fc025808706ce0dd41b688b7118e22d410488b3012e22bc0e18c0516da01f4037803d18220ac45798c0a812f01f433e926301aa0dfa043c03b00ce00c40d881b5040e01ec03888b10096054c01d8067006206c40da820700f601c4458804b036e20bc0d788b7041222cc03482fd05fe22d445781c300fa495c9318bff01220814529815d0b060fa2038c3710495012e0d881b5036e20bc01688af005e22e40068003000206bc00e80ff02ba021c0c1836706da22dc0b788b50412070c4598b6d00e2027c46184a1009622fc4a183f2809706dc0d881b5105e0f3c26288bb17fe154c0254087836a06c40db882f005e22e44f18a53010d01ee0db81b1036a00c4417803b07720a0413d88b11166082445b807b001a00bc4f1815d14a622e4043c58311760f3c45f407b82a6019a038c3a9074e177c139875b03f101a61c786f08097126c22e403180961d0c01880370056019c03d807103b601a2038c3010a4204c4081925480d301ec0388031007200ac02580670076081c1f380e30362021c102837106ce26544cc8993131a01f425b899700d20694252868d093611742328cd100b21202043c0e30602171c2c3857d030604c408184b900d20a041254069836226544c78991132e01a44c9407b806200dc015804b0602019c01d820706da0c54098807b058e0a543bf407b835e07640fa8245070e1dfa038c031007200dc015804b060200ec10f807106da050c18a8a530b0604c457881d9035e06c4163815d05c60a541a6827b00f501c60188039006e00ac02580e30602019c01d81b1010e0d9c03889ab04121a544ce40878062012c1808067040a171c098810300a2025a03dc22502160f3c0ad4071843e075407f81b106ce01c44c589c500fa070c5b68c05007a0ac418c8c0b15e63042038c367043e075407f81b100e2261403e81c316da301401e82b118162bcc2fc8c1080e30eb410f81d501fe04dc2d983a3073a01bc358881724360c8414482e680df087c0ea81b106321a3401e81c300fa261a01ecb0b17f100c602580e30602019c01d81b7036221a401e885b00de060c1b8836706ea0db442c885f10ba01c4290813102060a8c33e800d001600c427088570fb2070c608831917f101c60d881b710ba21bc09b85b30746219c327807b00fa21ac34680710dd61aba03ec15502a2001a03dc1b1036e217443788670c9e002c01888570386198c60540718b6616bc34684a50a7101be1c781b1036e21a40d7820514a6094c4d6834d0b061624431886b10da09dc43384b710de181c093403d8096038c1808067007606dc0d8807b040a171c098810300e22184019803d00dd01c6102858314a60fd4578807080f70dc41b388590412217a038c1b1036e21a410282530b06219c25c807080df06c40db80e310d20c0409b85b3074616bc0a9812f10be040c104800710b201640aa837106c221ac10288630b06162443384b910de12943468b57193a14e4218867b102e1ac2025c0670602038c037807b0096002401d81b70362030c003878f02a60354097885f06fe082442d407b809600240db81b110b2265401c807d0172066c003898f132205443dc899713260f8c034406f80ce012c00480e3060206dc0d8808700f6218c43480b902621494290886107c649b443383cf175632142778c9680cf06dc0d8806f00ce02940908009018621641b880ca824301bc03380a5060206dc0d88185030e0dc42e38859026200ac14b40a580ce06d40db81b1105e22c403d8b6680cf) (ReplayFast.packedGroup 6 0x35542d7c5f31ab5168e2ea808c8b27036400f4589831e13ac08d42b580aa0ad22c1c183041228e40ee4253809e094a139c36304e515962cc848f031107d613c83bf076207d201ac003000a00d411485650b03140423a83f28ad70ac45b187cc8acb08a41ec854d084501a603385210c7201a22a5c1c7238514ee19f8537854614dc1524539800600141e7427b80b2154c13d453785fa24044818a6b004914d614a879489cf015c267c2370206086c10c81dd149a09e41f144a580b60922216c42d0fb5020602b88070aaa0d4c1a1808102d912863868b39167512261fd81f30d59121627f8f7a88f703541518ae1004911b602b926504ea139a0d6c399035911a617f8182889f033c4da4445866a1a7c1c982a4887f0d241678389043110e626a8784803f007c3d24433861a060a128c36503060ce41284431850a28f2215c00307c90a7623d829c882b140414e41ad8b5206b2209caeb0cf90ffe2bf84970311054624d815087fb13ec06986a50b3a04521f1c3630712060a1e7c9ed15ee066405c43cb89a206221e4c55714bd0f1622581ba8787068c08943c19ebe3ca41578f9a876739b40f88e78875307bc68c43a786360c5c6c243a385ae0b64729439d803234fa1c8cb0d207e417c2658e76870b150c211437f8b26435c2638e9c86f3250486f43719da20ab489043619d86208476c435784ee098a1a7c60b1e5d030600d8f48804f009c060434d8c2e0a0c125434787720efc165433b8b320a72197c005097504d608a811b0a4204d2194c1a302290c862ce85a303a105961968164862b09b415b43038092014c68542e589761b6c25f42c983e2179a00fc01f12ad0a6e00f89128097007c0254297803e24e213dc01f0ac909d600f866684e7007c227407b803e01ea136c01f10f509a600f88f684bb007c58d4255803e2c52129c01f0d65092600f856a848b007c222423d803e092206ec01f01b908a600f8af8844b007c21540ef803e03ba109c01f0479082600f824483f3007c57141f7803e28620fac01f142d075600f83fe8387007c52e41bf803e299a0dec01f078506ee00f8268804b007c01241b9803e1e1a0d7c01f0675069600f82c882fb007c0be4199803e1bca0c5c01f249d062600f834e8307007c1a6415b8882056c0aec0010841056e200844107c9056600f805507e6250c2124157803e11241f483e10002100c20083a515ee0d3c2bd86170c3a05561418a3c82a711dc4f6415180fe2bea0a6c23f050a07620a5c0550749052600492448287045409ac301026904c61c780ae825f007c069800d080a13fc1f9843b07ce1a943e9848f09a22452093c00d23f1048622489ed00020f9208fc00d14e504465158551000a1092086cb1f0911028636986ee803f0d5c00f80a08217154422489f4803f014c00f410781aa4952081c23703b1007e1e081bf078a06f400f8aaf07da2aca04bc2af0c25007e04b801f0206005c5d041038032025a065c33f0549029619f8798812f007c04b40238bda2dfa00fc023000206e40de801f01a2032c08a4023803e03448fc8106803f0d5c08380a5003e2d2c02685c5037e06e42e680a903322ae400180cf0d4e156c011401f814a31b42e281bf037617340de8ab9019e034c5be8bcf18e2156c0b985310122214c4528c6b003e040a083c0a1037e06e41e283b300aa2aea081c0bb164503fe15691f281c70ab42ff40b988920f92011c20f00450296052800505120f040df81b9076606f417380b90231032e0df81b901730fc405540a585122ae2050c0a1078206fc0dc83c5076606f466b826318622e4467a80af01520fb41f88001000a010408a8b2f04060bb45da811f03e2232a050c5f50be6312204dc2a70515025e58e801b16310256136899b0ec1022e13f8202810f15fc271407d802607ec396804680cf019c098407b802647d450a81dc80df10cc287853f0b0227fa036c4331506135c23e4069860e16aa033c51b0a4212ea025c5150b020d3a01fc9f1022e06b201ec48f08ba117c2c286188077188c341853a806300f4180803f006100de04a8006806300c401d8207036606dc0d8884d018e00dc1c78262806f06cc01881b1007a06dc4268037121603240638b050076007402581b30362243c2dc85b707520e9c2ef806903ee096c03340698bbe0f243f7808b0a6a246c3148929072628b2033c3fd0425012e2e18922807f0e4408382ec807b06cc0da8031036e20b40d88891013a025401e810d0222032a01ec031036606d40d88891036e20b404e809b112e02540638391007606bc01e88950412226c01f834d00960a6c194800706f608a2025c1b3036a00c40d8889107220b9401fc1b3036a00c40db882d0362224404d8897007600f444a8209113602540618391040e0edc18182fd05fe226444981c3007e48741a38159000e002c0338b6d17f20ac460586b50cbd00fe0d981b500620bf444c803d112a0bfc44981c3036e20b40d888910136225c01d82091136025414d8087000d00f60d981b5036e00c441680c30076081c01e83b700dd00f601881b3036a06c444881b7105a0274450809b112e031c1c881af069a0dcc1b2836b007a49244f8859d0b5222b4344869b0c6633e201ec1b3036a00c40d8889107220b92018c03d006200fc0a48391021a01a201fc031072206bc03d82fd06da))) (q (q (ReplayFast.packedGroup 6 0x1da187c0cf0651054e02a8152829b004c0a640238822008a091c00b02450bd619389ce85e70da42a042998a3a0ffa14ac57b0cad0a062d48680806300c4627406580a60192139c9e108b2091c04784310c35067600582b68177000c00280b1015602ec0ce87f8848314640c440bb800a02ec3fd423f8b4e131c265910e847b006c6f341af84f2098a0cec49b07c9062e77f82d91e2502be0ce86e7064500fe37d83bc804f009c05785bb0d6a1974184803e82c316845d4413f81f216845ad41198d3a166c34c4111891e15940c580f881bf14d43ca838705cd02be35a86170b76009c1b5865d061214244d485bf01be0584088813f023206bc34080ae846334b468481731a2906be140818300aa0e64058413f8b761ad432e830901be14242df8ba90d6a185c01385bb15ce19745c9830901be058428485bf0b8e0dac34e813f08a2240417a824a827f0c7c2ad853524c9044635a89a90b7619745c983090a12185c088869d0832046418f82f30f2a499208cc5bb004e0dac35a865d06120a5417b8247058d044606f86b50cba16ec18485090b7e2ea206fc6b50cba16ec18485090b9e171c4d48b930c2e009c34c80f9035e08f406f841904ca04fc22e40df8b761ad432e8309004e185c5c985090b8e16fc34c80f9135206bc11e830f01be0ec411f823104fe0a0437c8047063e0a642ad9205083606ca06fc5bb0d6a197418480270c2e2e4c284869901f226a40d7823d061e0dac0c1827306720e2c19a811904960a540e982f70222037a0d7c0f90d6a1a642dd802706d619741848557068206bc14a824105ed0c761d485df07650bde2e385cf08b90bce34e86990b36156c2e38508850f0a0c2e1423d86d6091c11e8335058d05861cb8024807f0a0c2e185cf0a1100a62bc85970311009e2dd86b50cba0c242848711007e03e42dd86b50d320d8c30c8499004e001414c81610689009e35a865d0a46149c2df8711007e03e42bc8699004e128c30c85bb00522b9c1a083350ab60afc228844908360a1414380470367005400340298d6a19742918711007e03e42dd869906c6009c18481b3000217fc014829586b60b1a014c7110af21ad430c8499005106ce2df857906c6128c30c8309058e076414281af2406156a01fc6b50cba0bcc01f405f9a7e3ca47c684891ed900fe38886b50c3212642ea8b5a804f1ad429585bb06c61ad432e8619004e13ac3888499061215bc2bc805f063e0a5414c8341066a060c13e8287036600fc05782658af2166491841b38a4e0c7408d859d0311017e38885bb0d6a197430c856f06c60c24163863d14da017a06fc0db2405017e2bc84990b860a140ec808f000200a622e85570689009e35a865d0b760c2428485bb0d6a19742b786b50cba146429185270a0a1c442bc8619093217f4323868705e61a6451185c304ca0a1413e8287036615b40138ab7144223fc4fe888712e60bdc014805f06ba037c51740278dba1aac40e881f10461a1437b84cd004e228c49a892d127a06d41af82f7076a0e0c4ba402781be23e446d8841119a017c245802683672b6c0d98add143a27ec51d88fd12d61b741af82f707061f940d0456f861214242df8b5a8adb15bc2b68972868b170c1d8855906890bce17985708bab16fc2ea463d8d6a19744cf85ba8c7317346cc81ef1ac5189e2cc854308de06222e9c5d30521188e05282750ae911ee02b833d070211ec10d42bf85760afc0c1461f8aaa201c38583410fa100fe2ce803e8c1f112492180b88c1b17a42f88ef08c1314cc5d78a9281cb039439b898124a50eae027800f0756001a0eac10103aa21da303c0d5067a14da2ffc00f058d179e19f87d72431055635a83e50e22055430b45e181561b84056408180ae020400345df83da07cc74745dd8bba39447b584c51f0917762ee8e4909963d8a2eec4c7098639120dbc001008106ce0db81b310a1175628483bf0b8517366a9904103e2403a1d4cd230752345a187c527061e14222e5c1ed03de35ea2e2d027205a130c81145b98032355a1bfc01b1e410de61bf837921ed169e7598ebb09863aba2a0c6931505020e1b6808289ef06942a6819e897b035400f445585661d840f787ad0ffd10ee8f9865508271b5c3ff43c588e610041f94367888206221acc51f06b2209c15041cb89b212f20adc46f02b5052e0a58055045211c44f641b197fa35fa0c3c055049105d606c84ff026a0c7a0b1c4fb01cf13540c440e5898e0acc4c440bb8922127c055406b81a613dc0958116806f104c0e28367040900d602783c48063058c0358c43006203445bb8c3d0396101463180370d8e1ddc01a8bf5055a1f3460b403580d6310c0188b7701a230f40e58405006e19bc3dd8c6318aa033c5e4835b0982305c2b586a30956317c6338531006a311a01bc0e501ce0ab42a0403182ea01ac62181cb006200340898037017505d62dc81750212072c280806b188606cc0db81b1001a10140c08765053615fc22a849b030e21320bac06b1886072c018800d080a04ac08d83f30b4e10ec0ba87650afe06222dcc06b1886014463781ca80d701ac0e5cb210032305a035c03100d62e942e28bf516ee31542dc86490e96305c0f78933039630f415380be8b8b2ddc2dc86490f3a2ddc262800b012247145398b4715fa311a2dcc4c501cd16de0488d668b67) (ReplayFast.packedGroup 6 0x1acc0f78097014a17cc2f6859f200e0cfc065867305460a9c2ad8b4d0ffd025e04b86e283171ac40524097814a025c071403f86a200fa071c5f31f7d025e05286a70d661ac4357809703de1afc0c580e30be6399a0c5c2d903163f9409785708b7704742f1409783de1afc2f9900705b216ec32d809720091afe2f98fd88d6702942f98ffe8d6317cc7d646af81b20aaa27ec0d309f91a9e2cf80a48507036435a802709820d6432f82a70a6a0a2c3cc8427066a1c4430b8283057d1a562fa8fac8cf7014c8e54673a00a09ac80142ab8556032a32dc0270d6a130473382ad0e3918ce08c850a809b01342c646298d7e0d2a12dc25b019516ee2f985ed200516ae15784c3147d167e2f985fb1f9d15c600c8d4a86ef00847ea42ab80a6096a154c01b1e0109d6153859e84b70cfc13a82a283cf131c15882a8815f130401340a59f7219ec2d58695014a3ee47f985bb1fa61d940c0857f1fd6101473083291fe2136c35785ab0d2a15c40528fb91fe616ec7e987651fd639841948ff109b603b40c0857f0982101416c8a1109520a9c15587bd0f8a47d48de88010dca079c0fd87cf0ce632e41bb82551fde280c1f9825b0c661b34365862914b60dec05789cc8b77196c34a85710b56003405284a301a2472c00f800d080a1d942dd84f90a420fcc05181148ae33fcc7dc85711fa60b643588fa48ae33e947f58ff31f72029473086a70ae23fc2357c4eb0d1d0c9e0778333064d1a567ed85ab0d5e3e947f98fb90d2a3f4c16c86b19fd607bc0718e608d2b16ac34a8fdb0d5f02940488ae51f9617d47f746958d4e3fc47f980a51fb63e947f58fb909861a52353c6a71fdd16ae2d58fb88d4f02942518b530bd217d47f68fcb067e09aa179c2c10f4a0bbc191838705e61a4c35f8271069502960528fe90d4e3ee2356c4c10ad51aae315851d0d531a2c04c83f28d4f3fbc33d80d300323524005800700a617d47e5469b899615aa052cfeb1f4a02947e98fb91fe607bc2188e60814b3fa406c8fa51fd63ee47f78ff300363c1c27f84bb098202947f8869588aa3982052c0d9097617d45a980a51f951a3e12a83f289d313a440a45ab803235220fbc5ab03ee0bba32dc67b1f7118e60e3800689af14fc26b4575881a18e2052c575067e029432d87948d1b108c57a8b9e8bc70ab42f1468b8a421474020429788ca118426c84d1052e1e4a257c4af0dbd12e627f80d30971043e05585e1021e001a344c01b1a790b5e16c82d71ef509062cb82408d0b006c7b64683a11a006c7af468189ea095233fc01b1e1119ee00d8f068a4f02440e38021224d141611b8a30892725842bb92210235039e06984ff07e61a94200859d01ce12ea0a1c4ff01a6050a1bac37513850486249849d024111c62388504883b149c8ea43e187c21072337caef024216b2333c0d323cd145e28e8517063d198e2de85bf09c510e606981350b3a1a921f0c4d108060f8220ec15b083a0d7423a84388287050c08d465d81a604d21e5c57f079519660dc84b68613193428483b706122a02326c6610c9a197232bc0d90a6d194615a859d017629ca327c2e908fa0dbc382464d86de11f22c3c5870cb1145604e804088df1c145268b3e883f145407343eb883e13ec27a836708de0fac0b183e0883f13ec27a8367083b056c1ae841c848b01541ae8189083e09143e980d7019919260078a848c8f0ad4014839a8c8b003428b851507cd102e006840b01920102321c69d02c3058434b463d8bea4352246c15b00aa0ad423b846b091a05642cb8557016e16043b280cc8c73102c0c4424f849e2c3c10e40cd8bc203343fc83b10fa90d9e22383668c4f45c48b58ec90c3307bc218460f88c6189c0ef443988720622248c3e107d212440ae445388a6102c643457988d615e415a458188ee1604220860f07e513be27782b3098e260c3bd460f89f206222e6c2370e0913f60c481b909fa12fa1e8c5f31bf90bee1e884aa83e718e42e682fb03e642522ffcbc31f110d8e152836305410d762a3835c8bbf113422181888bab1b543e2436186c217548a584c722b5175626287248b8700646d842fb83da17320a5c0550892183c57b83e916e2052c271412585f604922ddc3e7010e0f92219c27f08651496068853a830f03640c3440f8066149420745a98032361a011c02316fe17ac56b459b84be098401283e3146116661908a588b2300bc1d040c7830607e402980c712cd15c626384548adf0a8c15287f105fa0eb4168456d8a8e14f41e5831e864f0c9c02989c7030501be06c806f06de1d62041c00300020d0438585d90aae020c0b6456580122a122adc2a70ca214d2014c49b005115061b98615161d14ae36b817313d5149e0028ad508b602dc2c8851d0a0b11e40c444b395aa112c25981de899b00646a7448fa03e00646ae448b8bd217ac8d5448980363dca22ec01b1eb510c616c80e28837005c6af43ff9fc2033c7b343d985b2025a039c2ad00e624ca1dec2d301c50ed639a8a648767006c7b043a98036249a1ccd0c901a23d021c5ca1b01d50e0e0ac876486d302444bb435f887e086a1aec53d03110d16260802706f10c8e32f86630a3e209a14ec68d13661ac214cc29907b20a72135c26b004d08fe323823e83170c8c0c54329898e15aa0acc47702b10c8e0768b6e84f7035c13d407781aa)) (q (ReplayFast.packedGroup 6 0x8041c1c3830bea01544bf8fe2879301544bf8fde870717d4733420180aa00a423b83831f92189472d408380b2035404141af819e31ba0c7c18f0bb1020e0418006831f21c41a98541079100a60c7802904a6173c20e418f826e031c01482530d82015400c8d5312fe345a084ca25030607e44e340298946031c084801b005217d479240298212031c01485f50f1504260de818f03e2031c09b8109056a15342bc847708d601540d285e107e60324133850308ca009c01685c5205a3c5c8148707205d063e014810988d6031c2668201088600646ac85e91ab500a602a813708d611dc2bc82b50a5215340d283f309d613e401484ad0312191c05687bf035e063c14081090e5e1a641898146834b10240d240438806010a20fc6e1083d114673d83918982009c1c841f180aa031c0f8903708ee06f481986251ce1095e0de903e83e307c4063813704ae094c0de86c10ed5095e0f880c7037a410c02a83830bea408a0f8c0c7026e114412981f10d8216e20f8c25300aa031c09b8091238a14ec246906508d611dc6ad81f104ad123604891c50bea1332228c0c708a2417402a83830bea409a228c3cd00aa031c09b809108a211dc358801920d612346ad4451818e17d422844a7884e2dca246c2b50a9a15e4235853b00aa06bc30b846488a3024429d805508ee1894737441f86ce183a1e9c0c30d150c46069824883eb34f42f48d3a83e71c248e241cb898a16c40c941b3888215fc22485510366001414b41b38aa2072c515841f0b421e4a063c13703660f4c37080c704a610a42358477044a1b0418e81f303ea114400c831088a3445420cd16308623b120fac05b0a4a0e7c03f85e0818f0f4c063846b037a07d4100844307eb00646ce83118bd2366a100c1bd056a15e423b846b00b60e84232839b015a0a040848065041e1a620fac1bd018e06cc0488562821315043498902818f0f4c370805b0366128c09b846b08ee15e415a8529005a177c0c484f709360fcc1cd80ad0bc213ac0c7810904be011c10083b7161e240c18981470e5e1efc256402d80b60e0c0de857908ee11ac37085cf081211940ac83f3144a009c27c851b0a32178417580c701b60b34539802d062104b615a852908d6109c02d81bd0af211dc37084a30d6204b42ef818909c213dc24d83f3073602b42f084eb0212097c2538047098a0804182830d0cc23bb42f48ef2825b0ad4294846b084e06f42bc84770946173c204846507e6106427584f900361772021c041008604b40fa820087a7123412981b3026e0f4c11286c1063a17d43f0431d8d8211dc235804f04ae189418e43d3891a013c12981b3026e0894235847708a21b042e5891f04af109c2df8091238601e48ee85e104ae13e41f983f513ce0f4c16991d30f351b0623b85bf0aca1024361448d83661b0402a846b08ee0ad42138529037a123436580190d9a34343128d068d9b257c2fa874d1b3a1df43168ba68d9700642fa8dba891b006436541bd856a15342bc847708d612340de83f28d970ad4294846b084e11dc02a8d7f0bd235f40a98d750d621bfc0578d808d8306cc09b805508d611dc2bc82b5084e14a42a681af031210241f9815909d6123427c8465004e1b0400d85dd0bea3da22eec4a30bba129a360c01b1e8225f47a64617883216f42a18b5a88331ad401384e10dbe173c2df840916b60fcc20c8711050e185a358c4c3090d16063a68750879f00341e742238d6a0b420d9c6b300aa06cc11183830d9a11ac0f784270b0238b487a8b0704421d3436291c71db516062c085f51789160615a854d0af211dc09b81af031210241f984f90bea28a21c1c6bf08d5088e0d983830b020894235842708a21ac487a914d232e071c1118565102236ca358c4510e251606878888b0bde46321c1c2250a76149421480030512006c7b1854b12f106ce02a86c108d61b6c1c186cd036638b48cf90f512be47a43c841b383de04dc23b8579056a153435885810d9600840d946b1856a15342bc8477026e06bc0c4840907e613e435885f508623a820d7c477080e126c1f9839b0bc202b408481a9035e011a1c1c6db0706463c8cf81ef08623b6a1c1c6e10db604dc1c184770dba15e43f9858182b606f42c080cc8dbb0f340108563802a29ca1c1c5630dc204dc12086dd02b606f41c146dd83de453c2188ec084831b8401080070dba110c2268a250bbe102423b82b502b20fcc01384f90a36090416682eb0bc200b418880c7818e07e450946e188ea15341ee46dd83de17a48cd84311db1158e715919305b20ad476b85290ac51b6e89485e9224e1ec400d8477056a3d5c368c54d144e177a360c22504a61b0423546cda31e17d487846cba29a17d486b46c18d821b2c36686cf83de00646da84311a411b3600c8dae8d9716fc09b8565081211dc361c9cb0dd91b06228910f0a4e15943d846bf867e0e7c90c85411581158e1568733051e087c3bb89030da6158a359c55105690fc62a886b3084a2bd41f8847504b91ace27a892e8d63006c7c346af814a062c36746a7911228c2339c50107e5062e2b88fbf0ae2062c7ec85711ffe3eb40f790070862399a32dc6b500c915c62f980a48317062c2adc0e3014913be008835188b205520c5c289012e02940c586b306a217cc2f6859f1ff6401c5e68879067e13bc33943518316) (q (ReplayFast.packedGroup 6 0xce486e85f300610ce604d8031041a07bc21787f50b690c7637f80af0ac508362fd86fa83c70a4c0f1820c80630bc404d80290d0e00c44af85f50e9a1d2c6578cb322861b1c31687751d9e13140be803a80630bc40f7805d01360a2425180290d0e43a42f490e700623a7c1a2893315960c72178c02921ca00a437c414f9c4247146d140c79c0647146bd409b8036026c15580c700a631bc0a780190925053e014841c818f026c15580c70c2e053c19c801900520bc4155849285e30aac251801d009a0bc470a8dd50bda131470784550282384a19cc2ab07f1053e155802907ed031e1558029018e3d547a98f59085e07bc72184c50dfe0f5c29887a103162c944448352818f00a415580c70032053c19c84938be6364219cc0290556031c00c814f05560ce421ac5f322290ce615584a3005217cc89d8eb90a0e11542f69139028244d20a7c2ab1b120aac88f84a3029e08fe2f4911c829f0aac891910d040e05041e4823f08aa44820a0c053004e1ad41c1826b067204240948937022e124c32140c7a23617cc897409b8052026c21a809b0052050204dc09b029e17ec063466180a231ba063c5a509be475401480c70cc2380c0f783b50032115c6854661805219840c580c7003206cc2f98d7f08af11fc006840508a60f941f384570be6441c11484db022219ca37dc5f321fd1b9e3978ad8829f026c01486e723aa053c02885cb18de0d320a7d1d5093200a40c586f90032053c110895f0bea1d3436291c7084e06046d346f98bea45da24cc02909311b9e04d802921da3d0c87283c90cc200646bb840521d21d9c22a90eb0eca137426d82550bd20fcc8738961027d026e04d80290dce1bde2fd85f522851bd626084c7004e4512373c0290db6435230bcddd00324714699409b8dce00a404d852d828210d62fd81c487f338348e280191b190fde00c8616838b17d488f414182e2432a04dc09b0bf6026c0a083f7238a07121fbc019005209662fa8da6845b00646d141c58052053e2fa8e24828300a402e85f50282062c2e58f76828308842628173159a0a9c15082a305a60c4c8bb81ef12be08b43a3874d07ee0fe48de86c50da6079458191c70dde05046598259086a14b40a740c78a5214c40c583410389026e26284a30136031c00c86f1238a1bce2f98d7e8de317cc70243599c06471400c8d7a818f1314014805d085e0f5c37f87a10a622c940c5870b0b960a9c8ef8f46813700a47a190ed21ca11540f790eb013638048e283d4813701742e5818b044e439c01386b5018e0d6432f842701351b9e37886e70bf63a72378c0190dce1bc42fd8e9a8de31bc42fd85dd8bba346a378c02900ba1bc40c585cb0bf63902378c42f094614c42fd86ff068a2dea373c0290dcd1bae8e28e248dd336ac8e28e268c2f185c6c446e789320f221e9c0211d8107fe1e981fe8dbf008486b46dd8bf61b6e2f990dc873302442fd83988d9f298c0688a088d9b033c5c646cba23a071c88646c3800a03440ff86be8d7b17cc2f68dc08d2b0a0434c45a78032368211fc5a7047e131489545078a0e44a2345c1a3061e059409481f88cc347542e5464780520f52129c01904a5187e2bf84e08c2f471470540318062435486590e3189600fc74f45dda38a374a2e5c3410e1601440d1877f06da2afa2e2c4c10e4516e61568733051e087c3bb8a310d8e1b4c18991f30fc61bba2d5c0191b55163600c8dc68b1714c415789310b561eec1898745154628c22c4c58d1de638dc15684c50e45159e00c8d7e8ac7441c8e28753085e38122a0cda70bd2369228dc0191b29146600c8da88a1f00646c84507898a3ae2281c0191a69090600c824089ef006468f44cd80363dea24cc5f51d9d123600d8f408907006c7aa445b885e1d4a20ec0191b110f5600c8d7687933ac41558e9e83d7006c7b241e980363d0a01fc2ad098a00ec3a68777126607340f581e9007d00ee3be862d07ae0f54254803b095500fe147829105aa00fa01dc58b0ace141c241803a871713fc3ec438386862b0c438406f8aaa187c385926506821a7417e82d10d7a01ba1bbc4d109f90d3600c8d3681ff3b8c07f8e30863b3a7c07f8e0085e3361c0268e0884af1a642bd850e84a7006c6984241803634da100c2d30b1107c600c8d7483670acc47040c7818e09aa0ccc4c509863b420bec2ad0715031e35a871106560cfc1a640298d6600a2016c551000a000c50084250366111c25b817d07cd00a601480c7005a17d482e402d8052031c813802d0852416c2f4905c805b031c0148257018e00a46f79059031e3e9c0f884770af211ac15a80210dc229cc830905d05b200646ab802d034a0bc42ef81891cee0fcc82d849902e6191c1bd8637129d031e48286b3018e00a412980c7005208040cc8289018e00a41bb82411fee1594367424183320a2402a80c7005211ac7fd8ff704821b720ccc9050d660662129c1bd1fb9066606380291faa0664100cfcd0bea3fea0ccc0c70052149433f4029920a00a2096c01b1e2d00a6096822500510046008819908b500a609682530052080436087ec840304b418e8252825b2414100812d00521a52100c1bd120a00a409688731f4611dc3128e56825b06f4482802907060804014812d08ee01541e481ef0c4a3f442188fe4825b00a472d8e5f012204b42b142018052) (ReplayFast.packedGroup 6 0x1864113801b03de00a410785fb003204740c580810aaa1a947a7411d92661d3436386c5055a09d427f84bb0982178c08e83bd022d0a0e27f84bb0982360c8f991c51c0d09d67a780531a7e47146378de71eda47248f98b311f2213040138f9a844f006c0218029044e272400d8043044e17cc47a4227803601fc0218029044e18648b880d31ef5089e03f86190036083c06985f31f2d083e03f81ef008617cc218919e839318ec0c5407f8036010c03f81c9044e034c107425d8bea44a2113c227045717cc894422781a2083e2f98b54839301fc107822704563d7427f86a5097644bc260820b222a05c40f781c91c22471428741c9885e17b41eb91350f422c940e486a7043e08b63498064845708ac2fd82ab1e9508ae2fd84ff0976082c26086a50556442487f90dd03de08ac70291c50acd08ae87f842f08fe0f5c14582830f361e8415391070c822c94151880303920a5431a8572844f083c021912900fe17ec155820f008643d2107c5f300fd082e352853f09fe0f141bb415589a6055427e40c79b7a4714719407f808600a4367807f018e447c15590e9041e062c037820b1ee201742e5420f8032083c0148ecf044e1bac6d3422792be1d34369822709fe3dda113c4bf097614a426086ef04ea2b32107c043005245ba063c07f008600a436780c70316083c03785f50556438a107d11907163d52105c043005200640378e1f238a3682063c6cf018e081c15591191eaa13fc35284bb0a7e152489184c1003236241e484552242134c12e815584aa101c1f940c7803217d4876813703de1b3c87190cb1e8635dc35284ff238a04bc29f8549248e0f2470090d50982115411390eb0506439a03fc04300521b3c88d82ab0689010e00d81550086031c014807f0316033c10581ef06b210c42f988808417033c0f1c5f31f1501fe0aa807f0086031c04880050a62078c0f7820b0b0210c400c85f30c5a12ac26091630eca3722105c029018e010c03f815503c607bc09b82890122000c25185f300323b142f68d271dd63bd41ec8ef301c2036a0f1c53101220ce415685f322a646a43e680190eee36ec31687790ec905f62608abc82ab00a4063804302aa062c06a80cf0ea9055601480c7008605f403f40e188a6009c13586b502aa08a426d84dd00ca06ac088820f01c105f60be81ef0a6204dc04884a30be617b441483b50f56078c068833f1f1e09ac7ca41e3800644d489c8c2d06a2009c1898e1109821b9c377417d8be644bc0688f8a80ff05f40f7807f008617ec1fb85b482fb0834021407f818e010c1cc807f03de00640be85fb10fd05f60be8531076a137c2fd80d108ae35ca0bec5fb168904162fa87aa80ff01fc06885fb1e8d01fe2fd90ce8087031c0148043020a006c048800503c607bc03f89330b0210c400c874b0d8e18b43ba9147041636ac3b3817c80ff07bc0488ed307b23b4475f80191c8e347c3b2840509b6137403f41e3840e02440018687227e3b2c5ef82ad22ee45ec3e687770ede1b1c3a2863f0bd208ac8ba9179004e0d4426091f31c41041602180c700520bc400d81ef17ae0ab421889330e961dd414890ed062e082a021c01b045a078c0638091094600a45278a61179604dc25a80190086036c6c484050eca0604260857f08aa448426d807f84aa0fcc082850108160622021c003000a03441cf8d37080a060436186bf00fe010a116c029018e006c11681c50bea3062116d0cb01a23d0a0f1c0c70052446c0688488818f08b40f781e30062031c0298c6f013600641fc84310be637221fcc0c700a600c40f1801918de0dc2116c031018e078c0298c6f003217cc6dd41e38062031c04d802903c607bc0298c6f0032347c2188daa83c7014c637822c818f078c2fd83f9018e026c00c8d1b003207bc2188d8287f3078c2fd801b238a078c3788029006231bc028818b0b4a14c40d9845709bd078e04d8031018e078c01483f9003209621fcc64703c707bc0148c6f00a2062c1fc83170bea1bac4af82210e921d2c3ae877503c50fe674f843121d9031e0148345018e00642fd8d7a818f00c4014834518de01440c583f9003614c400e85fb018e3d1c0d9845687f317ec75143458df2439201fc5ed22b100c6018803f01360d142f981ef08310d16018803f0be6454a018c09b006200fc00c8053036a0d141b8c5f31a4d0d1604d8031007e014c0da91c5068a17cc6ec4345813600c401f8053003606d401485ed068a0d662f98e4e868b10bc8e280530be63bac51280af03160d0c3bf40af80a614c42c586ff015e162219cc5f31dc506d626285810efa18b43fb403f805200fc04d8ebf227e07bc2189146807f00c404d8029067207bc01f805d238a13dc15684c504de0fe201fc0310672026c014834500620ce4029809b094600a4343803f00a6001c00d802906b2005201fc1ef098a10c42f181b5197a00fa1acc1ef0512391c76785e91d9a0d6430982af02820dc21acc2d91da50ce601483390032053a19cc0291942328c029809b0d0e3b2c01fc207055a13143db803e80630ce42fd835903de0ce4018809b07ee00642ee43f7886217cc8844359867200c42fd8358867300c419c809b03de00a41fb801907f3347c21886e887ef026c01491c5068b375c0f784311c4d0ce6018809b0052053c76581ed086245ea018c0310bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x126c23281f3003207d2274c01b046111461b8872688733ce42f88f3c84631364040805304620fac216c477010a13a21f5c1ff07310f662289010873342942f890aa868b42742f89098851f11dc04283f0846302040edcc030bd618c20a7c0170bee35c2040c4d900a61acc04082eb051e0b6400d81db029e0ffc05284391c8e09a46ef895102e60f646ef83cd1eea117c5b2414f89b20bac147801b03b608c4029814f099e002c00c85f31a79053e147801b044e053a118c3cd044e0b6404086b300a6053c1a28269085a254422f8949003208c21a2c053079a020435984a300162b9431c826912ee27042168de312a2117c8fe41db8d660d147b983ff1ec20e647238f790d5a076a1a2c22700a60d141f58511099e004c2814511844e006469743eb80a612c42a48f1a868b17b42f98f8e85b70fac8a1428f89b21acc28885130d660b6c29189db01fa1acc85180531d160a3c2a49010851f428c85082ad0e660a3c10f876f068a196c853452385b617cc5df86b300a63a4c4ed90bb0a4640642a4c00b099d148e85c82ad0e660a3c10f876f068a196c86045118d661444289cf390be63cca288c6b300a6143428884b1176d144602985f3177e12c62028c6f0eca135426884b10d1d143684884018be642621ecc2370cb50f261e482ad07b1076e009835b15a210040ed43cb80aa11dc0ad83cb056a08942a380cc89b313642868f4b0bf23e64359866a8a1b143426c827b0bea1442286c4d90bea144c286849e8a271acc288c5f31e85136626c8b8f00361374359850f8bf2431226ec5fb214913662fa84d900361372286c47700aa065c274c421056a212c221854706ba033427a870e89bb17c483f44d980361acc61544b584ce04fa0fdc1fb23710fc602a8477056a15e421083f10a8e178424d835d09ea134c1f984090a460334425864c895f17ec1f0449f8be60f8224cc5f121c1124e26587ca89230fcc2a381a48913002c4da44399ee63de434d8e4687d717a48a043e188722e0c2fa918887970f841f5815b001a10141f983e708ea0f2a242c15b07d615b40e8447b843e1ccc38f8ed085f30c4c17c445780363da222ac01b1edd11461568e8a887317e45c144198c9635921ffcf1d044e3cca1fcc5c901f6157c4ff42d185a20e1c17683b706950d8e06c856e85a30a841b182d1075e0d2a1fbc1d109d20c7a1ecc2b120350f2673682af1d290ef62f685fb21b501b606c87a505820bbc1c382ed076e01b449b43b581be0c8a1ccc0130f1213641ad8ad1092e076e1f786588117076c04581dc807b08dc0ea803d14ed0e2e2fd85f721c10e062f985f723690dde2fd85f30bee442a1b8c5f30bee41ba1a0c5550fb20d0493287970d3d0d4627f831f0d4a2054097835080ef015c19e8077121a1fc21b4c5fb0bee41fa0cdc00f03350bce06c82f2853b15a414e4359889225ea1a8c4ff08710d161598768809716f4025410980a6042219dc44109210ce624f859082c713440b142f1947a19ba169c5850c9d0a361b483fe80d30364034428b8b2e0cea141c577095d09d6224861c824b144c092422d8afa256a113c1c10085039626380e481bf0bf406f420f802e3cb20ffc5f70ee5079603b847b071e0e02025c57b009627fa0f1c01b1e3105562628450823b010c2f9905c81c3047401480432096024481e80031cea055400d89f71e3a04dc82880191aaa1d9426090550ad617d4829902501c217a4827415580860474014801b10e90476021811d0be639f208ec11d02aa006c0f18091008607942f9904283cb000c002804300521d940c084050afe07940c58bef035e0ca40e4851109b6084412a80c907e608a42308597027d07960018043005204dc0a785fb0be617b4815906d20ce0ca4070906a83c7010c0148f1f004240fc3b29061098241742b585f520be409c82e80cf000603842f4905a8393000c0ff41558086006c0a780d10be640ea0a7c5f31e49047602180ff803216ba063c01b1a5d01fe81980d11e35010e03f8043005204740aa80c722d64394040818b0032006c7b980d31d96053c0f2917a8103035c04040c782aa047402180190036031c09b89d701fe020410640ff826e275c8788daf1efe47141a181a302ca1dfa063c04300fe047400c801b0052062c0e4820d00a6078c0038339055a083c06382d9051e1ddc36385ed044e08b402684ff097613042f980fe845b00546dc86a5047608b4080422789fe082c25d40c780a636f463780c722aa13fc2e284ba841f006c00c8d39238a3e346f081e585b216e20f1c0d303c507262f9918e82ab00a408e85fb0df1047613a820f03ca072408e822703de01fc0148e9f01021a9427f853f0a92491c76982d90c2600641578d1f02aa3b4213ac1c9023a006c0148e46841f072408e849883cb010c01481c9023a3b220e4c1c903ca1a942a4855509fe089c29f8029248e006408e81ef00fe083c16c8613055e0dc42f981551de5083e2f98ef483cb047400d83588393047402185f31db50476113801b03de01fc01482ad126618643a3874d0e9646f43638775023a07241078275003212143ec828b03160b4c141828d03ca014c286428b8976045c26085ba84eb01fc30c80291ef5083e08e807f0c32010c0149170839301fc0f789330e961dd430c82ad008600a42fa916f090a1f640e4411d80fe) (ReplayFast.packedGroup 6 0x1daa037c04b01a613fc25d820b097e14fc26984fd04aa0fcc24e849702ee00fe2f9803e80db012c06984ff0976082c26086b300da01e403480c701fa089c096806f0a3216ac2fa91770592369a096c5f520a103f635980c700f2307a063c04b09fe034c35984bb0982082c036807900d243ac872907321da0b241138d7700de409203cc5fb009613fc06980c700da01bc03c84bb0982308c2f9820d2212441c1648d7e818f17ec6118227013b17cc81540798bf6012c27f80d30976082c36d40778be6159a035d0990bea41c2023c04b01a613fc25d820b0c5601ac0958409022a0fcc0d4809d05ce0bfc023406f8096034c27f84bb0416002c355800680db012c06984ff097612fc29f86b309a613f412a83f3093a125c0bb810c80d318f48a140678032355202fd0a11aca404484883d904dd012e02f804b090a019c034805f0096121426c80d905561ce402f84d900ce0364155801b029d01a65db834d1e65019e02f804b0eca101426a84d100d20954205816307e5012e0638067009601ba033c05f00ce01e406c82ab00da012c0f283eb0d0a133402f807900a6269c005809701b2471411e801b1e52394c5988f9a80cf012c03380fd00df006400d8d3e80db0a3c02f804b00da04b4266805f01b20aac1c0406d80960a3c036801b1e9e17d47cb406da0fa17ec854404b80de01b402f80d900ee01e40c384fb09ea0aac13883f90312012c3e98a55004501b6036806704f6031c120805f00da0d041bb406d80ce031c02f80d900de1e7c03681b703e605741bb8240836f019c0db806f018e01b435981b9003634dc7b98e47143e3de20dcc4df0036031a036c05f037201b2033c05f01b201bc005806714e6071e1bb83e0818f017c06380fd80de091492b800b05e609ec799805f038e07442a980fc838f071c07e424580be0364037879f05de0c8c179806d03e60b440aec4fb09ea036402a847714e609142f0849b02b90bce17782f286470bbc35982d105e70bcc190c5fb1e590bce2fd841a8373017c17981b903a10bbe02f80d900de002c0338a7305db0da485585f920e5071e27d84f500be11dc14782450aa603ec4ff41b7836e071a0f9c1d1063e0fdc29e846b01f607cc232406d81b20b0403687a505de0c8c1c38628836f06dc02f80d900de002c572806714e6030486a4271858209c403641f783a20bcc1fb41b7836e071e40581c68373017c06c83410556164c16087a509ae0004177838706f61a0417680b1077e098a0dbc05f01b201bc572838b00cf017c00589a70b2603640fb82b900ce06dc18f862b0a2e1aa20dbc00b03ee0ae406c87c3134e13d41f78063036e060c06481b90889071e02f806f01b2071c3f4800b14e642420e3c05f038e01bc06c8ae50fd10b7600d8f1c85a33594129c0171e65061e02989a701b20aac0e8831f0aee0794172855f07e60c84446828a827717dc00d80191a8101be037813b00be036403c82ab030e08fc00d873e830f17dc02f80d90556006c394413b80be031c037412d81b20aac1f540c781b20aac1f5807980a6269c23b846307ba07cc32b81e50a8e16642f0890700f2126c1e087f88103006c39c406f80de04b4257813a80df020403780c6827701bc1298080818f089c00c80c68103017c0408187025b0a3c13d805f01b20b441b14081810204b42fd8f32825b01bc04085fb176d0206796841b00df01bc040813b025a07cc2fa85fb20a104ee0f9813b044e17e42fd823e8277089c0f9849f003604ec87440c18bea17e48b2408180de02042f280c0847f006c7be40c18182065c11ac5eb22150206359822706fa17b400d83fe80df020403781f380aa10b2037c06f0337307c839406f8102017c0cd81c70bf63a141b4900b01b201bc04b8b3120f61ad401383b509820a84153872283c717ec61141c78bf641c20cdc05f01b247142fd8df28103017c23f8081030e076a040d0730bde428a02fc05f0d061364029805f010212c4042834e81031364040805f05d6066c0e3808503e6014c0058ae5099e1b2c22f81230b5a078c31c845c83c73d4c889911522220b743e4863714e1071e0298f2f2102182c0058639099e421a0cdc1d50336003c11a81c70b52152c22e41c7a102152c843408580362ee2040c08100be078c26c8053010a10b4040805f0906089c302408580be13640e3839d079608fc029847708d60ad42a38085019a126c2f043cb847e0f0602984b108ee11ac15a85790a8e021423280c90bc108fe11f911e873b020402f801b0ea9071e26c808100be014c0e38bb9003602020e3c4b1238a006c7ad81c71ea5020602f84d900a60204216835da11217cc841408180be42242f4908680bf1364029808109d2017c00d835d099e002c1ce435d80a63e441ce84b1001618e47b642358016014c11a80c30b4507ce02981f280bf13a404084d900be014c216801b1f2e17cc7bd405f89d2020426c80530a0611dc23582b50af2151c04285e1084e126c1e583f106ba1194360801b0782017a281c0810a063e442f68f7a8a07006c274c08109b2014c27486b3085a431c2f590bc89d342a4118c5f3218507d685185f3217507ce23b846b056a15e4216854704f6178413483cb09361192040c4e909b2020402981f3085a1ce20f9c4e90462136404080530e7211dc23582b50af2151c13d85e10796)) (q (ReplayFast.packedGroup 6 0x31c087803300422b9473a9051209a0ca42f490530282413a087c2270262089c04b86a30be2131476740ff807e4152063c04701ee00f439c803f07fd025601e806700d2025481e8ae504da0b6a04ac227229217c48a14069807a0254848806900cd02560338095007a011c07b8f3300660084854839913b642848518141214e130c05ac2af0cee1d8452280b50ffa04f436380eb1d1502a618d860880d300fc8084067807a02bc03480c70152019c02385f5007a45dc8c380fd86523b3a033c0a90bea00f482885f5008e03dc0198021007a04dc07e806707c103f601e918480cf019c33540a9808e00f487280fd015243aa07ec0330042409407b8f43026e0f84033c033021a019c35a8529076a190c34b82810235031e01e80af044e0f8205ac73d052102be01e819a8153011c01e90ed01470b640f38e9e812b00f48484047807a00cc8b785f10bd217d48b9916d21c6427c1138095209500f6023803d026e05c403c85f30c0a089c021903a80f317cc8444047808e00f403c8531001a101409b80a307ce060426085f30bda109c25587bd0f7e1f1440087af0dca105c23383f309d625840548453053614042d080430be60204113869f0f1a41b2054c023235e0b6417c8cb8814714c40068405026e0f9c0c084c10be607fc0378427095642e486184530f7e1ebc20b846707e60a6c4b08501027e3ce438390c080f3078c298800d080a04dc01983e7030213042fd85f308fe0ddc21384ab221243fc11387bd0f7e0b6481588010f5e019c20b910708ce1e9c05a4047807a04dc03c8043006603d2021c40506b6203c2bf800d00a602541348461033e11cc1e280c9021d00fe0198ae5012a149a01ec043007e00f4023409b8be6181481d809b211100f604891c50a6200cc2f98e110a0e00f2023c03f006608aa021c435007f010c0238531006600fc01091c515ca17ec2f9847f06ee3814217831c807f010c36e8095007d019e03380270d6a0a9c21e4043808e14c401980a30042471402180530bee17cc2f680a9006211448338df1072200f2018c031036a3bda054c5f300de07fc6fe9019085e02ba021c5fb0be60ddc815804320f1028e2f980fd2132010c8214047808e01e401980f5012b09b45724079806617cc025811d2161011e019804680cf009c0be826a809717dc2f991a0808f17cc2f69196807b10bc37f4039896a009a019c04b09fe00e418f803308ee11ac033829907e500ce025803900660254019804b007213fc18f81d1007a031a019c04b007213fc019803d025e061c1f040398096034c27f8039008e11dc23583f3053212ea023c0790066011c0524079807202a2023c0390096034c09b804700f2004c07f80a3000d011e019803d0bae00cc01e8047022a00cc01e8131a30e17c48c5412b9b4e17c46d64079807201e208ac451012e17c48bb86191d9d025e76a861922f900e6033804b09fe034c015803880cf012c27f8477056a12442354033807a012c27f841100ce074418f8033012e031e1a8828b1029025e019804b012a019a019c0c7009613fc03381d1063e15dc208803d025e00cc0fb80968067012c27f867d061e04ac019868e818f012c03384ff082200f409b8351030e0dda033c03d018e019c073c5f70be600646e540a3809613fc05180e709a20cba07fc04b01a613fc08a81430cba206c25c40a9809613fc0d180510cfa0c3c36c830105ce0ec41c78387016202a438a849481fb17dc2f99164807300f435284bb05ca20541f981ab07fa199c094803902620b9a063c04b09fe031c015c1a300a219f418786d9025200ac173838f0151031e02580d3007a10441bb80c723f103ee763916922ae186482440c7809613fc097803d01a61a9425d82e5102a0fcc2e0840f07f902560d1817480f300f402580d309fe1a9425d828b102a068c09a406d80a60c3c36c8301121a0b9a033c411008f0fac01ec04b01a613fc35987d9097e12ec29484c1041601b402982ab007a029403c8227012a011c033879f0c5604d428e83f3014e087418980c722363b2c710917905620512063c0191b5636a468f856b1b11011e04a804b01a601b41558046812b01e402580d30d6613fc25d803d097e14fc26984fd04aa0fcc203849d092e05dc00c854080f3012c06986b309fe12ec105806d007a01e415584c1214242a484180c7214e03ec5728d651d160ac404a40fb807a1acc02584ff01a6031c85390a9214212ec105806d00f20aac2609011008e1062063c04b01a600f427f86b300da0aac84184bb0416130425f853f09a613f412a83f3080e127424b805f14ee201203cd091044e40f4572851a807b012c069806d00a613fc25d820b0d6600f406380fd0f3e2b9431580fb05ee156453b807881fb031c01e82270096034c03682ab008e03fa063c03d0096034c27f84bb097e14fc26984fd04aa0fcc203849d092e05dc03cc0190d7900f602580d300da014c27f84bb04161acc03c803d0f3e18ac07d82f70ab229dc037403d80f2012c27f80d3007a01b415584bb0982011c2f99019218635ac860864b217101e602584ff01a612ec25f853f09a613f412a83f3093a125c0bb806f8be617b485d403d8096034c036805309fe12ec10586b300de01e431580fb0a3a15641f9803d007d01e602584ff01a612ec105806d055601bc2008227008e) (q (ReplayFast.packedGroup 6 0xc42fb8dce80df00642fb8411051200c41138dbf0c3234aa033cd9f0bf235d2032c411051200c4031c5f31ad5010e196820502cd00fe07d8019006610441448031007b17cc6d9402b807a00ac01d9083008600fc01d80648087006c530403f805600ec841802b0076025481a403b8bf600ec01f8405101e0d6c2bf800d0056010c0888170808700ec01f802b007a010c7e3403f80c600fc01e802b12d2019c4749039226244bc11380b32265019e019802b00c600fc0708604807f00ac01d803d0cc21dc201dc063005600f401d83a9012225a201dc5fb007a00ac033800b000e00ec028802b007a00fc7e3406780c600ac01e806700de02441d4406f807a00ac033896900c5019e0158063013600cc81b82270bee44b2031c02b00f100ee7e88057219100ae01e8031014a00ac005803b080a0d6c40784c10afe0444037809700ce001406780ff00c6072405880a301fa2d7a051d0ed21ca2f8c38390ea812f002c05280330d9a4952037c03b080a00ac005880f06b615fc01e8031014a04440cd4067806200ac032c00b00dd00ee018803d014a00ac01d8033018e008406783b2807700ac005803d0062029492a803300424242015c03d00620294019802b080a00ec032904b209a019c8128097026603844fb84c120aa415c18c8668812f0034037c03d24aa0292033c057035e0b72032c03b0062028c01d822700560034202803d006202940198067035e001c0f4842b026603fc2bf82d70c4e072423084f114a2038c505847b00c9019e113805707c100ee0158405007a00c4052806f0cc204cc06784c121520f646038f32805700c404b90550062025c81e803d014a00ec03380c9006639d426282d900363c7401584eb09f212a450887310f7a1f14153905310021b943388aa70cea1adc82b40a38bf2028a064c0332096089c5e34067807600c40648097207a4154018803d014a409401980210292413473a803300420ca4829806708a1025e018803b012e089c098409781e2089c074809681e3089c30c862f012d03260198627209500ee01d8031183d00ee064803d006203c405280572122309461090111d16131485285810be200ea078c03120e50326018806f8066427a018c031019201bc006803d0cfa010c2cf406f80620324037803d01e217ec202835b101e15fc00681150222018c028925501fe0724058801b1e9e3d1c72083291e99045602182a881e300c4064806f007a17ec202835b101e15fc00680f1022200cc514411180ae139c134811081e300cc33f40c9806200f406486af001a19f2064c5fb00de00c401e80c881c700340288007080a04cc260842b01fe15fc26d801b045209540d383f309d6099c25481690f8a0c4c372829319720a441d182ad17dd0326357800d0be6020401982272056419402b80e1000d01be018803d0192038c2fd806e8163014426d822904aa069c1f980b104ce098c1d6838914a205a2037c00d0be601bc2739078819317ec01e855b006203240d780571845032607d803d0ab6045402e8031001a101401982eb00a2001c21581330afe032416683c909c6191429083f30a2a03c42f98f38819310140068051000e04cc260842b0afe136c108825501920fcc23080390bee431c74c8f3d025e407a08ac03d0ab603ec018800d080a045409980cf0982046c6f68dd11bb637fc097c2ad180d046e20289e100dd0456003814900ae37ca088c46101ff173c24d821081f700cc2f990b0815f00cc83a404d806600848e1404780662f42018c033009a008407d80c701fe00cc026802101f602bc023837700ae17dc2f9803106e1043e275806c81ff00cc057804a81f702bc01e8600818f002c92a40af8066013401080af0016001c0288033009a0084057800b000e00f4029859e815f011c026803d0d5e00cc08e80210292089c2f985ed02aa006c792802b09d61c0c2178df0809b17ec02680af008e031c00585f721c2115402b928a818f011c02685f701f501362fd80af008e00f402680c70016436402b8007019e07aa063c22720810136026800b018e015c2738007019e03fc2f4845681ff006c14640c7809a002c0288007019e1232026c2270066047481180e1009a39cc01980e1044e411c1948067208902be01e80ae816b07e447640af8ae23f8a023c5fb0802011c1f5803300420524611805706a6001c10f800b00ce1f1c1e483d1085e1d3c034c5f32031019e1a1887106a60e0c58781650d721a52023c401007a3ed42fb8fc5007e062a01ec137007a019c0238069206a447c02185f5219501a6063804780ce0034202803d026e011c01980af00d2010c8fc8133098202d41138131015e00cc01e804700ce04dc0348043001a47e42028133098202d411386a3012d02d682a904d0d46038482b40a3844e02d2034c0af00ce00f40238405001a0f84264810d08a60f941f38069014603f62fa917701fa4612051d0e5014643aa05ac097231502be033800d080a00f409b8047015e010c8fc842b026613048549011214a17a41cc90a308a601a485380b5214101a62bf84db02221ad411483f30b2e190a033c03d00ce443403480ff007e40d207fc067018f00f48418095844e175a034c03d00ce0714865406780ce01a404a803d008e043c07f80330042031c572845081ff00f407f40c7807a011c0338069012a) (ReplayFast.packedGroup 6 0x4c29c801e8113071c0238033007e03c4027800b0181013e00c81b0808f031c0078047058210dc55a81dd048605fc186820d0a11011e0e38047018e089410880d101aa06ac027800f018611dc37680ad011216f452589d503b908460638649038d031e0e380c7008e03ec082c00b051229cc048801b0209031e3ee81c7008e17e40638019019a367a0d5c0911015031e01980130356041c0b480c682d70f940b583e8841b171c28f847d15cd07ee2fa8f8283d300cc00c821083cf006468e41c9803234820d3c2b91485046e1608705023606043b282e90879046e0098ab505821c1413f84bd04060ebc1dd811b053d061e0198019030d037606e8216829b060c10481fa827f003c0a6411b86960edc1a582bd034d0236024800f042602340c140a180ce00ac07d80a100ce00ac019800b027e046c0e481e7123e033406441e7801600ac0198a7308ee0ad423586d101b5046e00d811a83931b7c53940c1818229ca09fc067014200ac0058a730042126486e411b8066002c244844f017904461f483e7081a0d9a060c07901222fb205ec1c91e810286033811b00ce00ac06080bd120a17d470c8ec51fc6458c18b87910eee028415a40c1818202f6033802b0016079a054c2050e21019e00c80671ae617d46c84067803204fc03380a91aea1bcc0de8d768153019c00c813f03d217ec0de825880cf00cc00c813f00ce0834009801b1a6235e46858d1b1b0a19f40d58d43059e02f41d380a90a6605cc260811112b106ae53980bb0cfa06ac4f982b4844713ac2c740ad88ee0e6c056839506ad074e35a8027040a1c440bb81d30cbe147c27085c9050d06ee22481ba842b00040018248827f0064019813f1af2346c0668076827f04fc10a85f51a4d08560668033042317d46d9420d8032082e2fc85f51b95081617b861e840311dc037c0590842110c03741a787720d9449f415582aa3e3c2f88f92829f053c0d341ff924245642f8915e83b308bc0ec8279042905f60fc8053043a05f410c41f78122470a0f9c02b0a3107ae01585a683d317d46ce41e7804229ca0e8c02b0a3504f61a1813c816b094405a41cb812229ca0e4c0911e89071687285ed21f906e612b869e813b17ec04e41b7805610720dac019027d01de03b83d4829b1164123808f149a186c0a68202812f16fc04b41afa33e17a48cd41a9803619aa0d3d1350be244da0cfc5bf08f202ca0ccc48b234d065e2cd82188313006c6a041879b6217ac6db417d845e0cdc0c1411580660452063c15b018d05d6009846e82e30d5414e4159840e05620b7c0330a4d0086019802082d311e432841678afe0a5a0b1c0cf0d15057601290188137009404d825a81e3055c1ac82f101e20ee44b1407980f217d424c415981ea2cb2074c71301d243d20aac5eb0bd23e62078d205024203c20a7c5eb0bd244f20a4c3bd21aa17bc8a040b18cda1dd405840d381a615920a3c3c708262caa0a2c05b079d02c63e0831b0a662a5c0588292828717c42f98dac828317ac2f48dca827f17ec12c413d8aae176402c88eb02d902de6c580911b0d004600280b7089600442114137804a39f209ac5df0c1d04ce013826b09820c4c4aa41318a6206ca062c05b0395028629480a0807f065c01f408d818a0232097c6bd0a8104761ba8b35045a1a72088c95d07d103fe01386b5023208a207ec4c1004e066437a8ebe812f153404b40f184ea0a1c90240e98bde465a070d1150bea4322064caa913c901fe012906e8097012c8b985f122dd00fe2f2803f220501e68b285f921b900fe2f28234805f01542e084790ff500960198025202603240788025807e01e4017807f067e009415580e106fd01fe074807f005d03a62f9901080f301e42fa85f3204901e603c807f805206f4074402f81fa01e401f8289005e1142012c0d100a6087410d82a5054609841708024805f014c08a847701f603a415a86c907e6251c2ce839b005e0adc048801b00fd03f603c81e5007d03c62f89062819b01544bf40c788ee015407d8225019902ee23b80fb044a02ea02bc36f044500fe0198057007e00ac01480c701d311dc02a900f01d2404a063c11b007f03c402b85f3007e03fc0638029056a11ac6a69015201e03f4294842707f60bea07fc1bd018d00fe01f80292025015e01980ff0056015c81b8e710bea408402d8111023703ec015405781fe00ac02b805508ee03ec03c83dd0d92251c1f9859d073600bc8fc80210be2412201fc03f209504560298477056a11ac364894707e60a641458ad507b6194202bc5f100ad04464bf903280af01e407f802b00ae418c741811112fe4122088c17b109d03fe2f8848e8087015c021816e8077104401d40fd9cda131480740fb880a1d940ad815881e3354400c900c81d31894736406f80de0632016c4a5096600b2071ca690d3d0326014811d2095031e6aa8019202102ce23183dd0a9e0d9a058c201028d028e15f82a081370384832409780aa11c42124095863614cc377407980f241bc2fa903080f317e42f8902a80df1fe4192406580aa11c42ef8420806300c411881ff0e5601942fd85f3007e41e403790b880cb1cac03285fb055a10442f985ed21722c5c3a5877505220c4c860803320f242ec1c1826a80df131c1568411148a1d8429887ff0ab6015c2d8403180de006411384110512)))) (q (q (ReplayFast.packedGroup 6 0xcc027803b017e03248cc80cd22b5032605b804f007602fc02d80c9001618e42f49160819317a42c640b781c2032405b803b01d203ac066915d06524542075c2b1056a033429488e10bd207fc4828fe281d300ec05b80c901c20ac426382b5019a14a470d8a451c2d038606480b70076007c0668916819300ec063c04f017f004c0df81c301f6054405ec033056a11dc0de8a7302d21ed44a340b7807602dc05e80bf099600cc2358427035e0f5c16c8bbc817f00cc8a685e9229502f6019801f013102de01d80fb037a061a04cd1270bd244a2022c01303fa15d402240938616075a03dc4cb007b0ac401e403b8116007c01d81f3007601ec02780930996026415880a5007a02b61898504814b007c00c802b025d026601d801f036d024e00f81d0807b174c14886a10eee024c52a403b8076007c00c85f30056371a01dc07b0066013c103801f015a02dc2fe8237014a006401e85f3013200ec6ce4099898e0ac4217845b0e460f5c3d0879d0dca19e404c8756807b006400f803b00790296019804f003e02942fb8019017a116c298803b1b260d4c6a240bd8076361a052c01f0032029205bc01f003200ec35e40ad803e013c05680190be602dc267800b1a2502de00c820700560c0a056c01f003217b405e407b815a01ec00f81f280f702dc00f80ad017e031c03d802b14ad01ee01980c9098e0ac400f8013009e006c02980070bd201ec10f8be102e647cc21d87190c062592064c01f03d5031e05680331c3e38841948e26817f007c0db80ad815a02fc05bc01f009e004c05b40bf8be617b48d640ad803e013c00980b7015a0ac400f8033003602fc26385f70bda006406382d90f9a283c3bb876f0d8e18fc07586530caa06844478124818f00ec6e1409985aa026414840bf803e17b401d85c2817b00ec68840ad803e013c00980ad016f08dc2e68175149a28d416540ad803e00642f6803b1b1d029601d8d8a813305c432a408b84d2013a03dc1751461013e027807b003e02841d582250132247a03dc01f009e01ec1d5887c80f701ec00f8033219a013c033800b01f6072c864407b8116013c019807b0756007c03380a1001603ec75981cb1d5d022e027807b0756007c050808b019a007c019825c8117013c03d83ab003e028403380fb01c101ee027801f00f60284045809980421922045c07b003e02840278035123d021e7b4844f1fc501ee019808700f60f34027801f0116006405b86488117007c0b78564811305bc8e14087803e01ec0278067001605bc539407b803e01ec2f7911280f7013c01a801f00f617d488a407b803e013c07d8066809f007c020800f009e2a640478247068e0c14165836d00921ea2027c07b009e0104007804d0291013e03d804f0082003c00f90c9006607dc866407b808209cc027801f00f6432c8758e9f0066438c8768329038901ee020801f007604fc0864047808e1ea203bd10d01224462027c0410bf601ec03b8a99003e023c18282cb06da091c0078049009e020e026851a80f701041398077803e00ac2fd85ef14ad013e00f841c809301244844047877e0d1c0454041803e00ac033401f8066011c044801f00820cfc282401f8582013c05684810002001400f404f85821ad432f8027086e1c6c13583350656013c10287110866074c55a404fa3ea0c3403d4041811201dc1d5804700ee010404480830016013c043810503961232043c0470112020c02780331452011c0448083009e00cc00d81fa8107020c043801900ee03346948055011b11dc3584087806607a45e24083808207c4020804700ee020c043880b01a21f0c0c280bf0066139427685f51fc638648b08ec522a6458c0b984c70cee25ba043c04100661fca03bc047011201dc02780410066021c05e8047011201dc04380410066069c3e1814d066a111415182a50a520a9c29a86a106f203d44c48b2721d5013e0d380d1009e1f0c0a640878082032404380910ded021e03b80470112069c3e180e9029901f63d483b1011901de0da80768083011c044803300260104224853902d6031c5b886bb088a082413a4041808e022400980330232046c0d3845304e606043b284050982198c043852100820a6c1f9807d0132160c08391cb066a099434e86a10c2a1c1415380a50036137a052c0a51d3e380421d90ea81eb03d4871411b80ee04660238089002600cc0da81a703021d9420280870a4201f42c180e9809e06a2064c03302b1031e15c83bb0541022602380c701920cfc29d805b0112240400181d9023206e40748a6908c5046614f8ab514d611a2074c089067e06e42e88a750c65032606480c7023203a4066891e81d300cc0744119818e06f402340c7808e043419f8089018e0b04151829f0bce0014001838f03b211a455a40c7808e0434044833f0372031c2858a870231031e1c9839713b2032a044c2bd04662c22027c335009d011e0238089046e09b428283270572075c17f82a0818702440ce40c180360552044c0470182069c091805305ea060c0fc80888183011c01180c1022902fe15c82e1017d03060f2804681130ccc10e404f81a20b8c15240478112011c0e38033009e002c00f80d1018202b405e40c18112013c005801f01a2011c01980c1079a02f600d80bc8183011c06090db0bd24372060c11b0111013e023804e815b) (ReplayFast.packedGroup 6 0x82c0d84031806200ec83c85f30bd241cc83b807d02f641c203ec0af20f217cc83980cd1d0900ee01885f50bf217ec2f790c5214a42ec01990b100fa4264048803b238a01545398dfd00163a4c80c822103262c9446781cd09e6430203ec5f50bde42ec2fd817b214900ee26084c3011500c66af85f51ad5007e007822705121044015803a801b003c1138289082200ac3c54001806200340008ed51dee1f743068ead01e2016c03e400d8062007c0f780b722fa05ec0cc4001801a00c40798001001a054c20183ed007e02cc08a4001803e003401880f30002029421880bd029d029605291b2817b00fc05cc1e50229000607880b9000201f2006c405003e003401880bf0862031c05e803f02f6071a063c00d080a00ac05c814e817f02948c580b9236502f6006803101f619ec11f40318be6007c1bb80310c0a006c7cc801901a2049c6e540b783de07b46df407d82b601f205ac00d029502a6014833f00ef001c0ae405f9202038c1ee40478512011c0548f14808f02d4799828900be0234190802b00ee011a05ac08d02a6017e21c805f1e5a02d479880331e6a02f479980b703aa08dc6ed8353085e3bfc298875300ea3cea05ec033017a020c04640bd80663cd4798809104d2376c71f84c500b63cec05f873b056204f436b91f31dfd02de79985ed1e6d02d678a82890153001c796805f8bea3ce2003c05f000e0d7202fc00713b60fac0158031214600c48548033213e3a2c156805f0152429c26380530b621ffc3b090a0815300cc1c1855b09de04cc6fb405f8066427c0e080fd00bd022e01390c0805b00b405b4041a16217a485740399a3203946b640158892173c090833b02ee138a003c05b000e15840de8e87006642144bf9080800f00cc02090b10be217a485b90af037a00cc74682ad038210a40c78fbb1bf2022c37090b500b6424c010847708d60ad400390ad002a051c0d283f3216613e401c4041808208944458099018a02864128e92813342642f49096811b3cdc2f48f3880cf3efc2f48fbc8083019c0de8040809f37f42f48dfa8083019c297803300b601046fa8fb7213217a484b808b0b9e15640278e8902ee1f7c2c08173084e087c3c0408b8dc204d2020c1c100ce14bc370803300b6008406280411d2639642f480f71d2238fc5128481004e2d6c35a82c7060e037c1418116811335a42f48d6a80cf016c0ed8067068a02160ad80f100fb0e94114815680cf03141ef404f8382016c1e489f9008216042d886c7032637d48f98fb680833a542ed8e88807700943c5401f80fe003e020803b04d20eac007801f0112089448f404d9db60244762403b808200ec00f804d009e019c04182370116240c15a846b00fa057c22183a10735020e11b81c3120627a402d87e7090209f416183e280cf08dc045890300b609b4252827b087e0ee4054404f803e028401d8041009a007c033817b009e020c74d80851d5d020e019801f007601040268067009e05ec0418085019a4332042c00b0066010400f8a73012217e48964083803e43242fc9116809f013c1d8817b001600cc35a80270106281c21e8543039e13842048854810703e41c68af2809f002c02780c6809b01040268083010a023404c80fb033a00847614099809a0324046c04d0082021402d808d001603ec075408d809a00642f48d26810b02d4041c04d003e3adc2f48eb8809b0104041809900320134010819d006602140668db0810b00cc06685e91b65013601d8099009a023401d80410132013404283f4809b010401d80db0082026401d846b017a0454169804c81b703ec05ec03308d615e40c884650b9e0c22042c6e10026056c04240a58bd217ac8da4099816a020e00f80410106029402d803308ee02643128916814b007c43e4085883e08a45684083803e010407d815b00ce004c0df83a1017901f602d89e906be097c054404d838608cc0df8441033e05f41148367058629b433240418076007c015804d008202940ea807700ea0064095407780260382020c01f009a0104007810d04e601dc020810d04e6003c00f804d0056020a03bc03300ee470a026c0db003e00ac01d804d010a003c54c808f048e1bf452682c500f9021606d801f005600cc01d806701c2004c0e980e6809b036c0748273010a0064007801f0056013440440e981b6007c01580330076019c070801303a604ea070c2370206139c0ee87a9050a0b141d882790fbe0d2410b40db8032007c01586bc810b007c0158084818f08245cd814c81530edc1018178811b002c0464075846e009c054826d046e1f9c26b80750e2102d600f80a0811b048c0278053011a08cc05a408d832e0772027c1fd0f4500ee0278269009e036c05f805b006600ec06380e1011a0d840748ec2811b0384063804f01b6016c01d808d001603ae31c85e91d89023602d81e70bd2023477940e988ee121a070c0c7003e00cc01d8eb307a600cc01d804f01b606740e440c7818e036e00f803b005613dc01d801f005617cc00c8d26819300646924047846e00ac00985cd008e251205bc05b1402154457a868d0d3a059c0b084b6812f3b1c2f88ec48117048c00589e91206292c1f181dc808b070c1178233037e111c02d81bb023e025c06d80b50252011201dc08b009e00ec05b80bf846e27a4481825f056a0a5450340b7816e)) (q (ReplayFast.packedGroup 6 0x240158044800300cc0008023002a00c4001884f026e41740a280cd2085000e00080210062002401a802300a6005402480031dee17ac7758145012e013400d8e4f0022399c058879d08ee11ac36484a68023222c27885450efe00dc189852900da088c77a40038062008c0008021001200d40248053002a006c06285b10b021f14008804b011a000c08f81ff1ed2151401b8529021e12b2001c003019e010c043401180221592025c6d3002a00c402580fb03fd012e0a2808b012a3862024c015006246842508edb1116012c7fd831b0091012e76d801b1f0613c43bf8313009301cc0f7918e806b001c80c40218002008c0048031002a053c0a2911500663ae406691288003008c0048031002a17c42f48001226e051488b8021006644b2010c0cd1d79000600a80230be20084024807f006a006c00080d7019e012c021c53902a9000601880150be2006c156811f238a00cc02581a302ca1dfc18982910ede1d140e6821f13d2058c00085450086153c27c8064809700540188f89018a3dba01ac0150be2012403f80210c1a222c0198031002a18342a284f1004617c40048edf003639543bf8037062614a401a822300d901260048031002a0122010c5f1001200c400a80210093001c80f40218bd217c40118009006200540109137028a445c75e80150066033489640218046005401085650022222c04884a101a60302010c0150062008c2f8807f000205142f8803100a600540198477056a00d4364894707e616741cd8339056e00848ab8619012d00062f485f1006600048ce81ff019a183201ac5e90be200c400a8063234a031477d4023802a050401185f11ae237144458015006205046e28477022a01bc0c44023802a00c40a08d6b1b82222c23b811500de1a22004c031002a002405c80330062002401a8a73238a005402980888013017c00480151d9e17dc77b400980be00d40188053002a020c2fb804518de0fac22880232286012c7128009020208ec16f8049067a161a025c5f70062014c00a805d01021b8c019804b098a14cc30481b306264614518821d05460dac15d81f881030054011803109e20cf43bf80808107011401a803100a631bc02f801507d646248b280330096131400d8739238a38e421786ff0a5214c447d860080bf005402f80830066012a041c05f0be200d40188053002a020c53991c50066022623b82b50c0e0222041c015006636da02fc08300be0054306405f8062017c0f284a3006a014c00a888b14e611dc15a8089928e1b241f9859d067202aa041c05f006a03342f485f1002a020c6e2811f03fd020e0a980310a6e07944458b35010600542f8909d1c3a3f9c04482a105c21152044c17309460aec17e83050112139426380a48113373408f91668107020c193823903f22402041c9e901de240a02fc035002a0fac00a85f30be200c4029814318de45240418ed5098a002471480230946079402f86e312a20ebc1df81730112028c15084e5060a02964a581e1125502261708080810747e4018405f80a60c9c10e859b054500d606880d90006005402f803501120244041801b02aa052c7b4408d802a00c48048fe30bd605148014011802a222c00881fe811300d406c80d10512277201ac0d901a200d402f80150be217fc2f88003002a00c4048808300363dbc0a281548107076c0a5834480c745a40a291b280bf005404083ea806b00d4022c015028604ac2fb8dca806b03540188115002b018c0148031002a020c044805f06860cfc0168041011a00d4022402d84d200b202fc029151200b4020805f011b030c04c405f80522a2401680410142013c481821f001606fc02f84270a5215342ab811100ce13048e385d50955020e041806300520054018808d0a4a01da041c0830062018c076852f035a00a400a8077006614ec05d803c8107018c014803100b6020c1cf8076813f01e480c40838066018c01480150062016c04f80830a760cfc008869906e6093a041c03100c600a4041409f805200f4041c07902b900f6014853b0082024404c4029801e00a200ac03100c610a402d803d031e00540a280770a760cfc3119219073e04740418061013b42c404890988107016c1cf833f14ea18cc30a869103bd018621486990d6a185430889f909ca118c409809f010618844b689d1158e2a74030888281072b244b8888513a62a7c030c061027237a201cca750a1500560188063007a016c6a6809d1ac6042c2248af71ace0e142948015010603fc01c409d800e016c29d86230b6d020e19f8006807b00c4031805b062a08dc0dd82150016240c1cf8d631ace020c68c83131ac2131401e8d6c80c700c4029809d001e00c401d854900c50276018809d014a014c01d9011015e0cfc23685950c460e7c0c58e8b1bee09ac84f821f214e494c15984c7105502be0039010814b17cc029803b203201f603c846d00fa062a04ec031044e014c019809b005616ca031c0631ac901f611385951bfa11b419f862304d63a4c8588131218101e611380068077276c0fa4031806200ec0078029044e01e4096902480f300c401d800f044e027200fc227001e00a400f9024807700cc03e8bdd038e00ec03e80cd1d4e17c4756403b838e00ec03c817b007d01f601981c70bca00ec2fa85f900fa022e05a916480fb2f4406687dc8077) (q (ReplayFast.packedGroup 5 0x2004c007000600140238f2e800f005c0004005800a002c0064005800a000c00583eb000e006405740078006002400583eb000a3a2c003801104d209b411b8075214e004c007908280270044056807a800b000c00583eb0006002c01a8003002605742f9800b002201f403c80050555004e2f98003000e002c00a80110026006c1348075001237f47df8e930926430200dc5fb0006002c61340138bf6000c0058c27002217cc001826d046e4224007c33f01960374126400d838e00d4113800f00410026003800b0a19001e005801b0016001c007822700460094004903b001a4142003c0110016001c01a802b0026014c2674007801600c40038c26804700d41138021804a41442fd902a800f001c00cc0d10555002e02a80330016008400a801100020074235844d056a00642ae402180160214008401f8002007408a401988ea1052005c01f005214940088007001608dc00c400b803e016c008821904360e2405481090042002c17f82fd03ad008618380928017007c02d82190022086c054825f04da044c05383dd0d26002a00fc05500520044188819508ee27b4210842500d6109c29484870ea61304013907b0bea430200cc02902b9005600880cf002a007c00c80590046155c2978ad30042092c038833102d9008600f8001003a006401185d902a2016413b875e8033000400c8020805701a480840218062309c010846d07d500861f580150062008405790728043005401885f3013e309a00fc021003e000c018401f80020084015802d005600dc010801f184d0086482802b004100de0158037120a00860018020806f00ac00a8011038e14b4385926505c2015c29a4035984e00c62fa84dc805b0064176402b86a6008e0088001003a006c44582008037000400c83ea802b005400d8023001e2414010c0211819008e00884f102f9006e0078011003608dc1a983ea8037003c0cd800f03c50056028801505fe0c2c00d40218bea143a00dc0cf078500560008011011e0efc00e8015031a12543af4015802a0efc1d78262802b0044067823703ae0bf418383c280230044001801b002a06f404c4015802a000c05040158042006c0018011002a016c020802d0c4601da010c001079a006c0018011002a016c2518091098a00f40c986d5000e0574134813d009e019c5b4852a8037000c0ed4015802a17bc2fa80110bca00a485d4015802200fc0148a9520ed0046001803a8013003c11380530c46026a001c019000300040018015001e0faa001c009000600546b885f11ad50026018801100120002008c003002a076a005c237140a2952004c00b0629000e00780018002) (ReplayFast.packedGroup 2 0x80030be600140038f38800300340058009000600140088001003a016c007852f085214ec19f8623073e48644a88539013a01840d6802f0071003e00580090c0e007c005400d80060014000820f0006001400085f517c9002e001800504a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35046 : (runProg 6 (evenMask 217) (s35046,get4 s35046 0) p35046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h71 h74 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := (R u71 Z300 71)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have good : Claims4 f s35046 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3852,(R Z7476 u116 116),(R u65 Z20 65)⟩,⟨(R (R Z1037 u83 83) u116 116),Z5408,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u99 Z1845 99),(R Z6377 u116 116),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u53 Z2738 53),Z6974,(R u53 Z2738 53),(R u53 Z2738 53)⟩⟩,⟨⟨Z290,Z4875,(R Z7578 u83 83),Z290⟩,⟨(R u96 Z1241 96),Z5693,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),(R Z6528 u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7213 u74 74) u123 123),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z539,Z5046,(R (R Z7676 u116 116) u123 123),Z539⟩,⟨(R u96 Z1445 96),Z5864,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u99 Z2233 99),Z6705,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3373,Z7295,Z3373,Z3373⟩⟩,⟨⟨Z697,Z5191,(R Z7810 u123 123),Z697⟩,⟨(R u32 Z1580 32),(R Z6193 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),Z6826,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3589,Z7378,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3878,Z7501,(R u3 Z150 3)⟩,⟨Z1101,Z5497,Z1101,Z1101⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6417 u83 83),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u53 Z2789 53),(R Z7010 u116 116),(R u53 Z2789 53),(R u53 Z2789 53)⟩⟩,⟨⟨(R u71 Z340 71),Z4913,(R (R Z7606 u83 83) u116 116),(R u71 Z340 71)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5738,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2076 112),(R Z6605 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3158,(R Z7231 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z569,Z5068,Z7709,Z569⟩,⟨Z1489,Z5981,Z1489,Z1489⟩,⟨(R u112 Z2281 112),(R Z6757 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3424,(R Z7314 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z749 u7 7),Z5225,(R Z7829 u119 119),(R Z749 u7 7)⟩,⟨(R u32 Z1633 32),(R Z6242 u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2433 112),Z6856,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3641,Z7400,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4745,(R Z7525 u116 116),(R Z189 u67 67)⟩,⟨Z1137,Z5583,Z1137,Z1137⟩,⟨Z1951,Z6452,Z1951,Z1951⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z7176 u74 74),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z379,Z4932,(R (R Z7627 u83 83) u119 119),Z379⟩,⟨Z1342,Z5788,Z1342,Z1342⟩,⟨Z2136,Z6628,Z2136,Z2136⟩,⟨Z3206,(R Z7250 u74 74),Z3206,Z3206⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5116,Z7743,(R (R Z639 u5 5) u9 9)⟩,⟨Z1511,Z6048,Z1511,Z1511⟩,⟨Z2328,Z6778,Z2328,Z2328⟩,⟨Z3465,Z7333,Z3465,Z3465⟩⟩,⟨⟨Z883,Z5264,Z883,Z883⟩,⟨(R u96 Z1653 96),Z6289,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),(R Z6874 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3703,(R Z7420 u83 83),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z262,Z4774,(R Z7550 u123 123),Z262⟩,⟨(R u71 Z1188 71),Z5652,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z1974,Z6484,Z1974,Z1974⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7194 u74 74),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z475,Z4965,Z7651,Z475⟩,⟨Z1389,Z5844,Z1389,Z1389⟩,⟨(R Z2184 u74 74),(R Z6670 u116 116),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7278 u74 74) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z663,Z5147,(R Z7763 u119 119),Z663⟩,⟨(R u32 Z1535 32),(R Z6088 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2346,(R Z6807 u83 83),Z2346,Z2346⟩,⟨Z3528,Z7354,Z3528,Z3528⟩⟩,⟨⟨(R u3 Z944 3),Z5311,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6334 u119 119),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2648,(R Z6926 u116 116),Z2648,Z2648⟩,⟨Z3763,Z7448,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3860,(R Z7485 u119 119),(R u65 Z62 65)⟩,⟨Z1044,Z5414,Z1044,Z1044⟩,⟨(R u99 Z1853 99),(R Z6388 u119 119),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2749,Z6982,Z2749,Z2749⟩⟩,⟨⟨Z294,Z4893,(R (R Z7584 u83 83) u119 119),Z294⟩,⟨Z1254,Z5699,Z1254,Z1254⟩,⟨(R u48 Z2047 48),(R Z6545 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3108,(R (R Z7217 u74 74) u83 83),Z3108,Z3108⟩⟩,⟨⟨Z545,Z5056,(R (R Z7683 u119 119) u123 123),Z545⟩,⟨(R u96 Z1452 96),Z5869,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z6715,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3392,Z7300,Z3392,Z3392⟩⟩,⟨⟨(R Z720 u74 74),Z5204,(R Z7814 u119 119),(R Z720 u74 74)⟩,⟨(R u96 Z1600 96),(R Z6208 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),Z6831,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3613,Z7382,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z161,Z3884,(R Z7506 u116 116),Z161⟩,⟨Z1117,Z5505,Z1117,Z1117⟩,⟨Z1925,(R Z6422 u83 83),Z1925,Z1925⟩,⟨Z2796,Z7015,Z2796,Z2796⟩⟩,⟨⟨(R u71 (R Z347 u67 67) 71),Z4918,(R (R Z7610 u83 83) u123 123),(R u71 (R Z347 u67 67) 71)⟩,⟨Z1310,Z5744,Z1310,Z1310⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6610,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3177,(R Z7235 u74 74),Z3177,Z3177⟩⟩,⟨⟨Z599,Z5072,(R Z7714 u119 119),Z599⟩,⟨Z1498,Z6004,Z1498,Z1498⟩,⟨Z2295,(R Z6761 u74 74),Z2295,Z2295⟩,⟨Z3437,(R Z7318 u123 123),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z767 71),Z5235,(R (R (R Z7838 u116 116) u119 119) u123 123),(R u71 Z767 71)⟩,⟨(R u32 Z1639 32),Z6252,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2437 112),Z6860,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3656,(R Z7405 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4749,Z7530,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1141,Z5592,Z1141,Z1141⟩,⟨Z1956,Z6462,Z1956,Z1956⟩,⟨Z2958,(R Z7181 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R u71 Z386 71),Z4936,Z7633,(R u71 Z386 71)⟩,⟨Z1355,Z5801,Z1355,Z1355⟩,⟨Z2151,(R Z6640 u119 119),Z2151,Z2151⟩,⟨Z3211,(R Z7265 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z645,Z5129,Z7747,Z645⟩,⟨Z1515,Z6056,Z1515,Z1515⟩,⟨Z2333,Z6785,Z2333,Z2333⟩,⟨Z3491,Z7338,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5280,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z6301,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R (R Z6879 u119 119) u123 123),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3710,Z7424,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4778,Z7560,(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z5667,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1991,Z6492,Z1991,Z1991⟩,⟨Z3006,(R Z7199 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4979,(R Z7663 u119 119),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1409 u123 123),Z5849,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R Z2188 u74 74),Z6680,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7282 u74 74) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z667,Z5171,(R Z7768 u123 123),Z667⟩,⟨(R u96 Z1549 96),(R Z6172 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R Z6813 u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3536,(R Z7358 u119 119),Z3536,Z3536⟩⟩,⟨⟨Z990,Z5358,Z990,Z990⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6343 u123 123),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u53 (R u49 Z2682 49) 53),(R Z6933 u83 83),(R u53 (R u49 Z2682 49) 53),(R u53 (R u49 Z2682 49) 53)⟩,⟨Z3823,Z7461,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3864,(R Z7493 u83 83),(R u65 Z68 65)⟩,⟨Z1071,Z5453,Z1071,Z1071⟩,⟨Z1871,Z6397,Z1871,Z1871⟩,⟨Z2775,(R Z6988 u119 119),Z2775,Z2775⟩⟩,⟨⟨Z298,Z4904,(R Z7589 u83 83),Z298⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5706,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),(R Z6556 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3134,(R (R Z7222 u74 74) u83 83),Z3134,Z3134⟩⟩,⟨⟨Z557,Z5060,(R Z7691 u116 116),Z557⟩,⟨Z1463,Z5879,Z1463,Z1463⟩,⟨(R u48 Z2260 48),Z6726,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3397,Z7304,Z3397,Z3397⟩⟩,⟨⟨Z736,Z5213,(R Z7820 u116 116),Z736⟩,⟨(R u96 Z1604 96),(R (R Z6218 u74 74) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R Z6835 u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3617,(R Z7390 u123 123),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z181,Z4735,Z7511,Z181⟩,⟨Z1125,Z5521,Z1125,Z1125⟩,⟨Z1934,(R (R Z6434 u83 83) u119 119),Z1934,Z1934⟩,⟨(R u53 Z2803 53),(R (R Z7023 u116 116) u119 119),(R u53 Z2803 53),(R u53 Z2803 53)⟩⟩,⟨⟨(R u71 (R Z352 u67 67) 71),Z4922,(R (R Z7614 u83 83) u119 119),(R u71 (R Z352 u67 67) 71)⟩,⟨Z1317,Z5751,Z1317,Z1317⟩,⟨Z2113,(R Z6614 u119 119),Z2113,Z2113⟩,⟨Z3182,(R Z7240 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R Z614 u74 74),Z5087,(R (R Z7721 u116 116) u123 123),(R Z614 u74 74)⟩,⟨Z1502,Z6020,Z1502,Z1502⟩,⟨Z2313,Z6767,Z2313,Z2313⟩,⟨Z3446,(R Z7322 u83 83),Z3446,Z3446⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5242,(R Z7845 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),Z6274,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),Z6864,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3672,(R Z7409 u123 123),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4761,(R Z7542 u119 119),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1145,Z5624,Z1145,Z1145⟩,⟨Z1960,Z6466,Z1960,Z1960⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7185 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z446 65),Z4953,Z7638,(R u65 Z446 65)⟩,⟨(R Z1359 u74 74),Z5816,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2164,Z6649,Z2164,Z2164⟩,⟨Z3235,(R Z7269 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z651,Z5137,(R Z7754 u116 116),Z651⟩,⟨(R u32 Z1521 32),Z6062,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2338,Z6795,Z2338,Z2338⟩,⟨Z3498,Z7342,Z3498,Z3498⟩⟩,⟨⟨Z923,Z5294,Z923,Z923⟩,⟨(R (R Z1733 u33 33) u50 50),Z6308,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z6904 u74 74) u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3735,Z7434,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z282,Z4783,(R Z7568 u83 83),Z282⟩,⟨(R u32 Z1218 32),Z5676,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u71 Z2007 71),Z6506,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7204 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z5003,(R Z7667 u116 116),Z518⟩,⟨(R u32 Z1419 32),Z5854,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2208,Z6688,Z2208,Z2208⟩,⟨Z3328,(R Z7286 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z671,Z5177,(R Z7801 u123 123),Z671⟩,⟨(R u96 Z1559 96),(R Z6180 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),(R Z6817 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3555,Z7370,Z3555,Z3555⟩⟩,⟨⟨Z999,Z5368,Z999,Z999⟩,⟨(R u115 (R u99 Z1808 99) 115),(R Z6349 u83 83),(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,⟨(R u53 (R u49 Z2692 49) 53),(R Z6955 u119 119),(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩,⟨Z3829,Z7465,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3874,(R (R Z7497 u83 83) u119 119),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5473,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1899,(R Z6402 u83 83),Z1899,Z1899⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6997 u119 119),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4908,(R (R Z7593 u83 83) u119 119),(R u71 Z330 71)⟩,⟨Z1286,Z5731,Z1286,Z1286⟩,⟨(R u112 Z2070 112),(R Z6564 u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7226 u74 74) u83 83),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R Z563 u67 67),Z5064,Z7705,(R Z563 u67 67)⟩,⟨Z1484,Z5966,Z1484,Z1484⟩,⟨(R u112 Z2274 112),(R (R Z6751 u74 74) u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3415,Z7309,Z3415,Z3415⟩⟩,⟨⟨(R Z745 u7 7),Z5220,Z7824,(R Z745 u7 7)⟩,⟨(R u96 Z1608 96),(R (R Z6228 u74 74) u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),(R Z6842 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3632,(R Z7394 u119 119),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z185,Z4740,(R Z7516 u116 116),Z185⟩,⟨Z1130,Z5555,Z1130,Z1130⟩,⟨Z1945,(R Z6445 u83 83),Z1945,Z1945⟩,⟨Z2864,(R Z7033 u119 119),Z2864,Z2864⟩⟩,⟨⟨(R Z374 u7 7),Z4927,(R (R (R Z7619 u83 83) u116 116) u119 119),(R Z374 u7 7)⟩,⟨Z1335,Z5778,Z1335,Z1335⟩,⟨(R Z2131 u97 97),Z6620,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3191,(R (R Z7244 u74 74) u119 119),Z3191,Z3191⟩⟩,⟨⟨Z621,Z5100,(R Z7727 u119 119),Z621⟩,⟨Z1507,Z6040,Z1507,Z1507⟩,⟨Z2318,(R Z6773 u116 116),Z2318,Z2318⟩,⟨Z3454,(R (R Z7328 u83 83) u119 119),Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5259,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z6284,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2469 48),(R Z6869 u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3686,(R Z7415 u83 83),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4769,(R Z7546 u116 116),(R u65 Z238 65)⟩,⟨Z1159,Z5647,Z1159,Z1159⟩,⟨Z1969,Z6473,Z1969,Z1969⟩,⟨Z2988,(R (R Z7189 u74 74) u83 83),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z452 65),Z4959,(R Z7646 u116 116),(R u65 Z452 65)⟩,⟨Z1375,Z5836,Z1375,Z1375⟩,⟨Z2170,(R (R Z6660 u116 116) u119 119),Z2170,Z2170⟩,⟨Z3264,(R Z7273 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z656,Z5143,(R Z7759 u119 119),Z656⟩,⟨(R u32 Z1531 32),Z6076,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2342,Z6801,Z2342,Z2342⟩,⟨Z3512,(R Z7347 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5304,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1749,Z6324,Z1749,Z1749⟩,⟨(R u112 Z2487 112),(R (R Z6913 u74 74) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3759,(R Z7440 u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z286,Z4848,(R (R Z7574 u83 83) u119 119),Z286⟩,⟨(R u96 Z1232 96),Z5683,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u71 Z2018 71),Z6516,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3073,(R (R Z7209 u74 74) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u3 Z530 3),Z5015,(R Z7671 u123 123),(R u3 Z530 3)⟩,⟨(R u32 Z1431 32),Z5859,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u99 Z2224 99),(R Z6697 u119 119),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3337,(R (R Z7290 u74 74) u123 123),Z3337,Z3337⟩⟩,⟨⟨Z679,Z5184,(R Z7805 u116 116),Z679⟩,⟨(R u32 Z1575 32),(R Z6186 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),Z6822,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3561,Z7374,Z3561,Z3561⟩⟩,⟨⟨Z1015,Z5396,Z1015,Z1015⟩,⟨Z1832,Z6357,Z1832,Z1832⟩,⟨(R u53 (R u49 Z2699 49) 53),(R Z6964 u83 83),(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩,⟨Z3842,Z7469,Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7479 u119 119),(R u65 Z21 65)⟩,⟨(R (R Z1040 u83 83) u116 116),Z5409,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u99 Z1846 99),(R Z6380 u116 116),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u53 Z2742 53),(R Z6976 u116 116),(R u53 Z2742 53),(R u53 Z2742 53)⟩⟩,⟨⟨Z291,Z4885,(R Z7580 u83 83),Z291⟩,⟨(R u96 Z1242 96),Z5694,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z6532,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3101 u123 123),(R Z7214 u74 74),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z541,Z5047,(R Z7678 u119 119),Z541⟩,⟨(R u96 Z1446 96),Z5865,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2238 u123 123),Z6708,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3375,Z7296,Z3375,Z3375⟩⟩,⟨⟨Z707,Z5192,Z7811,Z707⟩,⟨(R u32 Z1581 32),(R Z6196 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),(R Z6827 u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3594,(R Z7379 u119 119),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z158,Z3879,Z7502,Z158⟩,⟨Z1102,Z5498,Z1102,Z1102⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6418 u83 83),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u53 Z2790 53),Z7011,(R u53 Z2790 53),(R u53 Z2790 53)⟩⟩,⟨⟨(R u71 Z341 71),Z4915,(R Z7607 u83 83),(R u71 Z341 71)⟩,⟨(R (R Z1305 u81 81) u121 121),Z5741,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2083,(R Z6607 u116 116),Z2083,Z2083⟩,⟨Z3163,(R (R Z7232 u74 74) u116 116),Z3163,Z3163⟩⟩,⟨⟨Z588,Z5069,(R Z7710 u123 123),Z588⟩,⟨Z1490,Z5986,Z1490,Z1490⟩,⟨(R u112 Z2285 112),(R (R Z6758 u74 74) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3433,Z7315,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z761 71),Z5226,(R Z7830 u123 123),(R u71 Z761 71)⟩,⟨(R u32 Z1634 32),(R Z6244 u83 83),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2434 112),(R Z6857 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3652,Z7401,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4746,(R Z7527 u119 119),(R Z190 u67 67)⟩,⟨Z1138,Z5585,Z1138,Z1138⟩,⟨Z1953,Z6453,Z1953,Z1953⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7177 u74 74),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z380 71),Z4933,(R (R (R Z7628 u83 83) u119 119) u123 123),(R u71 Z380 71)⟩,⟨Z1348,Z5792,Z1348,Z1348⟩,⟨Z2144,(R Z6632 u116 116),Z2144,Z2144⟩,⟨Z3207,(R Z7252 u74 74),Z3207,Z3207⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5120,(R Z7744 u119 119),(R (R Z640 u5 5) u9 9)⟩,⟨Z1512,(R Z6049 u83 83),Z1512,Z1512⟩,⟨Z2329,Z6781,Z2329,Z2329⟩,⟨Z3467,Z7335,Z3467,Z3467⟩⟩,⟨⟨Z894,Z5265,Z894,Z894⟩,⟨(R u96 Z1654 96),Z6292,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R Z6876 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3704,(R (R Z7421 u83 83) u123 123),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z263,Z4775,Z7551,Z263⟩,⟨(R (R Z1196 u83 83) u119 119),Z5658,(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨Z1975,(R Z6485 u123 123),Z1975,Z1975⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7196 u74 74) u116 116),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z478,Z4969,Z7660,Z478⟩,⟨Z1398,Z5846,Z1398,Z1398⟩,⟨(R Z2185 u74 74),(R Z6672 u116 116),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7279 u74 74) u116 116) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z664,Z5160,(R (R Z7764 u119 119) u123 123),Z664⟩,⟨(R u96 Z1546 96),Z6092,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2347,(R Z6808 u83 83),Z2347,Z2347⟩,⟨Z3530,Z7355,Z3530,Z3530⟩⟩,⟨⟨(R u3 Z953 3),Z5312,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R Z1760 u97 97),(R Z6336 u119 119),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6927,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3764,(R Z7449 u119 119),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3861,(R Z7489 u83 83),(R u65 Z64 65)⟩,⟨(R u53 Z1046 53),Z5416,(R u53 Z1046 53),(R u53 Z1046 53)⟩,⟨Z1857,Z6389,Z1857,Z1857⟩,⟨Z2750,Z6984,Z2750,Z2750⟩⟩,⟨⟨Z295,Z4900,(R Z7585 u83 83),Z295⟩,⟨Z1255,Z5700,Z1255,Z1255⟩,⟨(R u48 Z2048 48),(R Z6548 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3109,(R (R Z7219 u74 74) u83 83),Z3109,Z3109⟩⟩,⟨⟨Z548,Z5057,(R Z7684 u119 119),Z548⟩,⟨(R u96 Z1456 96),Z5870,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z6719,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3393,(R Z7301 u116 116),Z3393,Z3393⟩⟩,⟨⟨Z721,Z5206,(R Z7817 u123 123),Z721⟩,⟨(R u96 Z1601 96),(R (R Z6209 u74 74) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),Z6832,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3614,(R (R Z7384 u116 116) u119 119),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z178,Z3886,(R Z7508 u119 119),Z178⟩,⟨Z1119,Z5507,Z1119,Z1119⟩,⟨Z1929,(R Z6424 u83 83),Z1929,Z1929⟩,⟨Z2797,(R Z7016 u116 116),Z2797,Z2797⟩⟩,⟨⟨(R u71 (R Z348 u67 67) 71),Z4919,(R Z7611 u83 83),(R u71 (R Z348 u67 67) 71)⟩,⟨Z1313,Z5745,Z1313,Z1313⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6611,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3179,(R (R Z7236 u74 74) u123 123),Z3179,Z3179⟩⟩,⟨⟨Z600,Z5081,Z7715,Z600⟩,⟨Z1499,(R Z6008 u116 116),Z1499,Z1499⟩,⟨Z2302,(R Z6763 u74 74),Z2302,Z2302⟩,⟨Z3439,Z7319,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z768 71),Z5236,(R (R Z7839 u116 116) u119 119),(R u71 Z768 71)⟩,⟨(R u32 Z1642 32),Z6253,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),(R Z6861 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3658,Z7406,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4750,Z7539,(R u65 Z225 65)⟩,⟨Z1142,Z5593,Z1142,Z1142⟩,⟨Z1957,Z6463,Z1957,Z1957⟩,⟨Z2959,(R (R Z7182 u74 74) u116 116),Z2959,Z2959⟩⟩,⟨⟨Z391,Z4940,Z7635,Z391⟩,⟨(R Z1356 u74 74),Z5810,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2156,Z6641,Z2156,Z2156⟩,⟨Z3222,(R (R Z7266 u74 74) u116 116),Z3222,Z3222⟩⟩,⟨⟨Z647,Z5131,Z7749,Z647⟩,⟨Z1516,Z6058,Z1516,Z1516⟩,⟨Z2334,(R Z6791 u123 123),Z2334,Z2334⟩,⟨Z3493,(R Z7339 u119 119),Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5284,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z6302,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),(R Z6880 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3716,Z7426,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4779,(R Z7561 u119 119),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1212 32),Z5668,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z1999 u7 7) u35 35),Z6494,(R (R Z1999 u7 7) u35 35),(R (R Z1999 u7 7) u35 35)⟩,⟨Z3009,(R Z7201 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4985,Z7664,(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1410 u83 83) u123 123),Z5851,(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨Z2189,(R Z6684 u123 123),Z2189,Z2189⟩,⟨Z3318,(R (R Z7283 u74 74) u119 119),Z3318,Z3318⟩⟩,⟨⟨Z668,Z5172,(R Z7797 u116 116),Z668⟩,⟨(R u96 Z1556 96),(R Z6176 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),(R (R Z6814 u83 83) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3540,Z7359,Z3540,Z3540⟩⟩,⟨⟨Z991,Z5359,Z991,Z991⟩,⟨(R u99 Z1796 99),(R Z6344 u123 123),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u53 (R u49 Z2686 49) 53),(R Z6942 u119 119),(R u53 (R u49 Z2686 49) 53),(R u53 (R u49 Z2686 49) 53)⟩,⟨Z3826,(R Z7462 u116 116),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3866,(R Z7494 u83 83),(R u65 Z71 65)⟩,⟨Z1076,Z5459,Z1076,Z1076⟩,⟨Z1873,Z6398,Z1873,Z1873⟩,⟨Z2776,Z6989,Z2776,Z2776⟩⟩,⟨⟨Z299,Z4905,(R Z7590 u83 83),Z299⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5707,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z6557,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3141,(R (R (R Z7223 u74 74) u83 83) u119 119),Z3141,Z3141⟩⟩,⟨⟨(R Z559 u67 67),Z5061,Z7692,(R Z559 u67 67)⟩,⟨Z1466,Z5934,Z1466,Z1466⟩,⟨(R u48 Z2261 48),(R Z6727 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3399,(R Z7305 u123 123),Z3399,Z3399⟩⟩,⟨⟨Z737,Z5215,(R (R Z7821 u116 116) u123 123),Z737⟩,⟨(R u96 Z1605 96),(R (R Z6220 u74 74) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2408 48),Z6838,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3618,Z7391,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z182,Z4736,Z7512,Z182⟩,⟨Z1126,Z5537,Z1126,Z1126⟩,⟨Z1937,(R (R Z6436 u83 83) u119 119),Z1937,Z1937⟩,⟨Z2807,(R (R Z7025 u116 116) u123 123),Z2807,Z2807⟩⟩,⟨⟨Z353,Z4923,(R Z7615 u83 83),Z353⟩,⟨Z1327,Z5752,Z1327,Z1327⟩,⟨Z2116,(R Z6615 u119 119),Z2116,Z2116⟩,⟨Z3184,(R Z7241 u74 74),Z3184,Z3184⟩⟩,⟨⟨Z616,Z5091,(R Z7722 u116 116),Z616⟩,⟨Z1503,(R Z6024 u123 123),Z1503,Z1503⟩,⟨Z2314,Z6768,Z2314,Z2314⟩,⟨Z3447,(R Z7324 u83 83),Z3447,Z3447⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5247,(R Z7848 u123 123),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),Z6276,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2464 48),(R Z6865 u119 119),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3675,Z7410,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4763,Z7543,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1146,Z5637,Z1146,Z1146⟩,⟨Z1962,Z6468,Z1962,Z1962⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7186 u74 74) u123 123),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4956,(R Z7639 u119 119),(R u65 Z447 65)⟩,⟨Z1360,Z5831,Z1360,Z1360⟩,⟨Z2165,Z6652,Z2165,Z2165⟩,⟨(R (R Z3259 u119 119) u123 123),(R (R Z7270 u74 74) u123 123),(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨Z652,Z5138,(R (R Z7755 u116 116) u119 119),Z652⟩,⟨(R u32 Z1522 32),Z6064,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2339,Z6796,Z2339,Z2339⟩,⟨Z3500,Z7343,Z3500,Z3500⟩⟩,⟨⟨Z926,Z5297,Z926,Z926⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6312,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6905 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3739,Z7436,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z283,Z4798,(R Z7570 u83 83),Z283⟩,⟨(R u32 Z1219 32),Z5679,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6508,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7205 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z519,Z5005,Z7668,Z519⟩,⟨(R u32 Z1420 32),Z5855,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2214 u35 35),(R Z6692 u119 119),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3331,(R (R Z7287 u74 74) u119 119),Z3331,Z3331⟩⟩,⟨⟨Z676,Z5181,Z7802,Z676⟩,⟨(R u96 Z1560 96),(R (R Z6182 u74 74) u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2363 48),Z6818,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3557,(R Z7371 u116 116),Z3557,Z3557⟩⟩,⟨⟨Z1005,Z5372,Z1005,Z1005⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R Z6352 u83 83),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨(R u53 (R u49 Z2693 49) 53),(R Z6959 u83 83),(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩,⟨Z3830,(R Z7466 u123 123),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3875,(R Z7498 u83 83),(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5480,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1906,(R Z6404 u83 83),Z1906,Z1906⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6999 u123 123),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R u71 Z334 71),Z4910,(R Z7594 u83 83),(R u71 Z334 71)⟩,⟨Z1292,Z5733,Z1292,Z1292⟩,⟨(R u112 Z2071 112),Z6568,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3155 u117 117),(R Z7227 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z564 u67 67),Z5065,(R Z7706 u116 116),(R Z564 u67 67)⟩,⟨Z1485,Z5968,Z1485,Z1485⟩,⟨(R u112 Z2275 112),(R Z6752 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3417,Z7310,Z3417,Z3417⟩⟩,⟨⟨(R Z746 u7 7),Z5221,(R Z7825 u123 123),(R Z746 u7 7)⟩,⟨(R u32 Z1628 32),Z6236,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2430 112),Z6843,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3633,(R Z7395 u123 123),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z186,Z4742,(R Z7518 u119 119),Z186⟩,⟨Z1131,Z5566,Z1131,Z1131⟩,⟨Z1946,(R Z6448 u83 83),Z1946,Z1946⟩,⟨Z2865,(R Z7173 u74 74),Z2865,Z2865⟩⟩,⟨⟨(R Z375 u7 7),Z4928,(R (R Z7623 u83 83) u119 119),(R Z375 u7 7)⟩,⟨Z1337,Z5780,Z1337,Z1337⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6621 u123 123),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3192,(R Z7245 u74 74),Z3192,Z3192⟩⟩,⟨⟨Z622,Z5101,(R (R Z7728 u119 119) u123 123),Z622⟩,⟨Z1508,Z6044,Z1508,Z1508⟩,⟨Z2319,Z6774,Z2319,Z2319⟩,⟨Z3456,(R Z7329 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5260,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),(R Z6285 u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R (R Z6870 u116 116) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3697,(R Z7416 u83 83),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4770,Z7547,(R u65 Z239 65)⟩,⟨Z1161,Z5648,Z1161,Z1161⟩,⟨Z1971,Z6476,Z1971,Z1971⟩,⟨Z2991,(R Z7190 u74 74),Z2991,Z2991⟩⟩,⟨⟨(R Z455 u74 74),Z4960,Z7647,(R Z455 u74 74)⟩,⟨Z1376,Z5841,Z1376,Z1376⟩,⟨Z2176,(R Z6661 u116 116),Z2176,Z2176⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7274 u74 74) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z657,Z5144,Z7760,Z657⟩,⟨(R u32 Z1532 32),(R Z6080 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2343,(R Z6802 u119 119),Z2343,Z2343⟩,⟨Z3515,Z7348,Z3515,Z3515⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5305,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1751,(R Z6328 u116 116),Z1751,Z1751⟩,⟨Z2645,(R Z6919 u83 83),Z2645,Z2645⟩,⟨Z3760,Z7445,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z287,Z4854,(R Z7575 u83 83),Z287⟩,⟨(R u96 Z1235 96),Z5684,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6518 u119 119),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3075,(R Z7210 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z531,Z5028,Z7672,Z531⟩,⟨(R u32 Z1432 32),Z5861,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u99 Z2226 99),(R Z6698 u119 119),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3339,(R (R Z7292 u74 74) u123 123),Z3339,Z3339⟩⟩,⟨⟨Z680,Z5185,(R (R Z7806 u116 116) u123 123),Z680⟩,⟨(R u32 Z1576 32),(R Z6188 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),(R Z6823 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3564,(R Z7375 u123 123),Z3564,Z3564⟩⟩,⟨⟨Z1027,Z5397,Z1027,Z1027⟩,⟨Z1834,Z6361,Z1834,Z1834⟩,⟨(R u53 (R u49 Z2700 49) 53),(R Z6966 u83 83),(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩,⟨Z3847,(R Z7470 u119 119),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3856,(R Z7483 u119 119),(R u65 Z28 65)⟩,⟨(R Z1041 u116 116),Z5411,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u99 Z1848 99),Z6381,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u53 Z2744 53),(R Z6978 u119 119),(R u53 Z2744 53),(R u53 Z2744 53)⟩⟩,⟨⟨Z292,Z4888,(R Z7581 u83 83),Z292⟩,⟨(R u96 Z1245 96),Z5697,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2044 48),Z6541,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3103 u116 116) u123 123),(R (R Z7215 u74 74) u83 83),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨Z542,Z5053,Z7681,Z542⟩,⟨(R u96 Z1450 96),Z5867,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2242,(R Z6712 u123 123),Z2242,Z2242⟩,⟨Z3378,Z7297,Z3378,Z3378⟩⟩,⟨⟨(R Z718 u74 74),Z5197,(R Z7812 u119 119),(R Z718 u74 74)⟩,⟨(R u32 Z1582 32),(R Z6201 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),Z6828,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3595,Z7380,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z159,Z3880,Z7504,Z159⟩,⟨Z1105,Z5501,Z1105,Z1105⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6419 u83 83),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u53 Z2791 53),(R Z7012 u119 119),(R u53 Z2791 53),(R u53 Z2791 53)⟩⟩,⟨⟨(R u71 Z342 71),Z4916,(R (R Z7608 u83 83) u119 119),(R u71 Z342 71)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5742,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2084,(R Z6608 u116 116),Z2084,Z2084⟩,⟨Z3165,(R Z7233 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z590,Z5070,Z7711,Z590⟩,⟨Z1491,Z5988,Z1491,Z1491⟩,⟨(R u112 Z2286 112),(R Z6759 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3434,(R Z7316 u119 119),Z3434,Z3434⟩⟩,⟨⟨Z763,Z5228,(R Z7832 u123 123),Z763⟩,⟨(R u32 Z1636 32),Z6245,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2435 112),Z6858,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3653,Z7403,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4747,Z7528,(R Z191 u67 67)⟩,⟨Z1139,Z5586,Z1139,Z1139⟩,⟨Z1954,Z6456,Z1954,Z1954⟩,⟨(R Z2892 u116 116),(R Z7178 u74 74),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R u71 Z382 71),Z4934,(R (R Z7629 u83 83) u119 119),(R u71 Z382 71)⟩,⟨Z1351,Z5794,Z1351,Z1351⟩,⟨Z2145,Z6633,Z2145,Z2145⟩,⟨Z3208,(R (R Z7253 u74 74) u119 119),Z3208,Z3208⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5126,Z7745,(R (R Z643 u5 5) u9 9)⟩,⟨Z1513,(R Z6052 u83 83),Z1513,Z1513⟩,⟨Z2330,Z6782,Z2330,Z2330⟩,⟨Z3488,Z7336,Z3488,Z3488⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5266,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1655 96),Z6296,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),Z6877,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3706,(R Z7422 u83 83),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z267,Z4776,(R (R Z7553 u116 116) u119 119),Z267⟩,⟨Z1201,Z5661,Z1201,Z1201⟩,⟨Z1976,(R Z6488 u123 123),Z1976,Z1976⟩,⟨(R Z2998 u114 114),(R Z7197 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4970,(R Z7661 u116 116),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1407 u83 83),Z5847,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R Z2186 u74 74),(R Z6674 u119 119),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7280 u74 74) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z665,Z5164,(R Z7765 u119 119),Z665⟩,⟨(R u96 Z1547 96),(R Z6096 u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),(R Z6810 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3531,(R Z7356 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5339,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6340,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6928 u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3794,(R Z7451 u123 123),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3862,(R Z7490 u83 83),(R u65 Z65 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5417,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1859,Z6392,Z1859,Z1859⟩,⟨Z2754,(R Z6986 u116 116),Z2754,Z2754⟩⟩,⟨⟨Z296,Z4902,(R (R Z7586 u83 83) u123 123),Z296⟩,⟨(R (R Z1275 u9 9) u17 17),Z5702,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2050 48),Z6549,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3115,(R (R Z7220 u74 74) u83 83),Z3115,Z3115⟩⟩,⟨⟨Z550,Z5058,Z7689,Z550⟩,⟨(R u96 Z1457 96),Z5871,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z6721,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3394,Z7302,Z3394,Z3394⟩⟩,⟨⟨(R Z723 u74 74),Z5211,(R Z7818 u116 116),(R Z723 u74 74)⟩,⟨(R u96 Z1602 96),(R (R Z6212 u74 74) u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),(R Z6833 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3615,(R (R Z7386 u116 116) u123 123),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z179,Z4733,Z7509,Z179⟩,⟨Z1121,Z5508,Z1121,Z1121⟩,⟨Z1930,(R (R Z6428 u83 83) u116 116),Z1930,Z1930⟩,⟨(R u53 Z2801 53),(R Z7018 u119 119),(R u53 Z2801 53),(R u53 Z2801 53)⟩⟩,⟨⟨(R u71 (R Z349 u67 67) 71),Z4920,(R (R Z7612 u83 83) u116 116),(R u71 (R Z349 u67 67) 71)⟩,⟨Z1315,Z5746,Z1315,Z1315⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6612,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3180,(R Z7237 u74 74),Z3180,Z3180⟩⟩,⟨⟨Z611,Z5082,Z7717,Z611⟩,⟨Z1500,Z6012,Z1500,Z1500⟩,⟨Z2308,Z6764,Z2308,Z2308⟩,⟨Z3441,(R Z7320 u83 83),Z3441,Z3441⟩⟩,⟨⟨Z773,Z5240,(R Z7843 u119 119),Z773⟩,⟨(R u96 Z1643 96),Z6261,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),Z6862,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3660,(R Z7407 u119 119),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4751,(R Z7540 u116 116),(R u65 Z226 65)⟩,⟨Z1143,Z5597,Z1143,Z1143⟩,⟨Z1958,Z6464,Z1958,Z1958⟩,⟨Z2962,(R Z7183 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z405,Z4946,Z7636,Z405⟩,⟨(R Z1357 u74 74),Z5813,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2159,Z6644,Z2159,Z2159⟩,⟨Z3228,(R Z7267 u74 74),Z3228,Z3228⟩⟩,⟨⟨Z648,Z5133,(R Z7750 u119 119),Z648⟩,⟨Z1517,Z6060,Z1517,Z1517⟩,⟨Z2335,(R Z6793 u83 83),Z2335,Z2335⟩,⟨Z3495,Z7340,Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5288,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1712,Z6304,Z1712,Z1712⟩,⟨(R u112 Z2480 112),Z6882,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3719,Z7427,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z276,Z4780,(R (R Z7562 u119 119) u123 123),Z276⟩,⟨(R u32 Z1215 32),Z5669,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2001 u7 7),Z6502,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨Z3018,(R (R Z7202 u74 74) u83 83),Z3018,Z3018⟩⟩,⟨⟨Z512,Z5001,(R Z7665 u123 123),Z512⟩,⟨(R (R Z1411 u83 83) u123 123),Z5852,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2201,Z6685,Z2201,Z2201⟩,⟨Z3320,(R Z7284 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z669,Z5174,Z7798,Z669⟩,⟨(R u96 Z1557 96),(R Z6177 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2360 48),(R Z6815 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3542,(R Z7360 u123 123),Z3542,Z3542⟩⟩,⟨⟨Z992,Z5360,Z992,Z992⟩,⟨(R u115 (R u99 Z1797 99) 115),Z6346,(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,⟨(R u53 (R u49 Z2687 49) 53),(R Z6946 u83 83),(R u53 (R u49 Z2687 49) 53),(R u53 (R u49 Z2687 49) 53)⟩,⟨Z3827,Z7463,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3868,(R (R Z7495 u83 83) u116 116),(R Z87 u74 74)⟩,⟨(R Z1089 u81 81),Z5463,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u53 Z1879 53),Z6400,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2780,(R Z6990 u123 123),Z2780,Z2780⟩⟩,⟨⟨(R u71 Z328 71),Z4906,(R (R Z7591 u83 83) u116 116),(R u71 Z328 71)⟩,⟨Z1281,Z5720,Z1281,Z1281⟩,⟨(R u112 Z2065 112),Z6560,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3147,(R (R Z7224 u74 74) u83 83),Z3147,Z3147⟩⟩,⟨⟨(R Z560 u67 67),Z5062,(R Z7693 u119 119),(R Z560 u67 67)⟩,⟨Z1482,Z5956,Z1482,Z1482⟩,⟨(R u112 Z2269 112),(R Z6748 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3412,(R Z7307 u83 83),Z3412,Z3412⟩⟩,⟨⟨Z740,Z5216,(R Z7822 u116 116),Z740⟩,⟨(R u96 Z1606 96),(R Z6221 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),Z6840,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3619,(R Z7392 u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z183,Z4737,Z7514,Z183⟩,⟨Z1127,Z5540,Z1127,Z1127⟩,⟨Z1942,(R Z6440 u83 83),Z1942,Z1942⟩,⟨Z2840,(R Z7027 u119 119),Z2840,Z2840⟩⟩,⟨⟨Z365,Z4924,(R (R Z7616 u83 83) u123 123),Z365⟩,⟨Z1329,Z5760,Z1329,Z1329⟩,⟨Z2122,(R Z6616 u119 119),Z2122,Z2122⟩,⟨Z3189,(R (R Z7242 u74 74) u116 116),Z3189,Z3189⟩⟩,⟨⟨(R Z617 u74 74),Z5096,(R Z7723 u119 119),(R Z617 u74 74)⟩,⟨Z1505,(R Z6036 u74 74),Z1505,Z1505⟩,⟨Z2315,Z6769,Z2315,Z2315⟩,⟨Z3449,(R Z7325 u83 83),Z3449,Z3449⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5257,(R (R Z7851 u119 119) u123 123),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),(R Z6278 u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2465 48),(R Z6867 u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3677,(R Z7411 u83 83),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4767,(R Z7544 u123 123),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1147,Z5642,Z1147,Z1147⟩,⟨Z1963,(R Z6469 u116 116),Z1963,Z1963⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7187 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z449 65),Z4957,Z7644,(R u65 Z449 65)⟩,⟨Z1371,Z5832,Z1371,Z1371⟩,⟨Z2167,(R Z6656 u116 116),Z2167,Z2167⟩,⟨(R Z3260 u123 123),(R Z7271 u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z653,Z5139,(R (R Z7757 u116 116) u123 123),Z653⟩,⟨(R u32 Z1523 32),Z6072,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2340,Z6798,Z2340,Z2340⟩,⟨Z3505,Z7345,Z3505,Z3505⟩⟩,⟨⟨(R Z930 u81 81),Z5302,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6318,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R Z6906 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3756,Z7437,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z284,Z4812,(R Z7571 u83 83),Z284⟩,⟨(R u32 Z1221 32),Z5681,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u99 Z2014 99),(R Z6509 u116 116),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z3052,(R Z7207 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z522,Z5007,(R Z7669 u119 119),Z522⟩,⟨(R u32 Z1426 32),Z5856,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u99 Z2217 99),(R (R Z6694 u119 119) u123 123),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3333,(R (R (R Z7288 u74 74) u119 119) u123 123),Z3333,Z3333⟩⟩,⟨⟨Z677,Z5182,(R Z7803 u116 116),Z677⟩,⟨(R u96 Z1561 96),(R (R Z6184 u74 74) u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2364 48),Z6819,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3559,Z7372,Z3559,Z3559⟩⟩,⟨⟨Z1008,Z5381,Z1008,Z1008⟩,⟨Z1818,Z6353,Z1818,Z1818⟩,⟨(R u53 (R u49 Z2694 49) 53),(R Z6961 u83 83),(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩,⟨Z3831,Z7467,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3876,(R (R Z7499 u83 83) u123 123),Z141⟩,⟨(R (R Z1094 u81 81) u117 117),Z5488,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6408 u83 83),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7000,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R u71 Z335 71),Z4911,(R Z7596 u83 83),(R u71 Z335 71)⟩,⟨(R Z1301 u81 81),Z5734,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2073 112),Z6601,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7228 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z565,Z5066,Z7707,Z565⟩,⟨Z1486,(R Z5978 u83 83),Z1486,Z1486⟩,⟨(R u112 Z2279 112),(R Z6754 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3418,Z7312,Z3418,Z3418⟩⟩,⟨⟨Z747,Z5222,Z7826,Z747⟩,⟨(R u32 Z1630 32),Z6237,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2431 112),(R Z6844 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3637,(R Z7398 u83 83),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z187,Z4743,Z7523,Z187⟩,⟨Z1133,Z5580,Z1133,Z1133⟩,⟨Z1948,Z6449,Z1948,Z1948⟩,⟨Z2866,(R Z7174 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R Z377 u7 7),Z4929,(R (R Z7625 u83 83) u123 123),(R Z377 u7 7)⟩,⟨Z1338,Z5785,Z1338,Z1338⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6623 u123 123),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3193,(R Z7247 u74 74),Z3193,Z3193⟩⟩,⟨⟨Z628,Z5109,(R Z7729 u119 119),Z628⟩,⟨Z1509,Z6045,Z1509,Z1509⟩,⟨Z2326,(R Z6775 u119 119),Z2326,Z2326⟩,⟨Z3460,(R Z7331 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5261,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),(R Z6287 u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),(R (R Z6872 u116 116) u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3699,(R Z7418 u83 83),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z247,Z4771,(R Z7548 u119 119),Z247⟩,⟨(R Z1172 u7 7),Z5649,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1972,(R Z6480 u119 119),Z1972,Z1972⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7191 u74 74),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z471,Z4961,(R Z7648 u119 119),Z471⟩,⟨Z1380,Z5842,Z1380,Z1380⟩,⟨Z2179,(R Z6664 u116 116),Z2179,Z2179⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7276 u74 74) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z659,Z5145,(R Z7761 u123 123),Z659⟩,⟨(R u32 Z1533 32),Z6081,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2344,Z6805,Z2344,Z2344⟩,⟨Z3521,(R Z7349 u119 119),Z3521,Z3521⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5306,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1753,Z6330,Z1753,Z1753⟩,⟨Z2646,Z6921,Z2646,Z2646⟩,⟨Z3761,Z7446,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z288,Z4857,(R (R Z7576 u83 83) u123 123),Z288⟩,⟨(R u96 Z1236 96),Z5686,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),(R Z6520 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3077,(R (R Z7211 u74 74) u119 119),Z3077,Z3077⟩⟩,⟨⟨(R u3 Z532 3),Z5036,(R Z7673 u116 116),(R u3 Z532 3)⟩,⟨(R u96 Z1440 96),Z5862,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2228,(R Z6700 u119 119),Z2228,Z2228⟩,⟨Z3341,Z7293,Z3341,Z3341⟩⟩,⟨⟨Z694,Z5186,(R Z7807 u116 116),Z694⟩,⟨(R u32 Z1577 32),(R Z6190 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2378 112),Z6824,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3566,Z7376,Z3566,Z3566⟩⟩,⟨⟨Z1029,Z5406,Z1029,Z1029⟩,⟨(R Z1843 u35 35),Z6372,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2734,(R (R Z6967 u83 83) u119 119),Z2734,Z2734⟩,⟨Z3848,(R Z7472 u123 123),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3859,(R (R Z7484 u119 119) u123 123),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1042,Z5413,Z1042,Z1042⟩,⟨(R u99 Z1851 99),Z6384,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2748,(R Z6980 u123 123),Z2748,Z2748⟩⟩,⟨⟨Z293,Z4892,(R Z7583 u83 83),Z293⟩,⟨(R u96 Z1247 96),Z5698,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),Z6544,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3105,(R (R Z7216 u74 74) u83 83),Z3105,Z3105⟩⟩,⟨⟨Z544,Z5055,(R Z7682 u119 119),Z544⟩,⟨(R u96 Z1451 96),Z5868,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),(R Z6714 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3380,Z7299,Z3380,Z3380⟩⟩,⟨⟨(R Z719 u74 74),Z5203,(R (R Z7813 u119 119) u123 123),(R Z719 u74 74)⟩,⟨(R u96 Z1599 96),(R Z6205 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),Z6829,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3596,(R Z7381 u123 123),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z160,Z3881,Z7505,Z160⟩,⟨Z1114,Z5502,Z1114,Z1114⟩,⟨Z1924,(R Z6420 u83 83),Z1924,Z1924⟩,⟨Z2795,(R Z7014 u123 123),Z2795,Z2795⟩⟩,⟨⟨(R u71 Z346 71),Z4917,(R Z7609 u83 83),(R u71 Z346 71)⟩,⟨Z1307,Z5743,Z1307,Z1307⟩,⟨(R (R Z2105 u9 9) u33 33),Z6609,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3175,(R (R Z7234 u74 74) u119 119),Z3175,Z3175⟩⟩,⟨⟨Z591,Z5071,Z7713,Z591⟩,⟨Z1497,Z5992,Z1497,Z1497⟩,⟨(R u112 Z2287 112),(R (R Z6760 u74 74) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3436,Z7317,Z3436,Z3436⟩⟩,⟨⟨(R u71 Z765 71),Z5234,(R Z7836 u116 116),(R u71 Z765 71)⟩,⟨(R u32 Z1637 32),Z6248,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2436 112),(R Z6859 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3654,Z7404,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4748,(R Z7529 u123 123),(R Z192 u67 67)⟩,⟨Z1140,Z5591,Z1140,Z1140⟩,⟨Z1955,Z6461,Z1955,Z1955⟩,⟨Z2946,(R Z7180 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u71 Z385 71),Z4935,(R (R Z7632 u83 83) u123 123),(R u71 Z385 71)⟩,⟨(R Z1354 u74 74),Z5798,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2146,Z6636,Z2146,Z2146⟩,⟨Z3210,(R Z7256 u74 74),Z3210,Z3210⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5127,(R Z7746 u123 123),(R (R Z644 u5 5) u9 9)⟩,⟨Z1514,Z6053,Z1514,Z1514⟩,⟨Z2332,Z6783,Z2332,Z2332⟩,⟨Z3489,(R Z7337 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5267,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1656 96),(R Z6300 u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),(R Z6878 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3708,Z7423,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4777,(R Z7557 u119 119),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5662,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z6489,Z1977,Z1977⟩,⟨Z3005,(R (R Z7198 u74 74) u119 119),Z3005,Z3005⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4972,Z7662,(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1408 u83 83) u123 123),Z5848,(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨(R Z2187 u74 74),(R Z6676 u119 119),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7281 u74 74) u116 116) u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z666,Z5167,Z7767,Z666⟩,⟨(R u96 Z1548 96),Z6100,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),(R Z6811 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3533,Z7357,Z3533,Z3533⟩⟩,⟨⟨Z989,Z5353,Z989,Z989⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6341 u123 123),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6930 u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3799,Z7452,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3863,(R Z7491 u83 83),(R u65 Z67 65)⟩,⟨Z1070,Z5430,Z1070,Z1070⟩,⟨(R Z1870 u116 116),(R Z6396 u123 123),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2774,Z6987,Z2774,Z2774⟩⟩,⟨⟨Z297,Z4903,(R Z7587 u83 83),Z297⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5704,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z6552,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3121,(R (R (R Z7221 u74 74) u83 83) u116 116),Z3121,Z3121⟩⟩,⟨⟨Z551,Z5059,Z7690,Z551⟩,⟨(R u96 Z1458 96),Z5872,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),(R Z6725 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3395,(R Z7303 u119 119),Z3395,Z3395⟩⟩,⟨⟨Z724,Z5212,(R (R Z7819 u116 116) u119 119),Z724⟩,⟨(R u96 Z1603 96),(R Z6216 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),Z6834,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3616,(R Z7388 u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z180,Z4734,(R Z7510 u123 123),Z180⟩,⟨Z1122,Z5520,Z1122,Z1122⟩,⟨Z1931,(R Z6432 u83 83),Z1931,Z1931⟩,⟨(R u53 Z2802 53),(R Z7020 u123 123),(R u53 Z2802 53),(R u53 Z2802 53)⟩⟩,⟨⟨(R u71 (R Z351 u67 67) 71),Z4921,(R Z7613 u83 83),(R u71 (R Z351 u67 67) 71)⟩,⟨Z1316,Z5749,Z1316,Z1316⟩,⟨Z2110,(R Z6613 u119 119),Z2110,Z2110⟩,⟨Z3181,(R Z7238 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R Z612 u74 74),Z5083,(R (R Z7719 u116 116) u119 119),(R Z612 u74 74)⟩,⟨Z1501,(R Z6014 u119 119),Z1501,Z1501⟩,⟨Z2312,Z6765,Z2312,Z2312⟩,⟨Z3445,(R Z7321 u83 83),Z3445,Z3445⟩⟩,⟨⟨Z777,Z5241,(R (R Z7844 u119 119) u123 123),Z777⟩,⟨(R u96 Z1644 96),(R Z6272 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2460 48),(R Z6863 u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3665,Z7408,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4757,Z7541,(R u65 Z227 65)⟩,⟨Z1144,Z5603,Z1144,Z1144⟩,⟨Z1959,Z6465,Z1959,Z1959⟩,⟨Z2965,(R (R Z7184 u74 74) u119 119),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z443 65),Z4948,(R Z7637 u116 116),(R u65 Z443 65)⟩,⟨(R Z1358 u74 74),Z5815,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2162,(R Z6648 u123 123),Z2162,Z2162⟩,⟨Z3234,(R (R Z7268 u74 74) u119 119),Z3234,Z3234⟩⟩,⟨⟨Z650,Z5134,(R Z7752 u123 123),Z650⟩,⟨Z1518,Z6061,Z1518,Z1518⟩,⟨Z2336,Z6794,Z2336,Z2336⟩,⟨Z3496,(R Z7341 u123 123),Z3496,Z3496⟩⟩,⟨⟨Z920,Z5293,Z920,Z920⟩,⟨Z1723,Z6306,Z1723,Z1723⟩,⟨(R u112 Z2481 112),(R Z6883 u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3733,(R Z7430 u119 119),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z281,Z4782,(R Z7563 u119 119),Z281⟩,⟨(R u32 Z1216 32),Z5671,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u99 Z2004 99),Z6504,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7203 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u3 Z517 3),Z5002,Z7666,(R u3 Z517 3)⟩,⟨(R (R Z1412 u83 83) u123 123),Z5853,(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨Z2205,Z6686,Z2205,Z2205⟩,⟨Z3326,(R (R Z7285 u74 74) u123 123),Z3326,Z3326⟩⟩,⟨⟨Z670,Z5175,(R Z7799 u119 119),Z670⟩,⟨(R u96 Z1558 96),(R Z6178 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),(R (R Z6816 u83 83) u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3553,Z7361,Z3553,Z3553⟩⟩,⟨⟨Z993,Z5362,Z993,Z993⟩,⟨(R u115 (R u99 Z1799 99) 115),Z6348,(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,⟨(R u53 (R u49 Z2688 49) 53),Z6952,(R u53 (R u49 Z2688 49) 53),(R u53 (R u49 Z2688 49) 53)⟩,⟨Z3828,(R Z7464 u119 119),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3873,(R Z7496 u83 83),(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R Z1090 u81 81) u117 117),Z5472,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6401 u83 83),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6995 u116 116),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4907,(R Z7592 u83 83),(R u71 Z329 71)⟩,⟨Z1283,Z5724,Z1283,Z1283⟩,⟨(R u112 Z2067 112),(R Z6561 u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R (R Z7225 u74 74) u83 83) u123 123),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R Z562 u67 67),Z5063,Z7696,(R Z562 u67 67)⟩,⟨Z1483,(R Z5964 u74 74),Z1483,Z1483⟩,⟨(R u112 Z2273 112),(R Z6750 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3413,Z7308,Z3413,Z3413⟩⟩,⟨⟨Z743,Z5217,(R Z7823 u119 119),Z743⟩,⟨(R u96 Z1607 96),(R Z6224 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),Z6841,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3620,(R (R Z7393 u119 119) u123 123),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z184,Z4738,Z7515,Z184⟩,⟨Z1128,Z5541,Z1128,Z1128⟩,⟨Z1943,(R (R Z6444 u83 83) u123 123),Z1943,Z1943⟩,⟨Z2841,(R Z7031 u119 119),Z2841,Z2841⟩⟩,⟨⟨Z366,Z4926,(R Z7617 u83 83),Z366⟩,⟨Z1333,Z5777,Z1333,Z1333⟩,⟨(R (R Z2130 u97 97) u121 121),Z6617,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3190,(R Z7243 u74 74),Z3190,Z3190⟩⟩,⟨⟨Z618,Z5097,Z7726,Z618⟩,⟨Z1506,Z6037,Z1506,Z1506⟩,⟨Z2316,Z6771,Z2316,Z2316⟩,⟨Z3452,(R Z7327 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5258,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),(R Z6280 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2467 48),Z6868,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3680,(R Z7413 u83 83),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4768,Z7545,(R u65 Z237 65)⟩,⟨Z1148,Z5643,Z1148,Z1148⟩,⟨Z1967,(R Z6472 u116 116),Z1967,Z1967⟩,⟨Z2985,(R Z7188 u74 74),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z450 65),Z4958,Z7645,(R u65 Z450 65)⟩,⟨Z1374,Z5834,Z1374,Z1374⟩,⟨Z2168,(R (R Z6658 u116 116) u119 119),Z2168,Z2168⟩,⟨(R (R Z3262 u119 119) u123 123),(R (R Z7272 u74 74) u116 116),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z654,Z5141,(R Z7758 u116 116),Z654⟩,⟨(R u32 Z1530 32),Z6073,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2341,Z6799,Z2341,Z2341⟩,⟨Z3510,Z7346,Z3510,Z3510⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5303,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6320,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2485 112),(R Z6909 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3758,(R Z7438 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z285,Z4837,(R Z7573 u83 83),Z285⟩,⟨(R u96 Z1229 96),Z5682,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6512 u116 116),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3054,(R Z7208 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R u3 Z529 3),Z5011,Z7670,(R u3 Z529 3)⟩,⟨(R u32 Z1430 32),Z5857,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2219,(R (R Z6696 u119 119) u123 123),Z2219,Z2219⟩,⟨Z3335,(R (R Z7289 u74 74) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z678,Z5183,(R (R Z7804 u116 116) u119 119),Z678⟩,⟨(R u32 Z1574 32),(R Z6185 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),Z6821,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3560,(R Z7373 u119 119),Z3560,Z3560⟩⟩,⟨⟨Z1014,Z5389,Z1014,Z1014⟩,⟨Z1830,Z6356,Z1830,Z1830⟩,⟨(R u53 (R u49 Z2698 49) 53),(R Z6963 u83 83),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩,⟨Z3832,(R Z7468 u116 116),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3877,(R Z7500 u83 83),(R u3 Z146 3)⟩,⟨Z1095,Z5493,Z1095,Z1095⟩,⟨(R Z1919 u97 97),(R Z6412 u83 83),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2786 u114 114),Z7009,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u71 Z336 71),Z4912,(R Z7605 u83 83),(R u71 Z336 71)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5737,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2074 112),Z6604,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7230 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z567,Z5067,(R Z7708 u119 119),Z567⟩,⟨Z1488,(R Z5980 u83 83),Z1488,Z1488⟩,⟨(R u112 Z2280 112),(R Z6756 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3420,Z7313,Z3420,Z3420⟩⟩,⟨⟨(R Z748 u7 7),Z5224,(R (R Z7828 u119 119) u123 123),(R Z748 u7 7)⟩,⟨(R u32 Z1632 32),Z6240,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2432 112),Z6847,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3639,Z7399,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4744,Z7524,(R Z188 u67 67)⟩,⟨Z1134,Z5581,Z1134,Z1134⟩,⟨Z1950,Z6450,Z1950,Z1950⟩,⟨(R (R Z2887 u116 116) u119 119),(R (R Z7175 u74 74) u83 83),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨(R Z378 u7 7),Z4930,(R Z7626 u83 83),(R Z378 u7 7)⟩,⟨Z1340,Z5787,Z1340,Z1340⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6624 u123 123),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3202,(R Z7249 u74 74),Z3202,Z3202⟩⟩,⟨⟨Z634,Z5114,(R Z7742 u116 116),Z634⟩,⟨Z1510,Z6046,Z1510,Z1510⟩,⟨Z2327,(R Z6777 u123 123),Z2327,Z2327⟩,⟨Z3462,Z7332,Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5263,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),(R Z6288 u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R Z6873 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3701,(R (R Z7419 u83 83) u119 119),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z261,Z4773,Z7549,Z261⟩,⟨(R u71 Z1177 71),Z5651,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z1973,Z6481,Z1973,Z1973⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7192 u74 74),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z472,Z4963,Z7649,Z472⟩,⟨Z1385,Z5843,Z1385,Z1385⟩,⟨Z2183,(R (R Z6668 u116 116) u123 123),Z2183,Z2183⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7277 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z660,Z5146,Z7762,Z660⟩,⟨(R u32 Z1534 32),Z6084,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2345,(R Z6806 u83 83),Z2345,Z2345⟩,⟨Z3527,(R Z7351 u123 123),Z3527,Z3527⟩⟩,⟨⟨Z941,Z5309,Z941,Z941⟩,⟨Z1756,Z6332,Z1756,Z1756⟩,⟨Z2647,Z6924,Z2647,Z2647⟩,⟨Z3762,(R Z7447 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z289,Z4858,(R Z7577 u83 83),Z289⟩,⟨(R u96 Z1238 96),Z5692,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z6524,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3078,(R Z7212 u74 74),Z3078,Z3078⟩⟩,⟨⟨(R Z535 u9 9),Z5045,(R (R Z7674 u116 116) u119 119),(R Z535 u9 9)⟩,⟨(R u96 Z1444 96),Z5863,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u99 Z2230 99),(R Z6704 u123 123),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3372,(R Z7294 u83 83),Z3372,Z3372⟩⟩,⟨⟨Z695,Z5189,(R Z7808 u119 119),Z695⟩,⟨(R u32 Z1578 32),(R Z6192 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2385 112),(R Z6825 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3579,(R Z7377 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z1036 u83 83),Z5407,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1844,Z6373,Z1844,Z1844⟩,⟨(R u53 Z2736 53),(R (R Z6969 u83 83) u123 123),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3849,(R (R Z7475 u116 116) u119 119),Z3849,Z3849⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35046 ok35046)
