import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s27976 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9298239962830412316700) (lf 1106053) (lf 1106053)) (node (lf 11879686309) (lf 107762944606228) (lf 11879686309) (lf 11879686309)) (node (lf 5839167571) (lf 78070292037646) (lf 5839167571) (lf 5839167571)) (node (lf 69827243696219) (lf 1108000964973576266) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 112711552835723) (lf 7600878309163263246382) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802102669479) (lf 17247862834) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 107757106135060) (lf 14564384981) (lf 14564384981)) (lf 3424537)) (node (node (lf 12282224793) (lf 9372081006510169096264) (lf 12282224793) (lf 12282224793)) (node (lf 96718788214909369626001440) (lf 639585921125171208) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729169) (lf 84667361804314) (lf 729169) (lf 729169)) (lf 3391821)) (node (node (lf 1319065) (lf 74775448141832) (lf 1319065) (lf 1319065)) (node (lf 128107132035209) (lf 945832893064839180) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986896947) (lf 1098969576328544294) (lf 7986896947) (lf 7986896947)) (lf 3473789))) (node (node (node (lf 11208351879) (lf 8855419026968287068190) (lf 11208351879) (lf 11208351879)) (node (lf 12819226767) (lf 10805526548) (lf 12819226767) (lf 12819226767)) (node (lf 64327403610181) (lf 945833995261329422) (lf 64327403610181) (lf 64327403610181)) (lf 2089087)) (node (node (lf 25840603766799) (lf 9371864822732938641460) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639129) (lf 1157560357318737988) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 115454224449556) (lf 50033349713947) (lf 50033349713947)) (lf 3309861)) (node (node (lf 12416393353) (lf 9150548944137946316878) (lf 12416393353) (lf 12416393353)) (node (lf 9445588753034933305504) (lf 6125012661583527231496) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9445732885817342951584) (lf 7748524308352129875994) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3490145)) (node (node (lf 161631296618535) (lf 141296639574028) (lf 161631296618535) (lf 161631296618535)) (node (lf 42336231399437) (lf 8560027917512914272268) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905641074869) (lf 1107993268392067122) (lf 136905641074869) (lf 136905641074869)) (lf 8043681215233716191248))) (node (node (node (lf 92918464454789) (lf 9371846801737359360040) (lf 92918464454789) (lf 92918464454789)) (node (lf 16174686381) (lf 1157559254988521498) (lf 16174686381) (lf 16174686381)) (node (lf 65426915254343) (lf 84669777526804) (lf 65426915254343) (lf 65426915254343)) (lf 2105593)) (node (node (lf 7600842263877932630150) (lf 9372026953419035902006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094009373) (lf 10805428298) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 7382859796) (lf 6241755165) (lf 6241755165)) (lf 3424565)) (node (node (lf 1286173) (lf 9371927891819419615318) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 7748380183268449107976) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621220008) (lf 1107970178648211482) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3162479)) (node (node (lf 89464347826477860678565896) (lf 141296640311308) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 43435743043599) (lf 693632409685622798) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826975031351) (lf 8187887666) (lf 69826975031351) (lf 69826975031351)) (lf 8855193843688383250456))) (node (node (node (lf 10403029131) (lf 8043699245025388494892) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025198314593337364) (lf 141298384846886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 91264431472660) (lf 135804116164807) (lf 135804116164807)) (lf 3326217)) (node (node (lf 7674638256168252833928) (lf 8855419042361449857082) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341871) (lf 141302814425192) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 738675008532152346) (lf 6375989279) (lf 6375989279)) (lf 3162439)) (node (node (lf 10551960982613844549658) (lf 141300398063649) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 57729259986953) (lf 8560235080896750436360) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648386740299874350) (lf 1107975676205875236) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3252619)) (node (node (lf 8560118009301034107016) (lf 1157540562485264398) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7583965261) (lf 693632411296284686) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955258445145505848) (lf 134148204118066) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9372026936926361485336)))) (node (node (node (node (lf 9463472261) (lf 7379481342685233922078) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 108860308766740) (lf 97318390243469) (lf 97318390243469)) (node (lf 7718232147) (lf 78072707956750) (lf 7718232147) (lf 7718232147)) (node (lf 13946306041455445950522) (lf 135248118464586) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 112710479126669) (lf 9298077843139431333934) (lf 112710479126669) (lf 112710479126669)) (node (lf 16577388711) (lf 17247977522) (lf 16577388711) (lf 16577388711)) (node (lf 14564368585) (lf 107759522054164) (lf 14564368585) (lf 14564368585)) (lf 3375389)) (node (node (lf 14429905055) (lf 9298122895628379537484) (lf 14429905055) (lf 14429905055)) (node (lf 1564833) (lf 74770146295816) (lf 1564833) (lf 1564833)) (node (lf 1827025) (lf 84669777723418) (lf 1827025) (lf 1827025)) (lf 3424597)) (node (node (lf 160532187643941) (lf 1157533965012746248) (lf 160532187643941) (lf 160532187643941)) (node (lf 8560226109437932765320) (lf 1098955282677137420) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007157) (lf 891803993067012134) (lf 2007157) (lf 2007157)) (lf 7379382255796850196496))) (node (node (node (lf 13356032135) (lf 9372080983420424912926) (lf 13356032135) (lf 13356032135)) (node (lf 7583703087) (lf 88521021210650) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726248130400518164) (lf 78073513754638) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 69827243663423)) (node (node (lf 1216014783430656015) (lf 8043618185729653817398) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622837) (lf 1157540566243360838) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 134148203823124) (lf 122610245066907) (lf 122610245066907)) (lf 3227943)) (node (node (lf 2080612379) (lf 9298140911126400680014) (lf 2080612379) (lf 2080612379)) (node (lf 178125984563269) (lf 7748326140072920563720) (lf 178125984563269) (lf 178125984563269)) (node (lf 66528037642281) (lf 9002902905366661087258) (lf 66528037642281) (lf 66528037642281)) (lf 3195235)) (node (node (lf 96218610196615) (lf 1157515273583230988) (lf 96218610196615) (lf 96218610196615)) (node (lf 100344827939109294114897932) (lf 891789696731332620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135043461982617780) (lf 1044943972181000242) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 8855355968876922372112))) (node (node (node (lf 110512261111941) (lf 7896134297435675148328) (lf 110512261111941) (lf 110512261111941)) (node (lf 63225610018867) (lf 1157532867380150308) (lf 63225610018867) (lf 63225610018867)) (node (lf 12617996333166656897094) (lf 747687700647411732) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3252619)) (node (node (lf 26939175854093) (lf 9298077849736501100602) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107357) (lf 141303753916490) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 134148204118036) (lf 16980353243) (lf 16980353243)) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 9298239996915272777818) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 179226167279687) (lf 945830694041829384) (lf 179226167279687) (lf 179226167279687)) (node (lf 68726792233005) (lf 1098962979661971482) (lf 68726792233005) (lf 68726792233005)) (lf 3309935)) (node (node (lf 128104447402149) (lf 141296640409612) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858267791) (lf 882783596853755918) (lf 114912858267791) (lf 114912858267791)) (node (lf 13798732086116386258998) (lf 1098993765584617522) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 7379508360984463310872))) (node (node (node (lf 1269899) (lf 9371873825534146887724) (lf 1269899) (lf 1269899)) (node (lf 103366442524836) (lf 141298385141798) (lf 103366442524836) (lf 103366442524836)) (node (lf 14967038151) (lf 91267652698132) (lf 14967038151) (lf 14967038151)) (lf 3326221)) (node (node (lf 417819) (lf 9298239979323086733370) (lf 417819) (lf 417819)) (node (lf 12819325087) (lf 17247977580) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 747682203894595610) (lf 17114587355) (lf 17114587355)) (lf 3293511)) (node (node (lf 12819095707) (lf 17247862817) (lf 12819095707) (lf 12819095707)) (node (lf 99135754527527676485877768) (lf 74774978871304) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 111225898279995991998988336) (lf 7748524313849688014884) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3449251)) (node (node (lf 1532077) (lf 1157560353694859278) (lf 1532077) (lf 1532077)) (node (lf 7583965201) (lf 8559982882616152113166) (lf 7583965201) (lf 7583965201)) (node (lf 136905775456473) (lf 134148606820402) (lf 136905775456473) (lf 136905775456473)) (lf 8855193845887406506012)))) (node (node (node (node (lf 13221601413) (lf 8043681222930297585694) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060943) (lf 115459526115348) (lf 61026184060943) (lf 61026184060943)) (node (lf 119861130461395) (lf 882783599538503694) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727732019293) (lf 1098993765987549266) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 112711552835717) (lf 9150512897748741242926) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639543) (lf 945863679390810145) (lf 8120639543) (lf 8120639543)) (node (lf 14564270233) (lf 108856617779220) (lf 14564270233) (lf 14564270233)) (lf 3490077)) (node (node (lf 117659959279768) (lf 9150666036628746534988) (lf 117659959279768) (lf 117659959279768)) (node (lf 1548449) (lf 945830694041583624) (lf 1548449) (lf 1548449)) (node (lf 1810641) (lf 7305793443383040573466) (lf 1810641) (lf 1810641)) (lf 3424599)) (node (node (lf 99517145063557) (lf 141296371859464) (lf 99517145063557) (lf 99517145063557)) (node (lf 1486237360290627659) (lf 6125012663782550487052) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727597867061) (lf 91267653287974) (lf 68727597867061) (lf 68727597867061)) (lf 7379409277394614468624))) (node (node (node (lf 40134926016521) (lf 7379517376979811090472) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670225) (lf 1157532866709061658) (lf 3288670225) (lf 3288670225)) (node (lf 134705007206611) (lf 747682203089190932) (lf 134705007206611) (lf 134705007206611)) (lf 140754602934462)) (node (node (lf 113809185431687) (lf 7896134305132256542774) (lf 113809185431687) (lf 113809185431687)) (node (lf 1531963) (lf 108862456578118) (lf 1531963) (lf 1531963)) (node (lf 120960977617050) (lf 115455969345556) (lf 120960977617050) (lf 120960977617050)) (lf 3506473)) (node (node (lf 102815008792731) (lf 9372026966613175435342) (lf 102815008792731) (lf 102815008792731)) (node (lf 112713432342661) (lf 9076491713382424199176) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621357445551554600) (lf 945840591391571994) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342691)) (node (node (lf 100067236438150) (lf 882794047046451212) (lf 100067236438150) (lf 100067236438150)) (node (lf 990906280989720716) (lf 76973062111244) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023543) (lf 1107994367903711282) (lf 2023543) (lf 2023543)) (lf 9371927853336512643088))) (node (node (node (lf 110512261243017) (lf 9298239969427482083368) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482805) (lf 141298250924068) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 90164919828500) (lf 135804250415315) (lf 135804250415315)) (lf 3449251)) (node (node (lf 82209907429036952849072140) (lf 8855364999165921312826) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091061) (lf 141301337931858) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 134148606820372) (lf 14832803997) (lf 14832803997)) (lf 3506497)) (node (node (lf 990895282853224602) (lf 9372081016405773746266) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 118210990497927) (lf 1098953083654127624) (lf 118210990497927) (lf 118210990497927)) (node (lf 1639378441399271468) (lf 882795691481907236) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3457393)) (node (node (lf 97318121808009) (lf 738678859104550926) (lf 97318121808009) (lf 97318121808009)) (node (lf 122059751022734) (lf 1044913185855012878) (lf 122059751022734) (lf 122059751022734)) (node (lf 139654621749430) (lf 127550731649074) (lf 139654621749430) (lf 139654621749430)) (lf 7600959361861928157208))) (node (node (node (lf 42334217707533) (lf 9298140892434703007788) (lf 42334217707533) (lf 42334217707533)) (node (lf 134153036538020) (lf 107762944606258) (lf 134153036538020) (lf 134153036538020)) (node (lf 5973401685) (lf 115454224252948) (lf 5973401685) (lf 5973401685)) (lf 3326223)) (node (node (lf 1946361877) (lf 9371864833728054919240) (lf 1946361877) (lf 1946361877)) (node (lf 12819226783) (lf 1157560360539963508) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 8560036932408750424090) (lf 14967038111) (lf 14967038111)) (lf 3457353)) (node (node (lf 8191210140627843104910) (lf 1157502079175065608) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 639588116256112652) (lf 128106595147973) (lf 128106595147973)) (node (lf 140753663295664) (lf 90168141643812) (lf 140753663295664) (lf 140753663295664)) (lf 3187075)) (node (node (lf 1532043) (lf 90170758299668) (lf 1532043) (lf 1532043)) (node (lf 14027448465) (lf 9076491716680959082510) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302006923448) (lf 945863681269973060) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 9371765730346996776988)))) (node (node (node (node (lf 1122439) (lf 7600977379558972555294) (lf 1122439) (lf 1122439)) (node (lf 11879702671) (lf 17247862804) (lf 11879702671) (lf 11879702671)) (node (lf 1744981) (lf 78072573935630) (lf 1744981) (lf 1744981)) (node (lf 139104664395965) (lf 1108019656939978868) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7527046280383705464964) (lf 9372062977818008420398) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8120639529) (lf 1157552660737228868) (lf 8120639529) (lf 8120639529)) (node (lf 52232909905995) (lf 108859033698324) (lf 52232909905995) (lf 52232909905995)) (lf 3522847)) (node (node (lf 48932092846089) (lf 9372062994310682837068) (lf 48932092846089) (lf 48932092846089)) (node (lf 2105529) (lf 1098953083653881864) (lf 2105529) (lf 2105529)) (node (lf 2105561) (lf 882790196742488090) (lf 2105561) (lf 2105561)) (lf 3375457)) (node (node (lf 98967322140804) (lf 141296371974152) (lf 98967322140804) (lf 98967322140804)) (node (lf 1679437) (lf 8559982881516640485388) (lf 1679437) (lf 1679437)) (node (lf 13724936103172250681396) (lf 1044942872669356082) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 7379508356586416799760))) (node (node (node (lf 92918464454791) (lf 9150422822457658785832) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702673) (lf 84669643366426) (lf 11879702673) (lf 11879702673)) (node (lf 990910679573217476) (lf 84667361607700) (lf 990910679573217476) (lf 990910679573217476)) (lf 1056889)) (node (node (lf 113811198697611) (lf 9371900852629469298742) (lf 113811198697611) (lf 113811198697611)) (node (lf 104466222637210) (lf 141300532723782) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241820749) (lf 115456908869652) (lf 6241820749) (lf 6241820749)) (lf 3457325)) (node (node (lf 120409073901723) (lf 9298276022413756923988) (lf 120409073901723) (lf 120409073901723)) (node (lf 112163609419908) (lf 738665112927502344) (lf 112163609419908) (lf 112163609419908)) (node (lf 136355549880520) (lf 945840592331096090) (lf 136355549880520) (lf 136355549880520)) (lf 3178861)) (node (node (lf 57727112241161) (lf 945844441829752844) (lf 57727112241161) (lf 57727112241161)) (node (lf 990906280989720716) (lf 76974001635340) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 66528440148023) (lf 7248363570) (lf 66528440148023) (lf 66528440148023)) (lf 9372080975723843518480))) (node (node (node (lf 7379454317793297612932) (lf 9372080988917983051816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 64324987412517) (lf 141298251022372) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577667287) (lf 1107975676205760532) (lf 16577667287) (lf 16577667287)) (lf 3383707)) (node (node (lf 114908697059465) (lf 8043744288718243676218) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228341807) (lf 141302814310504) (lf 4228341807) (lf 4228341807)) (node (lf 8523604059) (lf 7231862351899992031258) (lf 8523604059) (lf 8523604059)) (lf 3195205)) (node (node (lf 34636696870927) (lf 9372081032898448162936) (lf 34636696870927) (lf 34636696870927)) (node (lf 117661570228358) (lf 882780301003620360) (lf 117661570228358) (lf 117661570228358)) (node (lf 69826438094895) (lf 1044925280483164196) (lf 69826438094895) (lf 69826438094895)) (lf 3178869)) (node (node (lf 128104447385737) (lf 891801246435426318) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465225) (lf 1107963581577723918) (lf 5436465225) (lf 5436465225)) (node (lf 66528440393833) (lf 7382859826) (lf 66528440393833) (lf 66528440393833)) (lf 9371846792941266337816))) (node (node (node (lf 95117487743115) (lf 9298276000423524368428) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633258023) (lf 10805133362) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901717) (lf 134148203626516) (lf 8120901717) (lf 8120901717)) (lf 3490065)) (node (node (lf 29139004497941) (lf 9150566955237920948296) (lf 29139004497941) (lf 29139004497941)) (node (lf 516153) (lf 630578721870413832) (lf 516153) (lf 516153)) (node (lf 778333) (lf 9076545766473557393434) (lf 778333) (lf 778333)) (lf 3195211)) (node (node (lf 270361) (lf 725164211529007112) (lf 270361) (lf 270361)) (node (lf 128106595147913) (lf 76969169551372) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852679251) (lf 891803990382493734) (lf 7852679251) (lf 7852679251)) (lf 3309947)) (node (node (lf 59926403915789) (lf 3355713556) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948553) (lf 747675606824828942) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979451) (lf 1098986069406154820) (lf 69827377979451) (lf 69827377979451)) (lf 9371900838335818137628))))) (node (node (node (node (node (lf 1138821) (lf 9372026939125384740892) (lf 1138821) (lf 1138821)) (node (lf 12684992677) (lf 141300398063636) (lf 12684992677) (lf 12684992677)) (node (lf 6107603027) (lf 945833992576712718) (lf 6107603027) (lf 6107603027)) (node (lf 69827243696187) (lf 115456908869706) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 86321394720901) (lf 9371765740242601426990) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819292327) (lf 17247879218) (lf 12819292327) (lf 12819292327)) (node (lf 14564384969) (lf 945863679390810132) (lf 14564384969) (lf 14564384969)) (lf 3473689)) (node (node (lf 14429708441) (lf 8043708269816829296716) (lf 14429708441) (lf 14429708441)) (node (lf 1564861) (lf 639585921259388936) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 945840589646479386) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490125)) (node (node (lf 1319057) (lf 882794046778015752) (lf 1319057) (lf 1319057)) (node (lf 128107668906121) (lf 1044912086343385100) (lf 128107668906121) (lf 128107668906121)) (node (lf 8255332435) (lf 91267652796454) (lf 8255332435) (lf 8255332435)) (lf 3506557))) (node (node (node (lf 13355835527) (lf 9150666011339979096094) (lf 13355835527) (lf 13355835527)) (node (lf 855780697969049742) (lf 17247977492) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327672045637) (lf 1044913187063660558) (lf 64327672045637) (lf 64327672045637)) (lf 69827243729007)) (node (node (lf 43432789811215) (lf 8855419039062914973748) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622839) (lf 141300398506052) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 127550328750100) (lf 67626072694811) (lf 67626072694811)) (lf 3326245)) (node (node (lf 14563877001) (lf 9298122896727891165262) (lf 14563877001) (lf 14563877001)) (node (lf 1613893) (lf 693629112761401352) (lf 1613893) (lf 1613893)) (node (lf 2900082) (lf 8560181047596826542106) (lf 2900082) (lf 2900082)) (lf 3514795)) (node (node (lf 161631833489447) (lf 725164211797442572) (lf 161631833489447) (lf 161631833489447)) (node (lf 59928551710733) (lf 747674507313201164) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664330421) (lf 107760327360562) (lf 139104664330421) (lf 139104664330421)) (lf 9150485859658302554128))) (node (node (node (lf 110510650499205) (lf 8855355982071061905448) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879653521) (lf 1157560354500165658) (lf 11879653521) (lf 11879653521)) (node (lf 65427317907539) (lf 1098962979258581012) (lf 65427317907539) (lf 65427317907539)) (lf 2105585)) (node (node (lf 7600842271574514024582) (lf 9372062982216054931510) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8389107757) (lf 17247879242) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 134148204101652) (lf 8389369885) (lf 8389369885)) (lf 3506485)) (node (node (lf 15944730714125) (lf 9372026971011221946454) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468220762757857351) (lf 882780298319118344) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68727060930637) (lf 84670583504922) (lf 68727060930637) (lf 68727060930637)) (lf 3211631)) (node (node (lf 97318121824421) (lf 1157559254048997388) (lf 97318121824421) (lf 97318121824421)) (node (lf 61028197556239) (lf 738668406630416398) (lf 61028197556239) (lf 61028197556239)) (node (lf 13798732086666477846614) (lf 1044950569250865202) (lf 13798732086666477846614) (lf 13798732086666477846614)) (lf 7527046284777389129752))) (node (node (node (lf 1155211) (lf 8855355984270085161004) (lf 1155211) (lf 1155211)) (node (lf 93091568025198314593222676) (lf 1157540564095877158) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134471) (lf 945847186716147732) (lf 14430134471) (lf 14430134471)) (lf 3178765)) (node (node (lf 221205) (lf 9150566947541339553850) (lf 221205) (lf 221205)) (node (lf 8523341855) (lf 17247879276) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 738675008666370074) (lf 8523603999) (lf 8523603999)) (lf 3211591)) (node (node (lf 86441664369572614550798350) (lf 17247584289) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57730333745221) (lf 945830695921139720) (lf 57730333745221) (lf 57730333745221)) (node (lf 1974385) (lf 90168141168676) (lf 1974385) (lf 1974385)) (lf 3277175)) (node (node (lf 12550791341) (lf 1157552657113350158) (lf 12550791341) (lf 12550791341)) (node (lf 5436448785) (lf 7231817309306648477710) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955257345633878072) (lf 135247849963570) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9372080980121890029592)))) (node (node (node (node (lf 11074084997) (lf 7379508364282998194206) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 141300532297748) (lf 103915460010125) (lf 103915460010125)) (node (lf 7718264915) (lf 1098956382189010958) (lf 7718264915) (lf 7718264915)) (node (lf 13946306040905085960250) (lf 1044950570459005010) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 112711552868493) (lf 9371864819434403758126) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974287311014) (lf 891820489163980868) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885013) (lf 1098986069003108372) (lf 16711885013) (lf 16711885013)) (lf 3391773)) (node (node (lf 14429905031) (lf 8855419052257054507084) (lf 14429905031) (lf 14429905031)) (node (lf 2105535) (lf 882780298318872584) (lf 2105535) (lf 2105535)) (node (lf 2105567) (lf 1098962979258777626) (lf 2105567) (lf 2105567)) (lf 3490133)) (node (node (lf 160532187676709) (lf 141296371580936) (lf 160532187676709) (lf 160532187676709)) (node (lf 8560262138234951729288) (lf 1107962482066096140) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727597867123) (lf 891803993872318502) (lf 68727597867123) (lf 68727597867123)) (lf 7600743184681767469072))) (node (node (node (lf 1122313) (lf 7527046293573482151976) (lf 1122313) (lf 1122313)) (node (lf 3288703017) (lf 84671052791834) (lf 3288703017) (lf 3288703017)) (node (lf 119311307530437) (lf 1098956382592204814) (lf 119311307530437) (lf 119311307530437)) (lf 115457138711704186634616894)) (node (node (lf 1216014783430770703) (lf 9297996782744185028662) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416524441) (lf 1044943976006484038) (lf 12416524441) (lf 12416524441)) (node (lf 122060556427474) (lf 135247849668628) (lf 122060556427474) (lf 122060556427474)) (lf 3309863)) (node (node (lf 32437673631771) (lf 9371927887421373104206) (lf 32437673631771) (lf 32437673631771)) (node (lf 178126521434181) (lf 8559982879317617229832) (lf 178126521434181) (lf 178126521434181)) (node (lf 62129453998121) (lf 9076689881661633511450) (lf 62129453998121) (lf 62129453998121)) (lf 3228003)) (node (node (lf 819750800968704134) (lf 747686058225090572) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912724033677) (lf 76970780409868) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355885252788) (lf 108858899480626) (lf 136355885252788) (lf 136355885252788)) (lf 9150503874056812068880))) (node (node (node (lf 92919001391241) (lf 9371873823335123632168) (lf 92919001391241) (lf 92919001391241)) (node (lf 7717953587) (lf 141298250629156) (lf 7717953587) (lf 7717953587)) (node (lf 12618104422856315822162) (lf 90163309215764) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3318163)) (node (node (lf 44531361898509) (lf 9371864826031473524794) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980091067) (lf 17247977546) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 135247849963540) (lf 14832853149) (lf 14832853149)) (lf 3408193)) (node (node (lf 85837127663781805736280076) (lf 9372026973210245202010) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179226167328839) (lf 1044909887320375304) (lf 179226167328839) (lf 179226167328839)) (node (lf 1639378441600868428) (lf 1107970178916728858) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3342703)) (node (node (lf 128104984289447) (lf 88520215658510) (lf 128104984289447) (lf 128104984289447)) (node (lf 122059751022790) (lf 891790796242714638) (lf 122059751022790) (lf 122059751022790)) (node (lf 136905775308983) (lf 1108000964973576242) (lf 136905775308983) (lf 136905775308983)) (lf 7600869289869380583448))) (node (node (node (lf 1155085) (lf 9371900847131911159852) (lf 1155085) (lf 1155085)) (node (lf 1098981675520925860) (lf 1157559255793827878) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16577716439) (lf 107756703334420) (lf 16577716439) (lf 16577716439)) (lf 3211535)) (node (node (lf 679963) (lf 9372026955618059157562) (lf 679963) (lf 679963)) (node (lf 17114325179) (lf 141303619682414) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 7231871359099246788634) (lf 14967070879) (lf 14967070879)) (lf 3342663)) (node (node (lf 14966579355) (lf 141303619682337) (lf 14966579355) (lf 14966579355)) (node (lf 99135754527527676485861384) (lf 1098953084057321480) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 111225898279995991730552880) (lf 9002902910864219226148) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3473785)) (node (node (lf 1417355) (lf 141296774627342) (lf 1417355) (lf 1417355)) (node (lf 14027448525) (lf 693632415188598798) (lf 14027448525) (lf 14027448525)) (node (lf 136905641238745) (lf 135248118464562) (lf 136905641238745) (lf 136905641238745)) (lf 9371720694350722990108)))) (node (node (node (node (lf 13221798021) (lf 8855337962174994251806) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 141301337702420) (lf 61026049777679) (lf 61026049777679)) (node (lf 14363033811) (lf 882783599672721422) (lf 14363033811) (lf 14363033811)) (node (lf 68727732019261) (lf 1108000965242306642) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 112711552966797) (lf 9371873826633658515502) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639465) (lf 945863682545041476) (lf 3825639465) (lf 3825639465)) (node (lf 16711884953) (lf 945864778902454292) (lf 16711884953) (lf 16711884953)) (lf 3359007)) (node (node (lf 117659959230598) (lf 9298239989218691383372) (lf 117659959230598) (lf 117659959230598)) (node (lf 2105533) (lf 1044909887320129544) (lf 2105533) (lf 2105533)) (node (lf 2105565) (lf 7748515301152875118618) (lf 2105565) (lf 2105565)) (lf 3490135)) (node (node (lf 99517413499013) (lf 141296371875848) (lf 99517413499013) (lf 99517413499013)) (node (lf 181424653697099) (lf 693631311784656908) (lf 181424653697099) (lf 181424653697099)) (node (lf 66528305913909) (lf 891820483057057842) (lf 66528305913909) (lf 66528305913909)) (lf 8855193839290336739344))) (node (node (node (lf 40134926082057) (lf 9371765736944066543656) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703081) (lf 141297579540506) (lf 7583703081) (lf 7583703081)) (node (lf 134704470319301) (lf 84665750994964) (lf 134704470319301) (lf 134704470319301)) (lf 2105473)) (node (node (lf 96217938927759) (lf 8855364996966898057270) (lf 96217938927759) (lf 96217938927759)) (node (lf 67623924949019) (lf 141300532625478) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869901) (lf 115456103563284) (lf 6241869901) (lf 6241869901)) (lf 3522857)) (node (node (lf 120409073885339) (lf 9372062995410194464846) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111478853765) (lf 693629117593239560) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361843598065704) (lf 945840591525789722) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3178857)) (node (node (lf 1384489) (lf 1157532865769537548) (lf 1384489) (lf 1384489)) (node (lf 114362968211596) (lf 76973196328972) (lf 114362968211596) (lf 114362968211596)) (node (lf 69827109511283) (lf 108859839004722) (lf 69827109511283) (lf 69827109511283)) (lf 9298239956233342550032))) (node (node (node (lf 6198790635083801870468) (lf 9372026945722454507560) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339638579237) (lf 1157559255659610148) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384979) (lf 945846087204503572) (lf 14564384979) (lf 14564384979)) (lf 3482023)) (node (node (lf 82209907429036952849072136) (lf 9298086856935755857978) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091053) (lf 1157559258746617938) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 135248118464532) (lf 14832738461) (lf 14832738461)) (lf 3522881)) (node (node (lf 8117414157133615939724) (lf 9298276037806919712880) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117661570236615) (lf 1107960283043086344) (lf 117661570236615) (lf 117661570236615)) (node (lf 69826572574799) (lf 891802890870865956) (lf 69826572574799) (lf 69826572574799)) (lf 3482023)) (node (node (lf 128104984289445) (lf 1157516373229092878) (lf 128104984289445) (lf 128104984289445)) (node (lf 999913480378695822) (lf 78072573493262) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136356019486902) (lf 1099005860212703282) (lf 136356019486902) (lf 136356019486902)) (lf 7822320290746845429784))) (node (node (node (lf 42334217805837) (lf 9150666019036560490540) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675520925860) (lf 141300398063666) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401673) (lf 127550328553492) (lf 5973401673) (lf 5973401673)) (lf 3408145)) (node (node (lf 3557007381) (lf 9371873840927309676616) (lf 3557007381) (lf 3557007381)) (node (lf 17114325167) (lf 141303619731572) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 747682207786909722) (lf 17114587343) (lf 17114587343)) (lf 3490121)) (node (node (lf 1318945) (lf 1157503178686709768) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 639588120148426764) (lf 110514274869385) (lf 110514274869385)) (node (lf 1153054011328954544) (lf 1098968477220110372) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3219847)) (node (node (lf 102266259734666) (lf 141298250317844) (lf 102266259734666) (lf 102266259734666)) (node (lf 14027432137) (lf 693632416128122894) (lf 14027432137) (lf 14027432137)) (node (lf 9445854496202495295672) (lf 9076743947946906239044) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 7600977378459460927516)))) (node (node (node (node (lf 11208302727) (lf 9298077834343338311710) (lf 11208302727) (lf 11208302727)) (node (lf 97318524477583) (lf 17247879188) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135158341) (lf 945833994321805326) (lf 64327135158341) (lf 64327135158341)) (lf 140754468896956)) (node (node (lf 7527046286980775231620) (lf 9372080992216517935150) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120639513) (lf 141300398391364) (lf 8120639513) (lf 8120639513)) (node (lf 67626341195851) (lf 1098987168514752532) (lf 67626341195851) (lf 67626341195851)) (lf 3178789)) (node (node (lf 10330573028833030774804) (lf 9372081008709192351820) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1450145) (lf 1107960283042840584) (lf 1450145) (lf 1450145)) (node (lf 1777825) (lf 9002893898167406329882) (lf 1777825) (lf 1777825)) (lf 3408225)) (node (node (lf 98967590576260) (lf 725157614727577612) (lf 98967590576260) (lf 98967590576260)) (node (lf 44535388921925) (lf 693631315676971020) (lf 44535388921925) (lf 44535388921925)) (node (lf 13724918087124272185396) (lf 107759387836466) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 7379517363785671557136))) (node (node (node (lf 110510650499207) (lf 7600959370658021179432) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686383) (lf 84671053266970) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269854716114) (lf 945840589646282772) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1056881)) (node (node (lf 113811198828687) (lf 9371909859828724056118) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074925) (lf 141301337702474) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 127550597431316) (lf 8389369941) (lf 8389369941)) (lf 3506477)) (node (node (lf 837756402579759242) (lf 9372081013107238862932) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 116561655931012) (lf 738665113867026440) (lf 116561655931012) (lf 116561655931012)) (node (lf 136355549880488) (lf 1044919783193903130) (lf 136355549880488) (lf 136355549880488)) (lf 3195245)) (node (node (lf 57727112224777) (lf 1157540562351046668) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 945832895749701644) (lf 1695823) (lf 1695823)) (node (lf 69826975260759) (lf 7382581298) (lf 69826975260759) (lf 69826975260759)) (lf 7379400274593406222360))) (node (node (node (lf 7379454317793767399558) (lf 9371765739143089799212) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 64324987412501) (lf 91270270042150) (lf 64324987412501) (lf 64324987412501)) (node (lf 122609976631495) (lf 90168141053972) (lf 122609976631495) (lf 122609976631495)) (lf 3178761)) (node (node (lf 6493974569610265067656) (lf 8855401027962940342330) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228309039) (lf 141302814326888) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 7305649328194964455450) (lf 6376054863) (lf 6376054863)) (lf 3227973)) (node (node (lf 52228882915343) (lf 141296371245064) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 945830694042025992) (lf 1646665) (lf 1646665)) (node (lf 1648386740367253582) (lf 90167201644580) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3277173)) (node (node (lf 6789194545579406164104) (lf 1157533965415399438) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7583965263) (lf 78073513017358) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445950943320) (lf 134148204101682) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 9150503878454858579992))) (node (node (node (lf 112709673787531) (lf 9372062976718496792620) (lf 112709673787531) (lf 112709673787531)) (node (lf 65425170161703) (lf 17247584306) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973385241) (lf 135247849472020) (lf 5973385241) (lf 5973385241)) (lf 3522833)) (node (node (lf 46731190542357) (lf 9298239987019668127816) (lf 46731190542357) (lf 46731190542357)) (node (lf 516145) (lf 639585915219591176) (lf 516145) (lf 516145)) (node (lf 778329) (lf 747682208726433818) (lf 778329) (lf 778329)) (lf 3244363)) (node (node (lf 270353) (lf 738678858701897736) (lf 270353) (lf 270353)) (node (lf 128107132035269) (lf 882782497342128140) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852679219) (lf 91264431570982) (lf 7852679219) (lf 7852679219)) (lf 3391869)) (node (node (lf 11068316686594672459788) (lf 10804936724) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027399313) (lf 7748380186566983991310) (lf 14027399313) (lf 14027399313)) (node (lf 68727732068443) (lf 1107993268660912196) (lf 68727732068443) (lf 68727732068443)) (lf 8855401011470265925660))))) (node (node (node (node (node (lf 1138823) (lf 9372080982320913285148) (lf 1138823) (lf 1138823)) (node (lf 11611185293) (lf 108856349040660) (lf 11611185293) (lf 11611185293)) (node (lf 7718215763) (lf 1044913185855258638) (lf 7718215763) (lf 7718215763)) (node (lf 69827243499579) (lf 1108019656671526986) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 95117487743109) (lf 7600977388355065577518) (lf 95117487743109) (lf 95117487743109)) (node (lf 135802505322663) (lf 141303619682354) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885015) (lf 1044942872669356052) (lf 16711885015) (lf 16711885015)) (lf 3490073)) (node (node (lf 14429659271) (lf 9298086866831360507980) (lf 14429659271) (lf 14429659271)) (node (lf 1564857) (lf 639585922064695304) (lf 1564857) (lf 1564857)) (node (lf 1827037) (lf 1044919782925025306) (lf 1827037) (lf 1827037)) (lf 3277139)) (node (node (lf 1351717) (lf 1157532865501102088) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 76973061865484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8255332403) (lf 891803990651093030) (lf 8255332403) (lf 8255332403)) (lf 3383707))) (node (node (node (lf 1368199) (lf 9298239963929923944478) (lf 1368199) (lf 1368199)) (node (lf 3288719405) (lf 738678859909857306) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 78072708431886) (lf 64327135043605) (lf 64327135043605)) (lf 69827243728991)) (node (node (lf 43433863553039) (lf 9372026952319524274228) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622761) (lf 108862456283206) (lf 12416622761) (lf 12416622761)) (node (lf 67626072629275) (lf 7248363540) (lf 67626072629275) (lf 67626072629275)) (lf 3162407)) (node (node (lf 972878685320454280) (lf 9371909873022863589454) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 46734412161093) (lf 7231817306008113594376) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 891797395863027738) (lf 1908841) (lf 1908841)) (lf 3539297)) (node (node (lf 161631833538599) (lf 1157509776025010188) (lf 161631833538599) (lf 161631833538599)) (node (lf 59928551661581) (lf 7305658327697637818380) (lf 59928551661581) (lf 59928551661581)) (node (lf 138555110105300) (lf 108856617779250) (lf 138555110105300) (lf 138555110105300)) (lf 9298059812248247402512))) (node (node (node (lf 92919001325701) (lf 9298077839840896450600) (lf 92919001325701) (lf 92919001325701)) (node (lf 16174686377) (lf 141297579933722) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003847) (lf 1107970178647539732) (lf 65426781003847) (lf 65426781003847)) (lf 3187075)) (node (node (lf 1187857) (lf 9372080996614564446262) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 134151224066122) (lf 8389107741) (lf 8389107741)) (node (lf 14832853205) (lf 135247849947156) (lf 14832853205) (lf 14832853205)) (lf 3424567)) (node (node (lf 85835946946058649289785356) (lf 9372081014206750490710) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1468220762757857351) (lf 891787497708077064) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68727060930605) (lf 1107970178648227866) (lf 68727060930605) (lf 68727060930605)) (lf 3244399)) (node (node (lf 101716168335525) (lf 1107974028415385612) (lf 101716168335525) (lf 101716168335525)) (node (lf 52232104501263) (lf 747675606019375118) (lf 52232104501263) (lf 52232104501263)) (node (lf 13798732086666477846582) (lf 115455969345586) (lf 13798732086666477846582) (lf 13798732086666477846582)) (lf 7379481339386699038744))) (node (node (node (lf 10403045515) (lf 9150503889449974857772) (lf 10403045515) (lf 10403045515)) (node (lf 134702591025317) (lf 1157552658723962918) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650899) (lf 91266847391764) (lf 16577650899) (lf 16577650899)) (lf 3244301)) (node (node (lf 417813) (lf 9371927876426256826426) (lf 417813) (lf 417813)) (node (lf 12819325111) (lf 141303619682412) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 9002749782979330211866) (lf 14967070935) (lf 14967070935)) (lf 3227975)) (node (node (lf 10551960982613844549646) (lf 141301337702433) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 57729259970569) (lf 945830696726446088) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946281) (lf 882795695105933348) (lf 62129856946281) (lf 62129856946281)) (lf 3408249)) (node (node (lf 11745468555) (lf 141296774512654) (lf 11745468555) (lf 11745468555)) (node (lf 7583965257) (lf 7305604285601620901902) (lf 7583965257) (lf 7583965257)) (node (lf 136905775554793) (lf 8188182578) (lf 136905775554793) (lf 136905775554793)) (lf 7379409283991684235292)))) (node (node (node (node (lf 13221568645) (lf 9371765731446508404766) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580074636) (lf 10805133332) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12470512453668972429395) (lf 1107963581577969678) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 2072701) (lf 115456909082706) (lf 2072701) (lf 2072701))) (node (node (lf 95118293049477) (lf 7896134300734210031662) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825655861) (lf 1157533969039278148) (lf 3825655861) (lf 3825655861)) (node (lf 14564368537) (lf 1107993268392067092) (lf 14564368537) (lf 14564368537)) (lf 3440925)) (node (node (lf 100066162573446) (lf 9150566957436944203852) (lf 100066162573446) (lf 100066162573446)) (node (lf 1548473) (lf 891787497707831304) (lf 1548473) (lf 1548473)) (node (lf 1826977) (lf 1107970178647736346) (lf 1826977) (lf 1826977)) (lf 3539285)) (node (node (lf 99517413531813) (lf 1044923633363648520) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769480) (lf 76974001389580) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 64329148440629) (lf 91266847686694) (lf 64329148440629) (lf 64329148440629)) (lf 7379400270195359711248))) (node (node (node (lf 22541666230281) (lf 8855211866882985787432) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702993) (lf 141297579343898) (lf 3288702993) (lf 3288702993)) (node (lf 134704738771155) (lf 1107963581846962190) (lf 134704738771155) (lf 134704738771155)) (lf 140754603131102)) (node (node (lf 96216999387275) (lf 9371846809433940754486) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622825) (lf 1157552660871446598) (lf 16711622825) (lf 16711622825)) (node (lf 999920078253867162) (lf 8187887636) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326247)) (node (node (lf 50029859676187) (lf 9150666037728258162766) (lf 50029859676187) (lf 50029859676187)) (node (lf 178126521466949) (lf 693629116653715464) (lf 178126521466949) (lf 178126521466949)) (node (lf 66527500509225) (lf 891797396802551834) (lf 66527500509225) (lf 66527500509225)) (lf 3260771)) (node (node (lf 95668787273862) (lf 88520081686540) (lf 95668787273862) (lf 95668787273862)) (node (lf 121509793800333) (lf 945832893065084940) (lf 121509793800333) (lf 121509793800333)) (node (lf 138554908508340) (lf 108859033698354) (lf 138554908508340) (lf 138554908508340)) (lf 9371864802941729341456))) (node (node (node (lf 110511187435657) (lf 8855419032465845207080) (lf 110511187435657) (lf 110511187435657)) (node (lf 7717969971) (lf 1157552658589745188) (lf 7717969971) (lf 7717969971)) (node (lf 12618104422856315822150) (lf 882795691481792532) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3350935)) (node (node (lf 26939175854089) (lf 7896134307331279798330) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058221) (lf 1157552661676752978) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 8188182548) (lf 14832804045) (lf 14832804045)) (lf 3440961)) (node (node (lf 85837127663781805736230924) (lf 9298276025712291807322) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393167559) (lf 74774038855688) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441600868396) (lf 747687701452734500) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3408241)) (node (node (lf 128105521160359) (lf 141296773791758) (lf 128105521160359) (lf 128105521160359)) (node (lf 999913480378695822) (lf 78070291791886) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140204310192311) (lf 115456908869682) (lf 140204310192311) (lf 140204310192311)) (lf 7379517368183718068248))) (node (node (node (lf 24740957921293) (lf 8855419034664868462636) (lf 24740957921293) (lf 24740957921293)) (node (lf 134153036562613) (lf 1157560355305472038) (lf 134153036562613) (lf 134153036562613)) (node (lf 16577650887) (lf 108856349179924) (lf 16577650887) (lf 16577650887)) (lf 3244303)) (node (node (lf 679987) (lf 9372062984415078187066) (lf 679987) (lf 679987)) (node (lf 12819292335) (lf 141303753916526) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 7305658335394219212826) (lf 14967038159) (lf 14967038159)) (lf 3375433)) (node (node (lf 122606218076303) (lf 17247977505) (lf 122606218076303) (lf 122606218076303)) (node (lf 114912455614661) (lf 1107960283312078856) (lf 114912455614661) (lf 114912455614661)) (node (lf 111225898279994892218925104) (lf 1107975676206071844) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3506553)) (node (node (lf 1532079) (lf 88521021014036) (lf 1532079) (lf 1532079)) (node (lf 14027448521) (lf 693632415322816526) (lf 14027448521) (lf 14027448521)) (node (lf 136905641238713) (lf 945863679390859332) (lf 136905641238713) (lf 136905641238713)) (lf 7379481341585722294300)))) (node (node (node (node (lf 882795696314450053) (lf 9150485867354883948574) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 61027123585039) (lf 127554154201108) (lf 61027123585039) (lf 61027123585039)) (node (lf 14631469267) (lf 882783600478027790) (lf 14631469267) (lf 14631469267)) (node (lf 114852675792889672658288700) (lf 1108013059870212200) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6346382602072256233604) (lf 9150666020136072118318) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3825639449) (lf 1157540566109143108) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 1044943972181000212) (lf 1794139) (lf 1794139)) (lf 3408159)) (node (node (lf 117659959279750) (lf 9372026965513663807564) (lf 117659959279750) (lf 117659959279750)) (node (lf 1515697) (lf 74774038609928) (lf 1515697) (lf 1515697)) (node (lf 1810593) (lf 8560172040397571784730) (lf 1810593) (lf 1810593)) (lf 3539287)) (node (node (lf 98967590600869) (lf 1157559253780561928) (lf 98967590600869) (lf 98967590600869)) (node (lf 181425459003467) (lf 7231817308207136849932) (lf 181425459003467) (lf 181425459003467)) (node (lf 68727329169461) (lf 107757106135090) (lf 68727329169461) (lf 68727329169461)) (lf 7527046280379342618640))) (node (node (node (lf 1188989886728896521) (lf 7379535391378320605224) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7583703057) (lf 1157540563290570778) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771141) (lf 882790193923571732) (lf 134704738771141) (lf 134704738771141)) (lf 1056895)) (node (node (lf 113811198713999) (lf 9150512902146787754038) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107355) (lf 1157559257941311558) (lf 12685107355) (lf 12685107355)) (node (lf 8389369947) (lf 1098993765584617492) (lf 8389369947) (lf 8389369947)) (lf 3375405)) (node (node (lf 102815008776331) (lf 9372081009808703979598) (lf 102815008776331) (lf 102815008776331)) (node (lf 117111747289221) (lf 738665109035188232) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803241) (lf 9002956948562189631514) (lf 136905372803241) (lf 136905372803241)) (lf 3211625)) (node (node (lf 22542605918217) (lf 891801246301208588) (lf 22542605918217) (lf 22542605918217)) (node (lf 120960239378572) (lf 1098955282677383180) (lf 120960239378572) (lf 120960239378572)) (node (lf 69827109511255) (lf 115454224449586) (lf 69827109511255) (lf 69827109511255)) (lf 9372026932528314974224))) (node (node (node (lf 7379382255801213173892) (lf 9298275998224501112872) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538661834789) (lf 1157560355171254308) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415303) (lf 90167201529876) (lf 135804250415303) (lf 135804250415303)) (lf 3514795)) (node (node (lf 82209907429036952849055752) (lf 9371873833230728282170) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091037) (lf 1157560358258262098) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 6125057707475405668378) (lf 16980353181) (lf 16980353181)) (lf 3547567)) (node (node (lf 990895282853224588) (lf 9372063014101892137072) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 113263121064070) (lf 74774978379784) (lf 113263121064070) (lf 113263121064070)) (node (lf 69826572574767) (lf 90164919943204) (lf 69826572574767) (lf 69826572574767)) (lf 3506545)) (node (node (lf 101716168319113) (lf 88520215904270) (lf 101716168319113) (lf 101716168319113)) (node (lf 122059683840142) (lf 78072707710990) (lf 122059683840142) (lf 122059683840142)) (node (lf 139654554370230) (lf 1108013059601662002) (lf 139654554370230) (lf 139654554370230)) (lf 8043681219631762702360))) (node (node (node (lf 1207006484530069517) (lf 9298239971626505338924) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1499191) (lf 108862456250418) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 7248166932) (lf 8120901719) (lf 8120901719)) (lf 3440913)) (node (node (lf 5704491029) (lf 9371900862525073948744) (lf 5704491029) (lf 5704491029)) (node (lf 17114325151) (lf 141303753949302) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 747682207921127450) (lf 14966972575) (lf 14966972575)) (lf 3539273)) (node (node (lf 270367) (lf 88519813005320) (lf 270367) (lf 270367)) (node (lf 128107132035271) (lf 693631310173995020) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986913395) (lf 1107975676474867748) (lf 7986913395) (lf 7986913395)) (lf 3244411)) (node (node (lf 1417261) (lf 91270269943828) (lf 1417261) (lf 1417261)) (node (lf 16174948557) (lf 738668407570071566) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979507) (lf 945863682075279428) (lf 69827377979507) (lf 69827377979507)) (lf 8855355975473992138780)))) (node (node (node (node (lf 13355786375) (lf 9371864810638310735902) (lf 13355786375) (lf 13355786375)) (node (lf 12819226791) (lf 141303619682324) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 945833994456023054) (lf 46734814781461) (lf 46734814781461)) (lf 1153060609204125884)) (node (node (lf 7527046286980976582788) (lf 9371765743541136310324) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416639157) (lf 141300398407748) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 1107994367903711252) (lf 52232909840411) (lf 52232909840411)) (lf 3195173)) (node (node (lf 10330573028833030774792) (lf 8043744299713359953998) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105521) (lf 74774978134024) (lf 2105521) (lf 2105521)) (node (lf 2105553) (lf 9076680874462378754074) (lf 2105553) (lf 2105553)) (lf 3440993)) (node (node (lf 1368103) (lf 1157503178955145228) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 9076491715581447454732) (lf 51132458688581) (lf 51132458688581)) (node (lf 13724936101522781667380) (lf 107759522054194) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 9371765723749927010320))) (node (node (node (lf 110512261111943) (lf 7822320299542938452008) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879686313) (lf 141297579819034) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716100) (lf 1044919782924828692) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2105599)) (node (node (lf 6420178585566483398790) (lf 9298140897932261146678) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4094074909) (lf 141302814277706) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 127550731649044) (lf 6241820701) (lf 6241820701)) (lf 3277107)) (node (node (lf 981871590655615114) (lf 8855419057754612645974) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 116561924366468) (lf 747672308289945608) (lf 116561924366468) (lf 116561924366468)) (node (lf 131957033337000) (lf 84669778198554) (lf 131957033337000) (lf 131957033337000)) (lf 3244397)) (node (node (lf 89462576903014139050622984) (lf 1157552656979132428) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 52232104534087) (lf 1044912087552032780) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826975260727) (lf 134148203823154) (lf 69826975260727) (lf 69826975260727)) (lf 7379409281792660979736))) (node (node (node (lf 7379454317793767399556) (lf 7527172396562072010796) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 64324987297813) (lf 141298384650278) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068499) (lf 91262820859924) (lf 135804653068499) (lf 135804653068499)) (lf 3211529)) (node (node (lf 7674638256168252850316) (lf 9298122885732774887482) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309023) (lf 1157559260223012968) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 7748371185964799000602) (lf 6376054815) (lf 6376054815)) (lf 3293509)) (node (node (lf 10551816850933027127310) (lf 88520082333708) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 57729259987013) (lf 74774039052296) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648386740367253550) (lf 90167335862308) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3309941)) (node (node (lf 8560118009301034123428) (lf 141296774234126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465169) (lf 6051225688587089690638) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445950943288) (lf 135247849947186) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 9371864807339775852568))) (node (node (node (lf 95118293049483) (lf 9372080991117006307372) (lf 95118293049483) (lf 95118293049483)) (node (lf 11437512784544570728498) (lf 141301337702450) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 8120901705) (lf 8187691028) (lf 8120901705) (lf 8120901705)) (lf 3424531)) (node (node (lf 46732801155093) (lf 9372026963314640552008) (lf 46732801155093) (lf 46732801155093)) (node (lf 499769) (lf 6051171642093026263048) (lf 499769) (lf 499769)) (node (lf 761945) (lf 882790193923768346) (lf 761945) (lf 761945)) (lf 3293515)) (node (node (lf 1319071) (lf 74770146402312) (lf 1319071) (lf 1319071)) (node (lf 128107668906181) (lf 891789696731086860) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255365235) (lf 945847186716246054) (lf 8255365235) (lf 8255365235)) (lf 3416479)) (node (node (lf 11068532865974057410572) (lf 8657453076) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8855378520966094717072) (lf 882783596854001678) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727732068411) (lf 115456103563338) (lf 68727732068411) (lf 68727732068411)) (lf 8855419025868775440412))))) (node (node (node (node (node (lf 9262121092) (lf 7379454321087469649950) (lf 9262121092) (lf 9262121092)) (node (lf 12684992653) (lf 108862456250388) (lf 12684992653) (lf 12684992653)) (node (lf 6107619411) (lf 78072573739022) (lf 6107619411) (lf 6107619411)) (node (lf 13946306041455445950554) (lf 134148606820426) (lf 13946306041455445950554) (lf 13946306041455445950554))) (node (node (lf 95118293082253) (lf 8043699246124900122670) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577454263) (lf 141303753916466) (lf 16577454263) (lf 16577454263)) (node (lf 14564384921) (lf 107759387836436) (lf 14564384921) (lf 14564384921)) (lf 3522841)) (node (node (lf 14429905049) (lf 8855401037858544992332) (lf 14429905049) (lf 14429905049)) (node (lf 1564849) (lf 693629111150739464) (lf 1564849) (lf 1564849)) (node (lf 1827033) (lf 84669643505690) (lf 1827033) (lf 1827033)) (lf 3391829)) (node (node (lf 160531650773029) (lf 891801246032773128) (lf 160531650773029) (lf 160531650773029)) (node (lf 7969930299079227113608) (lf 76973196083212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7718199347) (lf 891803992932794406) (lf 7718199347) (lf 7718199347)) (lf 3506559))) (node (node (node (lf 1630343) (lf 9372026940224896368670) (lf 1630343) (lf 1630343)) (node (lf 3288719377) (lf 84665751052314) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632852) (lf 78073513738254) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69827243663455)) (node (node (lf 1216014782356914191) (lf 9372080995515052818484) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416622745) (lf 141300532330566) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439131) (lf 7382581268) (lf 121510733439131) (lf 121510733439131)) (lf 3211559)) (node (node (lf 1269787) (lf 8855419053356566134862) (lf 1269787) (lf 1269787)) (node (lf 1459212463857270853) (lf 7305604282303086018568) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 66528037642313) (lf 891797395997245466) (lf 66528037642313) (lf 66528037642313)) (lf 3162467)) (node (node (lf 100617059377319) (lf 738678858970333196) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344237589254090412032012) (lf 882782497342373900) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 138555110105268) (lf 945864778902454322) (lf 138555110105268) (lf 138555110105268)) (lf 9371846788543219826704))) (node (node (node (lf 110511187370117) (lf 9371864816135868874792) (lf 110511187370117) (lf 110511187370117)) (node (lf 3691421747) (lf 90170758414372) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907527) (lf 84670582833172) (lf 65427317907527) (lf 65427317907527)) (lf 3219847)) (node (node (lf 9346855575561) (lf 8043699252721969889338) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107381) (lf 141303619682378) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 8188166164) (lf 14832853197) (lf 14832853197)) (lf 3522871)) (node (node (lf 85837127537679366701088780) (lf 9150666044325327929434) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 179225630408775) (lf 74771757154312) (lf 179225630408775) (lf 179225630408775)) (node (lf 62129722466349) (lf 9076897047244492931098) (lf 62129722466349) (lf 62129722466349)) (lf 3285391)) (node (node (lf 92919941079177) (lf 1157560353560641548) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197523471) (lf 78068681179150) (lf 61028197523471) (lf 61028197523471)) (node (lf 13798705064518622036022) (lf 115456103563314) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 9371729699350954491928))) (node (node (node (lf 1171595) (lf 9371864818334892130348) (lf 1171595) (lf 1171595)) (node (lf 134702859460773) (lf 141298385125414) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068487) (lf 1098969576328445972) (lf 135804653068487) (lf 135804653068487)) (lf 3293453)) (node (node (lf 679957) (lf 9150666026733141884986) (lf 679957) (lf 679957)) (node (lf 12819325103) (lf 141303753916524) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 738675009471676442) (lf 14967070927) (lf 14967070927)) (lf 3260743)) (node (node (lf 10671579279) (lf 141302814277665) (lf 10671579279) (lf 10671579279)) (node (lf 57729796874249) (lf 1044909888528777224) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856946257) (lf 891802891139465252) (lf 62129856946257) (lf 62129856946257)) (lf 3424633)) (node (node (lf 1433773) (lf 141296774529038) (lf 1433773) (lf 1433773)) (node (lf 5436416017) (lf 693632412906897422) (lf 5436416017) (lf 5436416017)) (node (lf 136905775554777) (lf 1108019656671526962) (lf 136905775554777) (lf 136905775554777)) (lf 7379454319987958022172)))) (node (node (node (node (lf 11074117765) (lf 7822320294045380313118) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 17247584276) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 78073513263118) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732084845) (lf 115456909099090) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 112710479093893) (lf 8043708253324154880046) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825655833) (lf 141300398112836) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 107760327360532) (lf 16711885001) (lf 16711885001)) (lf 3473693)) (node (node (lf 117658348617862) (lf 9298140910026889052236) (lf 117658348617862) (lf 117658348617862)) (node (lf 1548465) (lf 74771756908552) (lf 1548465) (lf 1548465)) (node (lf 1810649) (lf 84670583029786) (lf 1810649) (lf 1810649)) (lf 3359063)) (node (node (lf 95119098552453) (lf 1157552656710696968) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262142083443753096) (lf 6051225687487578062860) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727597867093) (lf 945847189400862758) (lf 68727597867093) (lf 68727597867093)) (lf 9371648630159615164432))) (node (node (node (lf 40133852274697) (lf 7379508369780556333096) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703085) (lf 882794047985975322) (lf 7583703085) (lf 7583703085)) (node (lf 121510330785989) (lf 738675003700232212) (lf 121510330785989) (lf 121510330785989)) (lf 1153061708849987774)) (node (node (lf 96216999387271) (lf 9371864823832450269238) (lf 96216999387271) (lf 96216999387271)) (node (lf 16711622809) (lf 141300532609094) (lf 16711622809) (lf 16711622809)) (node (lf 122060556427418) (lf 1044950569250865172) (lf 122060556427418) (lf 122060556427418)) (lf 3457321)) (node (node (lf 6107160603) (lf 9298239990318203011150) (lf 6107160603) (lf 6107160603)) (node (lf 117111747322053) (lf 693629116787933192) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361844068098088) (lf 8560235090792355086362) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3309923)) (node (node (lf 100066833784966) (lf 141296639819788) (lf 100066833784966) (lf 100066833784966)) (node (lf 120960239378628) (lf 1044912086343630860) (lf 120960239378628) (lf 120960239378628)) (node (lf 1135043461982617780) (lf 1098987168514752562) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9371873810140984098832))) (node (node (node (lf 110512261177481) (lf 9150566937645734903848) (lf 110512261177481) (lf 110512261177481)) (node (lf 11289920815357227335731) (lf 141298250907684) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 119311441748167) (lf 891802890870751252) (lf 119311441748167) (lf 119311441748167)) (lf 3416479)) (node (node (lf 82208726765350394861289480) (lf 8043708259921224646714) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685058205) (lf 141301337915474) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 1108019656671526932) (lf 16980353237) (lf 16980353237)) (lf 3473729)) (node (node (lf 121506572230797) (lf 9372063002007264231514) (lf 121506572230797) (lf 121506572230797)) (node (lf 113812943986823) (lf 74774173073416) (lf 113812943986823) (lf 113812943986823)) (node (lf 1639371844329504812) (lf 7305658340891777351716) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3441009)) (node (node (lf 128104447402121) (lf 1157509776159227918) (lf 128104447402121) (lf 128104447402121)) (node (lf 114363102445710) (lf 945833992576466958) (lf 114363102445710) (lf 114363102445710)) (node (lf 139654621749462) (lf 127550597431346) (lf 139654621749462) (lf 139654621749462)) (lf 9371765728147973521432))) (node (node (node (lf 42333143965709) (lf 9150566939844758159404) (lf 42333143965709) (lf 42333143965709)) (node (lf 134152768102564) (lf 141298385240102) (lf 134152768102564) (lf 134152768102564)) (node (lf 9076798002144061571270) (lf 4966465556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293455)) (node (node (lf 1234031381231910932) (lf 9150503904843137646664) (lf 1234031381231910932) (lf 1234031381231910932)) (node (lf 17114325175) (lf 17247977582) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 7748380193164053757978) (lf 17114587351) (lf 17114587351)) (lf 3424585)) (node (node (lf 14966579343) (lf 725156514947497992) (lf 14966579343) (lf 14966579343)) (node (lf 119310502125765) (lf 639588114242846732) (lf 119310502125765) (lf 119310502125765)) (node (lf 140753663492272) (lf 1044925281691566116) (lf 140753663492272) (lf 140753663492272)) (lf 3539321)) (node (node (lf 1433739) (lf 141297579147284) (lf 1433739) (lf 1433739)) (node (lf 16174948559) (lf 9002704740385986658318) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302812229816) (lf 8560235113882099269700) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7379508363183486566428)))) (node (node (node (node (lf 9597689991) (lf 9298059819944828796958) (lf 9597689991) (lf 9597689991)) (node (lf 11879702695) (lf 141302814277652) (lf 11879702695) (lf 11879702695)) (node (lf 14631485651) (lf 891790798793261070) (lf 14631485651) (lf 14631485651)) (node (lf 114852675792886373586534460) (lf 135248118464622) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7526974222789667537028) (lf 9372026949020989390894) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120639541) (lf 1044942876494856260) (lf 8120639541) (lf 8120639541)) (node (lf 67626206978123) (lf 108858899480596) (lf 67626206978123) (lf 67626206978123)) (lf 3440927)) (node (node (lf 1253401) (lf 9298276018015710412876) (lf 1253401) (lf 1253401)) (node (lf 1515681) (lf 74774172827656) (lf 1515681) (lf 1515681)) (node (lf 1777873) (lf 882790196608270362) (lf 1777873) (lf 1777873)) (lf 3318163)) (node (node (lf 94569275629700) (lf 1157560353292206088) (lf 94569275629700) (lf 94569275629700)) (node (lf 181425459019851) (lf 7748326142271943819276) (lf 181425459019851) (lf 181425459019851)) (node (lf 13724936103172250681428) (lf 945863679390810162) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 9371720687753653223440))) (node (node (node (lf 1188989886728962057) (lf 8855274917277769089064) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702701) (lf 1157552657918656538) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206597) (lf 891797393312530452) (lf 134705007206597) (lf 134705007206597)) (lf 1056893)) (node (node (lf 96217938911371) (lf 9371873831031705026614) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819325083) (lf 1157560357452955718) (lf 12819325083) (lf 12819325083)) (node (lf 6241869853) (lf 1108000964973576212) (lf 6241869853) (lf 6241869853)) (lf 3391789)) (node (node (lf 120407194820747) (lf 9372026969911710318676) (lf 120407194820747) (lf 120407194820747)) (node (lf 116561924391109) (lf 7748371176069194350600) (lf 116561924391109) (lf 116561924391109)) (node (lf 136904835670185) (lf 9076743924857162055706) (lf 136904835670185) (lf 136904835670185)) (lf 3309929)) (node (node (lf 57727112241189) (lf 141296640016396) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960037978252) (lf 1107962482066341900) (lf 120960037978252) (lf 120960037978252)) (node (lf 69827109511223) (lf 127550328750130) (lf 69827109511223) (lf 69827109511223)) (lf 9372062961325334003728))) (node (node (node (lf 7379454313395251101828) (lf 9372062974519473537064) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 29140480991253) (lf 90170759004196) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384967) (lf 90167335747604) (lf 14564384967) (lf 14564384967)) (lf 3547567)) (node (node (lf 79724190736521) (lf 8855392020763685584954) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341815) (lf 141301338030162) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 738675004639838234) (lf 6376087639) (lf 6376087639)) (lf 3178821)) (node (node (lf 1302559) (lf 9372081028500401651824) (lf 1302559) (lf 1302559)) (node (lf 117661167575174) (lf 7748515291257270468616) (lf 117661167575174) (lf 117661167575174)) (node (lf 62129856700463) (lf 945846087204618276) (lf 62129856700463) (lf 62129856700463)) (lf 3539313)) (node (node (lf 128105521160357) (lf 141296774037518) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465229) (lf 1098956382188765198) (lf 5436465229) (lf 5436465229)) (node (lf 2039929) (lf 127551536955442) (lf 2039929) (lf 2039929)) (lf 9298059816646293913624))) (node (node (node (lf 1207006484530167821) (lf 9372026947921477763116) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 65424767508519) (lf 141300532297778) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401625) (lf 7382384660) (lf 5973401625) (lf 5973401625)) (lf 3457297)) (node (node (lf 5704687637) (lf 8855419050058031251528) (lf 5704687637) (lf 5704687637)) (node (lf 516157) (lf 630578715964833800) (lf 516157) (lf 516157)) (node (lf 17114587295) (lf 9002758790178584969242) (lf 17114587295) (lf 17114587295)) (lf 3162443)) (node (node (lf 270365) (lf 141296371138568) (lf 270365) (lf 270365)) (node (lf 128107668906183) (lf 738667307118788620) (lf 128107668906183) (lf 128107668906183)) (node (lf 8255348851) (lf 882796790993535014) (lf 8255348851) (lf 8255348851)) (lf 3277179)) (node (node (lf 33538124849165) (lf 141298384551956) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027432081) (lf 738668411462385678) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979483) (lf 9076897070334237114436) (lf 69827377979483) (lf 69827377979483)) (lf 9371864809538799108124)))) (node (node (node (node (lf 1171591) (lf 9371873817837565493278) (lf 1171591) (lf 1171591)) (node (lf 11745419407) (lf 141303753916436) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158293) (lf 9076743918260092289038) (lf 64327135158293) (lf 64327135158293)) (lf 140754468700348)) (node (node (lf 1171471) (lf 7822320306140008218676) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 1157559257807093828) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 108859839004692) (lf 67626072694859) (lf 67626072694859)) (lf 3227941)) (node (node (lf 84628054252200188107194376) (lf 8855401038958056620110) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105505) (lf 6051225685288554807304) (lf 2105505) (lf 2105505)) (node (lf 1712289) (lf 882790197547794458) (lf 1712289) (lf 1712289)) (lf 3473761)) (node (node (lf 1324087980348211239) (lf 88520081440780) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 59928551710789) (lf 738667308058443788) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104933028053) (lf 1098986069003108402) (lf 139104933028053) (lf 139104933028053)) (lf 7822320286348798918672))) (node (node (node (lf 84122371432581) (lf 8043681228427855724584) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879686289) (lf 141297579835418) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 84669643309076) (lf 1761367) (lf 1761367)) (lf 2105597)) (node (node (lf 7600770206283894702214) (lf 9150666024534118629430) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8389107765) (lf 17247862858) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 127551536955412) (lf 8389369933) (lf 8389369933)) (lf 3391797)) (node (node (lf 981886983952621706) (lf 9298140915524447191126) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1630279) (lf 7305658325498614562824) (lf 1630279) (lf 1630279)) (node (lf 136355079848104) (lf 1098962979259252762) (lf 136355079848104) (lf 136355079848104)) (lf 3309933)) (node (node (lf 89464347826477860678582280) (lf 141296640294924) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 61028197556295) (lf 1098955283080577036) (lf 61028197556295) (lf 61028197556295)) (node (lf 65428660084791) (lf 135247849668658) (lf 65428660084791) (lf 65428660084791)) (lf 7379454317788934766616))) (node (node (node (lf 9597722763) (lf 7600977387255553949740) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 1157533967026012198) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038163) (lf 891803990382395412) (lf 14967038163) (lf 14967038163)) (lf 3293449)) (node (node (lf 7674638256168252850312) (lf 9371909862027747311674) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228243487) (lf 1157560359734657128) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 8560027925209495666714) (lf 8523604047) (lf 8523604047)) (lf 3342661)) (node (node (lf 10551960966121102983182) (lf 10805583892) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 40136939708425) (lf 74774978576392) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648379043718479918) (lf 1098968476816916516) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3211639)) (node (node (lf 8560118009301034123400) (lf 945833995731091470) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436448841) (lf 6125012664882062114830) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445950812216) (lf 8188166194) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9371873814539030609944))) (node (node (node (lf 112710479093899) (lf 7379508373079091216430) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416639143) (lf 141302814277682) (lf 12416639143) (lf 12416639143)) (node (lf 8120901657) (lf 891820483057057812) (lf 8120901657) (lf 8120901657)) (lf 3408153)) (node (node (lf 46732801187861) (lf 9372062992111659581512) (lf 46732801187861) (lf 46732801187861)) (node (lf 466993) (lf 639585917232857096) (lf 466993) (lf 466993)) (node (lf 761937) (lf 891797393312727066) (lf 761937) (lf 761937)) (lf 3342667)) (node (node (lf 1319069) (lf 88519813251080) (lf 1319069) (lf 1319069)) (node (lf 128106595131529) (lf 76970780164108) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986896979) (lf 91266847490086) (lf 7986896979) (lf 7986896979)) (lf 3441021)) (node (node (lf 90673421238059478307602444) (lf 17247387668) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 891790796242960398) (lf 1728595) (lf 1728595)) (node (lf 68727731871803) (lf 1098993765584617546) (lf 68727731871803) (lf 68727731871803)) (lf 9150666010240467468316))))))
set_option maxRecDepth 524288 in
private def p27976 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f4462832f11721904461858f0c86230478d802b0a8a216c18e831903c206342d78add0aca2baa78dc63d0c82230c32188c10c7e231428e8519063a0c6478d85250a5220cc78f8991071e07842a2854310b622bc0c6832f113a16bc2c889949e3f18f432188c10c82230c78d852910663c7c7928051007a013c02487cf0f3a05e423f83e91e6622bc7988f378c7a190c460863f118a150c289831f062626fc03787f11e6b3b9c0a94f338c7a190c460864111863c6c2948833009e1e7402887cf1e4a3c7c28e8513076a18f432188c107d21904461847f02f23cc60358f2f81aa3c8e33a86511e431a0408e4f1b8c7a190c460863f118a14742898f210a8622bc7858f231e360eba785c63d0c82230c28c831f06320a6c7928f0a9e5b02040034f238c7a190446188b90c7e23142c78f230b4a2652791c63d0c82230c45c84790c7e23142c786330bc61dac32986af0ece194433a864311823c842a188af0a8a216c28e8513063a0c4c78f8f19077208341bf818515ba07042d7818d10653c66035808b0f3a05ec78c4f218c7a19044618643118218fc462863313222b641bc837f1e3e3c843a786510ece3c9479188b90b1e11e42f14f238c7a190446189911e4a2b641bc837f15362abc1ad84191e4611d4795c3491e530cac793ce3d0dc13c9614c829b106601443e74f2393222b641bc837f0c7a190c4608f1f1e421d3c32887670c82230c31985190a26178c2c4843c9e4318f432188c10c661474289850b0ada0f841ed83e9115e22dc3ce83b901ae0f4a78fc233046a20cc027879c9e3b146418f831902493c6e31e8643118218fc462832f115e150c4c8837f15b13c661f480d49e2f129455d4f158cfe046a789c23507d215b2788c7f101260552787c2c50986178c30b87650efa1dea774c63f0c7a190446188c506320c4c2c485911dd13c36784879d005a3c2e09287ce9e13147418f831d01160382783c32d0dbe1a8c0c54e939d26068a782c6a11e071c5c36e4f018cae1a1a77fc1550fe13bf619785a49df706341344ef9807a01240034ef780ca38d277aca1f0bb2285a779c8b709c22032778c591150b294c5428a1c9ddf0ca4776c5230dae3bae3b88726948318f41898513063e05543f88a1d0632290473387cf01f23ba6136889c9ccf146418f831900320492520c63d0a260c7c18c8313148201a40038a1d02aa399c3f84a419482270c31e851306260c7c0a987f102862872733ce6714a609cc44e8a8584ae2a12733c63d0a320c7c18c8e67001622e409280fb0f9d3b9e03480069dcb2ae41df8aee921b190c320890d0a86251a771c065027d3b8656780e714313b7e0b3813c9dbb01840034edb8a3a14640088009071d3a2e352865b8ee2196a356c6ad1d160d2276cc46306b13b5e01383589dab01940034ed384ba062a174ca1b01ce2b4209ac2e9026a05c2768c23d031a076a767c63908ea135c2814ecd88ea18e414882db0b720c042f08ecb9d6e1b32762c3f31d893b26185850b02e13b1e20984ac9d8b0cbc1c349b3936226cc1904ec3865e13341d845738c8615ca4f8c9f313e20c82760c5650abd3afe0c681e09d7b0d3c0034ebb80c2025275cc6570e493ade32887669d6b140c345877d0e353ace4fb81448e43195439085028d7712fc2a481ff07521aec381c7230e051f7e3be86be8f8f1f1c05287de9d63077c014838c9d5f0c0435f877d0d9526a611e82cd031a269e4d489a70641295e52b8a5906413ab60a682630d1a1da43604eab865e0e3a4fbc6910602195436849f593ea27dc1904ea98052001a335c66b0ee61be23bcc7170ef139c62918e7103413a9e70e86f89d4b1aa4336c7610cd93a8e2f285d29d431df43454e9f8efa1d3274ec7610ee93a6e031820501291c3e3c2870e8e731dc439c4e998aee148a41cc51d0a260064003800d00120ee241bc31d0626004c008820c906b190c3208839106a149c41b4e979d020d1a74ac7170dd13a4e73186a49d23017c7354e8f9c8a0d1a326c64d0d593a36356834b1d1719343754e898ee619aa521ca8701d2290a4cbc1b3037206dc4cb8a551d0f002c0cb4e858782395a741c6430c8214e429d835b03660d1c0d08e818dd21c5c3554e7f801a001a45fc6430c8214ac29688be9cfb00347184e579cae148a73dc7610df51a8e32686a2916715642aa88b29cf300640034e778a461cb4382c7470e0939d61b885389ce7148c738c6a70ee61ca2737c1b7031139b610981a49cd700440034a2d8c8218f471b49ef93de28b407189fe9cd303f450e4e678a32144c009843c9ccb10cc2d24e638ee21a6a730c6410c7e0c6418982690b4d198e3b886629cbf39441ca4e5d9c3e1bea35ec7470d79396e01d80de9cb316e44994e578e5e394c1cb4e559c7e0ca2729c7170df9394637e85230c961cba727c05f1c9b008c0034e4b877e39261cb8e478696391671386f89c870e7c720c395065a38fe37b8e3d8ee21b5a71dc6410c7a11842e74e3995da09e45414e3788ca173a71ac01f000d38ce004805f1c63005c0034e2f80be001a716c39f065938ae291834b1c531ca4713c7730dc519263248e258e56148a493c92b0aaa249a711c463082d38862a385491291387e3b0872a9c3b1dcc3534ad395a6161c2bc8a8495a72b4c2bd8a7c93df039407489ee9c370f94119852b0ad5) (q (ReplayFast.packedGroup 6 0x97c29388f10a52211c52987ad0c7e246c289831f06261644450818d0322219c569c1411481294e28e831f063a013c0704a4182aa1fda4b5c6411187190c29d477f81da298a12fc8c30c7a19043218513063e0c4c0aa87f70a7618f412f88a1118618fc48d8643122a147418f831d031a06440ec886701c205043d646c18c8619040e4853a8c8b25ac533425f8c8218fc12885a70c7a18fc48d864112320a5c15f8591030a18cc520825f0d7e1b0432786510eca1dfc2f185dd09fa18542be86450a452906320863d123218fc48d85910c8a148c5698581145a2bc24b5c28b0c8f09e404046458e52191c37186a70e4e191436b86410c7a246431f891b0b2225ac15f88c30c86245428e831f063a14ec29c81b303b207241ad80e114d61eb40d081a3046a0ca47668a9f06920dc455a4985959a03b453f48c394fe039450b48c188ea178a45cc5231cba0e4a45bc021000d22be19488ad9e0a061a44ec6410c7a246431f891b06320c4c2c48591110709cc450485b8d161df433f4833824a1f72406c31d062620340c980090419203628e831f063a001c3e7818d00ae01e403380dc8f9f0c741898063041905060a081f50a8a01b404e89be8f3b190c3208add14a607642a0474d931226141ae898e8de3178c1b5876b09771d4c378415b802602ce00681e081270c7418c81dd03be002c71840818c86190431f863d0c66146428988c51182230c05988ad07ca11f429384bb0126056c42d822f0a8a15b43a786510dde0204419836a81031d34035863d01021f3c05988ad0a3a0c7c18e802b005e03843ce474d8c7a190c46080b3115a0f9432088c30a4e18fc462815b10b61514319822f0ada1d3432786b701262b942c8889d05860c6418981ff030a09ca0adc63d0126190c4608641118602cc45685270c7e231418c831302b6164444e880d115e150c56c82731073190c320818d0a8120ce191843c901b18f432088c301021f3c14d8179016622b423e864311822034419808b0f3a08d47918f189067203431e8641118618fc462815b0b22227404087cf0536190c46080b3115a149c23e83e50a3a144c18e8313077208341918185031a0dac41986f50466070432b86b282b718f432088c301021f3c14d80930c86230405988ad0a4e11f41f2863f118a18cc28e851315ca178c2a1876b115e194c378880d06d6056c19183b8901b18f404087cf016622b4015802f1e121e72040c63d0c86230431f88c501263ba45728543115e203425d85190a2610f47338837000e0204520480d812612ec31e86431182190446180b3115a149c31f88c50a32144c18f83190626216c2a28ad915ca164444e843d04e6049400687f183b2065a049c0930c82190c059853882b701ac31e86431182190446180b3115a149c23e83e50c660a6c2f187670ca2056c0bc86750fe2021c3ce823501a9056e035863d0c86230432088c3016622b4293847d0c7e23143198f0f02b6150c3ce808b115d12fe7338006812718f432188c10c7e231432088c3016622b42938ad90a8622bc2a2885b0b1211f428c831f06322034035808b012602043ce87f102b60a6c25f480d8c7a190c4608641118602cc45685270c7e231456c8543115e16be28e8513076912fe3e78839024912ee31e8641118602cc31f88c51172163c25d833b00223c2c52044bb8c7e18f446288b90c86230405988ad0a3a144c25d83af115d12ee2a18325153502ce31e86411186190c460863f118a12ec4578543016622e42c785a515c902ce31e8643118212ec45783e10c7e23142a184bf1e3600ac319851d0a32144c18f8313101a0c8c059838d0a4a16bc441879d046a15b43a6864f0e020ea4035806f1dfd220e31e8643118218fc46284bb115e150c78d802b0a3a0c7c18e80df015e02c444188b70aae2b8a2d7c51d1e3600ac28c80b3071a14944068333064618f432188c1097622bc1f0863f118a150c25f8633063e0c74786806b07521c04327874d0ada08d43ce83519d22037a059c80d06660c8c31e8643118218fc46284bb115e150c4b483e1097e3c6c0158641118618cc18e831906e2009c56c8529106607840ef81b11e1a01ac2d783a906a21c04327871b0a0602cc779c205013102ce31e851d063e0c7406f80b501663bca786c63d097622bc78d802b0a3a0c7c18e80e11e6e1e72406cf1b0056146428e8387004e144c18f8319024a10e423181128b5f009c31e8643118218fc46284bb115e150c78d802b0a3a0c7c18e806100be3b2406f89e5101a1e7405188b7069a045225dcf1b0056190c320851d0a3212ec2d7832f0a760e3a2d7c63d0c86230425d88331e3600ac31f88c50a320c7c18c85af0a8a3c3442d48bb804e001a2d7c63f0c7a231432088c31172163c7858ae4897712ec2d78ae511763c2e320863f0b4922ee28e8513065e0eba2d7c63d0c82230c31f88c50a32144c2c4858f11720cbc21e44bb8a3a144c25d83ae86a318f432088c308ea22ec1a8800682b718fc31e88c5058a130c32188c107d208d40bd8641118618cc18f85e30eca1d9c32786510d1619d438e814b01a2140c093815b013e3b2440644bb8c7a190c460863f118a151442d8f0b1e3600ac32088c30c661464289831f06320c4c191832f1172163c23c84bb0b5e14942f187650c9e1c1c21481250f9e03ec78845af8c7e) (ReplayFast.packedGroup 6 0x2462765c0cf1d963af675e80069dd30acc4754ecb8c863afc320831d0632003c00481db106614ec76d47dd887a09cc49b87dd11493af603089ee93b73b2c18040cf819e007c28e831f063a006406f40cf803e009c28e850b079a033c31e86430f6a24c43288897014a279c4ed870b877e2772328c31d061606a60d48222819f18f432187b5000a000475f87e102f201ac429802d04620064419870b0ca219d406a80cf07ba027c4988ebd1dd11c2e016863d0c82190c4aa829b08fe05e479046558caa1c2a774c63d0c86147418e831f01be1ed428583dd079a24c275fce671d7d1b1e32b86c69d7f3ac475ac063000d3ac628c831f063200240924ead9d6a052a1d8c51d0a260ec274fc76d0e461a12734c99506be2a7a461c52b118539765568abd077e2b6a478c2890ba1211e162814c8e9b211c3a68a8d06c22a62420c6430c7a210429388f09083190c31e884111f92b4e18e83191d7d29062948a408cef140c068871f0ca7194c33b4a818f0a1a4a32cc5030e321964349816092b7047c42d814c8ebf1dcc3af491980c23b2248ac6410c7a0c64185828b08da173a03cc079000d211e3a68365108d222e5578acf088a2b9a3fbc6430c7e18f43fb888b12ad219e18e8313041a1fdc433464595022b9c18c830b0c8923c6296885291972a841cf8ac8908314a442048c38062263a44ec63f0c7a19044ac864312ae147428c838f1202149c017898e9117151c43e48839136155c49a48678c7e18f432189570a3a0c7c18e831301c208343dc887d00e2151c4df47f78c8618f43fb484786be2ab2419c6430c82150431e89550fc2214c47e852d0066263a3fbc5430a9221da135c6430c82147428c83870a71021e13580871cc11f762c88e6884d718f431f891b010e190448c8319062609ac77888a08f9f009400347ad8c960ca23b7c319062609a236ec37f0671192e782818885b3190c32081cf0a7505060a080870c7a18fc48d8643122a144c18f831d0626083443382d915a61eb216cc31d0282147418f80e101ba07fe0338e3082830504043863d0c7e246c32189150c82144c18f831d062607fc16c820d10ce15144df899102aa1fdc03687ad0082010c2a042d983fe050429280870c8218f448c863f1236190c48a86330a320c7c18c806b001222744c8895b024a15143ee886708fe0a6c04285e30f5a1dbc11a83e901aa195c33d41ff8282149404386410c7a246431f891b0c8624543198519063e0c64189802b106604943ee847f053607fc3d680850106219c3fb854514323c3c07c8589110507fe320863d12320c7c18c802b0a3220cc09287dd053611fc0bc801100d605043e785250c7e246c3218915046a0fa401781ff10ce02343fb82c505b2228415f859101f2287216cc313010e0504292863d0c822464319831904e616242f1876703ce07a4328888b11961b3416c830083ff18cc2a281ff0ada2a6c3a783290ca21b743b3864b0bc61a842c88188906700ac18c831d010e18f43e7884703b6000c000863f1236190c48a851d0a260c7c189820d01c2219c3d68545137e01b406387f713ca054c10f81f3026202f23e7c6410366230c0a0c0870c8218f448c8643122a0c741898141041a20cc42385290f9e3b6c004808511e2263c01887ac8f9f190431e89190c86245441988470a52021c52681410f9e001c0128a65036a00644c74a41805a263a419c08702821f3c189831d041a0c640f081dd103b006c3efc009000d0506043863d0c82246431f891b0c862454289831f063a0c6418988670a8a2b64293852911e2211c01e81e1009e01243d681410fee3cd412fc0630131021e12f800f010e065c102825e8f0338a4291408784be01ac0c2863d0c82246431f891b0c862454319808711e20f9429381ff10ce06344508591057e14e456e42bf8c8218fc2d341ff845e151416181ff0ada3a7c35b408784be01ac0c2863d0c7e246c3218915010e00ac02787ad02f608d41f480d50ce6193c35b82bf114206344338545058607fa15fc63d010e01443ee804f0f5a190448c863f1236164415f408784be003c31e8641123218fc48d851d0a260c7c18e8313010e1644450818d09f205440308099000e1ad600f80de89f3147418f831d013a026c02f80de810f097c007806b030a190431e89190c7e246c28e8519063e0c7418c87df0f5a037c02f80870fee026c26182c5031a228414b84f901f220ca27cc1771d59021e28e831d063e037c04f825f00d6061431e863f1236190c48a86330a260c4c0438867045e1514161896903fe1ad435c86590ca61a4c3c081510c2e049c27c815f02ce20723efc25f001e144c18f8313018a1f7c0c6809d013201840a847df8c7a146418f8319114220cc15fc63d018a097c0078513063e0c4c15f80f90fee05440308ef2857f190431e891908fe0a5c31f891b057e05ec0c282630d7e193c78a425f830a190431e89190c7e246c32189150a32144c18f83190626097c293852911e2211c52987ad1cba05ec520818d11420afc0aa87f70fbe04943ee80f91436159450c47df852e00ac02887dd08fe03e408f82630fbe19fa01ec51d0a320c7418c803d1d613b3601481de948318f432089190c86245412f852711e214a44238a530f5a18fc48d8513063e0c4c4338545137e01b45204e5d8c7a190448c8643122a))) (q (q (ReplayFast.packedGroup 6 0x255c16280b70c9e1dec26186330c2e033c28e85130fee0ed40a040c98c8618f4062806d019221da065c591052e098a064c00b031a015c733805c817302dc327863f0c7a190c4ab864112aa04142c48591114a032c06680cf0c7a190c28e831d063e03843da863f12ae130c0bb80b70c9e1a2c08285890c8225542c888a50196211c0378141019224dc28c80b91d55032e321863d019224dc28e831d063e033c07087b50e0218fc4ab84c30a32144c18c80cb024a10f43f08323065e021c03783e3026a0ea2082c6430c7a02dc32780c9126e147418e831f019e03843da877b0d1618fc4ab82c5098618cc28c83190c2e041409287e101f2229406580b9071e0cbc043806f026b1fdc4b8818d005a214a065c63d0c860c7c18c8519024a1f8407c88a50a3a0c7406780e10f6a23f441980cb031a01b443b41058c7a190c28e831d063e033c07087b50c7e255c26181770a26211c037814107720cbc066c8fd0c7a190c28e831d063e033c07087b50a320c640928977005e1f82064c63d0c86147418e831f019e03843da87070d1618fc4ab84c302ee19044aa85130b1e11e40648847085201bc19183b902810326321863d0a320c7c18c80fb0191032e31e86430a3a0c7418f80cf01c21ed428c831912e200bc064c1250fc102e631e86430a3a0c7418f80cf01c21ed405b864f0d1618fc4ab82c5098605dc05c832f010e01bc0a5812713dd02e6360851d0a320e1c28c8513063e0c6401381250872118c48a8112816f18fc31e864312ae0b140bb80cf0c822554319851d0a32144c18f831d0cfe1d9406488a5016e1f8423f829b023a046c01580fb01c224dc3da802d005e214c47e80cb030a063443b806d019a0e3c05c843c819b08b4191832f010e0f8c35d40cb8c660c7418c831304e6078405cc5890a4a178a05bc765019e18f4320864312aa18cc28e831f063a03344a18475016e1ed407085b9009601344298541053226f450b85e10286032a05bc63d0c82190c4aa80cd1286041405b8299026e214a05bc63d0c86032445280cd12861b2c0bb863f0c7a190c4ab82c50c661d94320895508ea0414180871b0a320c7c18c8313024a04dc05b800b0d5e09cc2c485e2816f399c18f83190a3204940628057000e18f4320864312aa11d431f8957098605dc06786330a3a142c05b882709ba0b7c281889707c60f740a08931076202e41b983cc816f190c31e850b063e040404082d705b623ac44b80b7026904de18f83190a3204940158e670c7a1904321895508ea1c6c339863f12ae130c0bb863300a2011447e83e70a063b3c06984dd1296027c4138ec9026e001a082c6430c7a146418f8319046208b4113885310ee225c0f28125008a12fa066c63d0c861b2c31f8957058a05dc32089550c66040c0838105104e020414882dd060218f4321869502ee033c32089550a3a146418f831d06320494066815f0f6a012c06e85b90a82027c50b89bd028605720afc6430c7a08c4116822710a621dc44b804503ca001a066c6430c7a013402887b50462214a064c6cb0d2a19fc31f863d0c86255c1628177019e19044aa86330a3a0c7c18e8297037a1f840af84fb08ea250c0818107104e020416e830102ca027c06e87b5019a190c31e82fb019205940818826819b18f4321864112aa057c23e88fd08ea250c27d867f037a1f8414b86cb0d2a18fc4ab82c502ee033c3198103020e209c04082dd0602059411880cd10a601444b8415f8c7a190c32089550cfe06f43f082970c7e255c2c887650ce605dc3198519063e0c642f1876f01fe0494733893700561abc003815f0b721ed454287dd01a92a1606786430c7a0f8c1f3814111fa0cbc1d847dd8c8618f4116822710ee079444b45b980960134420415f863e18f4321864112aa19fc0de87e10ede0a5c31f89570b2218cc3b285df0d961a541628177019e147418e81430196250c0818107104e020416e815d0602027c06487dc81971c6c34a863f0c7a190c4ab84c302ee033c32089550c66147418f831d0b720204080882709ba140c0af809f01961f7606e87b48edf18f4320864312aa18fc4ab859104a20afc50e46af808e011442041bd852e05dc23f80f90235033e31f863d0c86255c320895500d63afc3f0817908fe0a6c0de88a51de2144c18f831302a21f740678edc85873bd450e41bd8c861904161853b0c8618f41618f09150a214c3b781851d960674067863d0c82190c4aa8ebf0fc20a6c23f81791e1a1ed40168231023a06f434187530d5d3c3628e831f063a0d42784c2c30fba033c75f83190626014c13482c30fba033c7844a8585862a143ee80cf1d7e147428c831906260e3c02982691e1301e40cb495b82f2256a782c319062609b2542c7dd019e3afc02c8832858718f43218a85019e3afc18c831304d206140c688770586043277fc6410c7a1742732c6410c7e3992161c63f0c7a190c4ab82c3150a209c765864112aa3afc3f0829b02f201ac31981a7112e0b7c11283010d96193c35b81fa9de71da434047dd8c7a190c75f87e106320c4c00780110fba09a415f47dd8c7e18f432189570c82255428c851306320c4c3ee4a859232033c321863d0c7e255c320895506320c4c003800f04d222942c882bf150939a67348ab49de3200c26180f9108e216c08d46cd8d9a0c0248cc31f00be) (ReplayFast.packedGroup 6 0x246c1d3815501c220143dc81bd005a01bc4538859020a04d21d3c09307c218fc31e8633063e144c285831300d63b740a888050982140c1d384ad12a2126424e8a3489f318fc31e8429088618cc2c4803d0a4a0c7c18c8519024a1f8c320895907ce144c189893b067a03ec402815500fe163a221c3331e1510a6320803d06a3190c29c411f80f6001a01ec63f0c7a19044ac8093063e146428983190626047c0a8815500c200f41a881250fc610a44808527131e00bc3dc8083000d10a618f803d0626144c08f815502a2018476d800686a300f41898513063e047c0aa815105ff01843ef403d803218f431f8e670fc619044ac8093063e147428c831d05fe240401e838d10b2008c52080df0f71047e31f863d0c822564049831f0a3a0c7408f8e670fc610a417f83511202038401e87b914822162214c019023d0d4631e863f023e399c3f18001000a0c7c28e8519063a050c17f8901071a177401180df012d0bfe31e863f1cce1f8c0a183230c82256414d8589012618cc18f851d063a10a401786b50f71050e31f863d063e147428c831d071e227448087b90e9a008c06f411f8c7a18fc1d888a70c822564049831f0a3a146418e8319023e050c092838f0fc6240444e85270e9a1ee44c7813701be00cc02f885903c206440034143823e18f431f880502ee19044ac80930a3a14640158143053611fc17f85270a52240442c8385009e04dc3dc806b046a0fa479742ff8c7e18f43208959028611fc14d802b0c9e20120c9c3a50772246a0a1c02b023e18fc31e880502ee16243208959012618cc28e85190fc6064c1c2804d00a204dc3dc885900d608d41f48529053203540a1867908c61c8c4a2876d1181064e31e863f023e0ec445385890c82256404986330a3a144c48083e50a4e11f40c9885904660a642f187670ed21d3c2b6880d0fee0ebc48d4193942e18f431f87e3008a001c03480e3146d050e31f863d0a32144c21c81931275047e31e863f100a05dc2c4864112b2024c31983231cca047c48083e50a4e11f450b8acd06a200ac214836b05f20bfc148829905361bb437986ef118a21643f187850e461da402586930eda19d43dc81070202176c06a89451052050c221816086a3024c31f863d0c822564293831f0a3a146418e8319024a263c3f1802f0f720d44070411f8c7a18fc1d888a7100a19044ac8093063e147428c8319023e04941c687e3026e00442ee84f915a6216452080790f711776320863f1df9047e31f863d0c82256408f85b985320a6c42c80510fc5047e1b9802b1cca162431f863d0c82256404986330bba1f8c23f86570a52216402787b9046a0fa408f85df0ce6246c197893b01f6284c2dc8a0a8ce705dc0378f2e823f024c1f482350c7e18f4320895908fe05dc3b3876d0ed21c8c33a868501aa047c03780fb12360cbc49d46578c7e18f432089590bba1f8c23f802b0c9f05dc2c486330bc3178c3b687230d0a04722eec373005639940bb85890c7e18f43208959012618cc02680510f72216411a83e90a522b3455685b90bba1d9c2d28769065e19d448d806f01a916e631f863d0a32142c2d8844508de2512214c3e50a4e11f437843b18c8218fc12885a68327285c54c841d159905064618900826f064c4f781370c7a1474289831f063a0c4c0aa83b1010e04d40a080dd01c2059c003863d0282003401f84290b5f118c08743b18b1e0ec209ac135010d163e320863f06320c4c0038335002609a42d444dd801a0dcc19c44298fee2b3c50c863d0a32144c21c8a9b083a1fe4039886a87cf05e414d847f02363a7c2f143e38f060f76391869085af2a1c0768ad4832704dc730800703260afa131c9bd146e050c50b413780ce04da0fdc6570d3104de03481eb0a3a0c7418f80dd0a260c4c0a9863d076a021c3fb815f137e04dc3c7415f947a26fc0a18a1882bb0dcc02b4141826e1e3c0398796826f01bc03887ea819f299456f827914fd024e321863d0a260c7c18980cf0126055440141358fee26fa082c31d0626063410640cd94660e8c4d240cb8146279205cc6d7065902de20784388127024c06785ae8127024c06786430c7a0c741898087041a21dc3fb8073137d024e067851d0a260ed405c8093010e002c06786430c7a18fc4ab80b7019626fc30789c88197033c321863d0a3a0c7c18e80cc816f02e404980b70c9e021c005877b0d1618fc31e864312ae0b1426180cf0c66147418f831d0c2a032c066c06f0f6a037401d80cc819718fc31e864312ae0b142618177019e0c4c185814b024e0ae477489ae81931fdc04340938172002c05b864f0ef618fc31e864312ae0b14261864112aa18cc06480cb012622942c880f90c2a1f84733800700d218fc31e864312ae144c285831306160ae447585ff095e252a065c0b90016033c321863d0c82255428e831f063a21042a089bd0032050c02b8a371daa0372049c0b9030a02dc32786b70c7a190c0c681c703b221dc04980ca819b019c003409380ce024a065c63f0c7a190c4ab82c5019e147418f831d01ba1ed4036822d03f503260c280b70c9e1afc31f863d0c86255c162864112aa032c45280c90b123c12064c0b90a3a0c7418f80cf0c7a190c31f8957098605dc05b864f0d16211c3208955058a1afc0c280cb114a03243da80dd002e203431f863d0c86)) (q (ReplayFast.packedGroup 6 0x440078387069e39a4480407d807618fc31e808d105201f403f8006811b00ec31f863d063e142c18581711dba01fe008808f011a022c43e407d8c7a18fc28e831d063e012c06f87b90126142c03e807f079a21f448d89350a8e032a025c63f0c7a19044ac80930056012c2938529120221640d48051009e1f8c3dc8179053611fc1f480b11e5d027601c863f0c7a0c64189880501f603e449d88a7065e09cc0c6809c816318f431f80930c8225640258527120214a442c804f0f7202c40e3803c823b0c7c28983131e6902c603580930c7a18fc32089590096149c480852910b201443f1804d00f300e431f863d06320c4c50e827313e6229c12c89fe809b00e431f863d063e144c18c831302aa09cc40280f9114d012e31f863d0c82256402585b9009606a408e837f009a18f431f80790f7205ec01580b10e4619e406980d503261d5c36a86b30ea21d4c3b5864112b218cc0df885900a207643f1847f069e178a0c9c06b012618fc31e86330a3a144c2b5856d0846064c54641bf837e067401e40b18c7a18fc03c87b9009604740d4802b0c822564358803d033a073c42c8299037d01e6025811d06fe00ec31f863d063e147418e804301ba047c045807910f9022e31e863f123600e4049854715ca2a6c1e28a18809b00ac01c863f0c7a19044ac8093063e147428c8513063a140427f83e907c21ee448d80dd009e0134045808900d621643f1887d100a0a64160895b01f602c208ec04b0352024c31f863d0c66147428589e3155a108c08e856b07b608a208ec04b00722b740d4802b0c7e18f4320895906320c4c3a887570ea61b54359811d0fc6014442c829903820614119ca1704e60974453411d8d06259c31f863d0c82256414d847f023906a6049863f0c7a08cc11a8859009e1ee2025c02b007218fc31e864112b2024c319890107ca11f40d487e3074e2b744f18aad142e0f141b586f30e461d54211856b1c3608d442c804b0f71108e31f863d0a3a142c1e38228878b00e431f863d0a32144c191842501610e9e31e863f03521f8c32086430a82073c02587b9007b1474285831d061600f20d4c63f0c7a19044ac890108fa024c1f2802b0c8618cc0bc829b023a1a1434387230daa1db437a85e306d60c8c0d4854103b20d3e01c863f0c7a19044ac85190a260c641898273087a229c2c9893a835318fc31e864112b218cc14d890108fa00ac0bc811d01260f9434386d50dea0da4392851d0a16278c0d48503078a08a61e689348353024c31f863d12020f94015864112b211f40bc829b023a1a1c36a86f506d60c8c31986850e461db42f180390a32144c21180b0820b2b94527825d143100ee00c803a816310f449d403d87a6088c01e403b804e024c31f863d0c82256401d89010a4e147428580b113c62ab455e83cd078224d2058c63d0c7e147418e831f01be1ee401d86430c82142c185854107a606a401ec63f0c7a24d4049889b0aae041201dc51d0a1600ec31e863f01621ee418e830b126a00f40128223020b18fc31e8935113602944f340b1863e147418e8e5a807b18fc31e8093063a0c2c2ab889b004a088a01cc63f0c7a19044ac80930c66162401e8525020a399c3f18179053611fc2f187670ed219d43a783a700d602c401c87b9046a0fa42b580d5005e00b44808859045224d4328844284531474285803b869e0f4a01cc6430c820c7c28e831d01be00ec01c854081630e9c035863f0c7a19044ac8589020a399c3f1829b007a1494319847f0bc61d9c3b4874f0cea05e4049809f08521ee405780b1113624d411483db0aae15aa214c23507d203421d3c63f0c7a19044ac8589020a399c3f1829b007a1494319847f0bc61d9c3b4867502f2024c18f85190a260c641898155100a0e9c3dc823507d210a424c809f0046008406880d300da01bc017802d10fa246c48088591da23b142d44499812618f431f8105074e1ee411a86330c8225642c48e670fc60a6c01e852508fe178c3b387690e9e0fa42b5851d0a160c741858027004a0f4c11188828887155c44d4429803204121d3c31f0a3a0c74070801701b9041601e85250b1218fc31e864112b218cc18f85130626041401583a702aa20140bb84290fc60a6c23f85e0885318fc31e83130a260c7c1d38155100a05dc01e810508520dfc01585250c82256428e804d00a21ee442c85a50532110c0378ec31235110e04983e9046a1474289831d0626035433c87230d6207040c2820d077204d21d3c3a71d690d463208350874f0414015803d0a4a162431f863d0c82256404986430c660c7c289831300120afc0aa880502ee0e9c480854107ca11f402280410fc61ee414d82350bc61d9c3b4867501aa01b4406887c874f18fc31e83130a260c7c0048155100a05dc005802b007a14942c4864112b2024c319831d008e010c3f187b9053611fc11a83e90bc61d9c3b4867501aa01b4106887c820b00f429285890c7e18f432089590c660c7c28e851906320c4c09287e308520f9c08282bf070e04dc0de800f04d106f631e863f0fc60c7c28c851306263b740a8880501f624ec21c8463000e246408741058c7e18f43208959063e0c6428c81250fc611fc14d8589007a149431985e30eda1c8c3428179023a10a43b387690e3a1d943be87010a3a144c18e83130646399422184f9065e) (ReplayFast.packedGroup 6 0x22442aa892c8753190c31e83a91119163e45885b7124115b621c85a48ad7278407689d68587190c320863f0585157674a834a87f7190431e809310820fec29588fe8ab30c2c18c828b13ce274c4f489d70aaf188c32344ff82ce045227cc72d0a45130654484bf81da2b5a24eca4501d22a2224cc00d1cf1110e73981a28853002c73c4423863e146418c810d007e04921fdc6410c7a210442b43e195b639741edc6230ac10f1610783a6877317e446843a9924a155448f43a7803e059c061438b8ee61d0a067c31906160a2c067808087133a340d2436995e22b547328aa086a324fc2fc8940869f1cc4291432f8e52148a16ac43f06950b0e4a988510a5a23ea14cc57d0b0a2a1a131c63f010222a42fb88aa846b18142ff80388467059c09f42298c0617f401c41c1837a24ac2fc8928837f002473c41bd8c7e18f446788d50bee234a0d4c63f010e23242fb88c683270e7c51840cd819a12940a1418d86ba0ca2066c0cd1479050e4e483a315d105062ac8557012504d655c8ae907820e8c48187f3025a206208fc31d06320c4c1858ab915d2295c1e083a303f2217a08ec51d0a260ed428584af0c8618fc4ce89dd139e27ac4f284a507460356487890b0a8a218202ec5231c520d1a02dc05d0002016a069c55f0726394c3a440cb8aba14a42e240b18712145c1c5409d85aa187a047c3f3098e1482046c3fb01b9022e0bf81548113003436e40798a0a14241da406f864a0f7c1d4404d803e02f2025c177058201b40a6403b84b20974636403986260c642898519063e18f431f803900760234033804b00de1f8c21e804d00f224ec0aa880501fe229c139800b097d01be03780798076012c00b8067011a00e450e800700160d3a037c08d007218fc31e831f0a32144c189843d009a01ba025c08d007218fc31e864112b20c7c28e85190a260c74189804d01c21ee40bd8f1d0fc60a6c23f804b0ed21a0408d843d00df0554037404b8c7a18fc28e831d063e013407087b9011a2274292809307d208d40bd803b013e18cc28c85130cea1d3c06984291e2600bc016890110b20ee41c3891b011e008c433818f0095013604e803b00be38c431f863d007214640468513087a24ec04e803b00be0c7c28e8319024a1f8c026880501f6001c501897700460e1c505835f1201013601c83190c7a18fc28c808d0a2610f449d864112b202c42c988a7063e04943f18079013a00ec02f806b0a3a001c0118143070e240441c804d10fa1ee4044808a816318f431f831f0632146409287e300720234289843d1276027401d8313143a03ec4028151003e3b7204ec08d0012003c03c408f8c7a18fc48d887d00e204d2046c03b011e019c046408f807218fc31e864112b20c7c28e85190a260c7418c8313001a0044009815501c209cc09288050f72229c3f180f9143a25dc2c9802f12760ccc480408d9c6a00ea03fc6ad034501f677c838c80df24ec07d8804809f190c3208e74807b22b4195403b807600f4037804f06f20dc403cc0390c7e18f418f85190a260c641898273024a0d3c21e88a70fc601f450e404f80de00ec01e80390c7e18f4320895901261464289831d06320c4c139804f114e14a442c81e106e6014403c843d0fc601f607e893a80df00ec31f863d0c82256404989010a4e0d44027c03915ba293431f863d06320c4c119404b80d618fc31e851d0a2604741dc880500de246a01dc185007a00ec01c863f0c7a19044ac80930c860c7c28e831d00961ee406f80dd0016013c48085270f3a01f429c807e80fb047c19c404f807218fc31e864112b2024c1b98379009e01fc42c852915b9012e01e80390c7e18f4320895901260c7c28c85130626012c005807d02aa2014046837306f210f403f893b15ba28744e180ff0a5201b44538859031a21f2046c63f0c7a0c4c289831f0096002c03e8155100a024c062803b0c82256448080570a4e0764773826280fb00ac04983e9046a05ec01e833f0c7e18f4320895900d6035433d86d50dea01f4480852708fa0da203ec03d007600e431f863d0c82256404985190a260dcc1bc843d127601f403f8add0a52216402881bc80ff18fc31e864112b200e428c8513087a24ec03e841f078a2a5454c85d91c762a8203eca1d14060b0c20d8e3b1425012e01d804b001e3af2026c63d0c7e0c7c18c8519024a1f8c01c864112b2024c017808f132a0f144bb404b8c7a18fc18f83190a3204943f181850072024c289831302aa01fc40280fb01f224ec453843d009601b4037887d12360634197885912d60502025c3230c7e18f4320895901260c641858971011e00b44808859065e26a409a403d8c7e18f418f851d0a320c7418c804b01be1ee403e81250fc601fc026808d007a0e32046c07d0c7a18fc28e831d063e012c06f87b90c82256404989010a4e02344f1898f018e26f2046c63d0c7e147418e831f0096037c3dc803d8d8200f203fc9a112ee031c4e6407d8c7e18f403e880500d6147418e831f0096037c3dc864112b2024c28c8319024a1f8c03f808d0646023c48080b1005a216404e89cd1416108c50d40b1809625cc4c484231325023e23f83e9046a05ec293802f01aa0dac33d86d50de9023631e863f063e0c6428c81250fc600e428e8513070e10f4480893b005e03ec4bb407f807218fc31e851d0a32)))) (q (q (ReplayFast.packedGroup 6 0x552067c2d7019e0b5c2c7870b0a32142c2378513095614741e5807d063a0c2c11183a90d5e1a64741864f042611144f042d78a3a142c1e5864100fa190c29d85390c7a146403382d70b9e1744084810b1df202fc00383870022294a16bc0670a3a142c1e5864100fa190c29d853907ce0b6410f802104d603047488a52819f13042c7870b0a26142c255807d0a3a0f4c28c846f0a4a0c4c1858351037a033c15c802500d2001c37782d70c7a18cc28e85130c46111422384410072024c49587af12ca125c1f485030e3e1d4c3a88f130a8a150c4348087106e0eba2c7c5130a1612ac28c846f15da1a4c4f343318a3a146477c83308ad729bc5448af504f215aa1f3c30b06320a2c28c850b08de13fc4f740cf9592111455d407d819e01f4320863d1c6e1bb21f0c7270a45033e323807d8c8218f403e8e37019d07b6033821f0042030a067c07d0c8218f447880cf0c0901f603e80cf0a3a142c1e58a6f03da0f841f3870b15ea2b2c5448581095b39441cb84950ede105a1f3c31306161d8c15c86ac87c307b4067807d14de147428583cb07c21c2c28c850b08de190c3208af515c21a6408089210752247c29481a710910f8628e850b07961d8c28e850b07962b2c772850b0a2612b428c846f15962b5c34c8675148907b603e8aee82031704320863d0b1d01f62ed81ed019e147428583cb0ed61bf4356870b0eee144c28586fd0a3a0f2c2ed81ed019e1dac356870b037a12bc03484950c8218f43198775004a01f40038a7f157a2b7c4f186ef0c4617041cb89330f5e1be437d87730ec21d0c39583e11d32083c37880e507ce04043e346ad80ce1ab237ec0cf03da176c28e850b07961dac189830b05721d8c38586fd0eef10fc14c8e2a8dfb176c06781ed0a3a142c1e5876b06260c2c15c87630e1601a4158829900fa2af456f8623082e12541cb860b8c161de437e407d853201f43118767159101f6320863d0a3a146404989330a52149c425807d11e51c2e348870a8eeb18fc31e8923119a17e4492476b8c8218f428e851914ca29b45308623077e024c49985d90a4e29ac4798e650709176e0f680cf14d22a0c2ed8ac30a3a142c1e58aed0afa1d8c4f386910ed61dbe21f8e2a8ed72bb42be87679ca20e5c3b2c495082d1d5e79383488d5b0c7c28e831d043e008406081f3035a001c042804101c107b6067851d0a32144c285846f05d20f2c255875706a21ab444581c10aca07b404986230c9d19ee722839686a3147428583cb06260c2c33d83510d220efc15c89dd0ec701a410f83a68eaf144c28584ab0a3211bc3578a61077e19ea380c02502291b2e10f8021036115ae0408aef0c86190428e850b07962b2c4598ee50d950ee62c1858514f902e6370877101710e26794834684673c9c19440cf819e190431e851d0a160f2c11985d10b9e2b2c55c8aef04ea10fc08581091dca0e2410782130eae27aa119c0cf145a191c28e850b0796033c516831306160ee40e082b900d207b41d3856b0d22084c38041c18a26142c255851d079606f434883bf14f6277403382330a26142c255863d0d0628cc34082b30aa623920dec1bd046a0702353cabb01da29ea1dcc0cf145a0ba20e0c63f0c7a0702067c19d0c86190428e850b06320c2c37683cb05160ee45658aef15122bd477280cf04f222cc36543b98dda147428583cb13de0674321863f05321a9c067862315be2b2457383bf0aca24bc1dc8069033a07b40f48997074e39c43798558819f024c06785650c891a9e0ce830b06320a2c3768adb1c72148c39487730dc61a9c0d188bf068e0d24348843f09fe15623abc06701851bb65598ab7155a2ae4376874f8c46024a3a6c1671dc51cc606380a886630cc41c3472d88360caa383c35d064d1c06320863d0ba2173c37ac275087e0e22338c6c90ce119be38b866e8de729b41098aec8de3207c05087ae8b83190431e85c11cb202022e0c5b50b8222d2377c31f0a3a0c7406f800901b91bb65598565155d1b7600d8e7e8d971b2c1c446d78372068a36ac8810c8218f444985b711211b2e2da88b48d7f1d1c3b146bb8e8e1dda35bc0ed150d1ad600e80068d67006c003458f8b1e249234ccab90d322bd2357c6af14d91ab65568adf088a2b322ffc6410bfd1a463568691156517fe2ff86b1909e149c41f46af94be111453146ad87860f1c553469b873e397a34cc44515ad1a4e285851d013e0f4c5778ab315861a4c1e0867a8d272acc2228ad08d230f04561468b808a044a343c18b0d0b148c775869a8847059c21180be8d071a0c78b8a348d07128c24f8a328ab315644f5426384c608d431f808104c617e445e46818c8618fc04989490bf2238233fc6790dc919ee31f863d124624942fb891c86a318fc31e8351046a237c2fb88dc8bbb177437246798ec21d1233ac4a11239193e321863d15da2b2456a83bf093e193a324c57d0c461922339ce1d0db1195e776832c81932b2455f86230191194625283968c9f249c44743518c7e18f41a888d88c93182c32487748c8f29dc0768aa88c0b1dfc52e46039d620c7c289831302a917fe321864111ee251c296884c89ff007c27f455786160c641458ab315722adc52f855714ed17f613c834b15121b942f0c6230bbb1d843a28560893b0c2c18c828b0102290c311849c8bb703a451f45b99266) (q (ReplayFast.packedGroup 6 0xe8c1cf8ba6907f0904199483981ca320a419ce2507d239ec74a862a90530d94298482787820e4a40fc35f165520662228348900b0fbc1aa4803839206b23fcc36501011fde15281de83af075c132c26503311fae0078e2e8fc7109471642d585aa104a3f0c02900462fea3eec495082e10fc38f47c7883238b2391c37f0e451de61cf87788f73125420a462b878218aa3dac0e5170118ae31583468efb12541cf877c8f5f35740728c568f3b03945bb47979aa60394627478f873e1e1671283e91cf63c0c3bfc395092a1df620a841906591dee1b883388ef31c241f483bb1e0619923bbc43306791a461ad86908eeb0d2c3b2c43f0ec912ee15682d887ab1ce41f0436b86d612ec1ea477380220ce23b8c4330825100e71283e91cf63c0c201476b87d20f042ae4769839a09fc0d74761877e22e23adc3f506651d661f783328ea73a541a447518aca14c23a3c1cb03591d160738c6a8e870dfc19d473d804a06b239ac0290e251cce1ac835707760d6c32f472f86da0d52395c37106a91ca61f883ca8e4f06d40c347258f021c7a391c00d06751c7e1df834a8e3b03b40738c5c8e3712541cb471984f609dc0de471781ce2de2389c37106ad1c463c083488e17106419e4709873e22e237eceed01011bee24282d88de738fc1c946f186ba0d22377c0e7185d100e196840307291bb61b083488dd3039c63b46e386ca2c9a36ac5d90b351b4e0c0817d021d1b460768d928d9f0f0472383928d93059c02646c584ca07140cc46b9874622e2357c0e718791ab61d6833c80eb0e8c06380748d3309442d5469386be0d22348c62f06a919f60738c4a8ceb0e7c20e832c8cd306ec0c34667836606b2332c35506b60ca2330c35b07760d5232fce550725197636d85570aa1193e0308e6a8b8f0cbc3af85c68c8f039c61846378c1a158c2a5463580260cf2318c0270c3918be1dd83928c5b004c0cd462b87260d6c1cc83388c3f0e8c1c9461d801e3b7230dc3c10695185e0bb8eb282bb00340ae406f897201ba2f1c6390bc5052e0bb814a829305dc0a4414582ee05120a3c177028d05360bb814c8c2b18d431545df8c72177a068c17b01a1046e0bc811a8c0b18dc30a45fd8c6e185a2b4c63b0ad117ce39187128be31b2433445ef8d9219822edc7170ccd170638b865e8b1f1d4c35c40ef8ed203ba2b8c7690e2115be3b487088ad71da436245598e8e1d6a2abc7610e79148e3b086648a071dcc39a449d8ee61972223c7710eb1108e3b8873287d31cbc29143e78e4a140a1eac71f0a050f4e38e8502879f1c6c28143c58e32140a180c6d106010ea6367830081df19f4077416182ea05820b1c17502c505960ba8164813b18fc04e408d830602321d3c01306750d460138ed88687003c74d40e18306038206dc18301b5037e0c180de82a305fc0a840dd83060372199c6430ae10cc6321856e824b0604092431f8c8217ca174c6410be10b6632085ee82e305f40b842d78c7a18c2135c63d0c5d098e31e862c83e318fc30f41ef8c7e18720f5c63f0c3506f618085031d721b4a0a9c167017d04d60db81a2823f01941d341018202047c6f585871c25047e2c185851b950476222849f1c9104062bf85810afa3732067c5231c3e1d12064c3d50a120f3a03ec0cf145a01f2040c39f065101f6067807d010203245598ab9156e188c01c826b1cca2ad43078aae8193142c28e810107a60204067807d0c86190418f8513062614e4135802503de098c08480c900d2018c0f881eb095e04740a983b50d2206f409a40c9819e190403e86430a720204135802504c610fc29d835b0d82142c28e810107a6001c1988333002220dc16b8415023e1c2c064849505d1098e289850b082e104c25783331dcd07be0408025019e190403e86430a720d6c13582d90a76142c28e810107a61b040d881ef03ce001c19883330022098c20a811f087e125416b870b01920ba633d834284d70b64135411f863a0c4c1068acb13d6047c4e442d782022bbc4f382990d2238aa131c31f0a320c640928112838301a409d410181021474289850b00ce087c17483cb074e12ba040c557019e01f432186410c7e1474285831d06320c2c1e585390a760d6c0d9828b04c6020424a81c10446156434882d7068e1b8c37487730e2e1ca4355835102021b5420782131d321694535435194da1bcc0d0408184c60c64320807d0c8614ec29c851d0a160f2c0678519063a0c4c04085590d2206f40f881e91df2076c1c38e65002609b40cd41359596291409a89c885d3019c320807d0c8614ec29c80cf0a3a146420a801f1df2001c199838685af2bb456185c11c91098e1858319051615aa0e0c51d0a160f2c28983190616019c1458081038212ba040c30b06320a2c033851d0a160f2c0e0851d0a160f2c033826301020c2c18982b905d2127413c8a6f05ae2982174caf515920b5e1df81bc81030c2c18c828b06262a2452e8a8714f6188c1df80810b8206f42fe83c50571098e18583190516019c28e850b07960c4c5348aef1c72098c15c81c1803e108c00341559c4e1a72067c64700fa190c320863d0a26142c29c853b09560d6c0d980cf0b9e174421f810904ea042c1448155038201fc53741c183820ba20aac64100fa190c29d8539063e147428c851306260c2c0f882b91df2001c09e83870022) (ReplayFast.packedGroup 6 0x4c427c870508320c8c7328193087e103472f8aba8327024c32186410c7a24f42da85cf0d6e0da209cc5130a1612ac732813082671474289833b066e00441da41319cbe2b1a035c0930c86190428e85130a16251c4738911095e04cc09c83b5024e1ffc411806b05c6138c0a583e70d1101ce1f2807100de024c2fc86430c82152403988e703d221ca039c07107ca152403780930bee190c289850b00e6049c257868103d221b2039c52506b601bc1cc807107ca15242968177012601cc26f813101262264547413187ca14941ad806f073201c42a4852d02ee024c03986251196183c320863f0a32144c1cf88b3158e38ec2b6407387ca14941ad806f073201c42a4852d02ee064c11a847d07be184431983cf00e63a84098423592c20e7c4b14193832628ca0bbc643067220dc480882c82630d6c03783e5012601c42fb86110c2614b4098860f0a4a190431f817706ca0e7c4598ac71316169400e891906ad05de04986430c8218fc31e8a8f153e0e8c2d2814b1232173c3fd85b5119504c61cc85250c8617fc3fe890102960e941d18a8e80e70f94038861108fa18cc1ef83c515021c8429685490c1e01bc04985f706b601cc038806f012617dc3218177026204cc41082e302c105de296839907ca01c4307806f012617dc2fc835b0a4a190c320863f106a1a0448088cb0b6a236c48c85a511ae0c9454f40738eda144c28585b10bbe0a5c0398a2d095501ce3218319062617fc4368efb114501c61f2806f0126190c320863f0c66144c285895308fa01c425589490bf608d426c868307c223a409387390a9615341ef84b300e620040988569104901ce0bb82c100e63ab22b4c17505c619621f3ca8102c107ee0fd83e680e301bc292835b058628b403e863f0c86024c28e85130a160c7418c856903be0784014835507a2019c003800f031e0ed446f80e100e115a603e863f0c86024c28e85130a160c74189801d06aa0f440ff8e330082002c10683b511be01c63d9887500e2244a1f2c06f012601f4571862304532b9c059ce3b1dc101be1ad8527101a01bc320863d016615942a2854307ca08a42fa88ed03d221ea1f2c07d07ca2bb419783e90ebe394c2b48597804e0d522b4c51d0a160eec1e88391004617dc427835687cb01f4289850b1c7612ac03e8e3b0c8218f4568849f10de253c0f488e2816701f428e850b15c602cc1e8802306ae10fc117832f0ebe0d8c2368ae686c7188c2e1422f8b0615f45678e3b15cd02ce47085b880df2034293835b0a4a190431f851d0a26142c42a890d00de15942a38917075e02cc11784ab129a127c568422f88321474289863f0c82245c1d783231cca28b447e83e1088e165c575406f90aa1904293880d06b6149431e8925124e01bc5738e3b155e173c1ae8361087e2a6c4c8815b067238cc1cc86cf13c901be292835b0a4e203442a892700d62494486822f0c8218fc31e895907ca1474289857d0c4a188c27c85690ab21d540378917075e02cc73284190b2e2b92037c70312d218cc037859715ca399454d8363073a1c82493c6410c7e147428983b5137e245c1d0890115352436320863f0c7a25644868925145a2b9c3118ae2924b190431f85130a162b3c255849f12992436320863f0a4a18f428e85130aca243448b8551075e155c19180b31c4a17ec47e894d1232173a486c399073e2a74480c15b067121e622383e0901b149c295835b0a4a190431f851d0a262afc48088b3151e0ebc1b2898b003a0d5c40689170a8e0c941d28879127226dc48c894d0bf60d3c3518187040a292a406cabf0c8218fc2a2860f0a86219456380870bee243448c880d0b51240655f89251202149c1ad852510aa13e42ac80b30832165c353415b863a0c640ad49018b0615dc48049258c1e1a9e5638e650d4d248e0db81a090ab0d6c320863f058614ac293885491c323841aa4921838e065a48fc013000d247612e8188923715d41f449198a26142c20784aa92073bb419349019576399456348ff8bb22b1a471c6410c7e25342fc88e291fb15dc2be858306d123ce1ae805c91e3022c09e48eb9d2a0d1a472c1f5030d238618e830b004600a411148df9382188c4e348dd8426068246cc5790836103246ac01d06ad234e4698af51c762b5c2c38a8891a7160454440438086038244aceed065512fe5448af51c7612fa2dcc8950c86190431e85b891a315dc2ec86230b8a233e35f84f881670c7418c83a701660cea466c0ed14e5232623683588123024479648c79446188c50f48c594d209d4320863d0ba238e2461ce1d034523061df88bf9d1e0e4a45ec0211d2122d60e388ac913317d42fb8e56912b050432186410c7a22542a9889891672af4553835d151d22c673d85f51c4917ee2fd8601007122b600d81ac84670d7411948ab9e4e0d1a119c233068d22a62878507091a121c763489d898a12ba11dc23b0665226e01481b082e30bc40b84897891212041a948938bb214ba448c35b0a79223e06180bf111b08e4070488b888a1c7a441c3bf072522062f886fe90fb121c092487788321ee2435c279034521a621f88678832104a42fc30f062a09b242ccd7901ca317a3bfc39f0efd215e16682370641214e65980e51b8d213e21f85c2909b324c0728da6909726ec4dc83208b3317642cc484981da211e0738c6c9083))) (q (q (ReplayFast.packedGroup 6 0x1f4037804f075e024c31186430c8214e41ad852b0d8206a452a8a491c7602041dc8eec8127024c043415f8c8618fc0af886110e2150c43641a9853201bc09b851d0a2601f402783af0a56077406a839f119638ec466859081ab190c04380d50352242c0f18555110d0a6603e806f009e190c320853906b614ac24f85fb053238ec37e8a94853317ec03e806f009e190c320853906b6232c7778aa083bb04dc28e851300fa01bc02783af0c86190429c835b0a7606cc28584ab1c76232c55080870652231c36f86a30312247412882bf15e1057e0fa86430c7e388406a41378a3a144c03e806f009e0ebc32186410a720d6c29d81b30a56142c571813703ba0a641cf8a5102be22bc1ff849f03ea12ac06a429980de01f40278a9c83bb01bc03e804f153a01bc2958ae30afa190c320853906b61bf209bc06f0d821904321853b036601f448a8eff053229a4462844280df0774571807d058638ec0ee8ae7045e15a4037852b02ee190431e851d0a260c743118327076a04dc4df808715ca137c2ec88d109ba09d40708991065e1edc28180c70a6627940dc86cb14cd0c9e0bb8063000e003c1fd41dd80fa0b0c71d856900de0ffc29586430c8218fc28e851303ba162c1b48af106460e7c2d283af010e1064193815f1e06159448985f507d1162e2b4858b0aca1d3a2c5c57d03ba0b0c2b4806f0a56190431f8aeb1cca169454e8419073e240a2b6c1b90341152e009819683bb183c01c857700fa0b0c71d856900de14ac0bb86430c7e147418e856d0aca188c47d81dd1c4a07d42ab854b07320e8c46584dd11be3a4406f80631db602622b6c57700fa0b0c2b483ff02be13e42ac85991506096c50d456980fa0b0c71d8ad915be15b456e860f0ad200e22b6c07d058638ec56f8ad90a5614742898e65075e2a641cf80870ad3188c56d42c3930a0b0c2c58568858701bc2b485130a1612ac295851d063a0c640088009001e15b41fd83af03c2127c2fb85910585162e0bb8eb48ad3144c28584ab0a5614741da85b50b16160c2db852b00fa05dc2b484191e162b9420f8a188b6f160c295807d02ee397c1d1856908323c2c4e1841f1341162e31f831d06320c4c1858acf10960e8c2c545b58a3a144c1da852b0c8618fc18e831906260c2c24f8acd159e212c1d180870bee244c2b28ad08b232b3c1cf8a948b170e5404388b1121d15b63218641063a0c6476d8009001e23e447b81e10a521ac22b4ce77081a10fc1ac83bb1cad054e03281528a9b15f41f4452d88da0a2a295ca7b01ca283a1fdc31d0632002476d81e107f501ce0398ae887cb0f9448841a98c7e021c48785f903510356321863f01a9149e39c86f689bf0c7418c83130616137c1d189b3073e137e54d83a1137d13660d3810c8983394c35044b58b1616441f3c68503110f96320863f122e151443243d5874222e2067c3db0afa033a1e7c029035d0d8e2be88cf06c50d9e21183e085c33c0c19542c38c86190431f8913108a14a448b42c187aa154211ac52b030d077656f856507aa1532049c0930a8600e20c9c251083216a205cc0b90695063e00b8ed482ef009c03e415f95da38ec568415d878222fa037c07d00d701ac1ad8acb019a01bc71d8af515121604098ce251cf618bc1a840cd95962ba41cc80730ee6050a038c02906ad01be03584c080db08140078196805f01ac574806b005e01b403e806f0a4a0d6c18e83191596234c53783e91ca6033403881df07760e4c081c39909ba01ca066c8d307c21ce44b68527012613643198855096a040c4cc801d0016065c77381f5040a03342a74103869e193423e852d06ce1c8473881a30f0e0b840c9402f80da01f429385250a5a01ac321851d063a0c640ee81770046040c57481311e3a1f044cc802f0f263a44070410380fa0d6c0bb802306ae019c0368525063a0c640ee806f092a14b42938643031e016c02b815d0c063ac409887e9020604f40af418f80fa05dc035851d0a26035c1da84dd02622ba20bbc17700f904c60368525063a0c640ee852d0a4e190c28e8513075e04c4421417786b61474285802707a20d52036c23500fa0d6c01483550a4e1494035851d0a160c7418c817707a206b403381e1000e190c28e8513063a0c4c007818f076a03840458acb028627243fa886300da1ea211ac07d06b600a41aa83570a3a142c0bb83d1035a06c403382350082042405e42358a3a00a41aa850b03fe0f420c9c5b70c2905de28e850b043e0f4209cc01b027101be037807c8273002c0e380588267002c490406f80de01ac469406f80d62ba4293835b0a4a01bc16183e10e72152c1cc8901026101c618e831900e101be296852706b6149403783990a9205dc098c06b00e72b2c1cf8aa280df397c037407186aa0074766406f8a4e0d6c28e851300de0ebc09986a70832190431e85890bb2164456485cf087e01c455d8e77081901c632183190626103c13688a280df14b4293835b0a4a190c320863f1216210c27c89010e0a22cc5478365131600741ab843f00de2aec71d840f0b4a23fc564406f8c8218fc20688d90832064a035c35b0c8218fc037809307ca01c42fc85f70bea1844309860f00e601ac09881391cbe064e2d28ac68273190c28e8513075e0f8471e890b0126190431e84191232173c48385b5065a2a82098c1330272) (ReplayFast.packedGroup 6 0x26ac000817d0302267c294852b84ea0432294c1b30002000c0c1817d030214a43c487bd0a56154e10780a1017a266a295c51913620c5c188831b061214ac4b7800b134e067c35586a51e06398c19580ff031114ae01b8e8b033d14a60d985191362000428d831702fa0c4428a831b0612060407d80f90072269c0c8889f0872043c21f846300fe26d2170c02b0a3226c418b818302fe0c6c0c0878d0f7600b43f3851d041e148413a81a703b626ac0c8819f133e1fbc35580fd05c114860c0817d0002043228ec17f02fa1f940c1878d0002000c05e851c8a3300040018317030605f40bf831b0302004c006801112de14643c687e50f7600b43f3810d03b6069c026851d8a3a1fb228cc011133e03c428c451d8142266a28cc0110026267c184831b062e0c444d3818104d226b412b87c88a270d941ae8986854b0a9414e81ae89e30d942ec832b09e214ca16fc379003a0d520b2c0a105be0592285c01902291226244848106ad12c601484b1095e139c22d83588417141428883d084130824105807289e33c0c39b4283804a0a0c0d84139838e002c00d8803033204cc046c1af05da0a7401740538036002c02982a70331014e029808d0271137e1c7835687730ee425fc4bf07860f1c6d244bf9b760f046d644b5899207c223ac3f101c10fee000819103590f9610e8072877330245ff83bf180107960e48003000a065c0f28802857f072415482a3057e0662135c4e904d502162728084876f15942a743b387420ca21d8c4f102e10ebe1d086f306590da6269808a869b066c1528196864f0d941944321840a003c03682a503350c7601483548617002c0e3830a863336a41af8d988627133403e430b832e0b340cc42c388da044a15fc001035d0a661f583d084e30edc28883b284df080c1a1800f059e066a11fc5d10baa121418f422f89e60b5a114c35f065105160a2853283f7104c44e841683c7073c4564085890602120eec3c3072d0736064802909ea03241e883ed02120d5a0d4c3970cd602aa0c9c425065505de0e4853e82bf00840af41758306060400d800b038e014a0afc21f0179056e1a381459d2a1cda0a1c0191db905060008e27093a38741a48037034610fc08b8275022504de24282e8820b1194209410389260abc09240d5804e2322066c2f905ee051405dc85b0235024e26384cd0829023e04d8097047e037a043c1cd050206ba017c02f10ad0216017808e80fb00bc2904073805e0c82037c271061a09ba035c6a30311013e781875c8073192c195402f8a3a144c0bb802f076a057c75a402f807201f4027802f0a56050c3188a450a26142c25780eb1c462b5a027c07d007200bc039804f00de2b84066835b02062664049831d063229640f0813700d619a434e8e630a0614cc1f0803900fa16cc25f406b8c8618fc0a0402f807201f4469806b005e02147778aa280d701ac042803906b62a8c01c807d11a63bba042c03900fa02ec469808506720d6c0278ae100de021c0fa8197036602045774087807201f4469806f009e2b841f08739010e153a05dc06f007201f40278ae109ba190c18e831903c204dc42180878aca2bba042c06f007201f428e8519063a0c640ba8085020a2a8c02784dd106e004c04380e102b6049406a80ba820b14ac01c817500de190c320831d06320c4c185810514ae002c511899903260eec1c986f71c7a0ca43fc835b0351064e01c807d06a2039c56b4105807202144e4817500de01f4321831d062606140fc820d020a218c01788af10ba064c294837915c102160ba8039002200240078aa3144629640428193005e0ca436f86a3123a06241d88af2805f00e4321864106b600bc0d4c53915c1064e01c86430c8206cc29d8136810b00e40078a59001226640088aa31d6205d403786430c8218fc48b89110fb6056c0358545010a0d6c3d5802d115d05d601c852b00e600440a1415f8a3a144c1da8011075d056e321864107c905062a4854710a101ae01c807d0c86190429c88ef00d62b8209bcae1133206ec52c410580de190c320851d0a260c7418983b5041a0f9206ac06f007227240fc8a588177190c3e1879510c629044154087809e056a040c32f0a061d42037cae9007301f4295851d0a2601bc02783af026e02041178039010e188c5738e3b159e02ce24f8e5e807301f4037804f01022a6c32186410a7208bc1ad853b036614ac0bb863f0a26142c26f8039095e3b740078a4f07d20f847818e630656062420c82510b52041201cc52b00fa020401c849f1c462b3a01cc07d00de013c0408a9b0c86190429c822f026e0d6c29d81b301661b0452782290c8218fc31e862307d20f8401c894f1e06398c25a832b0312064c57240b3810204dc0598ae70c461912059c081016601f2040c1370a3a144c03e806f009e0ebc32186410a720de418e83190a7614ac28580930c4602040ed80bb1196137c71d84ab0b22127c102815e8177020409b851d0a2601f4037804f075e024c31186430c8214e41ad853b036614ac28580bb01aa12ac71d8aa114da0ca436c86db1c3a39ec0d08141072102ee04081370a3a144c03e806f009e0ebc04986290c4e190c32085390a5618fc319831d0616125c25285f71226245c2aa85670aa62224482822301760d3404f881b121205d40b1847503f5020609b851d0a26)) (q (ReplayFast.packedGroup 6 0xe7c32b44b786ba225223fc419020910de0738bc680730d7c0da803882cb16040b24053838e014a21ac5750da9050e004814287cb08740d640ff898603fa0a6c0210299057e033815e85c70094171407f804e01fa09cc17502710f760128768813b135404e43d386ca0caa180c1af036207140e183e485fb0b4c26781f085f7099c0ca42f98312096412b8bd6846315f411842f78cf21aa2171c28903610b86153826c857b13a416b42b387c2111c2ce429b82fa0604000810e84e7119420b426b88c2105a118c6230b9108b607289ec843310cc20a41ef8bca14e20d4c5e50a75067e1e98571089505ce01281ae82cb0acc25286510c46182a0b1c12d09bd05661ae8710829b087c0d6414b886a10dc03e41478786084c0d4412d86ae0fb41ac412b898e0ed2094c37311a904660018ede81f7002c0ff40f98442086403940f180221ab2068c5a5055216b2066ce250cf23b0205dc3710a7902de0fc818681470c5c0be83090302009c086852d021d028600f80be805b0d7c016407f82fa06042d7404b8bca169a01ec60f0aee0b02016c51b030605f40bf85150302000c000851900fe003c004802d0f1a1e243c8803d01f603e43cf8799087a16842d185890f461e9414d847f058a130c36980b7027a1e84096814b145e25e4512868d0aa63adc0dd85e2807b060c0be802d0f2206043c4817f0f1a1464000800306121b4c01e80b70f3e12f423d810d0096028c05d816109c602843d340bb830605f43c8817f02521e32051c6950d2e3a84779814d05fa046a050c5cd04d5012e17b82f9017500f60c1817d0f2205fc3c6813d0f4204b44f6402d80fe002400785190002000c18b831106360c24078897512be28044f880a3005a028402584fd096e12f401c803d052a0af411680d10252033430b40d182fa0604408812b101d012e001800100fe003c00480f1014602844ba802d06220c5c18d830913e214640be80d1100e07840a3817d100e280428d851508f611fc01c803d101e205415e804b087a167c29a83dd0b12205c40987830a8a17f2068c003000201fc007800901e2028c0508975005a14645008311062e0c6c18489f112be05f40b9817f0302058c27d850108f604641958039007a1b6415e822d0096043c0868e1d0d121a3c1ee82751502194c180816501a20b8c0ac819f13da27d409e8289016e09ac47a41638006000403f800f001203c405180a112ea00b40b140a192ea00b418b817d02fe0c6c0c087e703b613640bf817d0fca060c05e80a10fd9051e03f800901e225d4051802d06220c5c007831b12be00040be817302c6201c0ed82e1034e202411389fb04d203a44058147019a0a5415e89f682c70c4418b831b061227c40be81810252051c06686890d1a043c5408ef3087e058408d84e1052a062434e8e27068a281c2318a1101da27ea051c17d02fe06043dd87bd0252028a050c0a11395028e0c0817f0f7603c428c8001000605f44f6813d02c612f40514163830205f43e9812b816e043a051c07f001e0c5c18885150302028c2c4827303de1f242ca87d681471064078818102fe1eec0a3868f0ca61a342b78689150204ac1ff817d0f7a109c27d85010826028c0b182fb01a1028e0be81810f7a143428f809f01461f4423183cc8257000c0bf817d01e227b409e850d0a2a12aa07fc2c50c0903c603f851901e2000c000800f030205f43de817f0f7603fc09e87d5025a039451440ff830205fc3dd831702fa0c4408780b70fa603fc13487c881e3146407880e514e103c6078812a8323179429f412b8006000403f800f001208c4016812b062e05fc188819112fd0b860be8181021908c6095831702fa05fc18d81810aa61f9c0ed84d902fe05f43f2812b062e060c18880bd0fda02844ea819184d2095c3f7412b862e060c0be817f063606044bd802d021a04ac3f287e703b6069c05e81910fd904ae0c0817d12f60434016831703060c6c07c812b105e202c0ed81a7017a21fc0c8c0a113a104ae18b831104d101fe28c8317030605f40bf831106360c244d8812b00fe1e443f28231100e267c07c8553101606444d3407f933e04ac0c1817f00fe03c43c6407f933e04ac28c89b1062e0c4418d83090a5208c428e89ab00fe1484170827512de067c00586a50526269a28ec12b0462267c28c89b1062e060c188831b06120604295896f02ea016c4d385530a3a069c290452b933e14ac09540bb81760532295c0f105c10a4e71e8e63065603f40c44231830606040d9802d00b625ba095c17f03021eec03f852b0f9a0a240c0817f0f7605f43de812b03061e2403f852b0f9a14a43e281a70f7e08c44d6856912ba000418489c50b02043c21f80ed04d626e43ec846305c626d41a486e70d7a093c07480e5057a0a4c30b412b800605f40bf82b1025604ec4d1455381f603e401c407f80fe267a294c0010006060c0be855280ff01fc2b485290306060402d896f0a3214ac2aa89b100020c5c0be8309021e02dc3e9841d1372041414540b78a36145405b4569830205f43de800302fe04f43ea812d134501fe29481830302016c4b789ab0a3214ac2aa80010a3605f428a80fb021e10fc2b4802d107a01fc21c8463136915a628d831703061454184879f0872159e232828a8aab060c0c088310f9a00b43cd452b800205f40c0852a8a53) (ReplayFast.packedGroup 6 0x1e62085c0250f4a070428d850d062e0c24085828b0a6a179416b85ce845b01a43ca41c18f4a1eec1ad807f0f4e14340be817f0a2a06043df87bd038210cc0f48495081e04440878275000a1e7c257834702761b9437382b11cf61af41cb825b049d07a63ca817d02fe07a20e0c7a5038210520f4c069027907060e08311061208b42b3833d03d20ae2116c4950f4a01fc3df817d03020094087843f0f3107060be817f038208b23dfc7a5062e060c0be83090302007c087810d08ca057c14547bb8f2a01a43dd822c8acf1e9418b817d06120604000829b0ace043219ac33508291eee3d2817d02fe04f424a807f062e060c18481810f76000414d810d087e1194145815f0f3303943cc47bd81ca272a3ddc17d02fe04ec19c81e983d2060c0bf851f0a2a3aec1da47b781523a940d047b3836a06823d5c1b901011e9607687a48f530dc419d47a78b0a039451047a581ca28423d0c4330209096e53c8a0d04b62b12289c7a10a262a2a3d1c0e5140d1e862898a9706c2260a3cfc7a1154a1e7c55847a187820f1c5604055803201523cfc3bf078627623cdc50d02fa05fc28a84ab027902460128311063602441064799939628343108a068143060c0be80a08f2b1e54116c0e904591e564fd80e31451144e289898d06be2aaa3c9c50d030605f428f8021079602fa161c027058513ee311855a85d3133421d41f18742390209bc2e9026e13ea0f5c1eb096a10c40f84487890e12342094791848603822c9c01f022514ce031820503e511e610081d1032d10c62188414852306dc1ae8233068e0e2437086eb1c4e12e473184230c9a062429981a305760a4423c8593048e03dc13086c30caa109c202832e8b330a742cc4173851205ca27ac37b0a79073606481cd09ea05c444d478d804a04323c4c3ef04750fee26384ae842f085c1fd47878df20e2c1ed43fb83860fea0d5c02103550fee10083fa8f07196c0da8293852600da3b9c41300020216042833a8edb0e841ca4085867a021420a476989da0f42189c33b06721204189437586ea201429c473384261cc22f1c1b50bc503e603280f88267006c0994683801e1cca11bc01b046d190e341864280a70c5402946038b0e180a3b3c20f0151010602081e08ec30de429f475d87f220fa1fdc19507f6065a2b7c1cf0add1d660ec86c18016066234fc2df06f21a7a1f2c6c107c91b4e760867f068d0f967138e1d068e1b4c0d0417583ea01da099c30b02ea071c099820107c91d562eb853e8e9f07240d747338332066c0e282088e070fd438143e587ca01ca390c53f0e07091419946fd8bca1692379c1cf0299181e31186068dab13bc13146d38366224233ac4190ce91b062b1855e8d6f09e473646b1813609b2226c70f08991ab66a5857f0cb116a62d481868bbf276c2ef46a789de0b5a267c8e503e510e62f2814f0b4e133c21c437786ee17ac29c46258c4a173a2d7c2510b5d1a7e2f281ef0a7e09143ac46998bae1a6234ac4f90d231afc118423782ea08da0a7c5e50b55023e0a7808e8d1f0eec06a468d840a066a2f9c5f30d851a262f285ce85fb17940cd85ab05fa169a07cc07301f20ade15b81f2846f0c2c45a81c7026606bc0cc823705da0a9403946838b02161470b408d900607240cc808d032d1a066078577181508be2e985cf045e0d62154c5ad0b4a0aa409b467b873e1cca33ac2510b5919ae2c08cca8cd315f463d46678b02161466946599a6e15f469c4653981a15f4607464b9a1a19162be8d0e8c87378c2be8de48c83096c6b5463f8afe36fa11ac3a503f208d231ec213015518ee163826c8c670e7c317cf031ca61a4419446298786395a313c3c301a518962e9822f85de08ba18fc37708aa0d5a151c2a3063d18861e0867b0c3514c62b285308c2f18ec31c852e8bb7176c35046158d4a398c2ff4613874a07e403b461184ba376a2fbc5f70ba9182e0fc8ed28a3b182c1f04447888e14720c6c3a50319182e71e818c89ab109412e84d48c0b109412e857709a9180e2bd85851c2117fe12b81888bb30d7c2ec45af8c1a16ba2fecd970b0a37d22fdcdc30b0a382a2fcc5d70a6517de31085608beb15e463c45e384a206222ecc8ab0451173610f82e283c306b40d8829f03c117260db891c89b306ec26c455786be0d1a11ac3e91c4a0f8478185571cc608d419445a98b52153a2e1c5830b0e303a2dcc35f032516de28285110795151e1af83888a63157c17b8922846b08d42a744d386ba398c71e8423030e06342a3853082a3120421c4095812a026426981508b6b139c44e45b386b60eec18e42cf9dda0f4a06fc17f0306025204dc2cf059a026c18782cf059a037c04a45af831615442d4c5570d3d168e17985d08137026c1fb80948b330b9403945958d46083c33381888b230d7c37e458b873e1d822b8c4a51cbd15be00d81ae8ad32f9c5f683bf17c9155600d82fe8a6b104c29a84168aa70efc0b2454981ca2f322a2c289035d13f627e8bd704ae302a17cc18905f213f46054535898a10f2296cbf501ca2f0a295ceed0ce914a621f87668a430d7c1954457804e0ddc22b83568a3b175c2cd4519873e0e42280c35f1e5513f612c825d178d13ee245841289c300741bc835689bf11b4013835689b306242c9853288ff11fc25e44d589f20d3c32b85590d4616742a4818a897b))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc40f785e50a121c823e0c1f90e4d130e1f783d088ab31dc0768cb2889b115403e441f8ffe107c2128d96807711346d7803b1aa50f160aa81868293136c1e240ff81fe130c0a44641884614ba226c44d04ae1f02226c641189d0f16239834107b211341e2480f9ce604d2406cc53195e06ec58847539a0618de07680e718650e9e1d382688a8b10fc08845378dfa18dc0f7435388c20d4a1bbc7530a990a1626f80270512151429b837685030a1414080729017002472746078afa181a2ccc35b0101122e245859890130d743a84807805206b21bbc46d0ba50ab61b8853906ee17a424582ac89bb13741ed455f878e237410986a90cf2157a06ec37101b9201670e88dc8e1b18042b042958006096a03ac1f900e9046e07e8295084e046c38648039a1a20060728c448fff31c463c841b18d51ff66298cb504b231c2275c6f91c4e1c7a0c9c35d0325030e000800309ce13ac06147fb80020a243f642458bca07bc29f824503b51a9e2c183e085d7174c2e882eb0d4d1fd60858412886b15d443c84348f53004c3d446f1867607bc1fa814a88d717942e9845908d601f22aec3e9078e1572195c35d06130cac37840dd86ae0d5418480dc81bf007406f420987ea082219ac433066e0cd419d47f190d20d22164c1190e9a0b2404547ef803e3a423f6c1130206174a387c3c104591b4e2bb83e885e3139425742e785ce0bc409d467f878e1b4a04ac26f0129137633f834a80f7073c03d417189d605c2244c417082604b61ac812d09ce1314244807c83bf0b1c0ef4449878a1c3c224448f89ce0fac03e4481891e0b6206ec4ed041102b600684e10e46137416f8481099a13b4184807c80f722b400d837f001a022402b83f70d6602b403d80dc86d30f041a3413d827e04f416483688fd30e9411447e787860e841c947c384f21b5a125c24d04961f0a3eac32f07c2387473187d503451f9607487db81da1f660728c3a8faf16042bd8d468a37013428d80c28dc71b8c1ae881e8dc71b8c69147d5848e06223e9c3a50cad1f4620b8413092a106472147bb8f760fa23e6c5850af6381a3e4c3c109591f162c2857b1c3119f6781867c8f7f11943df81048f873a4c0c447c184b2326a3dfc39f0f7b106420b84951c811eee74a8f0306920cae21f886706550246209849501211eb61af81b50f591e9e07280ed19251e961cf851c8f470e7c0ae405d877e01723cfc0ed0af632d23cdc0e501da314a3ccc0e50f2b03b4650479381ca32423c5c0ed19611dd63ba8e568f0f03b4641468f8d1e32da3b9c5850af637e23abc0e518991af6012800d1dcd1ab62c285811bf51a0e07280e9186919f6729877e8cb30d743ab818c814b068405280348c2b0e8c01e40dd84720372308c1b507c709e41f142ad8f5239d405d8001055a1bec38945b5890601f22d4c5830b0e343a2ccc37d0675046e780811a8233046477b43f387e601f2157c493055e0b62173c2c705ce01ca059c583016508b62c1822c8acf07e41d185650b51147e2bf8781103107a621981e88a370fc43c8451581d2038c6254223861e0c0c11181f28a270f1c10987b68a1b059c08644f796860d745a2431986322d0c5a2835d16950c6618c848d86c20d946c94457992603b463643e38c2a068a1e6c4e508290e1e33e8d56870b0394623414987c605221a1c0e71b910cf60728cb486370c6c12b8610863731d412c8cc2862f366c1d08db8821f059c09d410b821e0454246810a8627007c0b3810e82fb007c0be42f5804e0d44711846308ae139c14d812d094e01f2024c28908da0122038c4f705ea0b5a024c07100520f3c00380490626058c29b85d28627123c2e9431187861e1c1cb430987d60c061bd833885ab13b419c83eb04110a6e20985b5082d096e219802c849f1ab42c18658845b127c72b402d805a104a042ce8d034100b60168084841300b418941e9805a1dca0efc02d0b3107060168682811b00b404640f9805a03e20a5c02d0295060e0168300830300b4104402f805a00ba03ec02d00f901ce016807282ff106416a416d80ca05b4447417d82ce13fc093c10f02170a8409240df86e6118c1ab40a3877e1942050c00b0fe1025e2c28e5e81231064720407f9cc6247202ac1b5031100b602a80a3135a00b44bf81430f2900b602a80a3135a018c0c1817f00fe29d40168097073229e405089d50782037c1c986f71cc60d0c52381f50e4e024452d402d935a0024008897f005a29c203fc055014626b4031807f0f361e52050c18302fa0282051c055030605f408589d50143057c05180a0821707a424a805514f214340c1817d0a3e060404f8127145201a43cd807f14ea0f341e0810b072e044408786f904ea009400c8e271c3a296c4bf81a3018e07041a34127824e1e52050c50d0a3e019c1e580a0838300cc3c5410b887e015403f862114e900b628d851f067e0e1c016405580aa1e9403f87a280ab1e9403f851b0a1a147c0e0810b070a093c02a8513045a009400f83cd01ca0c5c18d81df06220c244fa8975141a28544e581b9078220ea116c24f045a001a02ac18303020152127c18302fa159c0af87a503d20a6c21f849500fe1e62085c1e90f4a01fc08580030536159c21f8793049d042e0f4810b000e143428a8069095d042e0f487a500fe05f40c0801f0216044421f824f892a) (q (ReplayFast.packedGroup 6 0x3400e812906e60b541aa4325882a104c24a843f1c950a4e1b68770800b00143c442778c460efc303855b0a860e42002c00510360014323800507fe093c24482770cca039c61b827b89f21c1424f84450a3e103419280b284ef0a4c00283ff049e12243e38665093e1a9c27b8e3d0c9a039c13b827b003a1bbc1ad8329073e119a13bce63036a09dc43584d91a091bbe37783548f8f0ffc12784890cca127c35384f71cc61934073870b04f606d44358d0710de09da13dc69b165909de0da83b100aa1c9c4358e7104ee09ec15d8261044a28ac5138eae8e170b7c377c3bb045919960768d0e85271bbc002c489000a352c69b84631a56350414985851a1917be3e38d4485270e7c69b83e107d238f47298229104e2cc45f886331c662e7211ac3bb0cc90016244870b19aa33ec2be888919e213dc19783e10bde389c0028ced06ba14741b483a117be2e447198b21186206ec14940058afa335467983e11c7a0fa411a80050ff22e4435a8b2091131c2c6778cfb0afa1224679839f05ea33b42a68f031ca608a44138b2117be38cc3198b90910f1dfc692487587d2394c1f08e3d10e921fe1cf8826870b0e14687470b8e161a4243cc3bb07a91c2e322887908c612241978e1d07d2394c1f08e3d0e1621fc35b877f1a791c2e1978e1d110e0fa472983e11c7a18cc38580e50efe30fa443c1b510d633fc2c88d0690ff0cbc7138cff078214a430d487b81ca2f0235ac0090d6921e62448ce70afa0f841f48e3d1ca6337443ac77f19c1199601186648d53336c6708bdd073e38cc1148b1e86ef10fc1ad83768c8b160432245e18bc21aa2319c3a10f090016002863289ab135461d46758c1a19d23e3c39f11060dbc37b843f1c7a1f1c2094873884a30c2438c64719dd21be20d84bc90db16043d247d9887e0dba3c4ccfd01ca30d2385cbe1164638cc5c946e78b0215d468546918fb2340a233c0ed1a0d0f3e13c8442876306d42214281821a0ec4089414b8bca00a439a83cf06ea021c23381cb0502052c16844ef8d221b9a1e7c0290e56201c3c480ba85030a0403985a31135053e0c48251029d0c1674a84450d25032e0d98807079e083c13a80ca807b00f430783990e16167214fc00d0eee048c17442458bca091429f8305053e0b5e27782d70ba11a161b884de8a6b004c01380dc810b0f1c109808489271a143e0416388da009c16181630926174a18fc31f0871016620b87f100b20e0c29a4863820a0a242e7c4170b9e175219cc5cf06711c8677685b88d3306d4390445b878e165202cc01900b222a429a41558026096a0a2c1450d320552227c2d104d2053a1b6c46108b6113c219833b06da01f2244c8631a01118e2318027091116560678595069d219626484ae90c7039461c45dd8e3e0efc2ee4861835a08ec0d4485d851215ba33fc2130cfd216e1ae87a290af0f0c3844855842639c2048c39f0121214621f8770909f335c425c0e5185d05462078150908b35fc0728c6486870d0c19ec0ed067916d627285b49087039c63d483f81ca2f5231cc3bf07a913ce57c8b5907422d72131c4f304c5177e31c825904aa177a41ec0ed1a6d20ee24f84a51a0515b61b08e970ad9173e274889c8547173c15185d4906f118c0138126906b2d045b081b7166d042e22f801f02de042a093c127022920c66e0860f1b7120be00f810a82a7007c0a9482d801a063a31dcc1d1842188c60f448b8e2620ac000848a869b18b41a6863a882310ac2084777803201621f9cca503f22dfa19dc2a909920862078c01108661ddc07883f3067503c621780f08877144428b843b06db0db419d833700020fac397444d88ce1132415c3710b8908e61b88334817f031c05340439dee019408f80bf0472010a3dec399016513ae08284650f790dbe275888284d71bfc1b7409188c20244135482587d20f1c47548238b06334a330c5870cc12086074881f81c631c2339c673064d206e0738c449033109432b42e581ce03b4106c0eb1865070e17682e5060e0c0c10681f28383070c0e281c10e83099c03945af83660532289c0c70a2515460a785af0df9111e1cf85508673173c22383e085d30cec17483388c833b042b286410e8113c6222861a89b3108c731836503761364278446988d2139c76b44f78afa0d3a0aac4f702aa1bb20a2c1bb06c20514376481780161aca243c4870a69205620c8f2a86571bac195465d9c5a0e7c32e47f1857a105a3a1c3c10239128e3b88219087e12543104449806202a21b7c6df0efd081e103806304450d5e26d834108e611220d7c36f089e0d5a066c1af036206cc10780cc894312846e684a51b69128625084a31b8119862bc85831bd10336066866101011c8634285fe8e0f084c06645f79cda084c13a85f68e070a040c145398a7e1c0c29c45c58e4214e229bc39f1c5a0ca420c835b0a6d0bbe4358279036617142eb8540857b179434485d305de0af2313c25909ed131e109862680f3131c03c84ae8ae709c41da8573099a1d0a380c2890e01146e1ae87f10e0d13de0dd8188891b007c28d42e7860e0b9a20fc589083d046e23d811a858b123427b416d8a1205b207fc2c501fd1f162c087c49027139c1fd4479801611e211bc00b046d204616584b4891f131c24746958afa1a52168c5e50b4a0b440a744ef8ba613bc2e846f18672) (ReplayFast.packedGroup 6 0x2ec39a872b07de1da211cc239052510be6198627160d0fee37387d71a19086e010821b0e8d0ef60d9833887370f0c11643398c920f841588e63099d032e31b8691019604b400242f5878214a42ae41319c4e155a096c46510c5032e3488803025a0014244813119b2347c06583391a21032e68a8cd91a3e15f41a786a3065e1d7c1c5800519fa346431180cb05e904c6244812d000a04c4231864507360fa47298f03077a1e9444343bd869e1a8c1f48e951a0e34941ae836917d605340d985ff187d0e6e69183bd1a7501060af821f00ce05341218041000d04c666f8ce119ce15f41f48f030262336c42d818d0d522e3a098c39f0afa04c21c6c3731a090a6e03187de825b0014244812d053634dc6898d211a7215347818e531a620e7c1148827071a2ca214dc12d109e0014244829b1a3a344468f833999fa34642be832f071613dc35183bf07b6083c39e81b305eb17fc61a429f84b2165214dc12d000a122414d8d2b0bde350214dc489053615f414f854d065e13e474a8f031ca60e2c35d82f5073e08a4413848905ea0ce41c6c1cf03c605341078569019e2fb219cc57d097a106459787b904ed0bd669e83bf019e155c10781e316590a7e692857d0f1d0a6e6a18d2d073e19141f48f031ca608a44138b330de62fca096c005091200a417a8d371a2634e4698839f0c5e1532027c1cf0ec1002612c83c30b2900160048647009e002466a800519de04b414f800919aa0014027812d0526114414d412d99f612dc67b8c310aee0ce2027c009000a013c3238cef19d612240968ced19e60e7c1fd8232825b1494096404f8012191c0274091877e08b2027c00919e23354675848919f600146778cf3012233b41c68cf70aee183c674825910e638b4027859c871b33cc1bb8e27097633d20dcc3bf07d2395c74a87dc80b30d1c1c486e5083239ec38d841480130e34244800901da11846874009801200141c68059025216a4357839b03710f1668385651a1106e658f8ce319c206e42cc84de87370cbc28181b707350e3602c83c500b20024002838d053f0414232842f0856105c14f84ae88a307a414a8e7e85370cd410c829b0ee10e3600287a100110a8e260861e853f13a4151415b877e056c3a8429b88ba11441c68511095d005e00b8e9080b318dc00480050912213c02c8d03053611fc1f08e63187634d448e8699053d13560338e3488ff11fc6908353815a0dc41224059909e12dc26a805906a60ce612e833886a70d4c6194339820a119419c44d59a1613260728c42896f10cc19a86fd06f61dc420a84c90b6911fe698832f07d2389c7298d33077e0d1c30f835b172e0044378439b89be0e6c1ad85f888cf17941cd40098c6e0022230c0ed045a119c67f439b81aa11b43124009800a002466c8d131a3e0e6c68a81b719fa16142218275020a11942e7439b8912347c6898cd91a2e33f42c282f51a2238941f48e7b1d2a11845928d19077e1c7c30f843f172a0e6c20b44619a3e16141a786a3036a062412c81411a350e6e71984951d0a2f8a004c00907360f1666e8d2f036e340c14d83e11cc617fc61d439b8012122400287bf07350ef61cf83e90c661e947818e53173208a441383c516550e6e24485b11a7628ec51c84610736118c6924009891200140048cdd1a620a6c1f483e11e061ce429b84d51a69002600284b70012050402c83bd1a9101662bb857b1a1d002617a848908fe12246928d0707c2398c26c8d3f08ca0964319818900aa2e6c0d98b2d0012016226cc48907d23a5469e84bb8e3e10fc3f844b799c2024466d8489073e339c43a857719ca338c3ec87f088c3350c2c28d06852306dc14843bd8b0a342a1cdc51d096e0564479839b073a11c41de819e878b38cc5f4429186ba0efc1a38291078904b6230812c86a7041423282590673106419c8416853734e42c28d02825b105c209829b113a04b41a988970a1200741c74467877e342221ac3bf04650f961df85d88123024424443778db21cec29b404b873e154420c865d1e0e1834128804a828311943f8402d87160f92002c14110e205042338cd5000a13646768377164200341788cf719e233e4618825d086a1064016437799f212ec1bb8cf689b30a4c67b84bb02522c8225dccf919e233ec27b86a3037624746184467828221c40a0800519f233ec2be848905ea33b41bb8cf712363a543ba83fb877e33d21bbccfb066a0ddc3b84141900618dc0a0439186b61bba1b6c7bd01110abe19d8c408283213c0028141055e1b9c197834f1c3a1a8c1b68279034606dc1b9c0e518790db66828d0b0b9230ca157c005109e050432282af1a5e340c1aac1b7079d0abe002884f05e205061aa8141055d0a7e59481b306fe0a7a157c2af06fe0db2157c3850c8a13e42ac84f70c9a1a8c1b6800d0e4610641b98279034606cc29f82af0eed0dce6858c3304ba24742cd81b30ea90506348829503d210cc391833506b60dcc32281b5065e0ec413c8cff0282001a19ac433066a1dc419b84e507f50d56056835506db19141c2836d06e72c8c0728b0686db06d41b684f707621a8c13c82d486db06d462183e31a150d5605682391a062ca43088c3a84730dc40f4843304721cac4098336855b06e422140bb817639d415684ba86770efc08e42f188661dc410c833b05e10b5648e8c328253))) (q (q (ReplayFast.packedGroup 6 0x7402782ff1759013e23185f91aae013c601805b1b860de46e3404f8742118c2fc8d57003a371c1e1862f0e7e13fc6e5804f1b860b546e244ff8b6213fa3c6c0ed0f1917e6076846309c217e23d8c25719411e3623185f88f131e3435b44e189c2003400e8ee70f111e3675385088e5f01a424c44e181da00743c4878d003a1cbc3c482ff09c21ec423180e5195e2e0443c82de8f63118c08085fb0d3e180a270c46309c2039462981b704951e360058ee68f13118c3f2472f81da0b0a36bc5850b0e37d236ac3a30165138627080ed0b9517461d080b28b97118c2b7c0e518c5138607680510ba1013e270856f0b96013a2e8c2a1058608dc0908005003a118c17f80e50b662e02161c4631071014626f81730512014416144ff85420f52263c073043a0a0a1bcc463067e05346e281b30ace174202dc4e106f20b7c02d856e8543118c080428b8aca131a090c463064900fe0b380651dee0c4c27f8121007e0a2c176804c8387019c18984ff0542070c14545158a2a0012346c72f199d041e2be8df880b7073c0f1810700b519ce33986d6812b002c033820501ae02521acc00f0d19098e36a826306b107460e88e8687932cd4584891d16a102d601183c880b702d402d477581c612222d4c5a91b7d1d862be85811b811d7e6bd80e518c11d562c085751b791d4e0728c508ea303946544481890214ea3a3c0e51791194e38d86528e7737dc2bb8dfa8d5f15d4357463d878618f2397c57719a51c6e2c08585185917861e182130bc21ada386c0e518b51c1e6f085771bc91bf66eb85771ba51bd66af85771ac51bce2c2857b18551b9e3e286908d6b0f0c37f874b0e1a0772357c57d19a11aa66d0857d1b4516ce1d083e11c7a22e42d983288c8b0e84322469997f203945e246918d2215dc2ba8dea8d23379c2be8de88ae7377c2bb8dda89870e64284427b8afe09ea021c01f0085033601480cc86af0f641ab44bb87ea15ca20ec3230839122e0c284ba86a7145c245414b82960d4a0a8c4c502a10826104800109861caa104c37104121dea248c1f90c2910c62538430808f3bdc23684df0626011c248817c87930f24397468981d20012332ce33161919765d38e331685192e5c18e3316250c2678183088c93038c63b464784c227f44fc8eae8c8b18bc1f44637877e101a314c1910eba06a2313c0e71b8d10763ff841f083a3722306c6e91b8d134608c84d1059117fe0da824b84961f522fcc0e51941010e0b380428bdf039458845dd81ce2c22203c32f1cae389c203834a8ba3369c4058bac8b8f171c2e7cca101ca36d22e4cc8101ca36522e3c0e701da31ba2dec39f18e916d648d8e950aad16a62bd8e048b3b004406e4017802e2d1a2cdc37f001a1bc2173cbcb0d6a2bea017c2e7005d16661e08709196116562c08cb68ad30eec06a83b88aa3039c6394437886e300a294c8471b4d13c6278857f0f0114966da851f81ce31ba284c3c30725140e21f88670a4101661df805889f703945e544e98fa20e7c21f86ce89b3237404286ab087e394c20b849503b9133e0718c6c8993179434486f50ba100b61e38213005913062bc8bb4897706740da8834896f03b45a344b19ca21f9a23fc32d1c7e1f9a230c0e518a511760768b44889b176459a442f81c631ca1e2c3c70e0d0e360718c6a870b06d42ab835f01490dd6075881e86a303a40718bc6864b03ac41042f181ca2f3a16ac1f9076d0abe1df8e56853f0d7402c429386c20172127c063103908e6222857f0e4906fe03181be81970efc065420b84260f6a0e6c35f0aae1e0c37041af88660c9206fc5bf0b7a1772065c3af08320c9203dc35f00b1002603d802902961cd406e872b0876004422683ef041500160028009025a1f6c0028009025a1d4a004c0090fca0b52004c00501960734006848905aa002406f81af05e20fec072832f1c4a30dc7138e7b0c562f020e6c00901960bc416a884b07f603941f08e63071a10bc26441af80420534365821f00ce39fc12740df8012032c0028461005206bc1a880df039a20da004c2d50fb60b544008005004a0b5432282af052608e4065848901ca0cbc713837500120f141e08c43070a0a7c62043c58c8a2fcc5f78bed0ad20a7a004c6451a5a349c694800917c90dd6244833506b62f041b48c36855f212c16a429384720b542448293107a039461d8c47055e30da149c0050d960534033821f019601ec127c7ef091a07ee084816f03f508e6065800500f60b54014873501ba1cac21f801109da0fbc1e881cd05260dd411c85d70206093c3c682750b8e20f216ac48908ba0b546878d0d19fe3414325832f071634241e283bf09f50b5622e80cb000a12242308cd71a1e2f8432582d5107618a468442d58c960d3c35182391a16037c6828b2303760b52230c029029a087c033812903c20c1c187823d057207ca22ec64b000a032c22e848908c2335c6878d0d19fe2f843a183c11a06009461984a31a1609742ca8d0888c30014065845d0912335c2308d0f1a1a33fc684833b1a051186244814d0366019c10f802108ba343c6868cff1a120efc2ca83391866097424a82191a15117603d848900521cd406e872b09da004436a8d0f1a1a2c8c5c98d090c460fbc149820b07a22f8411c84b107e2031c41d87b087df053436583c90f2204240af42938052) (ReplayFast.packedGroup 6 0x1342215c7610b0a38221f8c463007d0eb62e483ad00b50c9e7768326879737b405a8d96876f0edc293888282fb0efc30f416d8812102c725413b8466370a061c51100ad02f6273816c810702d46fe405b80ce016c10f804f100e06cc04185cd017a00141728853015205f406e85ce817b019c15a813a80b7016c06185cd000a02f4429814d0366019c10f817d01ca324c65c8ca10aa632da0bec1011b9a372c25083388147394c05140bd85ca016e033821f00421d8c0b385b7017a0fc41e5850709ce13b402d80d702f90eae7078df516ca0efc2ab43818b0e160c6f2437d81ca03a461d42f58afe208a15cc4810a79098e07680e5196507b60a882bc83c3212442641cb8c0637342bb8dc8831b073c0c8838110c1057e28b85e906fa171209fc5110b6e0384060413191e60cbc0988b6081b31414287846f024d030e00a82b88153005418e84630f2d020e0a681e10396048a02dc06900b604fa02bc263023d010e03388b6807f01a40418167007e046200ac7af00860c7400a84cb0186358c5fa8057173e02a40df8b3481530d7c3d18d5a80af0efc3f383a10df2057436782331d1238741c5835b06be10fc6ac8b3500ae353431e8e6d02ae09d4285405783c6073c00d820f01520f6c0628d6108d2015a061c4cb002a010c18e80c301b2122c2c282f481b30efc0df8bf7089e2bf2061c48b0b0a0efc45c83a10f39005602184cb002a358c1df8d5b073e11347198b9f0c3e162c37b83ab0afa38f439c8d61031a14dc6ac404d86be01161d088c0807f1d8c0b3846109ce057c06c83ca802b0054265806700860c741df8323003e001c0618e330916161419783e91c4e394c328800511e61c7c1a3843f06b600fc189810504e6013402284c5087a12540c8876d1741030e1df80c30b0a0fa474a8f031ca6155c59c877d0a31030e6b8844f167500560338021000e087c26583bf00860cfc2e680151c66078c0f6858507d2394c32880050ec6059c2db815f0592036406183ca83db35c46ba886d1add00560218323063a0cfc00a80830a29010e02181ed1aa216146b243ad843e07a414a84990fde04643b88109036107b618e83ab086604140f643ab8dea15ec2c28d7283db0c7437381af0ec235b2021c4cb008607b421543019c6611940828167105d07b628a831d03da0bd429641ed875a0c720d6c3ab0601010e26580430855046600f821f091a06b2041c1671dee07b40af83f101060f2c25481188087010c28a83bf00d21384296848b093213bc6b08b351a9a084c10587490e963a54337864d06d202a401888dc89c30efc012864f09c203946ad86b9173d13be0728c4905ee3162270cc550d722dda021c515077e010c3f7876f03850eb619f882d075a041226ec0111d69100e03e837b08060cda021c021067e0fbc3278042898f13bc38f444f873e17621eec3bf07d2394c28c412387ba131a026c12308b20c4a021c069043e010c3b18167009a030c3944087810e113a268c35f0f750bde35b82f7041511a6232828902e61a2c234405986be01620b8c46505c609cc0b8870089971d4c6aa448f887e2052245c70d1ac511a623287fa88c3134420a442b8eae3542207c7810aad100e1fb848f02a50fbe0108ed487a315dc0dc43ad88561fbc021840f02f90e4e012828908ca1fb209ec66d1d121b9437c862a808713440b38065027a0b2419b85110b6e010a1c3c51706fa0de62f585c4863b1e6c1c342ff801a0dfc044859b0a7217a417442eb8bca0baa161c3c704261372105c3c704150ae662780e71ad108261ae820885330fa474a8f030a350826104815884c722340a9425786c21eaa104c869112905961e382130ad9023e0088061075a023a09dc74d02ce11a409d40dd81da02d6231800908c1016e15a88f08013002427080e50bfe0bfa004c05b08c60b0c3f0856f0572037400887130e5613840048165029a02d43c8816702bd0596389872b09da0dc42318bcf053208241e88257066e39d421d85a10bca167c131863b114e306c4508543114900261dd84e108c6001400483ef183e30740b28c208587118c2b7809f0572016c1b884630e6a0c7421f84ed04120f4473a843b0bae17940728cb719720d8c659413b8956132c09d405b8572118c02d85851b1e0a14150405b80b6172a15cc46305721384245824a8573172c15c858501ca118c65c42b980b600a4270846301ca1f943278b81195e2034659856719610786014814d043e019c14181e1061e08f412181f302be059c15c405b80b60b0a17fc463162104a615a81f280b700a4072877900b504862b1889080b7118c658404f8bf200742318524803b04a409085f9009e0bfc005801d000e016c034801d0bf2048414d8b93074202cc68742ff80160074003846300d2340a16fc40b080a390a028c3a10805013e2fc804f0242001402882df05fe0e84059835781ce31f217fc74505bd014602882df88c6365c231801d05fe2eb41d083571b860b7c1dd83930dee38f4196841d0d3e04041ea435788c6355c5d683a1036e18bc35080b71b890b561ab87190d29013e094804f0016007400385f9024208dc0348ce880b701a467e4051803a0bfc38b404f809e016c028871c80b7118c0908005003a0bfc080804f0e3a17e43a2801d0ef216cc5d8404f8bf2118c6be8d97046e17e409084631a06)) (q (ReplayFast.packedGroup 6 0x101a12acb49169e094e0b68406842320cc0088bac810f01bc014803104221dc421981e9087e2d1c0a28db7010e10ac2ae8dba842b15446e1421180621492067cb490b062d5205fc63f1b6901be01980310052029c03780bf019e0f04108807503723762108c0250c9e07ee0dc8bb2819f2d445aa83d1169d00ce0188b471b8236f42bb8029067e12fc6dd80c9104a0d3c1b0803280df00c403780cf169200a41e08061014d033e014806f0782198420340619b8a01d40308bac80df00c46da8661005200c40fd833f042236f425f80c9019e0d3c019c6a300de00ca108c361019d07ee5a88b49169e15e42ae834f088a1a8c5a9817303660f22067cdbd1b6a36ec2bc882480630844067802900620bc40fd874706be1eec2c28c27073e17641df8c2883f72c142c281b9160500c610880cf006207ec3b88433087e00a410a85850ca62c140de8145184508560148725107d0846067854883f70bc4067c0310052033c0fd80e509460e4c33381b9162e134464441fb8062033c01480e5042232b42c281fa84231dc421f8ca7072610ac2ae41bd8bca169416881ea82630d7c74a8f030a060d12067c031014e00a43cc83c101da03941e580cf026232cc07681bd05620a14713832f0b0a38320dec5fd0ed60a4c144843f1d4637ba098cb6316ae2d942c2855d051204c421f8ea2819f0f0408083e90ed622e472b8e950966135c1b483ab08e60f7c10885571be22a445498df3004a033c0de845a84232d8c23f8b56837b094c12a8215042206f21e5c3c101da03941cd8cb100ea01845c0403180620f2c01483bd0af6152407281b917a90ef60728bd6817f0e4c373403180520f2c0538031017e15ec07281b9078201a4012800708d20ef458b8c890b6a332a1dec0250af6137458b8b87077a3302157c7650e4902fe01480310796039409380bf1991049e2c28cd0817f0fa474a80bf16320a1464540bf87d23a5438f843f069e19c41578495078220cc2088b19000200440938b8902ae02fa018c02901ca1d445878ca7078e15ec12c834f07d219c43518e95031200c41a343cb87960bc21f8c35f00b90f2e01483cb01ca03b43cc833d0af60fc4659847f87d23a541428b1087e315ec12c83c116ae0f841a783e91cc619c474a818906d200c60d980310ece1cf21e5c0a700c203940768ca100520f0407680e507362e0403a8cb0873703b42f743759b3a0ac46dd43658c861342158c3c1089d029e00283510d1200a405382b106ca0dd2158c37501c631bc0d78c76814f00a434482b1014e0d960718c7701c631bc584805918d504be5a382851b29029e158868901c6029c63b40c78aea31ea053c0290d12038c58483c706ca31e4012812d09ba31ec5bc85751236031c157866f025e029a1b2c68918dd0d5e3698dc080670d6c6db8c6f04ba24740d980330a7e040c3e542b18d120dd2142c3c70aad00a60148797091a00a61588029050a31b46d28bff1b66038c67f8069004a001c6d684bf08d236c42be835709ba364c42b8daa86af36cc0348db10afa2ffc5d483d51b2612645a280751b550ac60148529050b00a427d82850052039407480051922327c2c2855501ca01a436e8c7f193212c45be428581ca00a41428c9080eb187c4408074850b039464f8585050a009464e8c990786153472982b109ba31fc42b8c9685632df430f8c96850b0e4c3d341bb8e8a365a014c2b108fe06ec158802908c60d5c6da83650b3a0f2c6e382850202215c6e24365809e118c1588b49175a0d941e58dc71b6a1f9c37b866300ea37121b2c04f08c62d246da83f1029604041de8dc483770ac40148463009e0d5c6e18db5169206ec6e383c309ba0f2c1b2865f073e37120ddc04f08c60ac45a48db5175a371c2318dc30376159c6e2435785620d5c374839b0a3d0d5e158846306ae3732178c0ed05e11236231831c80c3018400887ce8903133c67f447f88c610da21ec01104b50fc601484630e6a1cac21d876887df36dc6dd8db91b2a2d1c2b281bb10510ef603a85f1069d0ac623180e501da02d4650421b874211fa02dc05b007e0084096846907dd07ee640814d89a22c3a08cc417091e1052084cd9b09a22d32020cdd9169a01646cd403f8902016c23180411b6636c46d68d53056200fc2be8067043e001425283bd02990106033821f09020ac40208643021238cc73e81e302dd0426020864309020ac409f805a8083016c231821f0082078c21e40418232016c24082b103f6001402084a5021222f41578b4f09a236720fdc3f100b5046602d846309020ac410f8de5007e010408481e3117a04620d8cdb30afa36c20b7c1b10afa37546d0816f176d06c66eb8bb91b4605be1d08434827f1a4409f857d16a601640d78da0827f06bc08ccb5500b2368a020c05b004201040fd86ca8213016c10d821f03c60fc401081b100ce118c09f811902de0424257841687b70efc1ed448b81ca327a237c4d11b290eb607280e9186d0ac61d685890dce016c231846f1c4a0d3c74e86a3091637046df8dbb1062188c30482b1043e019c0f981f50b5e061a245c34f0d4609642d78188875b0eb46de848180b6118c01f868888df00546b3444d8ac614f2215c761085636fa1d6c3ad00b6118c21ec0210d96010401f81fa875b0eb410f81e300b6118c1f8800501d236946df8b470ec2) (ReplayFast.packedGroup 6 0x36bc3f18d9289970fa478184c50b2216e46ed44c597fa3bdc0c244bf969a2d545a884bf1685130637385730f7e0eaa093c57b024d12fe1cf847e8967039c6e144ad81c633fa254c32b07551296072852481af2de45d680d7176214ac5d344a189d631ea205cbab18de029c6ca8dbd081636e2240cb7917722ed45d88ba7108211fa1d6c3ad09010bbe00782ee84831dec05d875b03a6065c12082b8876f0e8c1db448f994219145c043b5839e004c3d4877b099a0ed20a8c01f08c2059c0a887f4891b002c0c7444f8b12113a159c5770c1e0aca23fc4250aee195a239c5770f9111a60a08c9c88b7332458c804d1951113e2ba873a80bf017c0078e3483a301cc0c081d0810f0394043444d81d203945e58ef7186d10ee0ec8629014110465838ef715f50a6e14d8dc4810f1044043443781d203946238ef717b5095663780e304a910d60718d0a885f0dc437842e5885e039c1728ef7178d10be0438ef71805104677b8bce881710943e9440789d63272061c0c305910ff623183f781da1ed21f7c2790d1d0f465aa83cb81ca2c721e4c0ed0bb9054e77687e880af015c1fb815286fb0b94043c37d010d0eae3b98da30aee367a15bc069056d0e566ec8dbb0b222d3a114c39f04521b6436d8e271cf61a4c3b2839486571b9c098832b014d0cc619880c907f905ae22f816b022104be0978b50871b15ec2c28b6a870311b433d43799b4e37145a485911b690dd603488ba86af083c0f942b580d2080c15a8222860b36fc6ca8b471802393c1f483051b490d360138644868b19cc13a816286570e8427542f1877e113a14cc24d0ce504ee1ae815a82130efc1d0816d0275035e2608bac8133081403187c905320e641cf80990212035c603429989a21f2414c8b4b01f63012177c181032d0b4631887e4857b2d3c1e28b4c850b0d5c6de40a78f9a029a019c2850b0e00ca14dc5830b0e377a14bc06d040a074c07c42559dee1222129c0671c9900f627c88550ab206cc0cc819704a207d401e41e38a2e0de20e7c4630875072e009834c830b1a0c0e5417b8d5e1a32047c511011d05be3aa85a8825b1bcc34040dd830a0372004c1850011014e029801a80b7016c00d403f807e006a01ec577007902ae2c082ee80830a5c2ef402982f619da00dc01b005100c636f832a80530054014401b8156006c014803102de01045fe8c01039e04b42aa8b711812301c1d0863903f210d4340804b1809073e055801b181e00a4018804117fa300460686530a9a394c0e780050aaa2dc431c8c08839f12943b6825282e30d445f0401b806205bc0b8801b0d1201a423486b282e300a401880ab0e3601043a380e9000a15540728bcd16de18e45ea416f815610dc05582f0824310bc68240f38c92342205fc3c7194d02ae02080bf015600a4018801b01e6366c14d8bb11b720c5c6ec836f10d2086a079c255005200c400d8041015602fc14d80f3067e0ee40b880690d66006c0b781cf03c6083c234842b0c860e7c3d1812101a505be15e885b073e3744275816e82e3095405580bf000a038c63e81710cd10af65d58db7074a08ca12ac031008202ac05f802900360a6c07987c91c4a2eac63785230fa603d430940f39b2a2e9c42081f9031a1bdc3318e6300ee062c0798c6a83970e3467e40bf817e16142c080ab0062006c07480e5000a01a4359846919a502fe01480410062006c05f81cb01ca0a6c6608ca50c722e120e5c01b01ca0a6c0e58ca7170e0f041ea41cb878e162c41283e111e60fcc5bf835b0e72328c1d281cf04a906361e0861e817f02fc0c685550d0506360728c8116f60f0435c40bf81ca321a055c2d100820af40148031017e365c6e28db50782216c1cf8dc30d9e209c0f1843f0df2083c744838b1b8e158405585bb02ae1c046e540bf839615e4014801b0816102420286211e5602fc6de835d031a36da168c041057a00a41688d971b8a36d42c58dc685a3010415e802900620cfc1dc82d111e6149431b84f11bc621746e842d1880e365215ec2bd008200c42c28587003600a407286d71c060b440378e0d10b6063470542d18b02161c65b42bd808200a407680e5190616646504255889a153a129c24f16e104fe38b8bac82632ed42bb8bb88083094c002813f008200c409880e308a231e40b880c6827f04fc129c6bd006104fe09880410052001419f83b901c612b4637413180820b94043c81f1a050186074887a808300c435e8688806716147014031808200a4018803315fe0cfc1dc8061010e01ec5fe408780c201040188033181200a40d78681037101860188033180601040198031181200a419f83b904a501060188c010067018401480310066021c098804104aa0dd40dc8393027d09565a18b4f10b60e7c2c58b4b0d9e10fc20b82bd027d04c6043813100820ac41ba8d9f07a2368a098cb4316a22d345a7858b025f15dc5aa4087878209540438dd904a63712043c3c105620dd41298d96806701840188029067e00cc0978b47010e365425f842b06be04c41c48737083206f41f74087968e021c1e38d9d07260d92097c061006200a409782859b6a160c6e041cb9b46160c6cb412f9b760fa474a812e814f36f42bb8dc0810f0fa474a85571b2901be33081ca80c300a4043806f094600a404383c10062029c12a8061050a05b41c042858782)))) (q (q (q (ReplayFast.packedGroup 6 0x642188069033a367426283bf09aa136410982b5019206cc442808b033209940178196827b2eb45d88ba7108213ac5db8bb90afa07ea069c869075d02be07380e5015e0064009825b1b8902be07280ae8187075413240af814614a4009801901a602bc23c80c2815f02bc05184a501ce004c5a48dc7077e04f417240d38146034c0c7c72f06f9034e05780a3094a0e8c07380131b862d241b0815d05c9030e0ec875901121c8c1bf85a109761502057c13f0147004c04cc25b003100f6031800f0079006604c8018803b018c00788ba803302bc00c8463003a1e2c05140af814603b400c8463003a028c3cf804f1702328458883a3015e0ed4641801908c60074051879f004e123a057c463195e0ab41f788b88147006400e846309da31bc19f8c710146026e009828480330064031800f1cf20064031800f06b20c84136805f013502660ce8359064209b413782c70a66081c05787ea8033007400c8c9b1952026400e8cc3003a322c63c81270b16332204cc0d3003a006464d8c79067a0074654801d18f202643e480c281a7006400e8c7901da006400e8b891936034c22d8c8a81a7004c00c801d196a326c65480990f9213545eb4099803a049c63c4019803202641ff801d09f615e400e80ed01472de40288c6a81330064051801d01da0ffc397820c8033028c00580990032001c03483ac8133028c005801d0132034c637818d81d212240a6c0191dcd034e00e80d30af605345c280fb190e33042588bd2829b034c2bd800b003a0fa4729814d074606344418bd501d2063c620414d96f621fc12040d3803a31c45bc8c6b0742007463584a10aea246c45c8f03078203ec26740998146007404c8c6f01d21cbc2444099814602642bd800b003a20cc061c0e901f61cbc5e04099803a31d400e80a3013231cc5bc83a318ee0b841df828b0aca07d45e380d30396019c1ab40a3803a030c1ff8457003a028c076832a81470ffc00e84fb01da15e41ff80a281870074155814d193232446368b7d18fe15ec1d084b11172397c5e583ad07761254061414d803a0cac2bd8343190205346504343803a0cac2bd8343003a0de4205835f083f3bb41d9440b990606e46444395990e01346604379970e0fc45bd434395ee2c2c31c8b1685d32bdc2c88b7a85570aac00e80130a9606cc1748c9918da15ec42a844c85d3004c2a581b3003a0ba46608b15170a144c26a8bd285d3004c2a581b3003a0ba45bf8b0f194e144c26a8bcc85d3004c2a581b303960074174857b1066389473882411cf6083c1d1888303e6019c5ea42e9803a2de463b83a3077e13fc45c42ab803a07d415582e9194a321c58a8b851982013464b42e9803a0ba46488b7d0c2a327a174c32b0af60ba46408b7f02a62c3a174ce251cf60ba42c88c8902fa2dea195cc6f16f231dc584804d18d50aae00e80130556329458a8b851982325c1df84d517a604f609e87328557007400981f5055615ec1958c9919222df471283a31cf61424226432b8af6004c0fa801d06562dfc5878ca707d219bc26a8bcd078e1cca195c57b0026007441982410c2a10da174caf702fa2c5a170cc6f18da2de463b83b718e50aae6378b790c2a31f2120c4d516dd064e26a8bd081af0aac0ca403d86b20c84358401d807a129401e834301ae00f40c9806f003a109425e80e509de36aa00ec0e50326035c01e819d01ce08140078da71b2e0074036862d0642217c3fb82e90481064e06b8205007a064c03780e701ca0cfc1bc8dc501421e946e14193832600f414fc0e50375035e01e84a5053e064c01e80d701ca107c03781bb0742195a06bc193007a039406b4193807a064c252429f807a0d0a0c9c0e5007a004c0c9828586fa0dd429442559b4e00745a4419381ca064a051c0130145064e01e801300de028e41982e48133004c05081d90eb20dfc10182e10eed00f60728463007a081412a80991b4a36546de8285014e3c0c3908193168e02846db409988c602642568099086a00f4031800f000e095404c80a30032130439084be8147368c6ce8cfd013f028c369409984aa118c04c8daf099a36cc78186d2813300f412a832b007a0954007820508c6027c1dc807b053e12fc05086fd01310cae02f83ab0f922ff212ac03d040a067431681cb064214cc136826f040e02bc748403d807a095421a8dbd1b3e118c6d78ddb06561c2426883c1097e12346054255881600f4231848108920e8c23f8481074612a412a88b901f60efc1ca8d9c881700f4205447f9b6611fc6c94449862e366c2b9881884ab12041d184a911720fa41e08f03099d027e04f818f097e1304265403d88c600f46d78bb51b7a004c6ed83a31bc20efc44188c101c61be46858e891c3a13540348c0b0932084c46e844916a100f60098463007a36945d48db31b560e8c2bb88b909aa0ee201ec013007a36e45d88dd9077e038c68384d500d2301c24c813d04261cc45a6403d8a06004c01e87750f921354282403d8026141c6e08dbb007a095460045078f923bdc282c1b91811140e00980a702621b9c2b987070aee0e8c1df836f110610fc37c84d51c3a0e2c2fb8c0e89ff15dc63e42e98026057e0af837105d113ee3cc8c6e89df18c41be408781da021a276c5f518e1139e00784e1813e0b92106c20d18e1133e5fe8bc718161f8c60344cd9b56) (ReplayFast.packedGroup 6 0x1b40508cc10366023c58a83bf198a155c740886a803b01dc00e8087012a01dc0178017012e02bc63f878f0f4d02be043809500ee003c0178017015e0e7c2c88e251cf6081443f80a1163a15c420840af8032033c181800f03ae023c34182970165025e00c808f0ccd021e03b802f012e02540178017010e321c65d8c9706ba02bc02e8cc0815f16146634087802e025403b802f00da06cc057858507d23c0c074808718fe325461b87f902862c32043c3e91e06389473d800f01da030c6418caf10b6021a061c1b90efe3222057cc8f193e32fc09d8ccc8147118c3c54095812a00bc03b809788c60b4204ac077005e006404a8097011e1e9c007801701da021c6598cb905ee32da04ac077005e005c00c80970146030c181806d012a06cc0768cb919662f3c2c288548147025c03b800f005e005c3d380ed0736021c65781651965025e04c807780ee025c017801708c60ff40768c8300be0d3204dc0230ddd025e03b802f0026118c1ba87e480ef00bc00b809700ee2e1464b8c87013632ec1d08019072a330458a800b087607fc662878917a5026e1d0835d1182330203bc097005e01dc3d38017005e028c04d80190f0e03b40578b11196610ec2ca858a815f017c0a940a381da2e0204dc09b07461e1c0768caf06ba2304659409b96f62e0c5c085870f4901de04b802f002e01dc63f839f0f0a16042034077803200bc00b807701460e8c057800b087607fc04d80b39912323c64682f7179102be1d180c9015e026e04d866b0f0902be6448683191e32341b782f7087e2f240a88412814700645bd8b87073e0efc2ec8af7001610ec5c58789048101de0178019002e1624051800b01660e8c07480af0b0a0934647826b0be219340d181b31d0e07d403b80ff088e19f439f40af829a02ba059cb7b1706216c12040a3802e028c1d180b3191232145858361118102ce04d8229162d02be61a851d1879028e017801716f62e0c57b82e9073e0a6204bc02f002e0064009809704b61e2a04bc0a3005e1e9c0178017014603b41fb83a319660efc45c805f8b0a32e2017c01718ea00bc04b801d002e31b4057805f040a028202fcc6b16120ac402f40af802e31b46358c7310b6017e02f8bc6812f005c63a802f18d60e7c04b8c6d08c631c40598c7c812f2de463a809718f602bc638857f00a102be63b809b873e0efc069836e812f2de463a809718e20b7c02840978f7e31d2017c02f003a005c63680970026028c63884f105c9025e017801718f60074017801718ea0064636835900da31dc63e82670366023c63980af02b631c43878361178e0254584402f802e2de463a802f08c631c436a8c7c805f005c00c8c7718ea2de41d18c6d11060dbc729843f0ee231c40b683e8802f005c23184a501ca00ba047c359019e0c1c2f280f9023a14ca017c017005e14d4231801901ce06ec6e2802708ce04043bc408581aa11b431285d5020601c4088402f81ca005c23184ef002e013c231833f005e039c09f828504aa370c6e2801307460c9c0dd402f8542009c06a84df08da0fb400c8463067e08bc2f3809b071d005e047809701ca00bc00c806d0366005c10280a10212023c215800f1b7e36ec09e8db5088a021460087ef060904f65a380af08dd04260478097002e00bc0728108823b0bb42d141098032003c067830705fa03e4299820f04420bcc1dc84c881f3077c1754017811e025c072808f005e36e46db8dbb002e36541ae867f1802017c01740179b6e36ec04c8033078a095c00b8c008187003c061818103a2099c31640cf801e075c0c082ef0336074c3a0408f81ca023a062cc151852309c1788b04815f003c12d408f811e00bc007820500da06cc02f8dad17fe0ee446e82130f6e1aac0628e530986097a047c02f037e023a04ac4790642081407c8094811f00bc00780af011e039c1728b4905623712047c019005e0c841ac826700da033c0e98073015e06cc102800f09ce0ee404781bb06fa18341c382b702d2021409282ed0a89023e5fe8c03181e06b4075811d17c23034047828708d5033e057802f00da0d64102800f033a1fdc121825f07320424067813d02ba0d84259413d9806301460485c30525033e5a58aff019e0af2084c02f001e1384057c02f00da06cc057805f077201ec5a784d915fd02be00c806d0366003c02f825b1b3a13645fe4099801e026204bc0e51b4900be072802f015e2ea46d28d931b660e840598da709d636c42be8784805f03940178db9015e00bc6ca8bab012e36dc084842b02a61dd45a38069085104260738db50193050400c4097975636541d280e71b6a1964119843f01c60ee4209848901f60542045c20305f500be072802e80b316141578096805f039c057813d01c600bc6cd83171a0e01a46ec88c106be10a45a6402f815e04f4420802f1b2e371c1df858b1106176408483af0dee2d2407a866302ea0282017c0af027a038c138802f0016022c0c280f300b22c8a045c0af04e204f40718841005e002c0008019033a10c40a384eb02ae0ad41dc80c901160ebc07a87f282af11840b384950fea1a6c21f836f0c85051e6ce836f087e104c20b87f502a212540ab814717f900be420802f030a03cc13584d509d6162c1b7864d17c234342df8e6c805f210401781970c3e1be41d78e2702fd065e77b83b8805f)) (q (ReplayFast.packedGroup 6 0x66c2d38003059607ca030c07900b6042c10b837d00c202b4141807280c3016c03c802506fa01a40038013019200f402b861d042a017408080f10b8e042c10b821f043a079c03982fb034e018432280cd176101860f083b911e5017602d807900c207140d9803d00ba08dc01285cd05c60e4c14480c7014615a4107821d042a03c4042809704ce0b5c0f081130c5a175c21f80c90c820a6c0ac406182e601e202ec07900b6085c0e4819103520fe4199405780f2016c10b81c90116048a01ec05b00f200f411b802502e60a2408580a30392035c038823e807b00f402d807902de171c6378dbd08c6009405e80e31b4a122403d8069123d00f602d8079004a02f402b87eb0079015e03c805b017a085c030821f00860194047801306fa027402b80f308c60b1402e83ac80c301e402d810b00f2016c03081c9011e0ae411d80938a2e0fe409e4061817a01e40128093000e01a41be806100ae118c3e483ac812702f402d80130dce0fa474a8f030126118c0648215083a0cb471682cf09e5024e1dc809306320d1a05ec05b00f2093c07d80bc81a7009403c40b184e2036c058833080b7016c03c407580ea0afc3ae8176819f1614149407b968e36543908c6e80f31c74067846310b201e46bf80d30b0a04ba03cc0d300f6161403c407b8ebe0efc0958147002a35dc03d80cb167a06fc5d1412f8ebe06e4422412b908a01e42bb80d2825310b42d584850825048612c8686821f085c10f806480eb071403a410b861a009413f8182820f118c18f406580ca041a051c201014503fe35686a881e3098c30640e1871a04ba056c0690159006e085801a81a315f419c403f807e070a063c2170e0501fe03f83e081831ec46da40ad840604a2051c2030e05027609080e906e5024e6d48daf175236c46c98da5058a15d420f408f83921cf203cc1b90ebd01d615f853a80af0e4c1fd80e3018e31e200ac7710866114c1e687a1013a024c047829508c603c403e849907d608640aa807900ae00fc00a86990ebe128c09f8ba51b0e01d459f409d887e023c3d0843308c6086431a8337092a139401f8483013a0dec3af807d094e00141d680e91c9635fa047c017033a1e840518295086607a423180a909320864209843d087e117c04e808f066a001425780ad021e0d6c1bd85b701a216b41a482690dca1bac18780ff0cf2193407080c101d2083c0d081b516a62d3c1ed8b46821f10cc209845f087e005c23187a10146001405685a50bae03a46d683631b61023e0ce809d0866104c229845f04320a5424c8017086201f4047837b066e0fd429c84f50bda076c11e830f02560e9c2d6409d8866104c22f82190f420a54154809d015a07ac40882d3021e088a095c4b51022088a07fc2cd058e088a056c8650431028e0518433020a055401f40a38146118c6c5875f035e3642051c463014636cc231848b01471e8407f80a30256114458e80ad16da0f8c5aa412b814610cc39183d081ff028c00b84511675028e057843d086605443758415082610fc1a4835b066e04ac28b843302a21bac20a80a308c6104c21f834906960d6c19b83350126023c2ff83b8814700ac00b843301fe1dc421f80a281ff10cc08280ff19a632fc333835481ff10cc01581450dd603fc42886ec82a3005c22887a102a20f2c386864d036a21ac0728cd282a31144057815116d206bc5af41518d462ee43e08dde828b005c0a28cbf1c2a35bc3088b66828b1934209843f0796005c3e181451ae9028e5aa8dd7028a358a036c5fb00da028a0a6c41b03e1051e6c080e518cd050e217815e827f04fc6c283c31b1104fe1e383c11b19005600a8d4e827b0b640bb413b86ce224a084c1c5054a065205ec109061602f2099c8170035047e0da839f0b220d7c19487ad0db20924461411d88c6309460b8c11035e306208acbc917a200745e6406180c205c2088c3bd181504366098b030b223092085c237072504260e386c081af043408a887d054e035a083c11f08ea1b2207fcdd70c22385207cc00f0d8a07041774053838e04cc005819900a60a7410f81aa81a7360c0728c68817b014c13640bb804e1372056c1b7036a2d9a050c0bb014202f42bf80d3015a0dc40578463004e165c2ce83bb1776036615187c08143036423180a0817b034c05780ad01ba124c05e8bb881a7034c06c40ad815a2d7c05780d9017618446e040bb802e02ec0a580d908c6039c70940d988c6035665c80ed18f9034e056846301ce2d9205dc685039e02ec4158333062a0b6437d8352812b1fbc04a40cf8ade35f2064c29f190603b46354047808e0012061c1f9076d02f6013859c8167039c58e40af802e02a2052c6651795028e2c18dd68143039c7064099998e160c6584097824a040c22c85d2812b007c0b380d9059202f4255408f89ca100a043c73b089e041a03bc10508ca09cc085882f02ce2272036c5870bf5017e24e80a4805f2d4c2be8b54803b0d74479805d07822f5200cc58700bd005e00b801d18de1e3400b801d18de3244017801900ee01b46404077802e007463787950132006600b801d19222dfc00c8c81002e0074652802f18de054c587800b031901b63cc801709a206fc58740198026005c00e8c6f0032096c3ca402f802e007463785851959007600b802f00ee0254043801d0146321c00c8c97040a) (ReplayFast.packedGroup 6 0x4c0078045009231ec58d86670f9218e45ec8e3317150126007800b003601040228013001a01340248c7919860e7c02c404d98e616143e486390c960452024c00f0016006c0208045077e1fc40de843f08321c942c285bd017101166518ca9028232aa020c01b00160034231800f190a31fc6458c81191a1fc421f87250b0a31aa00dc013001a006c2be80410041010e3438675058100862318c991912008458b4041803616c4009800d08c6000c00b804118fe2c2c6358c8104f20bdc26380e9179210fc0028e33007d010600d80130006118c0078041008631b46488b7d0bc20292021c003001e006c020857d00261eec02181bf16260094584404396f200945c140418afa118c3198ca3192231bc01287ba8037004c0068ccd163a323c6568463193e032c00d402586b616141978e1d09f21afc71286790c4609e405586950ac60d042ad400b802600340018463002e02a40128041193231fc6488463161a000c64f832f1c3a389433c8e7b0cda010c3198b7d014a002c736404388c628240018c9f140a389473d83e11c7a398c1ff82590242062411581bf16fa0e843b683d5076607dc32b84eb092e126c1ec842105aa3272020c025001a010464481b9190101060018017015200940208013001a010c0228049004300846534049824216241f980031c4a39ec00b86390e4a0efc5c6843f0ca21f240028b6f090e0c4a022cb1715ee18e458740438006005c0128041002606fc58b8b0f01d21c94002843f0f922bec00f81670fe90106012801318ee2c246378639007b06fc5bc40218f9218cc5ea8e33170d006e0df8b8c8027003400180170152006c0098021004b15dc2bd8c7c8043000c0da846307c2398c0c4825918de31ac1f88c6c8027000c00b80a908c6003c0098021192a326c1d88c6d04f211a2010c0130006003400b80a9036a1344012802118d50096006801309a2322c0078c85003632343f8843f0e4a3202010c3cf0005004e0068463001e004c65f8c9f191e33441af811918fa00843334013802616140068c6b0b0a15f4006800f06be046463c8c7318f600860f681bc80373334644801b003b161463b401b88c6134464c400d8006005c054801500363334664857707c2398c0068b17036a062412c8c76801b006c6668015199215dc2318e251cf632640078cbd001a02240ff839917aa209c653401b802a000c00b80a900360074006802102f6009457b8b8b036a110c13c8b78804b000c00b80a908c6005400e800d004205ec00d8e2509f219e435f8025007a2c6c0018b1d002e2c240748279160e08c421f803e804b0f847318003036a124c18d81888043000c00e800d0036005c05480150006008403b81b5004a010c09688050d39007600e8003002a1cbc2318007802e001a00ec01b002a000c00b80a9003a008658e802115ed007600180170152118c00d801d002a010426a812c808706d40218577198602dc5c44043971a1f046634041836a084c46e86ab0d4a193474a8e531cc61c9c1f9862b0d6a327a00ec4d5003900f658d8b0d163a082c57d401d802a000c012801d15f500961978e1d07c2398c0da88dd05f1008658c8b1509222c3a00dc1bf0006006c1098015002e02a400e81b51ce2049c00984d918dd007600a8463161a2c7458c8473161d006e00180170152003c00a801103261fbc5ed811117a615dc27e835107c20acc731841903121c8c0da84108027004c2318c9f0b0a31b2009c01918fa160c638400f8006005c05481b7001e004c0d1864d0035004e00180170152003c0db801303121a8c00dc01b0b0a049c00c801508c6323c0188c9e803731f42c1857718e231e4231801518da00c46354013801e000c00b80a9049231dc63e85830aee31c463c8463002a31b4635829118dd003e0018017015206dc1f0880f1ce2398c16d8189030e08941238c7713f2003c05b8c74801f0aec1468003002e02a40db83e10846185c36683a90ad6163c0fe80810aca14bc23e800f0c8e04ec13e400f84f20102005c213078618f42b08651045a138c16e816101de1a5a003c3ad000a038c0748c7918ee31bc04f8c7c8007016c03c800301ca001c1be879900d20094131891f0192004c007800b07ee0e6c1d083e503c2012433386448027001c02d837d00d201e400180e501da009448f80c90f32010c0468ea9179e32c4657885b0f4d001e0698021003a118c00180e501d2016c03c8007190a30d463f8c810c3a014c6478c89019e2c2a003c0d308c6000c07280e900b601e40098007008601a400d83ad09121f245e0402180f2009402d8079027200f41c98044803b01e402d801d03ca00843a7803d0512011602d80790392085c02b82b901260cca01ec0750211008600087ce803b118c00180e501d2016c03c801d004203ec3f5803d075a12243718b75008a310201ec07900b600843f580fb021d007603c805b003a018c00787ce803b006c231800301ca01e400e809d007a01a4099401d809a00746488bcb0786326200ec323003a02fc08a401b8006039403c801b0ccd01364798c9107aa2df201ecca3192a2e0c589804d1979000e02d8079046e017401e8217004a042c02b806108c6055409b8003043e08740f380f900e602c413382fb0252169c0d381250c320a040b5807c800701e402d810b042e0a0c039820304ce))) (q (q (ReplayFast.packedGroup 6 0x5c01680e3000a001c01d804d1bc20efc00e8d9f039a032c00c401d80ce000c01d802d002e39f43f78077007e1b9c00dc43f0e49001e00d858908c6001c001401b803a01640168633009a007402c805d0042006c212803d1611006e026801d00b2017419180210b1200b425e804300350166010804d0b1200ec001802d0aee1b9c63e8273084a097424a803903e203840df8130803b01640348021009a162401d8003005a00741d5857718fa126412e807716aa04b40da806b008d007602c80690042013401d802d00ba1f2400e849900ee2bfa02cc069004201342c48003007600b400b80590dce0cbc713849900ba016c3f7803f087e1c7c5a7405d87c2398c00181b5123a000202dc5890dce0f8473183e91ca60cbc7138b0912fa2d544c08b5315fe2474742876b06d2209c0db84d7092e11041ef836a80b316240438021009a00761f08e630006368c635801d036a2d0c0df8ba70c16366a01dc00101ca000c026802d08c600ec6d98da9036e31b400e8daf002a364c02c81bf175218cc1d084eb0361016601d8463000601346d98da9036e31b400e8daf002a364c0168b45058a1e0c35286f707c206c4082827300ee106424a8bff07a61b6402f8396807701642318db1000601346d981b1005a00ec00a8d931b5a18cc27b8ba90c9a018c0df8b45036a1ecc1078dab01a221dc25e403b80b2118c6d881b11b56118c6d784f90d76000c6d9860f0076106420a84950c0e36b201dcdaf1b66005c01d40598006005c2318db31b5605040828daf083200ee01d82b280372ed400d8b788063000c026802d0062047c5de81bf16cd014e10988dd0c9a1ad2026c0af0005010e0df8b4c805b015c01640318006082401886a30c9a39bc1248134805b000c0298dc11b7200b46ca801518de36f412e801d056606dc0da841900b236da016c0531b72016c1a786a3065e36ec001804d041213446db8b47005a30047198bab18de182c0fc87d3074a010c6de405b9b7636e40018053009a029c21580151b2a016c0a08db680b706dc1ae84d310121b84184873680b31c8c5a3405781ca002a029c003002e355400b8752809b118c3c98da4809317fc001404787821bac37f861b0eca0e5a00cc01916a101165d781bf1695010610983110eca0b0a012c4630106371a011cde1005a0442010c0e5000100762bb807e80372e9c5dc8605176100667198bb4802737246e28dcd0c0a365a007c1f901ee03d40c585db0c25003607380018002002c2e340018016003c0018017015200040068caf196632e465b857d003a324c1df832f1c4e0d1c0128c70801b00040078003002e02a417a800d0026006424f8e251cf6077400d80dd18d631cc5e383710135006e001800f0002003400b80a90026006404882f5065e387464e801b036a21ac636401b98fe32541b68b0c8033004c0018cbf19a6323c0508239193d004e17a832f1c4e004c669888b193e037463e401385ea127c0098cc518f60f7406e8c9c8027389473d849f0eda07741f08e3d0676004c00c8b7d17061c2c57b401980c60b9c7198b0d162a0e7c11a85188027000c1978e1d036a39c4435820f01a2018c5bc400d8006005c054800d1932037463b400d8002332c0018017199a002c19f874317aa019c13d8c891cfa03ac04a800480030004005845480030004006809100020efc001800d0016003c00b80a9195e004c65a80191906006c588802306b606440f781b30ac600842af869d0d42398c5e7838b1ca60f84719855b170218043b640238016000c00b80a900020efc0078caf001a004c65a801919060d1c713837701320cba010c003002e02a4005818904a210e41c181e2803706d42ab85470dc21064731814e8033002c001801701520034000800f195e004c65a83bf033a0bfc122835b068e389c197801918e1004e00180170b12027c2bb8c3b07c20cbc0348e630026320c0168bcf1cfa2c440da87fd0311004e2bb832f1c4e0efc2ab8639162206fc5c040018006002c00b80a90042000c00b80a9002600342bb8e251cf60f8473185890016003c24f81dd003600045e5802306da2c340da803b0311008e24f8c7f029a01043328b7c8003000c00b80a9001a15dc1f08e3d00161c2c000804116162bec39680230721010624f857709f21c141f08e630b1216c40da818904b227e44fe87ff18d6195c44a840d045a0e740a44001801a002c1b886ef0002050a00dc0030aee389473d849f03ba005c00d40138026002c001801701520086649801d801231c2009c003001a003c00b8583093e389473d81dd0026006e64a8bd101d6011a009c00d093e000c2c18e251cf607741978e1d0d4e398c00b80a900260db400d8c9b17962c3403381b50e4e0ec40d081f504ea083c17581f280370dc40a586ef00460442009c00d093e000c2c18e251cf607743538e63002e02a40098c7f1792322c38580231616178c0834013801a1a9c39c8e3d0026326c29b8c968027003424f80030b06389473d81dd002e119c07580470221003606a800b801e118c006800b0036004c65f8ccd193e323c6688cad19a61fc41df8cc7087e0d2c71383768027004c0068041003a0082020c01b0016004c231800f0006005c0548041008a325464d8c9d192206f464b8419073e38b402586db03f239ec5be850901490116020801b0016) (ReplayFast.packedGroup 5 0x1bac25c865b1cc6193401b8055030e068c23d828f0b1a0aec124800a803b000c00f801b00520d7c011832909720cbc34e80550b1a06d408d80370b82196c35586e10f66068c1a482db051a16fc124847109b60072014c00506be000c00d801f00460ca425c83d7036a389c24e8e1d06920e1401b80350f66068c21f847109b6045c0bc822704ea00b40cf802910d60e846da402d800a164c4ef4023836a0d7c36c86df1e06389c24e8e1d0d460fa41a48037034601540c3858d08e2136c07e828f0b7e092415d844b0be6098200fc01b06be000c0268501007206d444a852107121b6426d849d1c3a00dc3d981a308ee0a3c16d85bf04920076225827d0d8e1c5200dc35f0036225400d835f08123caa00dc40506be10043884019800a078200ac005002a019c5a48da71b6a38cc73e8bad1b2e040431c8dc6802b019c00a8019168e39f46ca4019802a210c033801900362d5473e8da28037019c19d8d9d1cfa0f2200cc01500ce117473e86d0802b210c00a8e33096e1174719827b01650056421857f0a3e0054222872500a22eca00acdb30ba22ea2005c261084e19543614007836a0f9a002c021005a013400c803b00161f241e0801b000a001c0018273092a0e5c37c801d002a1c1c01182130a621bf200ec04d0036041420c8019005a00ec00583c104e612541cb86f71c7a38b400380031b3e36740a082130a623662005c01900360014003803b000601340168111002a002c6048bfd02820a44602400b800e044400a803b005a007460a800b018900760038111002a00ec0168585003a304c086800b837e002a00ec585007606e40164019800a007400c8c070b0a309a00ec0210036001c01d8003009a00b46ed8dd9028213640db8dce8037001401d8003005a015c00d8c071bb2377c0208ddc8037006c02b8005007600b419784f907d21f24713838b0d76394c6078c09181a1c7c3b282768037015c0028003007600b432986e70c86011c00a82130c9a03fc0d280df09d2377200cc0070076044400c811d09a206fc5804019800e00b40888b730c660472005c02d020a1064139849503e2001c01d84bd0b0a2efc0a08030800b0084005802d0032005400d8d9d1bb20e7c0028bb30c6613ac32140058032005400d8d9d0006005c0718005007606fc1808365169d006e00c801500760134016801d1b36006c06181b91b32050407f401b803e000c00b802d01c600140b38015007619745d3802b06021fd407f801a803b007c0018017005a038c002816700760efc00c804d052207340658045028200740df87f5005e006a00ec003002e2ee401f8bb7087e15f439240198006)) (q (ReplayFast.packedGroup 4 0x394588872f1875001e0028003009a005c027800d001202d40198b5b0182001a004c0050006005c027800d009a00246da8b49036a002c0a58dc31b8a00942b380bb1759002e002804d001a013c5a4806f00ba3722004c005001200340108d03031e0014005800f003236d40028b491806040410880050006005c6ab81b50a26371a007c0050006005c6ab8b490202009c26e800e8017001400180171aae04044168b490016094c008800f975a124c6e2400b800a20b404a4009800a0324000c00500120084000800d1691000600280010c4e013c026800b037e00040738005077200046da8c03175a0f5410d800f0535002e00280010006013c00c804d064638cc00a80e71b6a2eb46e28013052218e40fc804b00d900260068005000601340da800b003200ac1918009006636d41d883e704b209e413a8dff1c02119c0b14009800a002c026801b0032009c00181b50056005c004801d07620d3c1f382750c9a09446e28025097a237420c8c03083a16ac081850c803b00140058019009a0024001802b064604040378dc508ce0e7c1a2806c803700140058019004e013400d80091b9a20ec00e81010702371200ec0050d36371200dc005000601340da824b1b69002e0028003002e0c7400f801b06be000c0da801d039a155c20785d90dc2) (ReplayFast.packedGroup 2 0x141928005000203240028009001a001c0018b48800f00140c74003800a00340048dc5000601340058db5000e00646e383bf1b9a06d406c8bad0fde014c601400b800a0024006800700320fa47298db51b8a371c0be8bad002220cc3f78c02801303b402680050092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27976 : (runProg 6 (evenMask 217) (s27976,get4 s27976 0) p27976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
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
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h74 h75 h85 h89 h117 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s27976 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5188,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1122 85),(R Z6194 u74 74),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u9 Z2087 9),(R (R Z7120 u89 89) u101 101),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3117,(R Z7801 u101 101),Z3117,Z3117⟩⟩,⟨⟨Z283,Z5524,Z283,Z283⟩,⟨Z1395,(R (R Z6516 u89 89) u118 118),Z1395,Z1395⟩,⟨(R u112 Z2269 112),(R (R Z7249 u74 74) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3434⟩,⟨⟨(R u75 Z544 75),Z5788,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1642 32),(R Z6743 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2465 48),(R (R Z7436 u89 89) u101 101),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3672⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5987 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1863,(R Z6910 u74 74),Z1863,Z1863⟩,⟨(R u49 Z2908 49),(R Z7585 u89 89),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5303,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1188 85),(R (R Z6230 u74 74) u125 125),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2150,(R Z7157 u125 125),Z2150,Z2150⟩,Z3211⟩,⟨⟨Z308,Z5624,Z308,Z308⟩,⟨(R u96 Z1445 96),Z6564,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,(R (R Z7265 u74 74) u101 101),Z2313,Z2313⟩,Z3495⟩,⟨⟨(R u75 Z599 75),Z5825,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1658 96),Z6780,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2487 112),Z7454,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3762⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6036 u74 74),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1931,Z6953,Z1931,Z1931⟩,⟨Z2988,(R Z7695 u89 89),Z2988,Z2988⟩,Z4863⟩⟩,⟨⟨⟨Z179,Z5381,Z179,Z179⟩,⟨(R u96 Z1242 96),Z6340,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2197,(R (R Z7198 u74 74) u119 119),Z2197,Z2197⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z349,Z5704,Z349,Z349⟩,⟨(R u32 Z1533 32),(R (R Z6614 u101 101) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z7283 u74 74) u118 118) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3566⟩,⟨⟨Z671,Z5856,Z671,Z671⟩,⟨Z1770,Z6811,Z1770,Z1770⟩,⟨(R Z2680 u114 114),(R Z7481 u118 118),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3818⟩,⟨⟨Z1015,(R Z6088 u119 119),Z1015,Z1015⟩,⟨Z1990,(R Z7038 u74 74),Z1990,Z1990⟩,⟨Z3018,(R (R (R Z7711 u89 89) u101 101) u125 125),Z3018,Z3018⟩,Z4948⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5476,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1330,(R Z6420 u101 101),Z1330,Z1330⟩,⟨Z2229,(R (R Z7219 u74 74) u101 101),Z2229,Z2229⟩,Z3359⟩,⟨⟨Z405,Z5743,Z405,Z405⟩,⟨(R u32 Z1581 32),(R Z6672 u125 125),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),(R Z7406 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3642⟩,⟨⟨(R Z747 u11 11),Z5914,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1828,Z6863,Z1828,Z1828⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7520 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3854⟩,⟨⟨Z1041,Z6144,Z1041,Z1041⟩,⟨(R u48 Z2044 48),(R Z7071 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3077,(R (R Z7727 u89 89) u119 119),Z3077,Z3077⟩,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5225,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,(R Z6199 u74 74),Z1133,Z1133⟩,⟨(R u9 Z2099 9),(R (R Z7124 u89 89) u119 119),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z3127 u53 53),(R (R Z7817 u101 101) u125 125),(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨Z288,Z5557,Z288,Z288⟩,⟨(R u75 Z1406 75),(R (R Z6532 u89 89) u125 125),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2279 112),(R (R Z7253 u74 74) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3451⟩,⟨⟨(R u75 Z557 75),Z5805,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1646 96),(R (R Z6753 u74 74) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2474 112),(R (R Z7440 u89 89) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3710⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5996,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1867,(R Z6914 u74 74),Z1867,Z1867⟩,⟨Z2946,(R Z7601 u119 119),Z2946,Z2946⟩,Z4741⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5312,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1210 32),(R Z6306 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2162,(R (R Z7169 u119 119) u125 125),Z2162,Z2162⟩,Z3226⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5658,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z6576,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2334,(R (R Z7269 u74 74) u101 101),Z2334,Z2334⟩,Z3501⟩,⟨⟨(R u9 Z619 9),Z5830,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6786,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2646,Z7458,Z2646,Z2646⟩,Z3767⟩,⟨⟨Z968,Z6048,Z968,Z968⟩,⟨Z1950,(R Z6983 u89 89),Z1950,Z1950⟩,⟨(R Z2995 u121 121),(R Z7699 u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z4872⟩⟩,⟨⟨⟨Z183,Z5391,Z183,Z183⟩,⟨Z1258,Z6364,Z1258,Z1258⟩,⟨(R Z2211 u11 11),(R Z7202 u74 74),(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3322⟩,⟨⟨Z356,Z5723,Z356,Z356⟩,⟨(R u96 Z1548 96),(R Z6624 u101 101),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),(R (R Z7287 u74 74) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3613⟩,⟨⟨Z694,Z5864,Z694,Z694⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6832 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2754,(R Z7487 u125 125),Z2754,Z2754⟩,Z3824⟩,⟨⟨Z1019,(R Z6100 u125 125),Z1019,Z1019⟩,⟨Z2010,(R Z7043 u74 74),Z2010,Z2010⟩,⟨(R Z3025 u51 51),(R Z7715 u89 89),(R Z3025 u51 51),(R Z3025 u51 51)⟩,Z4981⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z5487,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6436 u119 119),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u75 Z2233 75),(R (R Z7226 u74 74) u125 125),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3380⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5748,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1601 96),(R (R Z6688 u118 118) u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),(R Z7412 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3649⟩,⟨⟨(R u75 Z762 75),(R Z5934 u118 118),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1843,(R (R Z6880 u119 119) u125 125),Z1843,Z1843⟩,⟨Z2864,Z7532,Z2864,Z2864⟩,Z3861⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),Z6164,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R u48 Z2050 48),Z7076,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3086,(R (R Z7731 u89 89) u125 125),Z3086,Z3086⟩,Z5084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5272,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1158,(R Z6206 u74 74),Z1158,Z1158⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7132 u118 118),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3166,(R Z7831 u125 125),Z3166,Z3166⟩⟩,⟨⟨Z292,Z5563,Z292,Z292⟩,⟨(R u32 Z1420 32),Z6541,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2286 112),(R (R Z7257 u74 74) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3456⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5811,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1650 96),(R Z6757 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2478 112),Z7444,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3719⟩,⟨⟨Z923,(R Z6012 u118 118),Z923,Z923⟩,⟨(R (R Z1892 u33 33) u53 53),Z6933,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2959,(R (R Z7629 u119 119) u125 125),Z2959,Z2959⟩,Z4774⟩⟩,⟨⟨⟨Z160,Z5353,Z160,Z160⟩,⟨(R u32 Z1218 32),Z6312,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2168,(R Z7189 u74 74),Z2168,Z2168⟩,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z333,Z5681,Z333,Z333⟩,⟨Z1466,(R Z6586 u119 119),Z1466,Z1466⟩,⟨(R (R Z2346 u101 101) u125 125),(R (R Z7273 u74 74) u118 118),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,Z3514⟩,⟨⟨Z647,Z5834,Z647,Z647⟩,⟨Z1751,Z6791,Z1751,Z1751⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7469 u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3774⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z6062,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R Z1972 u101 101),(R (R Z6987 u89 89) u118 118),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2999,(R Z7703 u89 89),Z2999,Z2999⟩,Z4897⟩⟩,⟨⟨⟨Z187,Z5413,Z187,Z187⟩,⟨Z1307,(R Z6388 u119 119),Z1307,Z1307⟩,⟨Z2218,(R (R Z7207 u74 74) u101 101),Z2218,Z2218⟩,Z3333⟩,⟨⟨Z377,Z5728,Z377,Z377⟩,⟨(R u96 Z1558 96),(R Z6640 u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),(R (R Z7291 u74 74) u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3618⟩,⟨⟨(R Z720 u74 74),Z5868,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1800,(R Z6836 u89 89),Z1800,Z1800⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7512 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3829⟩,⟨⟨Z1027,Z6114,Z1027,Z1027⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z7047 u74 74),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7719 u89 89) u119 119),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z5013⟩⟩,⟨⟨⟨Z263,Z5501,Z263,Z263⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6494 u89 89),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2243 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3390⟩,⟨⟨(R u9 Z460 9),Z5760,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1606 96),Z6704,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2434 112),Z7417,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3656⟩,⟨⟨Z774,Z5956,Z774,Z774⟩,⟨Z1847,(R Z6890 u89 89),Z1847,Z1847⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7560 u118 118) u125 125),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3866⟩,⟨⟨(R u117 (R u85 Z1088 85) 117),(R Z6178 u74 74),(R u117 (R u85 Z1088 85) 117),(R u117 (R u85 Z1088 85) 117)⟩,⟨(R u112 Z2065 112),Z7080,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3103,(R Z7750 u119 119),Z3103,Z3103⟩,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5277,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u85 Z1177 85),(R (R Z6216 u74 74) u118 118),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2136,(R (R Z7147 u101 101) u118 118),Z2136,Z2136⟩,⟨Z3203,(R Z7852 u125 125),Z3203,Z3203⟩⟩,⟨⟨Z296,Z5585,Z296,Z296⟩,⟨(R u32 Z1431 32),Z6548,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2306,(R (R Z7261 u74 74) u119 119),Z2306,Z2306⟩,Z3467⟩,⟨⟨Z585,Z5815,Z585,Z585⟩,⟨(R u96 Z1654 96),(R Z6761 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2482 112),(R Z7449 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3758⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6028 u125 125),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1924,Z6940,Z1924,Z1924⟩,⟨(R Z2968 u50 50),(R Z7691 u89 89),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z4828⟩⟩,⟨⟨⟨Z173,Z5370,Z173,Z173⟩,⟨(R u96 Z1235 96),(R Z6329 u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2184 u74 74),(R (R Z7194 u74 74) u101 101),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z342,Z5692,Z342,Z342⟩,⟨(R (R Z1515 u89 89) u125 125),(R Z6600 u125 125),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u48 Z2359 48),(R (R Z7277 u74 74) u125 125),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3531⟩,⟨⟨Z660,Z5850,Z660,Z660⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6801 u118 118),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7473 u125 125),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3810⟩,⟨⟨Z999,Z6074,Z999,Z999⟩,⟨(R Z1976 u118 118),(R (R Z6991 u89 89) u125 125),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3009,(R (R (R Z7707 u89 89) u101 101) u118 118),Z3009,Z3009⟩,Z4903⟩⟩,⟨⟨⟨Z191,Z5417,Z191,Z191⟩,⟨Z1316,(R Z6400 u125 125),Z1316,Z1316⟩,⟨(R u75 Z2225 75),(R Z7213 u74 74),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3341⟩,⟨⟨Z386,Z5738,Z386,Z386⟩,⟨(R u32 Z1574 32),(R Z6656 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2404 48),Z7401,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3633⟩,⟨⟨Z738,Z5872,Z738,Z738⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6843 u118 118),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2807,(R Z7516 u89 89),Z2807,Z2807⟩,Z3842⟩,⟨⟨Z1031,Z6134,Z1031,Z1031⟩,⟨(R u48 Z2035 48),(R Z7051 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3054,(R (R (R Z7723 u89 89) u118 118) u119 119),Z3054,Z3054⟩,Z5020⟩⟩,⟨⟨⟨Z276,Z5506,Z276,Z276⟩,⟨Z1375,(R (R Z6502 u89 89) u101 101),Z1375,Z1375⟩,⟨(R u48 Z2254 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3397⟩,⟨⟨Z471,Z5780,Z471,Z471⟩,⟨(R u32 Z1628 32),(R Z6726 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2456 48),Z7421,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3663⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5970,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1854,(R (R Z6906 u74 74) u89 89),Z1854,Z1854⟩,⟨(R u49 Z2901 49),(R Z7579 u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3871⟩,⟨⟨Z1114,(R (R Z6189 u74 74) u89 89),Z1114,Z1114⟩,⟨(R u112 Z2073 112),(R Z7096 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3109,(R Z7767 u125 125),Z3109,Z3109⟩,Z5177⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5189,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u85 Z1126 85),(R Z6196 u74 74),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u9 Z2090 9),(R Z7121 u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3118,(R (R Z7802 u101 101) u125 125),Z3118,Z3118⟩⟩,⟨⟨Z284,Z5531,Z284,Z284⟩,⟨(R u75 Z1403 75),(R (R Z6520 u89 89) u119 119),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2273 112),(R Z7250 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3436⟩,⟨⟨(R u75 Z545 75),Z5791,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1643 96),(R Z6744 u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),(R Z7437 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3677⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5990,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1864,(R Z6911 u74 74),Z1864,Z1864⟩,⟨(R u49 Z2910 49),(R (R Z7587 u89 89) u125 125),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5307,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u119 119),(R (R Z6232 u74 74) u125 125),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2153,(R Z7162 u125 125),Z2153,Z2153⟩,Z3222⟩,⟨⟨Z309,Z5643,Z309,Z309⟩,⟨(R u96 Z1446 96),(R Z6568 u125 125),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,(R (R Z7266 u74 74) u101 101),Z2314,Z2314⟩,Z3496⟩,⟨⟨(R u75 Z600 75),Z5826,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1712,(R Z6782 u89 89),Z1712,Z1712⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7455,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3763⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6042,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1934,(R Z6960 u89 89),Z1934,Z1934⟩,⟨Z2991,(R (R Z7696 u89 89) u125 125),Z2991,Z2991⟩,Z4865⟩⟩,⟨⟨⟨Z180,Z5386,Z180,Z180⟩,⟨(R u96 Z1244 96),Z6344,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2201,(R Z7199 u74 74),Z2201,Z2201⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z352,Z5706,Z352,Z352⟩,⟨(R u32 Z1534 32),(R (R Z6616 u101 101) u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2364 48),(R (R Z7284 u74 74) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3569⟩,⟨⟨Z676,Z5859,Z676,Z676⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6829 u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2748,(R (R Z7482 u118 118) u125 125),Z2748,Z2748⟩,Z3820⟩,⟨⟨Z1016,Z6092,Z1016,Z1016⟩,⟨Z1993,(R Z7039 u74 74),Z1993,Z1993⟩,⟨(R Z3020 u51 51),(R Z7712 u89 89),(R Z3020 u51 51),(R Z3020 u51 51)⟩,Z4957⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5477,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1333,Z6424,Z1333,Z1333⟩,⟨(R u75 Z2230 75),(R Z7220 u74 74),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3372⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5744,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1582 32),(R (R Z6676 u118 118) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),(R Z7407 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3644⟩,⟨⟨Z748,(R Z5922 u101 101),Z748,Z748⟩,⟨Z1832,(R Z6865 u119 119),Z1832,Z1832⟩,⟨Z2840,(R (R Z7521 u89 89) u125 125),Z2840,Z2840⟩,Z3855⟩,⟨⟨(R u85 Z1070 85),Z6148,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2045 48),Z7072,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3078,(R (R Z7728 u89 89) u119 119),Z3078,Z3078⟩,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5237,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,(R Z6200 u74 74),Z1138,Z1138⟩,⟨(R u9 Z2102 9),(R Z7125 u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z3131 u53 53),(R Z7822 u125 125),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨Z289,Z5558,Z289,Z289⟩,⟨(R Z1408 u89 89),Z6534,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2280 112),(R Z7254 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3452⟩,⟨⟨(R u75 Z558 75),Z5807,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1647 96),(R Z6754 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2475 112),(R Z7441 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3713⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6000 u101 101),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1868,(R Z6915 u74 74),Z1868,Z1868⟩,⟨Z2947,(R Z7604 u125 125),Z2947,Z2947⟩,Z4743⟩⟩,⟨⟨⟨Z141,Z5318,Z141,Z141⟩,⟨(R u32 Z1212 32),(R Z6307 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2164,(R Z7171 u125 125),Z2164,Z2164⟩,Z3234⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5661,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),Z6578,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2342 u101 101) u125 125),(R (R Z7270 u74 74) u101 101),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z3505⟩,⟨⟨Z621,Z5831,Z621,Z621⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6787,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2647,Z7459,Z2647,Z2647⟩,Z3769⟩,⟨⟨(R Z983 u81 81),Z6050,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1963,(R (R Z6984 u89 89) u101 101),Z1963,Z1963⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7700 u89 89) u118 118),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4873⟩⟩,⟨⟨⟨Z184,Z5396,Z184,Z184⟩,⟨(R u9 Z1264 9),(R Z6372 u101 101),(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R Z2212 u11 11),(R (R Z7204 u74 74) u89 89),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3326⟩,⟨⟨Z357,Z5724,Z357,Z357⟩,⟨(R u96 Z1549 96),(R (R Z6628 u101 101) u125 125),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),(R (R Z7288 u74 74) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3615⟩,⟨⟨Z695,Z5865,Z695,Z695⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6833 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7488 u125 125),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3825⟩,⟨⟨Z1022,(R Z6102 u74 74),Z1022,Z1022⟩,⟨(R (R Z2024 u101 101) u119 119),(R Z7044 u74 74),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3035,(R Z7716 u89 89),Z3035,Z3035⟩,Z4983⟩⟩,⟨⟨⟨Z247,Z5493,Z247,Z247⟩,⟨(R Z1355 u89 89),Z6440,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u75 Z2234 75),(R (R Z7238 u74 74) u89 89),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3384⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5749,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1602 96),(R Z6692 u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),Z7413,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3651⟩,⟨⟨(R u75 Z763 75),Z5942,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1844,(R Z6882 u125 125),Z1844,Z1844⟩,⟨Z2865,Z7536,Z2865,Z2865⟩,Z3862⟩,⟨⟨(R u117 (R u85 Z1078 85) 117),(R Z6168 u125 125),(R u117 (R u85 Z1078 85) 117),(R u117 (R u85 Z1078 85) 117)⟩,⟨(R u112 Z2058 112),(R Z7077 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3092,(R (R Z7732 u89 89) u125 125),Z3092,Z3092⟩,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5273,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,(R Z6208 u74 74),Z1167,Z1167⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7133 u119 119),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3167,(R Z7832 u125 125),Z3167,Z3167⟩⟩,⟨⟨Z293,Z5565,Z293,Z293⟩,⟨(R u32 Z1424 32),Z6543,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2287 112),(R Z7258 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3460⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5812,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1651 96),(R Z6758 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2479 112),Z7446,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3722⟩,⟨⟨Z926,(R Z6016 u119 119),Z926,Z926⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6935 u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2962,(R Z7688 u89 89),Z2962,Z2962⟩,Z4795⟩⟩,⟨⟨⟨Z161,Z5362,Z161,Z161⟩,⟨(R u32 Z1219 32),(R Z6320 u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2170,(R (R Z7191 u74 74) u89 89),Z2170,Z2170⟩,Z3264⟩,⟨⟨Z334,Z5683,Z334,Z334⟩,⟨Z1485,(R Z6588 u119 119),Z1485,Z1485⟩,⟨(R u48 Z2350 48),(R (R Z7274 u74 74) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3515⟩,⟨⟨Z654,Z5836,Z654,Z654⟩,⟨Z1753,(R Z6792 u125 125),Z1753,Z1753⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7470 u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3793⟩,⟨⟨Z989,Z6064,Z989,Z989⟩,⟨(R (R Z1973 u101 101) u118 118),(R (R Z6988 u89 89) u119 119),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨Z3000,(R (R Z7704 u89 89) u125 125),Z3000,Z3000⟩,Z4899⟩⟩,⟨⟨⟨Z188,Z5414,Z188,Z188⟩,⟨Z1309,Z6392,Z1309,Z1309⟩,⟨(R u75 Z2219 75),(R Z7208 u74 74),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3335⟩,⟨⟨Z378,Z5730,Z378,Z378⟩,⟨(R u96 Z1560 96),Z6644,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),(R (R Z7292 u74 74) u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3619⟩,⟨⟨Z721,Z5869,Z721,Z721⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6837 u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2795,(R Z7513 u89 89),Z2795,Z2795⟩,Z3830⟩,⟨⟨Z1028,Z6120,Z1028,Z1028⟩,⟨(R Z2028 u119 119),(R (R Z7048 u74 74) u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7720 u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z5014⟩⟩,⟨⟨⟨Z267,Z5503,Z267,Z267⟩,⟨(R Z1359 u74 74),(R Z6496 u89 89),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2247 48),(R (R Z7242 u74 74) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3393⟩,⟨⟨(R u9 Z465 9),Z5767,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1607 96),(R Z6708 u125 125),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),(R Z7418 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3658⟩,⟨⟨Z777,Z5960,Z777,Z777⟩,⟨Z1848,(R Z6896 u118 118),Z1848,Z1848⟩,⟨(R Z2892 u118 118),(R Z7565 u125 125),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3868⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),(R Z6180 u74 74),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u112 Z2067 112),(R Z7081 u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3104,Z7752,Z3104,Z3104⟩,Z5157⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5283,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1180,(R (R Z6220 u74 74) u119 119),Z1180,Z1180⟩,⟨Z2144,(R Z7153 u118 118),Z2144,Z2144⟩,(R (R Z3206 u118 118) u125 125)⟩,⟨⟨Z298,Z5586,Z298,Z298⟩,⟨(R u32 Z1432 32),(R Z6552 u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2309,(R Z7262 u74 74),Z2309,Z2309⟩,Z3488⟩,⟨⟨(R Z588 u11 11),Z5816,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1655 96),(R Z6762 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2483 112),Z7450,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3759⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6030,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1925,(R Z6941 u118 118),Z1925,Z1925⟩,⟨(R Z2970 u50 50),(R (R Z7692 u89 89) u118 118),(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z4839⟩⟩,⟨⟨⟨Z174,Z5374,Z174,Z174⟩,⟨(R u96 Z1236 96),(R Z6331 u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2185 u74 74),(R Z7195 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z346,Z5697,Z346,Z346⟩,⟨(R u32 Z1530 32),(R Z6604 u101 101),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2360 48),(R (R Z7278 u74 74) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3533⟩,⟨⟨(R Z665 u73 73),Z5852,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6805 u125 125),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7474 u118 118),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3811⟩,⟨⟨Z1005,Z6076,Z1005,Z1005⟩,⟨Z1977,(R Z7021 u125 125),Z1977,Z1977⟩,⟨Z3011,(R (R (R Z7708 u89 89) u101 101) u119 119),Z3011,Z3011⟩,Z4911⟩⟩,⟨⟨⟨Z192,Z5453,Z192,Z192⟩,⟨Z1317,(R Z6406 u89 89),Z1317,Z1317⟩,⟨Z2226,(R (R Z7214 u74 74) u125 125),Z2226,Z2226⟩,Z3351⟩,⟨⟨Z400,Z5739,Z400,Z400⟩,⟨(R u32 Z1577 32),(R Z6660 u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2406 48),Z7402,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3635⟩,⟨⟨Z739,Z5874,Z739,Z739⟩,⟨Z1818,(R Z6856 u101 101),Z1818,Z1818⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7517 u89 89) u118 118),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3847⟩,⟨⟨Z1036,Z6136,Z1036,Z1036⟩,⟨(R u48 Z2038 48),(R (R Z7052 u74 74) u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3073,(R (R Z7724 u89 89) u118 118),Z3073,Z3073⟩,Z5026⟩⟩,⟨⟨⟨Z277,Z5507,Z277,Z277⟩,⟨Z1378,(R (R Z6504 u89 89) u101 101),Z1378,Z1378⟩,⟨(R u48 Z2255 48),(R (R Z7246 u74 74) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3399⟩,⟨⟨Z472,Z5784,Z472,Z472⟩,⟨(R u32 Z1629 32),(R Z6731 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),(R Z7422 u125 125),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3665⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5974,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1856,(R Z6907 u74 74),Z1856,Z1856⟩,⟨(R u49 Z2902 49),(R (R Z7580 u89 89) u101 101),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3874⟩,⟨⟨(R Z1116 u21 21),(R (R Z6190 u74 74) u89 89),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2074 112),Z7100,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3111,(R Z7768 u125 125),Z3111,Z3111⟩,Z5179⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5192,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u85 Z1127 85),(R Z6197 u74 74),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u9 Z2093 9),(R Z7122 u89 89),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3121,(R Z7815 u101 101),Z3121,Z3121⟩⟩,⟨⟨Z285,Z5551,Z285,Z285⟩,⟨Z1404,(R Z6524 u89 89),Z1404,Z1404⟩,⟨(R u112 Z2274 112),(R Z7251 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3437⟩,⟨⟨(R u75 Z547 75),Z5794,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1644 96),(R Z6747 u125 125),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2472 112),(R Z7438 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3703⟩,⟨⟨Z883,Z5992,Z883,Z883⟩,⟨Z1865,(R (R Z6912 u74 74) u118 118),Z1865,Z1865⟩,⟨(R u49 Z2911 49),(R Z7597 u101 101),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5308,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u32 Z1203 32),Z6294,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2156,(R (R Z7163 u118 118) u119 119),Z2156,Z2156⟩,Z3223⟩,⟨⟨Z310,Z5649,Z310,Z310⟩,⟨(R u96 Z1450 96),(R Z6570 u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2315,(R (R (R Z7267 u74 74) u101 101) u118 118),Z2315,Z2315⟩,Z3498⟩,⟨⟨(R Z617 u74 74),Z5827,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1723,Z6783,Z1723,Z1723⟩,⟨Z2628,(R Z7456 u118 118),Z2628,Z2628⟩,Z3764⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6044,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1943,Z6962,Z1943,Z1943⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7697 u89 89) u101 101),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4866⟩⟩,⟨⟨⟨Z181,Z5388,Z181,Z181⟩,⟨(R u96 Z1245 96),(R Z6348 u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2203,(R Z7200 u74 74),Z2203,Z2203⟩,Z3318⟩,⟨⟨Z353,Z5707,Z353,Z353⟩,⟨(R u32 Z1535 32),(R Z6618 u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2375 112),(R (R Z7285 u74 74) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3575⟩,⟨⟨Z692,Z5862,Z692,Z692⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6830 u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2749,(R Z7484 u119 119),Z2749,Z2749⟩,Z3821⟩,⟨⟨Z1017,Z6094,Z1017,Z1017⟩,⟨Z1995,(R Z7040 u74 74),Z1995,Z1995⟩,⟨(R Z3021 u51 51),(R (R Z7713 u89 89) u118 118),(R Z3021 u51 51),(R Z3021 u51 51)⟩,Z4969⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5478,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1348,Z6428,Z1348,Z1348⟩,⟨(R u75 Z2231 75),(R (R Z7223 u74 74) u119 119),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3375⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5746,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1599 96),(R Z6680 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),Z7408,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3645⟩,⟨⟨(R Z749 u11 11),Z5926,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1834,(R Z6868 u125 125),Z1834,Z1834⟩,⟨Z2841,(R Z7530 u125 125),Z2841,Z2841⟩,Z3859⟩,⟨⟨(R u85 Z1071 85),(R Z6152 u118 118),(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R u48 Z2047 48),Z7073,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3080,(R (R (R Z7729 u89 89) u119 119) u125 125),Z3080,Z3080⟩,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5257,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1147 u118 118),(R (R Z6202 u74 74) u101 101),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2104 u33 33),(R Z7126 u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3158,(R (R Z7826 u118 118) u125 125),Z3158,Z3158⟩⟩,⟨⟨Z290,Z5560,Z290,Z290⟩,⟨(R u32 Z1414 32),Z6536,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2281 112),(R Z7255 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3454⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5808,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1648 96),(R Z6755 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2476 112),(R Z7442 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3715⟩,⟨⟨Z920,Z6006,Z920,Z920⟩,⟨Z1869,(R (R Z6916 u74 74) u125 125),Z1869,Z1869⟩,⟨Z2956,(R (R Z7608 u101 101) u119 119),Z2956,Z2956⟩,Z4758⟩⟩,⟨⟨⟨Z158,Z5323,Z158,Z158⟩,⟨(R u32 Z1215 32),(R Z6308 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2165,(R Z7172 u125 125),Z2165,Z2165⟩,(R (R Z3258 u119 119) u125 125)⟩,⟨⟨Z329,Z5671,Z329,Z329⟩,⟨(R u96 Z1457 96),Z6580,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2343 u101 101),(R (R (R Z7271 u74 74) u101 101) u125 125),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3506⟩,⟨⟨Z622,Z5832,Z622,Z622⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6788 u118 118),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2648,(R Z7460 u125 125),Z2648,Z2648⟩,Z3771⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z6058 u89 89),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1968,(R Z6985 u89 89),Z1968,Z1968⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7701 u89 89) u119 119),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4875⟩⟩,⟨⟨⟨Z185,Z5408,Z185,Z185⟩,⟨(R u9 Z1270 9),Z6380,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R Z2214 u11 11),(R Z7205 u74 74),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3328⟩,⟨⟨Z359,Z5726,Z359,Z359⟩,⟨(R u96 Z1556 96),Z6632,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7289 u74 74) u119 119) u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3616⟩,⟨⟨Z697,Z5866,Z697,Z697⟩,⟨Z1796,(R (R Z6834 u89 89) u118 118),Z1796,Z1796⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7490 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3827⟩,⟨⟨Z1024,(R Z6104 u74 74),Z1024,Z1024⟩,⟨(R Z2025 u101 101),(R (R Z7045 u74 74) u101 101),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3044,(R (R Z7717 u89 89) u125 125),Z3044,Z3044⟩,Z4992⟩⟩,⟨⟨⟨Z261,Z5499,Z261,Z261⟩,⟨(R (R Z1356 u74 74) u89 89),Z6444,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u75 Z2235 75),(R (R Z7239 u74 74) u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3385⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5751,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1603 96),(R Z6696 u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),Z7414,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3652⟩,⟨⟨Z765,(R Z5950 u125 125),Z765,Z765⟩,⟨Z1845,(R Z6883 u125 125),Z1845,Z1845⟩,⟨Z2866,(R Z7544 u101 101),Z2866,Z2866⟩,Z3863⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),(R Z6174 u74 74),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R u112 Z2061 112),(R Z7078 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3093,(R Z7741 u101 101),Z3093,Z3093⟩,Z5105⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5274,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1168,(R Z6210 u74 74),Z1168,Z1168⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7136 u125 125),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3181,(R Z7842 u125 125),Z3181,Z3181⟩⟩,⟨⟨Z294,Z5581,Z294,Z294⟩,⟨(R u32 Z1425 32),Z6544,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,(R Z7259 u74 74),Z2295,Z2295⟩,Z3462⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5813,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1652 96),(R (R Z6759 u74 74) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2480 112),Z7447,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3724⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6020,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6936,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2965,(R (R Z7689 u89 89) u101 101),Z2965,Z2965⟩,Z4804⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5363,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1221 32),Z6324,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2176,(R Z7192 u74 74),Z2176,Z2176⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z336,Z5684,Z336,Z336⟩,⟨(R u85 Z1500 85),Z6592,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2351 48),(R Z7275 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3527⟩,⟨⟨Z658,Z5837,Z658,Z658⟩,⟨Z1756,(R Z6795 u89 89),Z1756,Z1756⟩,⟨Z2672,Z7471,Z2672,Z2672⟩,Z3794⟩,⟨⟨Z992,Z6066,Z992,Z992⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z6989 u89 89),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z3005,(R (R Z7705 u89 89) u101 101),Z3005,Z3005⟩,Z4900⟩⟩,⟨⟨⟨Z189,Z5415,Z189,Z189⟩,⟨Z1312,Z6396,Z1312,Z1312⟩,⟨Z2223,(R (R Z7210 u74 74) u118 118),Z2223,Z2223⟩,Z3337⟩,⟨⟨Z379,Z5731,Z379,Z379⟩,⟨(R u96 Z1561 96),Z6648,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),Z7398,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3620⟩,⟨⟨(R Z723 u74 74),Z5870,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z6838 u89 89) u125 125),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z2796,(R (R Z7514 u89 89) u101 101),Z2796,Z2796⟩,Z3831⟩,⟨⟨Z1029,(R Z6126 u89 89),Z1029,Z1029⟩,⟨(R (R Z2029 u101 101) u119 119),(R (R Z7049 u74 74) u119 119),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7721 u89 89),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z5016⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5504,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1360,(R Z6498 u89 89),Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3394⟩,⟨⟨(R u9 Z466 9),Z5773,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1608 96),(R Z6712 u125 125),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),(R Z7419 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3660⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5962 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1850,(R Z6902 u74 74),Z1850,Z1850⟩,⟨(R u49 Z2895 49),(R Z7566 u125 125),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3869⟩,⟨⟨Z1095,(R Z6182 u74 74),Z1095,Z1095⟩,⟨(R u112 Z2070 112),(R Z7084 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3106,(R Z7753 u125 125),Z3106,Z3106⟩,Z5161⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5284,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1185 85),(R Z6224 u74 74),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2145,(R Z7154 u119 119),Z2145,Z2145⟩,(R Z3207 u125 125)⟩,⟨⟨Z299,Z5597,Z299,Z299⟩,⟨(R u96 Z1440 96),(R Z6556 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2310,(R Z7263 u74 74),Z2310,Z2310⟩,Z3489⟩,⟨⟨(R Z590 u11 11),Z5823,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1656 96),(R (R Z6763 u74 74) u125 125),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2484 112),Z7451,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3760⟩,⟨⟨Z936,Z6032,Z936,Z936⟩,⟨Z1929,Z6944,Z1929,Z1929⟩,⟨(R Z2971 u50 50),(R (R Z7693 u89 89) u119 119),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z4848⟩⟩,⟨⟨⟨Z177,Z5375,Z177,Z177⟩,⟨(R u96 Z1238 96),(R Z6332 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2188 u74 74),(R Z7196 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z347,Z5700,Z347,Z347⟩,⟨(R u32 Z1531 32),(R Z6608 u101 101),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2361 48),(R (R Z7279 u74 74) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3559⟩,⟨⟨(R Z666 u73 73),Z5853,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6807 u89 89),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7479 u118 118) u119 119),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3813⟩,⟨⟨Z1010,Z6080,Z1010,Z1010⟩,⟨Z1988,(R Z7026 u125 125),Z1988,Z1988⟩,⟨Z3012,(R (R Z7709 u89 89) u101 101),Z3012,Z3012⟩,Z4927⟩⟩,⟨⟨⟨Z193,Z5464,Z193,Z193⟩,⟨Z1327,(R Z6408 u89 89),Z1327,Z1327⟩,⟨Z2227,(R (R Z7216 u74 74) u89 89),Z2227,Z2227⟩,Z3352⟩,⟨⟨Z403,Z5741,Z403,Z403⟩,⟨(R u32 Z1578 32),Z6664,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),Z7404,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3639⟩,⟨⟨(R Z745 u11 11),Z5879,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1821,(R (R Z6858 u101 101) u118 118),Z1821,Z1821⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7518 u89 89) u119 119),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3848⟩,⟨⟨Z1037,(R Z6140 u101 101),Z1037,Z1037⟩,⟨(R u48 Z2039 48),Z7068,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3074,(R (R Z7725 u89 89) u118 118),Z3074,Z3074⟩,Z5028⟩⟩,⟨⟨⟨Z281,Z5508,Z281,Z281⟩,⟨(R Z1383 u11 11),(R Z6508 u89 89),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u48 Z2259 48),(R (R (R Z7247 u74 74) u89 89) u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3405⟩,⟨⟨Z475,Z5785,Z475,Z475⟩,⟨(R u32 Z1632 32),Z6734,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2461 48),(R Z7434 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3668⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5985 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1858,(R Z6908 u74 74),Z1858,Z1858⟩,⟨(R u49 Z2904 49),(R Z7581 u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3875⟩,⟨⟨(R Z1119 u21 21),(R (R Z6191 u74 74) u89 89),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2079,(R Z7118 u89 89),Z2079,Z2079⟩,⟨Z3112,(R (R Z7799 u101 101) u119 119),Z3112,Z3112⟩,Z5183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z5198,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u85 Z1129 85),(R Z6198 u74 74),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u9 Z2096 9),(R (R Z7123 u89 89) u118 118),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z3126 u53 53),(R (R Z7816 u101 101) u125 125),(R Z3126 u53 53),(R Z3126 u53 53)⟩⟩,⟨⟨Z287,Z5554,Z287,Z287⟩,⟨(R u75 Z1405 75),(R Z6528 u89 89),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2275 112),(R (R Z7252 u74 74) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3439⟩,⟨⟨(R u75 Z548 75),Z5803,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1645 96),(R Z6749 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2473 112),(R (R Z7439 u89 89) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3708⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5994,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1866,(R (R Z6913 u74 74) u119 119),Z1866,Z1866⟩,⟨(R u49 Z2913 49),(R Z7600 u118 118),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5309,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u32 Z1209 32),(R Z6305 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2159,(R (R Z7166 u118 118) u125 125),Z2159,Z2159⟩,Z3225⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5652,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),(R Z6572 u101 101),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2328,(R (R (R Z7268 u74 74) u101 101) u119 119),Z2328,Z2328⟩,Z3500⟩,⟨⟨Z618,Z5828,Z618,Z618⟩,⟨(R (R Z1733 u33 33) u50 50),Z6784,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2645,(R Z7457 u119 119),Z2645,Z2645⟩,Z3765⟩,⟨⟨Z967,Z6046,Z967,Z967⟩,⟨Z1946,(R Z6982 u89 89),Z1946,Z1946⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7698 u89 89),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4867⟩⟩,⟨⟨⟨Z182,Z5389,Z182,Z182⟩,⟨(R u9 Z1257 9),(R Z6358 u89 89),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2206,(R (R Z7201 u74 74) u125 125),Z2206,Z2206⟩,Z3320⟩,⟨⟨Z354,Z5720,Z354,Z354⟩,⟨(R u96 Z1546 96),(R Z6620 u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7286 u74 74) u118 118) u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3579⟩,⟨⟨Z693,Z5863,Z693,Z693⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6831 u89 89) u101 101),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2750,Z7486,Z2750,Z2750⟩,Z3823⟩,⟨⟨Z1018,Z6096,Z1018,Z1018⟩,⟨Z1996,(R (R Z7042 u74 74) u89 89),Z1996,Z1996⟩,⟨(R Z3023 u51 51),(R (R Z7714 u89 89) u119 119),(R Z3023 u51 51),(R Z3023 u51 51)⟩,Z4978⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5480,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1351,(R Z6432 u118 118),Z1351,Z1351⟩,⟨Z2232,(R Z7224 u74 74),Z2232,Z2232⟩,Z3378⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5747,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1600 96),(R Z6684 u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),(R Z7410 u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3647⟩,⟨⟨(R u75 Z761 75),Z5930,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1837,(R Z6873 u125 125),Z1837,Z1837⟩,⟨Z2843,(R Z7531 u101 101),Z2843,Z2843⟩,Z3860⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),(R Z6156 u119 119),(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R u48 Z2048 48),(R Z7074 u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3081,(R Z7730 u89 89),Z3081,Z3081⟩,Z5078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5270,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,(R (R Z6204 u74 74) u101 101),Z1148,Z1148⟩,⟨Z2110,(R (R Z7127 u89 89) u125 125),Z2110,Z2110⟩,⟨Z3163,(R (R Z7829 u119 119) u125 125),Z3163,Z3163⟩⟩,⟨⟨Z291,Z5561,Z291,Z291⟩,⟨(R u32 Z1419 32),(R Z6540 u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),(R (R Z7256 u74 74) u125 125),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3455⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5809,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1649 96),(R (R Z6756 u74 74) u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2477 112),(R (R Z7443 u89 89) u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3716⟩,⟨⟨Z921,Z6008,Z921,Z921⟩,⟨Z1870,Z6932,Z1870,Z1870⟩,⟨Z2958,(R Z7617 u125 125),Z2958,Z2958⟩,Z4767⟩⟩,⟨⟨⟨Z159,Z5342,Z159,Z159⟩,⟨(R u32 Z1216 32),Z6310,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2167,(R Z7188 u74 74),Z2167,Z2167⟩,(R Z3260 u125 125)⟩,⟨⟨Z332,Z5679,Z332,Z332⟩,⟨(R u96 Z1458 96),(R Z6584 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z7272 u74 74),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,Z3512⟩,⟨⟨(R u9 Z631 9),Z5833,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1749,(R Z6789 u119 119),Z1749,Z1749⟩,⟨(R (R Z2650 u50 50) u51 51),Z7468,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3773⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R Z6060 u89 89),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z6986 u89 89),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R Z2998 u114 114),(R Z7702 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4882⟩⟩,⟨⟨⟨Z186,Z5409,Z186,Z186⟩,⟨(R Z1276 u17 17),(R Z6384 u118 118),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2217,(R Z7206 u74 74),Z2217,Z2217⟩,Z3331⟩,⟨⟨Z374,Z5727,Z374,Z374⟩,⟨(R u96 Z1557 96),(R Z6636 u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),(R Z7290 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3617⟩,⟨⟨Z706,Z5867,Z706,Z706⟩,⟨Z1798,(R (R Z6835 u89 89) u119 119),Z1798,Z1798⟩,⟨(R (R Z2757 u50 50) u53 53),Z7492,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3828⟩,⟨⟨Z1025,Z6112,Z1025,Z1025⟩,⟨(R (R Z2026 u101 101) u119 119),(R Z7046 u74 74),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7718 u89 89) u118 118),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5001⟩⟩,⟨⟨⟨Z262,Z5500,Z262,Z262⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6448 u125 125),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2236,(R (R (R Z7240 u74 74) u89 89) u101 101),Z2236,Z2236⟩,Z3388⟩,⟨⟨(R (R u9 Z429 9) u11 11),Z5758,(R (R u9 Z429 9) u11 11),(R (R u9 Z429 9) u11 11)⟩,⟨(R u96 Z1605 96),(R (R Z6700 u119 119) u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2433 112),Z7416,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3654⟩,⟨⟨(R u75 Z768 75),Z5954,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1846,(R Z6884 u74 74),Z1846,Z1846⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z7556 u125 125),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3864⟩,⟨⟨(R u117 (R u85 Z1084 85) 117),(R Z6176 u74 74),(R u117 (R u85 Z1084 85) 117),(R u117 (R u85 Z1084 85) 117)⟩,⟨(R u112 Z2064 112),Z7079,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3101,Z7748,Z3101,Z3101⟩,Z5117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5275,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1175 85),(R Z6212 u74 74),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7140 u118 118),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3184,(R (R Z7851 u119 119) u125 125),Z3184,Z3184⟩⟩,⟨⟨Z295,Z5583,Z295,Z295⟩,⟨(R u32 Z1426 32),Z6546,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2303,(R (R Z7260 u74 74) u118 118),Z2303,Z2303⟩,Z3463⟩,⟨⟨Z565,Z5814,Z565,Z565⟩,⟨(R u96 Z1653 96),(R (R Z6760 u74 74) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2481 112),(R Z7448 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3756⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6024,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6939,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2967 u50 50),(R Z7690 u89 89),(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z4812⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5369,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1229 96),Z6328,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2179,(R Z7193 u74 74),Z2179,Z2179⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z340,Z5686,Z340,Z340⟩,⟨(R u85 Z1506 85),Z6596,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2352 48),(R Z7276 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3528⟩,⟨⟨Z659,Z5849,Z659,Z659⟩,⟨(R (R Z1759 u97 97) u114 114),Z6799,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2674,Z7472,Z2674,Z2674⟩,Z3799⟩,⟨⟨Z993,(R Z6072 u101 101),Z993,Z993⟩,⟨(R (R Z1975 u101 101) u118 118),(R Z6990 u89 89),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z3006,(R (R Z7706 u89 89) u101 101),Z3006,Z3006⟩,Z4902⟩⟩,⟨⟨⟨Z190,Z5416,Z190,Z190⟩,⟨Z1315,(R Z6398 u125 125),Z1315,Z1315⟩,⟨(R u75 Z2224 75),(R (R Z7211 u74 74) u119 119),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3339⟩,⟨⟨Z380,Z5734,Z380,Z380⟩,⟨(R u32 Z1573 32),(R Z6652 u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),(R Z7400 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3632⟩,⟨⟨Z724,Z5871,Z724,Z724⟩,⟨(R (R Z1815 u97 97) u115 115),Z6841,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2797,(R Z7515 u89 89),Z2797,Z2797⟩,Z3832⟩,⟨⟨Z1030,(R Z6128 u89 89),Z1030,Z1030⟩,⟨(R u48 Z2032 48),(R Z7050 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3052,(R (R Z7722 u89 89) u125 125),Z3052,Z3052⟩,Z5019⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5505,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1369,(R Z6500 u89 89),Z1369,Z1369⟩,⟨(R u48 Z2249 48),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3395⟩,⟨⟨(R u9 Z469 9),Z5779,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1627 32),(R Z6714 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2437 112),Z7420,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3661⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5964 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1852,(R Z6903 u74 74),Z1852,Z1852⟩,⟨(R u49 Z2898 49),(R Z7578 u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3870⟩,⟨⟨Z1112,(R Z6184 u74 74),Z1112,Z1112⟩,⟨(R u112 Z2071 112),(R Z7090 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3108,Z7766,Z3108,Z3108⟩,Z5164⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5291,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u85 Z1186 85),(R Z6228 u74 74),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2146,Z7156,Z2146,Z2146⟩,(R (R Z3208 u118 118) u125 125)⟩,⟨⟨Z300,Z5610,Z300,Z300⟩,⟨(R u96 Z1444 96),Z6560,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R (R Z7264 u74 74) u125 125),Z2312,Z2312⟩,Z3491⟩,⟨⟨Z591,Z5824,Z591,Z591⟩,⟨(R u96 Z1657 96),Z6779,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2485 112),(R Z7452 u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3761⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6034 u74 74),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1930,(R Z6948 u89 89),Z1930,Z1930⟩,⟨Z2984,(R Z7694 u89 89),Z2984,Z2984⟩,Z4861⟩⟩,⟨⟨⟨Z178,Z5377,Z178,Z178⟩,⟨(R u96 Z1241 96),(R Z6336 u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2189,(R (R Z7197 u74 74) u118 118),Z2189,Z2189⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z348,Z5702,Z348,Z348⟩,⟨(R u32 Z1532 32),(R (R Z6612 u101 101) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2362 48),(R (R Z7282 u74 74) u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3564⟩,⟨⟨(R Z670 u73 73),Z5855,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1765,Z6809,Z1765,Z1765⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7480 u118 118),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3816⟩,⟨⟨Z1014,(R Z6084 u118 118),Z1014,Z1014⟩,⟨Z1989,(R Z7035 u125 125),Z1989,Z1989⟩,⟨Z3015,(R (R Z7710 u89 89) u101 101),Z3015,Z3015⟩,Z4942⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5473,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,Z6416,Z1329,Z1329⟩,⟨(R u75 Z2228 75),(R Z7218 u74 74),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3357⟩,⟨⟨Z404,Z5742,Z404,Z404⟩,⟨(R u32 Z1580 32),Z6668,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),Z7405,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3641⟩,⟨⟨(R Z746 u11 11),(R Z5887 u74 74),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1822,(R (R Z6862 u101 101) u125 125),Z1822,Z1822⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7519 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3852⟩,⟨⟨Z1040,Z6143,Z1040,Z1040⟩,⟨(R u48 Z2041 48),Z7069,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3075,(R (R (R Z7726 u89 89) u118 118) u125 125),Z3075,Z3075⟩,Z5035⟩⟩,⟨⟨⟨Z282,Z5511,Z282,Z282⟩,⟨(R u75 Z1394 75),(R Z6512 u89 89),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2261 48),(R Z7248 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3433⟩,⟨⟨Z478,Z5787,Z478,Z478⟩,⟨(R u32 Z1636 32),(R Z6737 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2462 48),(R Z7435 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3670⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5986 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1860,(R (R Z6909 u74 74) u101 101),Z1860,Z1860⟩,⟨(R u49 Z2907 49),(R (R Z7584 u89 89) u119 119),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3876⟩,⟨⟨Z1121,(R (R Z6192 u74 74) u89 89),Z1121,Z1121⟩,⟨Z2083,(R Z7119 u89 89),Z2083,Z2083⟩,⟨Z3115,(R Z7800 u101 101),Z3115,Z3115⟩,Z5187⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27976 ok27976)
