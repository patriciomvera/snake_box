import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s41159 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3449251) (lf 7453232278088559411208) (lf 1138823)) (node (lf 102816082649227) (lf 1144003926154002462) (lf 1107994370320023622) (lf 102816082649227)) (node (lf 48933166964745) (lf 9298122867041077215256) (lf 48933166964745) (lf 48933166964745)) (node (lf 1826977) (lf 9372063014101892137072) (lf 1826977) (lf 1826977))) (node (node (lf 918820095555379338) (lf 3359023) (lf 9076680866765797359628) (lf 918820095555379338)) (node (lf 11879686289) (lf 918836589504331834) (lf 8560181070686570725444) (lf 11879686289)) (node (lf 114912724033677) (lf 7527046293573482151976) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915945) (lf 90169885884449) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10330573028833030774792) (lf 3318163) (lf 15570468968) (lf 10330573028833030774792)) (node (lf 16711622837) (lf 9297843639466133225488) (lf 16711622837) (lf 16711622837)) (node (lf 16443482325) (lf 7527082324569524437036) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 1157552658589745188) (lf 2007157) (lf 2007157))) (node (node (lf 29140078370853) (lf 756694357259911184) (lf 134151425392676) (lf 29140078370853)) (node (lf 516145) (lf 7526983234382605828120) (lf 516145) (lf 516145)) (node (lf 16846119115) (lf 9371873829932193398836) (lf 16846119115) (lf 16846119115)) (node (lf 69827377979483) (lf 1157562559697469558) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 1188989885655154697) (lf 3457297) (lf 9002920909869565952008) (lf 1188989885655154697)) (node (lf 11879686315) (lf 783720904101576748) (lf 8560054952304818077732) (lf 11879686315)) (node (lf 119310502125705) (lf 7379454319987958022172) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876131) (lf 1157516372826439688) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365063) (lf 3473729) (lf 1125981280233537550) (lf 87420906365063)) (node (lf 4094074917) (lf 1135017068199903304) (lf 9224480031222948347974) (lf 4094074917)) (node (lf 114912858267791) (lf 7379517376979811090472) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980517093) (lf 11409825834) (lf 16980517093) (lf 16980517093))) (node (node (lf 837756402579759242) (lf 3309929) (lf 891802896105521188) (lf 837756402579759242)) (node (lf 855787295844155546) (lf 6346391609265000529936) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12618104422856315822150) (lf 7822347323339725979692) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1135043461982617780) (lf 1157552658723962918) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1324114369164148775) (lf 734172511369134104) (lf 135251339690026) (lf 1324114369164148775)) (node (lf 1548465) (lf 7822176175558769311768) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 7896161326730020814902) (lf 14832853205) (lf 14832853205)) (node (lf 140204578660539) (lf 7305550239107557474312) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 900812294652502150) (lf 3440927) (lf 882786900220870668) (lf 900812294652502150)) (node (lf 34637770743847) (lf 918829992434565166) (lf 9224471005331995918372) (lf 34637770743847)) (node (lf 50033081294923) (lf 7896107269240841109532) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274535) (lf 84671790850060) (lf 7047274535) (lf 7047274535))) (node (node (lf 7600842271574581174406) (lf 3408201) (lf 891797398144729102) (lf 7600842271574581174406)) (node (lf 1098981675319459988) (lf 1135023665269669972) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5436465169) (lf 8855337967672552390696) (lf 5436465169) (lf 5436465169)) (node (lf 16175128751) (lf 17248993398) (lf 16175128751) (lf 16175128751))) (node (node (lf 121506572181645) (lf 3277175) (lf 1044942875622441028) (lf 121506572181645)) (node (lf 12685107381) (lf 7822203192758487072784) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 7822257252446690033710) (lf 5973385241) (lf 5973385241)) (node (lf 136905775440087) (lf 891820483057057825) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 57727112224777) (lf 1144003925751349272) (lf 137452510462026) (lf 57727112224777)) (node (lf 178126521466949) (lf 7379481339386699038744) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376054863) (lf 9372026955618059157562) (lf 6376054863) (lf 6376054863)) (node (lf 16980549853) (lf 1107966881321369608) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 42334217707533) (lf 3375401) (lf 747682209934393356) (lf 42334217707533)) (node (lf 1450033) (lf 1080962877555081268) (lf 7453367404769078444074) (lf 1450033)) (node (lf 42336231399437) (lf 7527055295275178770462) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243881) (lf 84671925854222) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7674638256168252850316) (lf 3408207) (lf 9224254820455253835790) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 1144052854756982908) (lf 3825655861) (lf 3825655861)) (node (lf 16174948497) (lf 9298122875837170237480) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161131920359472) (lf 141304022646906) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 999903581619609754) (lf 3391869) (lf 11007115300) (lf 999903581619609754)) (node (lf 8523341879) (lf 9372080975723843518480) (lf 8523341879) (lf 8523341879)) (node (lf 67626206978123) (lf 9372080992216517935150) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554745) (lf 1157559257941311558) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 128104984289417) (lf 1134996726765027356) (lf 1044926383350677542) (lf 128104984289417)) (node (lf 118211393167559) (lf 9371765728147973521432) (lf 118211393167559) (lf 118211393167559)) (node (lf 9371950412022486253726) (lf 9372081006510169096264) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17114783967) (lf 882790198487318536) (lf 17114783967) (lf 17114783967))))) (node (node (node (node (lf 9597689991) (lf 3178761) (lf 7231889363602151653384) (lf 9597689991)) (node (lf 837765199679471754) (lf 819747502097350696) (lf 1126034057596977268) (lf 837765199679471754)) (node (lf 57729259970569) (lf 9372080980121890029592) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810593) (lf 630578723279699976) (lf 1810593) (lf 1810593))) (node (node (lf 1171471) (lf 3326259) (lf 9224281840953506480140) (lf 1171471)) (node (lf 16174686353) (lf 981886984287633466) (lf 9002920942854914785348) (lf 16174686353)) (node (lf 8117504253868195217548) (lf 6715398561528040243240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803241) (lf 134150351650849) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 972878685320454292) (lf 3473761) (lf 90170289455140) (lf 972878685320454292)) (node (lf 9150418326558640242840) (lf 6346382602065745772560) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16443416725) (lf 9371765739143089799212) (lf 16443416725) (lf 16443416725)) (node (lf 66528305913909) (lf 1157562554194542628) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 160532187676709) (lf 819744752043212816) (lf 107763280150566) (lf 160532187676709)) (node (lf 466993) (lf 8855148807692109463576) (lf 466993) (lf 466993)) (node (lf 9224371956933029609626) (lf 9372026952319524274228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732002875) (lf 693631317555904520) (lf 68727732002875) (lf 68727732002875)))) (node (node (node (lf 92918464454791) (lf 3408153) (lf 9076842994153359736840) (lf 92918464454791)) (node (lf 12684992683) (lf 900814494413422636) (lf 7453367401470543560740) (lf 12684992683)) (node (lf 128107668906181) (lf 7527046286976412385308) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 1157533965012746248) (lf 16443580645) (lf 16443580645))) (node (node (lf 113810124972175) (lf 3178821) (lf 93468018163726) (lf 113810124972175)) (node (lf 64325524299813) (lf 1080976071694614604) (lf 9224480033421971603530) (lf 64325524299813)) (node (lf 113813078204559) (lf 7896026211044618059816) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980517037) (lf 13288128545) (lf 16980517037) (lf 16980517037))) (node (node (lf 981886983952621706) (lf 3441009) (lf 1107975678219698212) (lf 981886983952621706)) (node (lf 1126004372998013082) (lf 7379409277394614468624) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14967038151) (lf 8043735273822407524396) (lf 14967038151) (lf 14967038151)) (node (lf 66528440377431) (lf 1157562554328760358) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 127004935774343) (lf 783715955561054232) (lf 127556503011396) (lf 127004935774343)) (node (lf 1515681) (lf 6641602569237720039448) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 9371909859828724056118) (lf 14832804045) (lf 14832804045)) (node (lf 1144052860663316666) (lf 9076437670186895654920) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 11476770955) (lf 3178789) (lf 1125981280099319820) (lf 11476770955)) (node (lf 97318524510375) (lf 1080959579020197934) (lf 9076563787469136674854) (lf 97318524510375)) (node (lf 1486246157188956235) (lf 9298113862040845713436) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1908967) (lf 1157532865769537548) (lf 1908967) (lf 1908967))) (node (node (lf 82209907429036952849072140) (lf 3539273) (lf 1107970180258906126) (lf 82209907429036952849072140)) (node (lf 65424767508519) (lf 1117010366271782998) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965257) (lf 7600977385056530694184) (lf 7583965257) (lf 7583965257)) (node (lf 17114652847) (lf 90170759266340) (lf 17114652847) (lf 17114652847))) (node (node (lf 8117414157133615939732) (lf 3408249) (lf 1044943975134068806) (lf 8117414157133615939732)) (node (lf 12685058221) (lf 9371765723749927010320) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 7527172397661583638574) (lf 14564384981) (lf 14564384981)) (node (lf 1144050661371723990) (lf 1044942872669356065) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 89464347826477860678565896) (lf 783715955829489692) (lf 135256305746036) (lf 89464347826477860678565896)) (node (lf 1026937276964864197) (lf 7895990173451506008088) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6375989279) (lf 8855365006862502707272) (lf 6375989279) (lf 6375989279)) (node (lf 2089087) (lf 91268592222216) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1207006484530167821) (lf 3506473) (lf 1107970180124688396) (lf 1207006484530167821)) (node (lf 7583703087) (lf 837769597188259894) (lf 9224254835848416624682) (lf 7583703087)) (node (lf 12249052440094493458444) (lf 7379535385880762466334) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66528037642313) (lf 1157516373229092878) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117108525703317) (lf 3539279) (lf 9224281842053018107918) (lf 117108525703317)) (node (lf 3825639465) (lf 6346364587667236257808) (lf 3825639465) (lf 3825639465)) (node (lf 1786068) (lf 9298239969427482083368) (lf 1786068) (lf 1786068)) (node (lf 1974449) (lf 765702107411333156) (lf 1974449) (lf 1974449))) (node (node (lf 270367) (lf 3506557) (lf 13288816710) (lf 270367)) (node (lf 12819325111) (lf 6420169582758764707864) (lf 12819325111) (lf 12819325111)) (node (lf 14832853195) (lf 7822257255745224917044) (lf 14832853195) (lf 14832853195)) (node (lf 136905641238745) (lf 1157552661139882058) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8560081976655523119240) (lf 783715955963707422) (lf 891806195043057706) (lf 8560081976655523119240)) (node (lf 118211393151111) (lf 7527172385566955733016) (lf 118211393151111) (lf 118211393151111)) (node (lf 761937) (lf 9372081008709192351820) (lf 761937) (lf 761937)) (node (lf 1056895) (lf 1107970179856252936) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 13355835527) (lf 3178765) (lf 9224137723566407106568) (lf 13355835527)) (node (lf 24741897609229) (lf 927833893154439208) (lf 7305658340891777351716) (lf 24741897609229)) (node (lf 99135754527527676485861384) (lf 7379409283991684235292) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105553) (lf 141297177395208) (lf 2105553) (lf 2105553))) (node (node (lf 43433863667727) (lf 3359031) (lf 9933275150) (lf 43433863667727)) (node (lf 483381) (lf 1144016570873266234) (lf 9224471022924181962820) (lf 483381)) (node (lf 43435743043599) (lf 7822203205952626606120) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052579048063144) (lf 141303754162294) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 102815008792731) (lf 3162467) (lf 108861987127366) (lf 102815008792731)) (node (lf 11585104751533025091626) (lf 7526974222785304559632) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 134705007206597) (lf 7527172396562072010796) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724918087124272185396) (lf 1157532867514368038) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 8412526040113757855906) (lf 927831143100301328) (lf 134151559610406) (lf 8412526040113757855906)) (node (lf 1056817) (lf 6346436649659320827928) (lf 1056817) (lf 1056817)) (node (lf 8389369947) (lf 9371783759039157452854) (lf 8389369947) (lf 8389369947)) (node (lf 69827243630651) (lf 8559919828922833928200) (lf 69827243630651) (lf 69827243630651)))) (node (node (node (lf 110512261111943) (lf 3522841) (lf 6272532573176966791180) (lf 110512261111943)) (node (lf 103915460010125) (lf 1080958479508570156) (lf 8560181053094384680996) (lf 103915460010125)) (node (lf 128107668906121) (lf 7822203199355556839452) (lf 128107668906121) (lf 128107668906121)) (node (lf 1876165) (lf 1157552656710696968) (lf 1876165) (lf 1876165))) (node (node (lf 96217938911367) (lf 3293509) (lf 127552879132686) (lf 96217938911367)) (node (lf 103915996881045) (lf 981897979403911246) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609439662223) (lf 7379535391378320605224) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980222125) (lf 13557047370) (lf 16980222125) (lf 16980222125))) (node (node (lf 1279072875734892573) (lf 3539313) (lf 1044926382948024358) (lf 1279072875734892573)) (node (lf 4094124061) (lf 8855148803294062952464) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568621101254) (lf 9372026947921477763116) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69826975260759) (lf 1157533967294447658) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8486322024707295297670) (lf 900809545872900120) (lf 111063962566726) (lf 8486322024707295297670)) (node (lf 2105505) (lf 7600833261072361553944) (lf 2105505) (lf 2105505)) (node (lf 14832738461) (lf 9372062982216054931510) (lf 14832738461) (lf 14832738461)) (node (lf 14020102025499227619420) (lf 738671711876317192) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 13624270987) (lf 3309861) (lf 93467883945996) (lf 13624270987)) (node (lf 11879702671) (lf 819754099167117364) (lf 9076680881059448520742) (lf 11879702671)) (node (lf 120410282221707) (lf 6346436652957855711262) (lf 120410282221707) (lf 120410282221707)) (node (lf 2023655) (lf 1157559254048997388) (lf 2023655) (lf 2023655))) (node (node (lf 114908697059469) (lf 3260747) (lf 7453232281387094294542) (lf 114908697059469)) (node (lf 11437512784544570728486) (lf 1117012565295038554) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14027448521) (lf 9371864816135868874792) (lf 14027448521) (lf 14027448521)) (node (lf 139654084739246) (lf 107762474844193) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 1288081174635479071) (lf 3506553) (lf 1044946174157324362) (lf 1288081174635479071)) (node (lf 16980091053) (lf 7600959357463881646096) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 9371846805035894243374) (lf 14564368585) (lf 14564368585)) (node (lf 1144050110474928310) (lf 1107993268392067105) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 128104447402149) (lf 900809546141335580) (lf 765702106941571108) (lf 128104447402149)) (node (lf 125358554316997) (lf 7379508360984463310872) (lf 125358554316997) (lf 125358554316997)) (node (lf 17114587355) (lf 9371900862525073948744) (lf 17114587355) (lf 17114587355)) (node (lf 14093889002893577273406) (lf 111059801817096) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 95118293049483) (lf 3244331) (lf 7305658327697637818380) (lf 95118293049483)) (node (lf 3288670225) (lf 954863187500105782) (lf 9076689890457726533674) (lf 3288670225)) (node (lf 114912724082829) (lf 9150485867354883948574) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196226605860044872) (lf 1044913185855119374) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 116558702772373) (lf 3490133) (lf 9224480000436622770190) (lf 116558702772373)) (node (lf 8120639529) (lf 7379382255796850196496) (lf 8120639529) (lf 8120639529)) (node (lf 64327672045637) (lf 9372080988917983051816) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175145137) (lf 882795695575695396) (lf 16175145137) (lf 16175145137))) (node (node (lf 1319071) (lf 3408255) (lf 16510042230) (lf 1319071)) (node (lf 12819292335) (lf 7895909108658213191704) (lf 12819292335) (lf 12819292335)) (node (lf 121510733373595) (lf 9150485879449511854132) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812360920) (lf 1157562556744679498) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1400875) (lf 900809546275553310) (lf 1125993375666749482) (lf 1400875)) (node (lf 1035945575462789254) (lf 7600977376260437671960) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1056857) (lf 9372026966613175435342) (lf 1056857) (lf 1056857)) (node (lf 2105599) (lf 7231862342004387381256) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 22541666230281) (lf 3244303) (lf 7453376393276635529224) (lf 22541666230281)) (node (lf 11068316686594672508964) (lf 1080956280485314600) (lf 9224119724561060380708) (lf 11068316686594672508964)) (node (lf 110514274869385) (lf 8855148809891132719132) (lf 110514274869385) (lf 110514274869385)) (node (lf 942183) (lf 738678858701897736) (lf 942183) (lf 942183))) (node (node (lf 1216014783430770703) (lf 3350935) (lf 891794099609845774) (lf 1216014783430770703)) (node (lf 942135) (lf 963880282359513160) (lf 9076707920249398837318) (lf 942135)) (node (lf 12322848423588720590862) (lf 7527082322370501181480) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 9150666052578913616040) (lf 11007172644) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 120409073885339) (lf 3309923) (lf 137449289449594) (lf 120409073885339)) (node (lf 105015911211163) (lf 8043483056850111528976) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003002018649834291348) (lf 7600977387255553949740) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905641074869) (lf 909818394999078950) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1368103) (lf 1080953530431176720) (lf 108863060230186) (lf 1368103)) (node (lf 1564849) (lf 6862945483724127797272) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 9371846809433940754486) (lf 6241820701) (lf 6241820701)) (node (lf 114248139087094465260372026) (lf 6051171642093026263048) (lf 114248139087094465260372026) (lf 114248139087094465260372026)))) (node (node (node (lf 110512261243017) (lf 3473693) (lf 9933258764) (lf 110512261243017)) (node (lf 6936768500368374268044) (lf 810743601377476654) (lf 9076707901557701165092) (lf 6936768500368374268044)) (node (lf 8560262138234951729288) (lf 7822230220953321111580) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 81373256753164) (lf 15369543845) (lf 15369543845))) (node (node (lf 6420178585566483398790) (lf 3227975) (lf 738675010813853710) (lf 6420178585566483398790)) (node (lf 846777897163456660) (lf 1144027565989544014) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1712209) (lf 7600959370658021179432) (lf 1712209) (lf 1712209)) (node (lf 138554572898476) (lf 16375881844) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 121506572230805) (lf 3309941) (lf 1044928581971279914) (lf 121506572230805)) (node (lf 8389107765) (lf 7379472327789397770256) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 7600869301964008489006) (lf 8120901719) (lf 8120901719)) (node (lf 113038991888536552793096246) (lf 1157552658992398378) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 22542605918217) (lf 981874339165716504) (lf 137452242026566) (lf 22542605918217)) (node (lf 1459212463857270853) (lf 9371720692151699734552) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087639) (lf 9298059835337991585850) (lf 6376087639) (lf 6376087639)) (node (lf 16980599029) (lf 891794099207192584) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 7453250302387237781643) (lf 3227943) (lf 134149814779916) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 927840490224205876) (lf 9002920926362240368678) (lf 11745452175)) (node (lf 119860459298954) (lf 7527046288075924013086) (lf 119860459298954) (lf 119860459298954)) (node (lf 16577781927) (lf 9529729038) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316510998665) (lf 3440973) (lf 7305676343195658960910) (lf 97316510998665)) (node (lf 135252279746726) (lf 1135039058432458864) (lf 135252279746726) (lf 135252279746726)) (node (lf 16174948557) (lf 9371873823335123632168) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 141302814687336) (lf 1974385) (lf 1974385))) (node (node (lf 122606218076303) (lf 3244411) (lf 1099005862360285288) (lf 122606218076303)) (node (lf 4228341791) (lf 9150548910053085855760) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 7896161322331974303790) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445145505848) (lf 909835987185123398) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 128104984289445) (lf 963859940924637212) (lf 1107975678622351396) (lf 128104984289445)) (node (lf 56630687899719) (lf 9371756720948718764056) (lf 56630687899719) (lf 56630687899719)) (node (lf 14967038111) (lf 9298239987019668127816) (lf 14967038111) (lf 14967038111)) (node (lf 140204578889919) (lf 137448081276936) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 112710479126669) (lf 3391789) (lf 9224119711366920847372) (lf 112710479126669)) (node (lf 11879702697) (lf 1116992774085738550) (lf 9076707904856236048426) (lf 11879702697)) (node (lf 14832738507) (lf 9372026940224896368670) (lf 14832738507) (lf 14832738507)) (node (lf 136905372803303) (lf 1157560353694859278) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1253401) (lf 3359067) (lf 11409719338) (lf 1253401)) (node (lf 12416639129) (lf 7895891089861657165840) (lf 12416639129) (lf 12416639129)) (node (lf 14564368581) (lf 7600842279266732589100) (lf 14564368581) (lf 14564368581)) (node (lf 958579) (lf 1157533966891794468) (lf 958579) (lf 958579))) (node (node (lf 1351843) (lf 3539327) (lf 107763145932836) (lf 1351843)) (node (lf 17114325167) (lf 6420178589958019465240) (lf 17114325167) (lf 17114325167)) (node (lf 14967070875) (lf 8043699249423435006004) (lf 14967070875) (lf 14967070875)) (node (lf 9445854496202495295672) (lf 1157562558757945448) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1342130966965354539) (lf 963859941058854942) (lf 1107993270808395844) (lf 1342130966965354539)) (node (lf 48933166964805) (lf 7896134288639582126104) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827037) (lf 9372026969911710318676) (lf 1827037) (lf 1827037)) (node (lf 3252619) (lf 9076536749378697986056) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 1335431) (lf 3482023) (lf 8560036922513145774088) (lf 1335431)) (node (lf 837765199746654370) (lf 774711505823563816) (lf 1126008768829538374) (lf 837765199746654370)) (node (lf 57729259986953) (lf 9371909843336049639448) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810649) (lf 9372081028500401651824) (lf 1810649) (lf 1810649))) (node (node (lf 918828891648401546) (lf 3457327) (lf 9224254819355742208012) (lf 918828891648401546)) (node (lf 16174686381) (lf 927843788759089210) (lf 9076689904751377694788) (lf 16174686381)) (node (lf 14027432077) (lf 7600833269868454576168) (lf 14027432077) (lf 14027432077)) (node (lf 128108608430249) (lf 91270270844966) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 101715094446217) (lf 3375457) (lf 16375775348) (lf 101715094446217)) (node (lf 12416524441) (lf 9371630615761105649680) (lf 12416524441) (lf 12416524441)) (node (lf 14832803989) (lf 7600869300864496861228) (lf 14832803989) (lf 14832803989)) (node (lf 64329148440629) (lf 1098968476816801825) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1315079681447624741) (lf 774708755769425936) (lf 135250937036836) (lf 1315079681447624741)) (node (lf 516129) (lf 7600770210677578252312) (lf 516129) (lf 516129)) (node (lf 14698504347) (lf 8043735278220454035508) (lf 14698504347) (lf 14698504347)) (node (lf 69827377979451) (lf 5239505895649074839560) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 1188989886728896521) (lf 3490065) (lf 9076707886164538376200) (lf 1188989886728896521)) (node (lf 103915460059301) (lf 810742501865848876) (lf 9076563786369625047076) (lf 103915460059301)) (node (lf 128106595147913) (lf 7600815248872875294748) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892515) (lf 765700456466169864) (lf 1892515) (lf 1892515))) (node (node (lf 96216999387271) (lf 3506497) (lf 10335928334) (lf 96216999387271)) (node (lf 7852236853) (lf 1144024267454660680) (lf 9003056054142271029322) (lf 7852236853)) (node (lf 14027448463) (lf 7527091329569755938856) (lf 14027448463) (lf 14027448463)) (node (lf 16175112397) (lf 11409563690) (lf 16175112397) (lf 16175112397))) (node (node (lf 981871590655615114) (lf 3342697) (lf 909817294615035940) (lf 981871590655615114)) (node (lf 1126004373065261226) (lf 6420178585559972954128) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564384967) (lf 8043708252224643252268) (lf 14564384967) (lf 14564384967)) (node (lf 1117027413064843444) (lf 1098969576328445985) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1324114369164197927) (lf 734173610880778264) (lf 137450362978346) (lf 1324114369164197927)) (node (lf 1548449) (lf 7895963151853741735960) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 9371900852629469298742) (lf 14832853197) (lf 14832853197)) (node (lf 139654890217690) (lf 7453124191697502322696) (lf 139654890217690) (lf 139654890217690)))) (node (node (node (lf 900812294652559497) (lf 3473695) (lf 891794099475628044) (lf 900812294652559497)) (node (lf 25841409253391) (lf 927837191689322542) (lf 9224480012531250675748) (lf 25841409253391)) (node (lf 58829174317131) (lf 7822338307344378200092) (lf 58829174317131) (lf 58829174317131)) (node (lf 7986798663) (lf 1157516373094875148) (lf 7986798663) (lf 7986798663))) (node (node (lf 7600842271574514024582) (lf 3424585) (lf 909811796654243854) (lf 7600842271574514024582)) (node (lf 9002857885867424645268) (lf 1144030864524427348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436448841) (lf 9150485872852442087464) (lf 5436448841) (lf 5436448841)) (node (lf 17114734799) (lf 16778215457) (lf 17114734799) (lf 17114734799))) (node (node (lf 121508719730837) (lf 3309943) (lf 1098986071150985284) (lf 121508719730837)) (node (lf 12685107373) (lf 7379508356586416799760) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 8043618181331607306286) (lf 8120901705) (lf 8120901705)) (node (lf 136905775308983) (lf 891820487016497220) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 57727649128457) (lf 734173611149213724) (lf 134155988795496) (lf 57727649128457)) (node (lf 117111747322053) (lf 7527055291976643887128) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 9372080998813587701818) (lf 8523604055) (lf 8523604055)) (node (lf 16980549821) (lf 1125981279830884360) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 42334217805837) (lf 3408169) (lf 765696608443908108) (lf 42334217805837)) (node (lf 3288719405) (lf 1116991674574110772) (lf 8560172049193664806954) (lf 3288719405)) (node (lf 51132458688525) (lf 7822203200455068467230) (lf 51132458688525) (lf 51132458688525)) (node (lf 66527500755017) (lf 141297580097550) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7674638256168252850312) (lf 3440975) (lf 7453376396575170412558) (lf 7674638256168252850312)) (node (lf 3825655849) (lf 5756068777307456864272) (lf 3825655849) (lf 3825655849)) (node (lf 14698602709) (lf 9371909852132142661672) (lf 14698602709) (lf 14698602709)) (node (lf 13577380161131920359472) (lf 747687700647411745) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 8191210140627843104910) (lf 3416479) (lf 11141333030) (lf 8191210140627843104910)) (node (lf 4228243487) (lf 5829873772398985314328) (lf 4228243487) (lf 4228243487)) (node (lf 67626341195851) (lf 9371765743541136310324) (lf 67626341195851) (lf 67626341195851)) (node (lf 136905775456473) (lf 1157560357452955718) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 128105521160329) (lf 1144003926019784732) (lf 1107976778133979174) (lf 128105521160329)) (node (lf 113812943986823) (lf 7379535382582227583000) (lf 113812943986823) (lf 113812943986823)) (node (lf 778329) (lf 9298113888429124780108) (lf 778329) (lf 778329)) (node (lf 17114783935) (lf 891797397742075912) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 11208302727) (lf 3211529) (lf 7305676339897124077576) (lf 11208302727)) (node (lf 1417261) (lf 837761900606865448) (lf 1126035157108605046) (lf 1417261)) (node (lf 57729796874249) (lf 6198817663272125448220) (lf 57729796874249) (lf 57729796874249)) (node (lf 1777873) (lf 725157614459142152) (lf 1777873) (lf 1777873))) (node (node (lf 25840603766799) (lf 3391797) (lf 9224416948942327840780) (lf 25840603766799)) (node (lf 3959873589) (lf 1080966176089964602) (lf 9076707919149887209540) (lf 3959873589)) (node (lf 1695823) (lf 7379481348182792060968) (lf 1695823) (lf 1695823)) (node (lf 132506789159081) (lf 134150351757428) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 972878685320454280) (lf 3490145) (lf 91269801082918) (lf 972878685320454280)) (node (lf 1531963) (lf 6420169578360718196752) (lf 1531963) (lf 1531963)) (node (lf 134704738771141) (lf 7527109346167288709164) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 765703206922960934) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99517413531813) (lf 837759150552727568) (lf 108862791794726) (lf 99517413531813)) (node (lf 466977) (lf 9150296712871999160344) (lf 466977) (lf 466977)) (node (lf 1810525) (lf 9372080995515052818484) (lf 1810525) (lf 1810525)) (node (lf 68727731871803) (lf 6051162634893771505672) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 110510650499207) (lf 3424537) (lf 9224416946743304585224) (lf 110510650499207)) (node (lf 11611234445) (lf 918828892922937388) (lf 8560172045895129923620) (lf 11611234445)) (node (lf 119310502109321) (lf 7822194192156302082076) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 909815644542287880) (lf 15638241477) (lf 15638241477))) (node (node (lf 113811198713999) (lf 3195205) (lf 107761669537806) (lf 113811198713999)) (node (lf 11363716799950966136868) (lf 1117004868713644108) (lf 9224480056511715786868) (lf 11363716799950966136868)) (node (lf 14966972619) (lf 8855256902879259574312) (lf 14966972619) (lf 14966972619)) (node (lf 16174915757) (lf 13288874054) (lf 16174915757) (lf 16174915757))) (node (node (lf 1286173) (lf 3457393) (lf 1125990076729212964) (lf 1286173)) (node (lf 1548349) (lf 7526983229984559317008) (lf 1548349) (lf 1548349)) (node (lf 16577716439) (lf 9371900847131911159852) (lf 16577716439) (lf 16577716439)) (node (lf 69827109511255) (lf 1157532867782803498) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8486322024707362447522) (lf 810737553325326360) (lf 134153572876356) (lf 8486322024707362447522)) (node (lf 2105529) (lf 6862963498122637312024) (lf 2105529) (lf 2105529)) (node (lf 16980353237) (lf 9371927874227233570870) (lf 16980353237) (lf 16980353237)) (node (lf 138555311210682) (lf 9224011622776840503304) (lf 138555311210682) (lf 138555311210682)))) (node (node (node (lf 13624254603) (lf 3195173) (lf 10335911948) (lf 13624254603)) (node (lf 97318524510351) (lf 1116988376039227438) (lf 7305793449980110340134) (lf 97318524510351)) (node (lf 1486246157188972619) (lf 9298122869240100470812) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16577798375) (lf 891789696731193356) (lf 16577798375) (lf 16577798375))) (node (node (lf 82209907429036952849072136) (lf 3162443) (lf 1125984578768420878) (lf 82209907429036952849072136)) (node (lf 4228309031) (lf 1135024764781297750) (lf 4228309031) (lf 4228309031)) (node (lf 5436416017) (lf 7822338313941447966760) (lf 5436416017) (lf 5436416017)) (node (lf 15503843503) (lf 141298385502246) (lf 15503843503) (lf 15503843503))) (node (node (lf 8117414157133615939724) (lf 3424633) (lf 1098987170662613062) (lf 8117414157133615939724)) (node (lf 12685058205) (lf 9297996761853464100880) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 7600959373956556062766) (lf 14564384969) (lf 14564384969)) (node (lf 1144050661371723958) (lf 1044942874347372612) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 97318121824421) (lf 810737553593761820) (lf 137455329034356) (lf 97318121824421)) (node (lf 116561924391109) (lf 8043564126041450856472) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523603999) (lf 9150512912042392404040) (lf 8523603999) (lf 8523603999)) (node (lf 69827243728991) (lf 93467615510536) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 86321394720907) (lf 3522857) (lf 1125984578634203148) (lf 86321394720907)) (node (lf 3288703017) (lf 900819991971561526) (lf 7453376411968333201450) (lf 3288703017)) (node (lf 12249052440094493409292) (lf 7527109338470707314718) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66528037642281) (lf 882783596853862414) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117110136316053) (lf 3375445) (lf 9076842997451894620174) (lf 117110136316053)) (node (lf 3825639449) (lf 6420151563962208682000) (lf 3825639449) (lf 3825639449)) (node (lf 1786070) (lf 9372026945722454507560) (lf 1786070) (lf 1786070)) (node (lf 16175145169) (lf 1157518573728776228) (lf 16175145169) (lf 16175145169))) (node (node (lf 270365) (lf 3539325) (lf 13557252170) (lf 270365)) (node (lf 12819325103) (lf 6641530511643681980440) (lf 12819325103) (lf 12819325103)) (node (lf 16846135515) (lf 7527172400960118521908) (lf 16846135515) (lf 16846135515)) (node (lf 136905641238713) (lf 1157559258209747018) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8560118005452542083208) (lf 810737553727979550) (lf 1044928582373933098) (lf 8560118005452542083208)) (node (lf 1035945575865450695) (lf 7600959361861928157208) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1056861) (lf 7896161339924160348238) (lf 1056861) (lf 1056861)) (node (lf 1056893) (lf 1125984578365767688) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 13356032135) (lf 3293453) (lf 7453367386077380771848) (lf 13356032135)) (node (lf 33538124898317) (lf 954855490918711336) (lf 7453232293481722200100) (lf 33538124898317)) (node (lf 114912455614661) (lf 7526983236581629083676) (lf 114912455614661) (lf 114912455614661)) (node (lf 1712289) (lf 10805641224) (lf 1712289) (lf 1712289))) (node (node (lf 1215997190170869775) (lf 3359035) (lf 84672328613902) (lf 1215997190170869775)) (node (lf 7718002741) (lf 918844286085726280) (lf 9224480030123436720196) (lf 7718002741)) (node (lf 52232104534031) (lf 7895990182247599030312) (lf 52232104534031) (lf 52232104534031)) (node (lf 8855486620552901755048) (lf 1319066) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 120407194837147) (lf 3195235) (lf 127553684799592) (lf 120407194837147)) (node (lf 103916399583387) (lf 7600761199080276983824) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510330671253) (lf 7600959372857044434988) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101522781667380) (lf 891803990382395425) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1026915284316102818) (lf 954852740864573456) (lf 135251071254566) (lf 1026915284316102818)) (node (lf 96718788214909369626001440) (lf 6420223625954293252120) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869853) (lf 7600959378354602573878) (lf 6241869853) (lf 6241869853)) (node (lf 69827243499579) (lf 666610819303325704) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 92919001391241) (lf 3375389) (lf 7305550241306580729868) (lf 92919001391241)) (node (lf 12684992677) (lf 1116987276527599660) (lf 9076689887159191650340) (lf 12684992677)) (node (lf 8560262142083443769540) (lf 8855220867485170778140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876133) (lf 1098966828892192776) (lf 1876133) (lf 1876133))) (node (node (lf 113810124955783) (lf 3342661) (lf 134149948997646) (lf 113810124955783)) (node (lf 134702859460773) (lf 1080977171206242382) (lf 134702859460773) (lf 134702859460773)) (node (lf 13893165199) (lf 8855274917277769089064) (lf 13893165199) (lf 13893165199)) (node (lf 138554573095116) (lf 17248632906) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 10478164998020239958028) (lf 3178869) (lf 1098969578476568614) (lf 10478164998020239958028)) (node (lf 8389107771) (lf 9297870661063897497616) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 9372080991117006307372) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 909820591874850858) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1384489) (lf 918823944382414872) (lf 127556637229126) (lf 1384489)) (node (lf 9445588753034933305504) (lf 7822194189957278826520) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353181) (lf 9372080996614564446262) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658288700) (lf 747678911131074568) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11476885643) (lf 3326245) (lf 108861046964236) (lf 11476885643)) (node (lf 105015105904807) (lf 837768497676632116) (lf 8560181054193896308774) (lf 105015105904807)) (node (lf 119860593524939) (lf 7379454321087469649950) (lf 119860593524939) (lf 119860593524939)) (node (lf 1892551) (lf 1107962482805096460) (lf 1892551) (lf 1892551))) (node (node (lf 97316511015049) (lf 3293515) (lf 8560036925811680657422) (lf 97316511015049)) (node (lf 104465954168998) (lf 1135026963804553306) (lf 104465954168998) (lf 104465954168998)) (node (lf 16174948559) (lf 7896134297435675148328) (lf 16174948559) (lf 16174948559)) (node (lf 131956832059566) (lf 107762945310788) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 10551960982613844549646) (lf 3539321) (lf 1098989369685868618) (lf 10551960982613844549646)) (node (lf 16980091037) (lf 7822320286348798918672) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 7822338317239982850094) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 1157560357318737988) (lf 2039929) (lf 2039929))) (node (node (lf 97318121824393) (lf 918823944650850332) (lf 882795697253416996) (lf 97318121824393)) (node (lf 1630279) (lf 7527082313574408159256) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 9298122893429356281928) (lf 14967070879) (lf 14967070879)) (node (lf 14093889002893308837950) (lf 127552476479496) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 112710479093899) (lf 3309867) (lf 8560036924712169029644) (lf 112710479093899)) (node (lf 7583703081) (lf 963870386754863158) (lf 9224263843047671382058) (lf 7583703081)) (node (lf 121509793849541) (lf 7896161313535881281566) (lf 121509793849541) (lf 121509793849541)) (node (lf 13282196226605860044840) (lf 1044923633766301710) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 954862087519273109) (lf 3539285) (lf 1261716) (lf 954862087519273109)) (node (lf 8120639513) (lf 7526956208386795044880) (lf 8120639513) (lf 8120639513)) (node (lf 1531287651155116117) (lf 6641611587432091074604) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 16174948529) (lf 1157532867380150308) (lf 16174948529) (lf 16174948529))) (node (node (lf 1319069) (lf 3441023) (lf 16778477690) (lf 1319069)) (node (lf 12819292319) (lf 9150287705672744402968) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139035) (lf 9371846808334429126708) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812360888) (lf 1099005863232700520) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 32438747504683) (lf 918823944785068062) (lf 891820488694218820) (lf 32438747504683)) (node (lf 1035945575865442438) (lf 7896125281440327368728) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 729121) (lf 9372081009808703979598) (lf 729121) (lf 729121)) (node (lf 2105597) (lf 7305649318299359805448) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 40133852274697) (lf 3375377) (lf 8560181037701221892104) (lf 40133852274697)) (node (lf 11068316686594672508940) (lf 1116985077504344104) (lf 7231889378995314442276) (lf 11068316686594672508940)) (node (lf 128107132035271) (lf 9150296715071022415900) (lf 128107132035271) (lf 128107132035271)) (node (lf 942187) (lf 1157515273314795528) (lf 942187) (lf 942187))) (node (node (lf 87420906365067) (lf 3375425) (lf 909808498119360526) (lf 87420906365067)) (node (lf 942139) (lf 981894680869027912) (lf 9224281872839343685702) (lf 942139)) (node (lf 114912858300615) (lf 7600869298665473605672) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255266891) (lf 11141390374) (lf 8255266891) (lf 8255266891))) (node (node (lf 102815008776331) (lf 3342691) (lf 747687708029403172) (lf 102815008776331)) (node (lf 138001528610987) (lf 8855139796094808195088) (lf 138001528610987) (lf 138001528610987)) (node (lf 1761367) (lf 7822338316140471222316) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 1157536166049300518) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30239724216359) (lf 1116982327450206224) (lf 111062083518506) (lf 30239724216359)) (node (lf 1564833) (lf 7379454317788934766616) (lf 1564833) (lf 1564833)) (node (lf 8389369933) (lf 7896134305132256542774) (lf 8389369933) (lf 8389369933)) (node (lf 140204713140443) (lf 6124958618387998687240) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 756688309946753158) (lf 3490077) (lf 84672328597516) (lf 756688309946753158)) (node (lf 1433647) (lf 819750800632234030) (lf 9224281854147646013476) (lf 1433647)) (node (lf 8560262142083443769480) (lf 9371756723147742019612) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892455) (lf 141297177427980) (lf 1892455) (lf 1892455))) (node (node (lf 7600770206283894702214) (lf 3260743) (lf 747682210068611086) (lf 7600770206283894702214)) (node (lf 1098981675520925860) (lf 963886879429279828) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5436465229) (lf 7822320299542938452008) (lf 5436465229) (lf 5436465229)) (node (lf 138553767592108) (lf 17248977012) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 103914386186381) (lf 3342709) (lf 1098971777499824170) (lf 103914386186381)) (node (lf 4094009373) (lf 7527046280379342618640) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 7822230230848925761582) (lf 5973401625) (lf 5973401625)) (node (lf 140204444672231) (lf 1157559256062263338) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 57727112241189) (lf 1080953530968047640) (lf 127556905664586) (lf 57727112241189)) (node (lf 1459212463857270853) (lf 6641611576436974796824) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 9371846811632964010042) (lf 6376087631) (lf 6376087631)) (node (lf 139105067245757) (lf 909808497716707336) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1155085) (lf 3260711) (lf 135249326424076) (lf 1155085)) (node (lf 11745419407) (lf 954862087988478004) (lf 9076843010646034153510) (lf 11745419407)) (node (lf 119860593516682) (lf 7822194193255813709854) (lf 119860593516682) (lf 119860593516682)) (node (lf 15503777959) (lf 10805690382) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697043081) (lf 3457357) (lf 7453250295785603809294) (lf 114908697043081)) (node (lf 1107989974287311014) (lf 1144046257687216240) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14027432081) (lf 7896161319033439420456) (lf 14027432081) (lf 14027432081)) (node (lf 1657395039200673872) (lf 134151224377460) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 122608365592731) (lf 3277179) (lf 1126027460124557416) (lf 122608365592731)) (node (lf 8523341883) (lf 9298122862643030704144) (lf 8523341883) (lf 8523341883)) (node (lf 16711884953) (lf 8043735274921919152174) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955257345633878072) (lf 1044943972181000225) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 101716168319113) (lf 981874339434151964) (lf 1125990077131866148) (lf 101716168319113)) (node (lf 1468229558850879559) (lf 7379517368183718068248) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 17114587343) (lf 9372026963314640552008) (lf 17114587343) (lf 17114587343)) (node (lf 17114816735) (lf 738675010411200520) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 112711552868493) (lf 3440941) (lf 7305676342096147333132) (lf 112711552868493)) (node (lf 11879702673) (lf 1135007172595253302) (lf 9224416965435002257450) (lf 11879702673)) (node (lf 121509793849485) (lf 9372080983420424912926) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404873) (lf 1319060) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1261038684137005064) (lf 3391835) (lf 13154549828) (lf 1261038684137005064)) (node (lf 16711622839) (lf 8043465042451602014224) (lf 16711622839) (lf 16711622839)) (node (lf 16443449557) (lf 7822203208151649861676) (lf 16443449557) (lf 16443449557)) (node (lf 8255365235) (lf 909817295487451172) (lf 8255365235) (lf 8255365235))) (node (node (lf 1368227) (lf 734170311808974864) (lf 108862657576996) (lf 1368227)) (node (lf 17114325151) (lf 6641539518842936737816) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356811) (lf 9371864822732938641460) (lf 138003676356811) (lf 138003676356811)) (node (lf 2056315) (lf 1157560360539963508) (lf 2056315) (lf 2056315))) (node (node (lf 1342130966965370923) (lf 981874339568369694) (lf 1126007669317910596) (lf 1342130966965370923)) (node (lf 57729259987013) (lf 9371873814539030609944) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827033) (lf 9372081013107238862932) (lf 1827033) (lf 1827033)) (node (lf 3318163) (lf 9224110701968642834440) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1335435) (lf 3514795) (lf 9002758780282980319240) (lf 1335435)) (node (lf 783720904639398026) (lf 783718705078321192) (lf 1108013062017695848) (lf 783720904639398026)) (node (lf 57730333745221) (lf 9372026936926361485336) (lf 57730333745221) (lf 57730333745221)) (node (lf 1810641) (lf 9372081032898448162936) (lf 1810641) (lf 1810641))) (node (node (lf 918828892453707914) (lf 3522863) (lf 8560181039900245147660) (lf 918828892453707914)) (node (lf 11879653521) (lf 954865386523361338) (lf 9224263857341322543172) (lf 11879653521)) (node (lf 13758931085) (lf 7822194198753371848744) (lf 13758931085) (lf 13758931085)) (node (lf 128108474212521) (lf 107762945261636) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 119307280490633) (lf 3408225) (lf 16509993078) (lf 119307280490633)) (node (lf 16711622825) (lf 5829873768000938803216) (lf 16711622825) (lf 16711622825)) (node (lf 16443416773) (lf 7822230229749414133804) (lf 16443416773) (lf 16443416773)) (node (lf 68727597867093) (lf 1157559255659610148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 160531650773029) (lf 783715955024183312) (lf 137449960325156) (lf 160531650773029)) (node (lf 1056831) (lf 7895918115857467949080) (lf 1056831) (lf 1056831)) (node (lf 16846119067) (lf 9371900851529957670964) (lf 16846119067) (lf 16846119067)) (node (lf 68727732068443) (lf 666609719791681544) (lf 68727732068443) (lf 68727732068443)))) (node (node (node (lf 1188989886728962057) (lf 3522833) (lf 9224281838754483224584) (lf 1188989886728962057)) (node (lf 95119232770189) (lf 819749701120606252) (lf 9224137738959569895460) (lf 95119232770189)) (node (lf 128107132035269) (lf 7895963154052764991516) (lf 128107132035269) (lf 128107132035269)) (node (lf 15436906658) (lf 1157532865501102088) (lf 15436906658) (lf 15436906658))) (node (node (lf 113809185431687) (lf 3522881) (lf 90169483231246) (lf 113809185431687)) (node (lf 7852171301) (lf 954875282128011340) (lf 9224416983027188301898) (lf 7852171301)) (node (lf 122609439695047) (lf 7600878305864728363048) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175112365) (lf 13153894433) (lf 16175112365) (lf 16175112365))) (node (node (lf 981886983952629915) (lf 3285391) (lf 1044925283436396580) (lf 981886983952629915)) (node (lf 1126004373065261210) (lf 6641539514444890226704) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16577667287) (lf 9371873825534146887724) (lf 16577667287) (lf 16577667287)) (node (lf 1135041811574325428) (lf 1157559255793827878) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 100617059377319) (lf 756694357796782104) (lf 108864805060676) (lf 100617059377319)) (node (lf 2105533) (lf 9371702677753190219800) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 8855401025763917086774) (lf 16980353243) (lf 16980353243)) (node (lf 139654890217658) (lf 8559928836122088685576) (lf 139654890217658) (lf 139654890217658)))) (node (node (node (lf 9597722763) (lf 3490079) (lf 1044916486806503436) (lf 9597722763)) (node (lf 11142112670088899674126) (lf 954858789453594670) (lf 7231889380094826070054) (lf 11142112670088899674126)) (node (lf 1486237360290627659) (lf 9298077833243826683932) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7986798631) (lf 882782497342234636) (lf 7986798631) (lf 7986798631))) (node (node (lf 9346855575561) (lf 3457353) (lf 1044919785475604494) (lf 9346855575561)) (node (lf 1499191) (lf 981902377450422358) (lf 1499191) (lf 1499191)) (node (lf 7583965261) (lf 9298059825442386935848) (lf 7583965261) (lf 7583965261)) (node (lf 17114734767) (lf 16778535034) (lf 17114734767) (lf 17114734767))) (node (node (lf 6936696433977169445004) (lf 3342711) (lf 1126007668915257412) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 7896026197850478526480) (lf 12685107357) (lf 12685107357)) (node (lf 5973286937) (lf 9297996778346138517550) (lf 5973286937) (lf 5973286937)) (node (lf 140204310323415) (lf 1157533969039278148) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 89462576903014139050622984) (lf 756694358065217564) (lf 135255500439656) (lf 89462576903014139050622984)) (node (lf 125907840344261) (lf 7600842268271616311320) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 7822338331533634011208) (lf 6376054815) (lf 6376054815)) (node (lf 16980353213) (lf 10335879176) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1207006483456327693) (lf 3424553) (lf 891797398010511372) (lf 1207006483456327693)) (node (lf 3288719401) (lf 1135006073083625524) (lf 9002893906963499352106) (lf 3288719401)) (node (lf 44535388872717) (lf 7896026205547059920926) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500754985) (lf 738668406630522894) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7674638256168252833928) (lf 3457359) (lf 8560181040999756775438) (lf 7674638256168252833928)) (node (lf 3825655833) (lf 5829855753602429288464) (lf 3825655833) (lf 3825655833)) (node (lf 14631485652) (lf 9150566937645734903848) (lf 14631485652) (lf 14631485652)) (node (lf 1974505) (lf 747687708901818404) (lf 1974505) (lf 1974505))) (node (node (lf 999903581619609742) (lf 3441021) (lf 11409768490) (lf 999903581619609742)) (node (lf 8523341871) (lf 6198808653873847435288) (lf 8523341871) (lf 8523341871)) (node (lf 1558312547588472923) (lf 7527109350565335220276) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 136905775456441) (lf 1157562556476244038) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6789194545579406164104) (lf 756694358199435294) (lf 1125991176643493926) (lf 6789194545579406164104)) (node (lf 127008023060679) (lf 7600896311467144855576) (lf 127008023060679) (lf 127008023060679)) (node (lf 778273) (lf 9372026965513663807564) (lf 778273) (lf 778273)) (node (lf 9445881521099733975230) (lf 1044919785072951304) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 13355786375) (lf 3293449) (lf 7453250292487068925960) (lf 13355786375)) (node (lf 26941055131685) (lf 900812295390167080) (lf 6272640672762163413028) (lf 26941055131685)) (node (lf 99135164195684672269221896) (lf 6346391615862070296604) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105561) (lf 1157503178686709768) (lf 2105561) (lf 2105561))) (node (node (lf 43432789811215) (lf 3424565) (lf 9076897039547911536652) (lf 43432789811215)) (node (lf 450613) (lf 1116994973108994106) (lf 9224281871739832057924) (lf 450613)) (node (lf 44535523139599) (lf 7527055300772736909352) (lf 44535523139599) (lf 44535523139599)) (node (lf 136904835670185) (lf 141303619944564) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7969822190145161560200) (lf 3514795) (lf 93468824338474) (lf 7969822190145161560200)) (node (lf 4228341803) (lf 6862891436130552741904) (lf 4228341803) (lf 4228341803)) (node (lf 119311307415701) (lf 7600896322462261133356) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724936103172250681428) (lf 1157518573862993958) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 125906229502117) (lf 900809545336029200) (lf 111061815083046) (lf 125906229502117)) (node (lf 1056825) (lf 9297870665461944008728) (lf 1056825) (lf 1056825)) (node (lf 6241869909) (lf 7896044233139708969014) (lf 6241869909) (lf 6241869909)) (node (lf 69827243696219) (lf 6124949611188743929864) (lf 69827243696219) (lf 69827243696219)))) (node (node (node (lf 92919001325703) (lf 3473689) (lf 666610819571761164) (lf 92919001325703)) (node (lf 11879686309) (lf 954857689941966892) (lf 9224254832549881741348) (lf 11879686309)) (node (lf 128106595131529) (lf 8855211860285916020764) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 1044909887320236040) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 3227973) (lf 108861181181966) (lf 96217938911371)) (node (lf 101716973625493) (lf 1135019267223158860) (lf 101716973625493) (lf 101716973625493)) (node (lf 13893197967) (lf 9150404808059149271080) (lf 13893197967) (lf 13893197967)) (node (lf 16980418733) (lf 17248600134) (lf 16980418733) (lf 16980418733))) (node (node (lf 1279055281669775372) (lf 3482023) (lf 882796796362391590) (lf 1279055281669775372)) (node (lf 4094124085) (lf 7822131135164449013776) (lf 4094124085) (lf 4094124085)) (node (lf 16577650887) (lf 9298122878036193493036) (lf 16577650887) (lf 16577650887)) (node (lf 69827109511223) (lf 891806195512819754) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8486285992611741450374) (lf 819744752580083736) (lf 135253084520516) (lf 8486285992611741450374)) (node (lf 1450145) (lf 7379472332187444281368) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 9150666024534118629430) (lf 14832803997) (lf 14832803997)) (node (lf 139654822838458) (lf 9933225992) (lf 139654822838458) (lf 139654822838458)))) (node (node (node (lf 10403045515) (lf 3227941) (lf 90169349013516) (lf 10403045515)) (node (lf 11879702699) (lf 1135002774548742190) (lf 8560172046994641551398) (lf 11879702699)) (node (lf 120410416455883) (lf 9372026939125384740892) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257863) (lf 1157533965281181708) (lf 15638257863) (lf 15638257863))) (node (node (lf 82209907429036952849055752) (lf 3195211) (lf 6125057700878335901710) (lf 82209907429036952849055752)) (node (lf 7986405415) (lf 1144031964036055126) (lf 7986405415) (lf 7986405415)) (node (lf 7583965201) (lf 7896125290236420390952) (lf 7583965201) (lf 7583965201)) (node (lf 17114456239) (lf 93469294149674) (lf 17114456239) (lf 17114456239))) (node (node (lf 8117414157133615890572) (lf 3449251) (lf 1107994369917370438) (lf 8117414157133615890572)) (node (lf 16980091061) (lf 9371783738148436525072) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 7822320302841473335342) (lf 16711885015) (lf 16711885015)) (node (lf 1144050661371592886) (lf 1157552660737228868) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 101716168335525) (lf 819744752848519196) (lf 137455463252086) (lf 101716168335525)) (node (lf 125358017413317) (lf 9371729699350954491928) (lf 125358017413317) (lf 125358017413317)) (node (lf 14967070935) (lf 9371873840927309676616) (lf 14967070935) (lf 14967070935)) (node (lf 14093889002893577470014) (lf 107761266884616) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 95117487743115) (lf 3162411) (lf 9224110704167666089996) (lf 95117487743115)) (node (lf 3288702993) (lf 918834390481076278) (lf 8560181056392919564330) (lf 3288702993)) (node (lf 114912724082885) (lf 7822257243650597011486) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 891790796242821134) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117110136348821) (lf 3391829) (lf 9224416950041839468558) (lf 117110136348821)) (node (lf 8120639541) (lf 6641512492847125954576) (lf 8120639541) (lf 8120639541)) (node (lf 1744981) (lf 9298275998224501112872) (lf 1744981) (lf 1744981)) (node (lf 16174948529) (lf 882795691481792545) (lf 16174948529) (lf 16174948529))) (node (node (lf 270361) (lf 3359103) (lf 15570518120) (lf 270361)) (node (lf 12819325087) (lf 7379400274593406222360) (lf 12819325087) (lf 12819325087)) (node (lf 14832853147) (lf 7600959377255090946100) (lf 14832853147) (lf 14832853147)) (node (lf 136905641107641) (lf 1157560357721391178) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8560118009301034123400) (lf 819744752982736926) (lf 1098971777902477354) (lf 8560118009301034123400)) (node (lf 963883583378350214) (lf 7822320290746845429784) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 761889) (lf 9371900865823608832078) (lf 761889) (lf 761889)) (node (lf 1056889) (lf 6125057697579801018376) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 891803995215036551) (lf 3326221) (lf 8560172030501967134728) (lf 891803995215036551)) (node (lf 26941055082509) (lf 963862690173468712) (lf 8560036937906308562980) (lf 26941055082509)) (node (lf 119310502125765) (lf 7600770212876601507868) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445732885817342951584) (lf 17248092168) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1216014782356914191) (lf 3473723) (lf 765693310043242510) (lf 1216014782356914191)) (node (lf 942133) (lf 927851485340483656) (lf 8560199086184591867974) (lf 942133)) (node (lf 52232104501263) (lf 9371729708147047514152) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150634525732254580904) (lf 2105498) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 102814874558603) (lf 3228003) (lf 134150754566260) (lf 102814874558603)) (node (lf 138001394393259) (lf 7822122127965194256400) (lf 138001394393259) (lf 138001394393259)) (node (lf 134705007206549) (lf 7822320301741961707564) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028053) (lf 1157533967026012198) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1026919682362613922) (lf 963859940119330832) (lf 137450094542886) (lf 1026919682362613922)) (node (lf 1564861) (lf 6641584554839210524696) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 8855337975369133785142) (lf 6241820749) (lf 6241820749)) (node (lf 114248139091603013227069498) (lf 78074452492296) (lf 114248139091603013227069498) (lf 114248139091603013227069498)))) (node (node (node (lf 110511187435657) (lf 3391773) (lf 8559928838321111941132) (lf 110511187435657)) (node (lf 11611185293) (lf 1135001675037114412) (lf 9224263839749136498724) (lf 11611185293)) (node (lf 7969930299079227113608) (lf 7527082315773431414812) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 1107974028146950152) (lf 16443547845) (lf 16443547845))) (node (node (lf 113811198697607) (lf 3162439) (lf 135249460641806) (lf 113811198697607)) (node (lf 134702859460757) (lf 1117005968225271886) (lf 134702859460757) (lf 134702859460757)) (node (lf 14966972559) (lf 9150422822457658785832) (lf 14966972559) (lf 14966972559)) (node (lf 138554573095084) (lf 15570575464) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 86322065875085) (lf 3195253) (lf 1125991176240840742) (lf 86322065875085)) (node (lf 4094074925) (lf 7379454313390888255504) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 7379508373079091216430) (lf 5973401685) (lf 5973401685)) (node (lf 113039213253971786519593046) (lf 1157536166317735978) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 26940786663461) (lf 927831143637172248) (lf 134153707094086) (lf 26940786663461)) (node (lf 1613893) (lf 7895981166252251250712) (lf 1613893) (lf 1613893)) (node (lf 9298154428528259072156) (lf 8855337977568157040698) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 14020102025499227422780) (lf 765693309640589320) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 13624369291) (lf 3162407) (lf 111060070252556) (lf 13624369291)) (node (lf 11745452199) (lf 900818892459933748) (lf 9076689888258703278118) (lf 11745452199)) (node (lf 981897982156300426) (lf 6420241643651337650206) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1892519) (lf 1157560353560641548) (lf 1892519) (lf 1892519))) (node (node (lf 114908697059465) (lf 3342667) (lf 9224119712466432475150) (lf 114908697059465)) (node (lf 1107989974287311014) (lf 1144034163059310682) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14027448465) (lf 8855364989270316662824) (lf 14027448465) (lf 14027448465)) (node (lf 139654084542638) (lf 111061009776673) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 10551960982613844549646) (lf 3187075) (lf 1107996568940625994) (lf 10551960982613844549646)) (node (lf 1564735) (lf 9150485859658302554128) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 7822347324439237607470) (lf 14564368537) (lf 14564368537)) (node (lf 66528440393833) (lf 1157562556342026308) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 128104447402121) (lf 927831143905607708) (lf 891802896508174372) (lf 128104447402121)) (node (lf 47834058006599) (lf 7600869289869380583448) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038159) (lf 9150566955237920948296) (lf 14967038159) (lf 14967038159)) (node (lf 17114816759) (lf 134149546344456) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 112711552835723) (lf 3326251) (lf 9002758782482003574796) (lf 112711552835723)) (node (lf 7583703057) (lf 981884785264377910) (lf 8560199070791429079082) (lf 7583703057)) (node (lf 13758980293) (lf 9150548917749667250206) (lf 13758980293) (lf 13758980293)) (node (lf 13282160193960348811304) (lf 1157552657113350158) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 116560313385109) (lf 3359063) (lf 11007066148) (lf 116560313385109)) (node (lf 12416639157) (lf 7600743184681767469072) (lf 12416639157) (lf 12416639157)) (node (lf 1531287651155091524) (lf 7379481350381815316524) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 7986913395) (lf 891802890870751265) (lf 7986913395) (lf 7986913395))) (node (node (lf 1319065) (lf 3473791) (lf 91270471270436) (lf 1319065)) (node (lf 17114325175) (lf 6198817661073102192664) (lf 17114325175) (lf 17114325175)) (node (lf 14967070923) (lf 7600977391653600460852) (lf 14967070923) (lf 14967070923)) (node (lf 9445854497302812229816) (lf 1157559260223012968) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 58827026571307) (lf 927831144039825438) (lf 1044942876025094212) (lf 58827026571307)) (node (lf 1646665) (lf 9371864807339775852568) (lf 1646665) (lf 1646665)) (node (lf 663585) (lf 9298122900026426048596) (lf 663585) (lf 663585)) (node (lf 2105593) (lf 7453223270889304653832) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 40134926016521) (lf 3408145) (lf 9224263824355973709832) (lf 40134926016521)) (node (lf 11068316686594672459788) (lf 1134999476013858856) (lf 7305676355290286866468) (lf 11068316686594672459788)) (node (lf 114912455614601) (lf 9371657643955939688476) (lf 114912455614601) (lf 114912455614601)) (node (lf 194621209395302) (lf 747672307484598280) (lf 194621209395302) (lf 194621209395302))) (node (node (lf 96216999387275) (lf 3408193) (lf 1044916486940721166) (lf 96216999387275)) (node (lf 1378164162030911540) (lf 1080973872671359048) (lf 9224416980828165046342) (lf 1378164162030911540)) (node (lf 14027448523) (lf 7822230227550390878248) (lf 14027448523) (lf 14027448523)) (node (lf 8255266859) (lf 17248337958) (lf 8255266859) (lf 8255266859))) (node (node (lf 120409073901723) (lf 3178857) (lf 765702106538917924) (lf 120409073901723)) (node (lf 138001528610971) (lf 9371648630159615164432) (lf 138001528610971) (lf 138001528610971)) (node (lf 1540282755513507910) (lf 8043699245025388494892) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 1135043461982748884) (lf 1044926379994693665) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 56628003282983) (lf 1134996725959720976) (lf 127554758180906) (lf 56628003282983)) (node (lf 2105535) (lf 7527028270378879615000) (lf 2105535) (lf 2105535)) (node (lf 6241755165) (lf 8855364996966898057270) (lf 6241755165) (lf 6241755165)) (node (lf 140204713140411) (lf 6272532570977943535624) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 900803498022609030) (lf 3522845) (lf 738671712144752652) (lf 900803498022609030)) (node (lf 26941189349415) (lf 837765199141748782) (lf 9076843009546522525732) (lf 26941189349415)) (node (lf 8560262142083443753096) (lf 7379535384781250838556) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986815079) (lf 10805673996) (lf 7986815079) (lf 7986815079))) (node (node (lf 7600842263877932630150) (lf 3293511) (lf 765696608578125838) (lf 7600842263877932630150)) (node (lf 1098981675520925844) (lf 1080980469741125716) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 5436465225) (lf 7896107275837910876200) (lf 5436465225) (lf 5436465225)) (node (lf 17114734823) (lf 16509747233) (lf 17114734823) (lf 17114734823))) (node (node (lf 121508719730843) (lf 3211639) (lf 1125993375264096298) (lf 121508719730843)) (node (lf 8389107757) (lf 7600833256674315042832) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 9371756733043346669614) (lf 5973385289) (lf 5973385289)) (node (lf 140204444672215) (lf 1157560355573907498) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 31338833174537) (lf 1116982327987077144) (lf 134153975529546) (lf 31338833174537)) (node (lf 178125984563269) (lf 6715398552731947221016) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523604059) (lf 9371900854828492554298) (lf 8523604059) (lf 8523604059)) (node (lf 16980599005) (lf 1044916486538067976) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 24740957921293) (lf 3309863) (lf 137448349712396) (lf 24740957921293)) (node (lf 12819226767) (lf 963869287243235380) (lf 9224480013630762303526) (lf 12819226767)) (node (lf 1679437) (lf 8855211861385427648542) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 17248141326) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559497) (lf 3490125) (lf 9224137726864941989902) (lf 114910844559497)) (node (lf 135252682399910) (lf 1135043456478969976) (lf 135252682399910) (lf 135252682399910)) (node (lf 16174948553) (lf 8043735271623384268840) (lf 16174948553) (lf 16174948553)) (node (lf 1657395039200673840) (lf 141303619993716) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 855771900802187406) (lf 3342715) (lf 1108019658684809332) (lf 855771900802187406)) (node (lf 4228309039) (lf 9372026932528314974224) (lf 4228309039) (lf 4228309039)) (node (lf 9150562459341049888920) (lf 9371900848231422787630) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136905775554793) (lf 1044943976006484038) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 128105521160357) (lf 1080953531236483100) (lf 882796796765044774) (lf 128105521160357)) (node (lf 1468229559387750471) (lf 7527091320773662916632) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 14966972575) (lf 9298276015816687157320) (lf 14966972575) (lf 14966972575)) (node (lf 17114816703) (lf 747682209665957896) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 112711552966797) (lf 3457325) (lf 7453250294686092181516) (lf 112711552966797)) (node (lf 16174686383) (lf 1144014371850010678) (lf 9224471008630530801706) (lf 16174686383)) (node (lf 13758980237) (lf 6715389554328785485864) (lf 13758980237) (lf 13758980237)) (node (lf 132506789404841) (lf 2105492) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1261056277933719577) (lf 3490139) (lf 13288767558) (lf 1261056277933719577)) (node (lf 12416622761) (lf 8855121781696298680336) (lf 12416622761) (lf 12416622761)) (node (lf 14564368533) (lf 9371729710346070769708) (lf 14564368533) (lf 14564368533)) (node (lf 974963) (lf 1157536165915082788) (lf 974963) (lf 974963))) (node (node (lf 1400995) (lf 734172510832263184) (lf 111061680865316) (lf 1400995)) (node (lf 9371806279240076607646) (lf 6862900447727854010392) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245001371) (lf 7822347327737772490804) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827377979507) (lf 1126034055449444385) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 102816082665643) (lf 1116982328389730334) (lf 1044943975536721990) (lf 102816082665643)) (node (lf 40136939708425) (lf 7896161310237346398232) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827025) (lf 9372081014206750490710) (lf 1827025) (lf 1827025)) (node (lf 3350935) (lf 7231871349203642138632) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 10872766598) (lf 3547567) (lf 9224119709167897591816) (lf 10872766598)) (node (lf 837764100167843978) (lf 810740302842593320) (lf 1126027460527210600) (lf 837764100167843978)) (node (lf 48933166948361) (lf 9372062965723380514840) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105565) (lf 141296773898254) (lf 2105565) (lf 2105565))) (node (node (lf 918828892453732493) (lf 3195187) (lf 9224263826554996965388) (lf 918828892453732493)) (node (lf 16174686377) (lf 963872585778118714) (lf 8560199085085080240196) (lf 16174686377)) (node (lf 14832738445) (lf 7895981175048344272936) (lf 14832738445) (lf 14832738445)) (node (lf 136905372803273) (lf 141302814638184) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 972865490711117960) (lf 3440993) (lf 16778428538) (lf 972865490711117960)) (node (lf 16711622809) (lf 6198808649475800924176) (lf 16711622809) (lf 16711622809)) (node (lf 14295802005) (lf 9371756731943835041836) (lf 14295802005) (lf 14295802005)) (node (lf 68727597867061) (lf 1157560355171254308) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 160532187643941) (lf 810737552788455440) (lf 93469628776486) (lf 160532187643941)) (node (lf 499745) (lf 8043492068447412797464) (lf 499745) (lf 499745)) (node (lf 138003407790235) (lf 9371909858729212428340) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732068411) (lf 76974940848136) (lf 68727732068411) (lf 68727732068411)))) (node (node (node (lf 84122371432583) (lf 3375385) (lf 9003056017858387312648) (lf 84122371432583)) (node (lf 11611234469) (lf 837764099630121004) (lf 7305793448880598712356) (lf 11611234469)) (node (lf 114912455598217) (lf 7379472334386467536924) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908965) (lf 891801246032773128) (lf 1908965) (lf 1908965))) (node (node (lf 96217938927759) (lf 3547567) (lf 91268994875406) (lf 96217938927759)) (node (lf 64325255864357) (lf 963882481382768716) (lf 9224471026222716846154) (lf 64325255864357)) (node (lf 13893198023) (lf 7822239234749645635624) (lf 13893198023) (lf 13893198023)) (node (lf 16980517069) (lf 13154656324) (lf 16980517069) (lf 16980517069))) (node (node (lf 981886983818403978) (lf 3375473) (lf 1098968478964940836) (lf 981886983818403978)) (node (lf 1126003273486385306) (lf 6862900443329807499280) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 135804250415303) (lf 7896161321232462676012) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 1157560355305472038) (lf 2023543) (lf 2023543))) (node (node (lf 96218610196615) (lf 774708756306296856) (lf 111063828348996) (lf 96218610196615)) (node (lf 1515697) (lf 6420241640352802766872) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 9150548930943806783542) (lf 14832853149) (lf 14832853149)) (node (lf 1144052860663316666) (lf 9002650693891923230728) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 10403029131) (lf 3522847) (lf 1098959682335047692) (lf 10403029131)) (node (lf 11142112670088899641358) (lf 981880387217866798) (lf 7305676356389798494246) (lf 11142112670088899641358)) (node (lf 1486246156383649867) (lf 7896161312436369653788) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 6912794663) (lf 882794047046451212) (lf 6912794663) (lf 6912794663))) (node (node (lf 82209907356971112272592904) (lf 3490121) (lf 1098962981004148750) (lf 82209907356971112272592904)) (node (lf 3825655847) (lf 1080981569252753494) (lf 3825655847) (lf 3825655847)) (node (lf 5436448785) (lf 9371846801737359360040) (lf 5436448785) (lf 5436448785)) (node (lf 16174932143) (lf 90170288537633) (lf 16174932143) (lf 16174932143))) (node (node (lf 8117288054694580748428) (lf 3375481) (lf 909835986312708166) (lf 8117288054694580748428)) (node (lf 16980091067) (lf 9150404794865009737744) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 9371783754641110941742) (lf 8120901657) (lf 8120901657)) (node (lf 140204310192311) (lf 1157536168062566468) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 89464347826477860678582280) (lf 774708756574732316) (lf 137454523727976) (lf 89464347826477860678582280)) (node (lf 125908377247941) (lf 7822203197156533583896) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604047) (lf 9371864833728054919240) (lf 8523604047) (lf 8523604047)) (node (lf 9445872513900345000124) (lf 90169080578056) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1207006484530069517) (lf 3457321) (lf 1044919785341386764) (lf 1207006484530069517)) (node (lf 3288719377) (lf 1144013272338382900) (lf 9076680883258471776298) (lf 3288719377)) (node (lf 12249052440094493458500) (lf 9150404802561591132190) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 57731273269289) (lf 738678859104550926) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 99516339658901) (lf 3490127) (lf 9224263827654508593166) (lf 99516339658901)) (node (lf 8120639543) (lf 6198790635077291409424) (lf 8120639543) (lf 8120639543)) (node (lf 1753300) (lf 9150666016837537234984) (lf 1753300) (lf 1753300)) (node (lf 1974481) (lf 1157516374705487908) (lf 1974481) (lf 1974481))) (node (node (lf 1318945) (lf 3473789) (lf 13154598980) (lf 1318945)) (node (lf 8523341855) (lf 6346382606463792283672) (lf 8523341855) (lf 8523341855)) (node (lf 12765696389844770185290) (lf 7600896326860307644468) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 136905775325369) (lf 1044946175029739594) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8560118009301034123428) (lf 774708756708950046) (lf 882798995788300330) (lf 8560118009301034123428)) (node (lf 127007083520135) (lf 7896044216647034552344) (lf 127007083520135) (lf 127007083520135)) (node (lf 761945) (lf 9372062994310682837068) (lf 761945) (lf 761945)) (node (lf 2105473) (lf 1098962980601495560) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 11208351879) (lf 3326217) (lf 8560054936911655288840) (lf 11208351879)) (node (lf 33538124898341) (lf 918826693899681832) (lf 7231871364596804927524) (lf 33538124898341)) (node (lf 99135754527527676485877768) (lf 6420178592157042720796) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777825) (lf 88520619261960) (lf 1777825) (lf 1777825))) (node (node (lf 43433863553039) (lf 3506485) (lf 9224479999337111142412) (lf 43433863553039)) (node (lf 7717969973) (lf 1135009371618508858) (lf 9224416979728653418564) (lf 7717969973)) (node (lf 44535523106831) (lf 7600842277067709333544) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579048063176) (lf 135250735956086) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 87421711769739) (lf 3539297) (lf 107762475499588) (lf 87421711769739)) (node (lf 8254873643) (lf 7379400270195359711248) (lf 8254873643) (lf 8254873643)) (node (lf 134704738771093) (lf 7822257251347178405932) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724936103172250681396) (lf 882796790993436705) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 810742502202319010) (lf 918823943845543952) (lf 127554489745446) (lf 810742502202319010)) (node (lf 401441) (lf 9371657641756916432920) (lf 401441) (lf 401441)) (node (lf 6241869901) (lf 9150422830154240180278) (lf 6241869901) (lf 6241869901)) (node (lf 69827243696187) (lf 6272523563778688778248) (lf 69827243696187) (lf 69827243696187)))) (node (node (node (lf 110511187370119) (lf 3490073) (lf 78074720927756) (lf 110511187370119)) (node (lf 11879686285) (lf 963864889196724268) (lf 7453376408669798318116) (lf 11879686285)) (node (lf 128107132035209) (lf 7379481341585722294300) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007269) (lf 1044923633363648520) (lf 2007269) (lf 2007269))) (node (node (lf 113811198697611) (lf 3260741) (lf 111060204470286) (lf 113811198697611)) (node (lf 134702591025317) (lf 1144026466477916236) (lf 134702591025317) (lf 134702591025317)) (node (lf 14966972615) (lf 9371765736944066543656) (lf 14966972615) (lf 14966972615)) (node (lf 15369609389) (lf 13557309514) (lf 15369609389) (lf 15369609389))) (node (node (lf 1279072873855819788) (lf 3506545) (lf 891803995617148966) (lf 1279072873855819788)) (node (lf 4094124077) (lf 8043492064049366286352) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068487) (lf 9371909854331165917228) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440148023) (lf 891806193365336106) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8486322021408760414342) (lf 837759151089598488) (lf 137452107808836) (lf 8486322021408760414342)) (node (lf 2105521) (lf 7527046284777389129752) (lf 2105521) (lf 2105521)) (node (lf 16980353229) (lf 9372026953419035902006) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 84672328564744) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11476787339) (lf 3260709) (lf 91268860657676) (lf 11476787339)) (node (lf 97318524477583) (lf 1144009973803499566) (lf 9002893904764476096550) (lf 97318524477583)) (node (lf 113813212455051) (lf 9372080982320913285148) (lf 113813212455051) (lf 113813212455051)) (node (lf 15638257831) (lf 1157552656979132428) (lf 15638257831) (lf 15638257831))) (node (node (lf 79724190736521) (lf 3244363) (lf 8560027918612425900046) (lf 79724190736521)) (node (lf 65425170161703) (lf 1080983768276009050) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027448525) (lf 8043699242826365239336) (lf 14027448525) (lf 14027448525)) (node (lf 139654084739278) (lf 141298653937706) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 1288063580436160526) (lf 3473785) (lf 1126008768426885190) (lf 1288063580436160526)) (node (lf 12684992669) (lf 7527172381168909221904) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 9150485876150976970798) (lf 14564384921) (lf 14564384921)) (node (lf 1117028512710705334) (lf 1157559257807093828) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 92919941079177) (lf 837759151358033948) (lf 747687708432056356) (lf 92919941079177)) (node (lf 125358554284229) (lf 6862999526919656341528) (lf 125358554284229) (lf 125358554284229)) (node (lf 14967070927) (lf 7896161336625625464904) (lf 14967070927) (lf 14967070927)) (node (lf 115457138711704186634616894) (lf 108860778528776) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 112709673787531) (lf 3195179) (lf 7231871351402665394188) (lf 112709673787531)) (node (lf 7583703085) (lf 927841589735833654) (lf 9002902914162754109482) (lf 7583703085)) (node (lf 14027432139) (lf 7600959365160463040542) (lf 14027432139) (lf 14027432139)) (node (lf 66527500509225) (lf 1157533965415399438) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 98966516727957) (lf 3424597) (lf 9224470993237368012814) (lf 98966516727957)) (node (lf 3825541145) (lf 6862873421732043227152) (lf 3825541145) (lf 3825541145)) (node (lf 64327403610181) (lf 9372062974519473537064) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175145169) (lf 882795697723179044) (lf 16175145169) (lf 16175145169))) (node (node (lf 270353) (lf 3383707) (lf 16375824500) (lf 270353)) (node (lf 17114325179) (lf 7600761203478323494936) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139083) (lf 7822320306140008218676) (lf 138003542139083) (lf 138003542139083)) (node (lf 136904835801273) (lf 1126010965704917025) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8560118009301034107016) (lf 837759151492251678) (lf 1107978977157234730) (lf 8560118009301034107016)) (node (lf 1035941177416278150) (lf 9371846792941266337816) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 729169) (lf 9150666037728258162766) (lf 729169) (lf 729169)) (node (lf 1056881) (lf 6272631650169745866760) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1122313) (lf 3211535) (lf 9224254817156718952456) (lf 1122313)) (node (lf 33538124849165) (lf 981877088682983464) (lf 9076545771971115532324) (lf 33538124849165)) (node (lf 128106595147973) (lf 7895918118056491204636) (lf 128106595147973) (lf 128106595147973)) (node (lf 876647) (lf 738665108095639560) (lf 876647) (lf 876647))) (node (node (lf 1216014783430656015) (lf 3522875) (lf 882786900355088398) (lf 1216014783430656015)) (node (lf 483383) (lf 954873083104755784) (lf 9002920943954426413126) (lf 483383)) (node (lf 12322848423588720623630) (lf 7379508369780556333096) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 9150666052579047833768) (lf 11006148641) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 120407060603019) (lf 3260771) (lf 135250266194038) (lf 120407060603019)) (node (lf 138001394393243) (lf 7895909104260166680592) (lf 138001394393243) (lf 138001394393243)) (node (lf 134704470204565) (lf 9371846803936382615596) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028021) (lf 909818389160312865) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1026919682631049378) (lf 981874338628845584) (lf 107763548586026) (lf 1026919682631049378)) (node (lf 1564857) (lf 6715371531134182948888) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 9150485880549023481910) (lf 8389369941) (lf 8389369941)) (node (lf 114248065300118170422165562) (lf 693632417067548680) (lf 114248065300118170422165562) (lf 114248065300118170422165562)))) (node (node (node (lf 110512261177481) (lf 3440925) (lf 9002650696090946486284) (lf 110512261177481)) (node (lf 12684992653) (lf 1144008874291871788) (lf 8560199067492894195748) (lf 12684992653)) (node (lf 8560226109437932765320) (lf 7600869292068403839004) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 639588115115261964) (lf 16443547813) (lf 16443547813))) (node (node (lf 113811198828687) (lf 3211591) (lf 137448483930126) (lf 113811198828687)) (node (lf 134702322458773) (lf 1135020366734786638) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191291231262545068174) (lf 7527172394363048755240) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131956697825452) (lf 17248878696) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 103914386186389) (lf 3277173) (lf 909820593149919274) (lf 103914386186389)) (node (lf 4094074909) (lf 6420241635954756255760) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 7527082325669036064814) (lf 5973401673) (lf 5973401673)) (node (lf 113039213253971786519593014) (lf 1044928582843695146) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 31338833174565) (lf 954852741401444376) (lf 135253218738246) (lf 31338833174565)) (node (lf 46734412161093) (lf 8043555118842196099096) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 9150485882748046737466) (lf 1826911) (lf 1826911)) (node (lf 14020102025498824769596) (lf 882786899952435208) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 13624500363) (lf 3211559) (lf 127552744914956) (lf 13624500363)) (node (lf 12819226795) (lf 918833290969448500) (lf 9224263840848648126502) (lf 12819226795)) (node (lf 113263389532298) (lf 7379472335485979164702) (lf 113263389532298) (lf 113263389532298)) (node (lf 16577781959) (lf 1125976880844120076) (lf 16577781959) (lf 16577781959))) (node (node (lf 114910844559503) (lf 3391821) (lf 7231889366900686536718) (lf 114910844559503)) (node (lf 135252682408119) (lf 1117024659922944112) (lf 135252682408119) (lf 135252682408119)) (node (lf 14027432137) (lf 9150512894450206359592) (lf 14027432137) (lf 14027432137)) (node (lf 139653413453998) (lf 127554154610792) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 105014032031887) (lf 3219847) (lf 1126010967450140746) (lf 105014032031887)) (node (lf 4228341815) (lf 9371846788543219826704) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 9150512897748741242926) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950812216) (lf 909835981346619425) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 97318121808009) (lf 954852741669879836) (lf 1044925283839049764) (lf 97318121808009)) (node (lf 56630151028807) (lf 7822230218754297856024) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114587351) (lf 9150666034429723279432) (lf 17114587351) (lf 17114587351)) (node (lf 140204578889951) (lf 135249057988616) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 95118293082253) (lf 3375405) (lf 9076545758776975998988) (lf 95118293082253)) (node (lf 11879702701) (lf 1080963977066709046) (lf 9002920928561263624234) (lf 11879702701)) (node (lf 112713566560397) (lf 9298122870339612098590) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196222757367775272) (lf 1157559254183215118) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 116560313417877) (lf 3424599) (lf 11141283878) (lf 116560313417877)) (node (lf 12416639145) (lf 7822104113566684741648) (lf 12416639145) (lf 12416639145)) (node (lf 12544308438262711230532) (lf 7527055302971760164908) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 8255348851) (lf 891802896977936420) (lf 8255348851) (lf 8255348851))) (node (node (lf 1319057) (lf 3506559) (lf 93469494558756) (lf 1319057)) (node (lf 12819226783) (lf 6346391613663047041048) (lf 12819226783) (lf 12819226783)) (node (lf 16846151899) (lf 7822338320538517733428) (lf 16846151899) (lf 16846151899)) (node (lf 9445854497302006923448) (lf 1157560359734657128) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1342130966160048171) (lf 954852741804097566) (lf 1098986071553638468) (lf 1342130966160048171)) (node (lf 44535120453701) (lf 7822347312344609701912) (lf 44535120453701) (lf 44535120453701)) (node (lf 106390194915959185433296928) (lf 9371909876321398472788) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 2105585) (lf 8560027915313891016712) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 40134926082057) (lf 3440913) (lf 8560199052099731406856) (lf 40134926082057)) (node (lf 97318390292645) (lf 1144006675268616232) (lf 7453250307880231714852) (lf 97318390292645)) (node (lf 128107668906183) (lf 6420223628153316507676) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892581) (lf 747686057956655112) (lf 1892581) (lf 1892581))) (node (node (lf 113809185431691) (lf 3440961) (lf 1107966881724022798) (lf 113809185431691)) (node (lf 1482805) (lf 1117002669690388552) (lf 9224471024023693590598) (lf 1482805)) (node (lf 14027448519) (lf 7896017203845363302440) (lf 14027448519) (lf 14027448519)) (node (lf 7181262891) (lf 11408850977) (lf 7181262891) (lf 7181262891))) (node (node (lf 120409073868939) (lf 3211625) (lf 882795696850763812) (lf 120409073868939)) (node (lf 138001260044443) (lf 6198817656675055681552) (lf 138001260044443) (lf 138001260044443)) (node (lf 1540295950055702615) (lf 9371864818334892130348) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 1135043461982748852) (lf 1044926383820439590) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1324114368627277863) (lf 1144003925214478352) (lf 134151828045866) (lf 1324114368627277863)) (node (lf 1548473) (lf 7600815246673852039192) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 9150512902146787754038) (lf 8389369885) (lf 8389369885)) (node (lf 139105067032763) (lf 7231763262812585050120) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 900812294115631238) (lf 3359007) (lf 747678911399510028) (lf 900812294115631238)) (node (lf 26941189316623) (lf 900815593925050414) (lf 9224416962136467374116) (lf 26941189316623)) (node (lf 1663051) (lf 8855274910680699322396) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 9396297740) (lf 7047274567) (lf 7047274567))) (node (node (lf 7600842271574581174410) (lf 3342663) (lf 882790198889971726) (lf 7600842271574581174410)) (node (lf 1098979476296204436) (lf 1117009266760155220) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7583965263) (lf 8043681228427855724584) (lf 7583965263) (lf 7583965263)) (node (lf 16175128783) (lf 16510099574) (lf 16175128783) (lf 16175128783))) (node (node (lf 103914386137229) (lf 3252619) (lf 891820488291565636) (lf 103914386137229)) (node (lf 8389107741) (lf 7379481334988652527632) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 9371765740242601426990) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672183) (lf 1157562554597195818) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 57727112241161) (lf 1134996726496591896) (lf 135253487173706) (lf 57727112241161)) (node (lf 178126521434181) (lf 6862972505321892069400) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087583) (lf 9150666026733141884986) (lf 6376087583) (lf 6376087583)) (node (lf 16980598973) (lf 1098959682066612232) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 42333143965709) (lf 3326247) (lf 738675010679635980) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 981883685752750132) (lf 7305793452179133595690) (lf 7010555477762724118670)) (node (lf 44535388921925) (lf 7379481342685233922078) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454243913) (lf 84671925067790) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7674566190327676371080) (lf 3359055) (lf 7453367389375915655182) (lf 7674566190327676371080)) (node (lf 1515577) (lf 1144050655733727352) (lf 1515577) (lf 1515577)) (node (lf 14027399313) (lf 9371900844932887904296) (lf 14027399313) (lf 14027399313)) (node (lf 1657395039200477232) (lf 141303754211446) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 999887088878043278) (lf 3375485) (lf 1126034057194324084) (lf 999887088878043278)) (node (lf 4228309023) (lf 9372062961325334003728) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 9372026949020989390894) (lf 1794139) (lf 1794139)) (node (lf 136905775554777) (lf 1157552660871446598) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 128104447385737) (lf 1116982328255512604) (lf 891803996019802150) (lf 128104447385737)) (node (lf 1468229559387799623) (lf 7822239225953552613400) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 17114587295) (lf 9372062992111659581512) (lf 17114587295) (lf 17114587295)) (node (lf 140204578693311) (lf 765696608175472648) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 774704907479523466) (lf 3506477) (lf 9224137725765430362124) (lf 774704907479523466)) (node (lf 11879686313) (lf 900822190994817082) (lf 9224480015829785559082) (lf 11879686313)) (node (lf 14027432133) (lf 7379472340983537303592) (lf 14027432133) (lf 14027432133)) (node (lf 136904835915977) (lf 10805788820) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10330573028833030774792) (lf 3539291) (lf 13557203018) (lf 10330573028833030774792)) (node (lf 12416622745) (lf 9150269686876188377104) (lf 12416622745) (lf 12416622745)) (node (lf 14832804037) (lf 7379508371979579588652) (lf 14832804037) (lf 14832804037)) (node (lf 1007731) (lf 1044925280483049505) (lf 1007731) (lf 1007731))) (node (node (lf 1351717) (lf 734173610343907344) (lf 127554355527716) (lf 1351717)) (node (lf 516157) (lf 7379409281792660979736) (lf 516157) (lf 516157)) (node (lf 138003676356763) (lf 8043708256622689763380) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827377979499) (lf 1157562559563251828) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 96218878664843) (lf 1134996726899245086) (lf 1098987171065266246) (lf 96218878664843)) (node (lf 57730333745223) (lf 9371900836136794882072) (lf 57730333745223) (lf 57730333745223)) (node (lf 2105567) (lf 9298276037806919712880) (lf 2105567) (lf 2105567)) (node (lf 3416479) (lf 7305658325498614562824) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p41159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117435a820b1a121fc453e87f5036634fc38e871f0c4a13b4282829f0316192442953dfa64a0682990c8511b2324044584d3f8fe234fc3fb87f30d6a0eac9ef8d9090a73c047a6818310a64c841e053df8fe21fd46d887f70fe634246d98707261e3dd269fc7f114fa34fc6d5c6830c4934fe3f88a7d0fee1fcc35a86b31a7e34243fa8db11b660eac7ba87071b234da46b14d3f8fea1fcc308860d0e3a18941e1868327c134263f887f51b621fdc6d78a7d0fe61844306865d0cd619a46578d991a1218bc35a86b30e3a4f7c1e184329a131fc43fb8daf0fea36c43348d990cd632bc32e8a7d0c2218341d783ab1b2234240f6843b0cb61892684c7f10fea36c43f98db30fee36bc3358caf0756364435a93691ac61c1c3348d99006200e468481cf1a7d34263f887f51b621fcc6d98d630e0e29f474680ef000e01c46d58d089b231fc43fb8daf0fea36c43348d990cd632bc32e87f31b661844306860707620eac1d286310c6610f415d8017006e00c401c8d6316922f8438382ed02de09d426685471d1a040441580ef1002364440f814b00b603329f1c94d12c920c64038830a7c310cc9efc7f50fe60ebc1d586250e3e196c0c581e6a7bb0f0c38e53db8062001a748ce910eaa3a1a9ecc3bd1153187445493d792aa24429eac60d07620eac0844dab8fe229f46d58edc9a133cec72887f1075e0e946848f049b57014c0034d918fe61fc46d98a7d000e4edc08b8d911b561e2c3d48f7e9a1308e41088d089a7f1fc453e8e95000e3c943f883af073a014c0268f3b1cee097c1218d3ea7a7013409453d1864604a29e7c6510d9d4f3632983f2a797011c00352ef88c24bba9e4c02310aa20264aa8808a62b1fcc3f887a30b0a3a5242fc85f262a0f729e3c3af073a004c008825ea78b013400353c38fee1fcc35953c18fe2176c30a53bf8b4e045c0a553bd8d121de29cdd39927354eae26b93aaa7774e2409953b98fe21b429dbc115000d4ed631583d0a767011c04153838bee4e0c27b53b18bee4d044b68902a75305cc2d393a8a75f05cc1a2836907654e3e1b8938ea5630e9c1cb92b0a75b18b40ca53ab878610d29d4c5cf0c294e5e26885cf27424e5c30a844d0aa20f429d3c1a703c9391e7238e4907654e962ff860107654e8e1e185a909114e862d085a307a14e7e22684b6a73b22741c952bf8c3a4afc0fb539789a24e5c30a4c6f98de023c0468c5e98df31bc0458d4aa73707940f7864f03614de69bc8392a73305e40bd81e4a72f105425b539587c6001a9c9c04700fd301e3f487ed180d4e46403890ea71f0694169538d8fd21fb4677538b9002252a9c4c5f7106a258c4824c89995e0d946444f0d9e1a04b29c3c89d10f3258c43c538582e616c403e814aa70724149c0c96311d9242e402890b0bed4dfe2fd84b691bb243446e537d85c21ccc9bdc39326824de644d896d92de25b2445c96311154dde0f6801308754dd615583931116258c44e53738aae1dda777cef31dde0eca9b8c62b079d4dbe5c6870717154db613f8349031608e29b5c175269a18341d9488d929a22329b4c18b26cf0d2415d53658c4e18929b1c34904fe0eca0aec17102b94d8626b83c308793c3641d8393100a228a785cf0b1e1a0eca9afc36906414d760098006a6b705e415681cd03294d5e077935701ed4d6618193578aaa4d329aac44725d74bac0fc53538c6218929a8c5a90a314d3e0ba855902154d360ba810aa69705c41b6815c90af187442b819ea693194c31253478ca2189204cc099127f216440cc93f10311f4e3f485c30fa54d163ea86510ea1224e4b78892a6871fa42e387d2a6831fa43e9533f92c620d299ec6e126770e4c495892d11414ce628384e8a66f24fc4ac53358092089403f53338c6e1892998c96f11e9237e4b788dea65f0adc0cb53118ca21d3a659c61107620ebc03d80e099631fdc3fa8cb5196219a465948bda6220f6a438c90111791fe63fc8870a65b090c0fd532b801202ea994c19f264f061c992d2fb10a91ff63fe8874a64721d41de93218ffa22ca98fc69f263b112c97581faa6374b7c1ed53198ffa217a98bc85f07be4c563fe88be902f255c40b53138c8e1fdc3fa868f0d220fd40d983db033e4c4645e890110b94c3e324868e9b5b1fdc3fa866d0cde36b2979d2f30c39233e49f88cea61b1ff442953058fee1fcc982530ba5f621b2984c7f70fe6089c35a53078c3a215e42b895712254c1623a86b2a60706ec0c353018fea1fc41d5839d05a61d2a97fc61f0fee1fd4308860d0c9a10d434c4887a56e221a97ec5050e394bee4aa88489023255440852f98ff6112295ed2bd119d4bde3fa87f30a121c7297ac02b01c54bce48c92f191a6112a977c44925db4b6c1de52eb90e6234e48088d2a5d33bcc0dd8f4c8ff7234c30e87fb12314b9e78281bb1ee94b9602292e38022001a970c3df25bf22dc46652dd88920f0496dc8cb25b3255445452d78fea1fc42968748a5ab06cc0cf52d3808a4b460048006a59f011400352cd8c3a0f7c965c913116f255c45b487190e207e2964c61d257e07ea963c93f10e14b1632392baa5871fe448ac9150c394b0630e92bf90e24af649f8914a577068c95cc86f256f255c42b52b58fee1fc412a86d0a5670ebc1ce92b182f605f412f52af899209cc33686e0a55b0ebc1d581a503cd) (ReplayFast.packedGroup 6 0x51a611c86b4a8cf1fcc3f887a2900b20144b487b6a8cb0e941d7823928c71fdc3f986b8918318d46f848358c720f3a3ffc8c10ffe20d43f987f10fee380c19f859f287b05ac09853ed80a2001a602c18b27da010a460c7f10fee05ac3fa8e0110522304602854705e603f2460c3b10756183408488c1287e3aea9d3c2ed02d6151c07e4e919d223a329c3c82d10cf24b443352fd82da50f273ec72705ad37e629682d69be31fd43f992fc90572534415489f913e0e4a036c06d0fee1fc456d8007008e3a526edc62b0d1d36269c383929abf1fdc3f886530da134c63fb93b899d71fdc3fa87f1075e0eac324868f0c5a4e9c3684b5d8fee06363f886ce80db39f43f887f50fee38040368c0505e6151c02d87f31c061f9c6af85e90b3e165c2cd8c4d1bf20634076807d00f236246988b5d0e0e09b46f8875b0cba512c00d80191bb64ddc675544b82da50ee08080cd1056253440f536b8a8e37c60b68951100a20bc07e4dc19bf203b46c44d5f8fe21fd43fb8e0100da3014179854702da016c3f98e0301fa20a43ff883528a2313409a8e9491e320144784c798c5a1a3a460c7f30fe21fdc70187f51c021c143838df901d63622448c96f112101b61d783ab074a0e749b587f70fe22b6c3fa8e0100da001c016802f0d2e512a036c3b10fe61fc43fb85ff073a01140b28c7900da313444ec07300e21ae2036c169008e012402d87f30fe21fdc70187f51c021f9c1d2859f067e514441a87ff113a01b469888c119d60bc4135839306be0d64400935f1b8123063f887f7007200cc6ed8b5d04da518a036c7f30fe21fdc701859f02d2016ca28883b100a25a441a87ff1182207419f804b008e011402480170fea38043f386110bfe0ebc1ce806d00ea2d740c684c7019a031c1338271011a357c6758df104be00e425b81a51bb60f4c2a1840f0f6e1d54a1d8edea8c71fdc3f884cb02d6207430683ab019a005c00d934d18095186179875728bf0404a2ec95128b7243441746e384d21b8aa2cc6330d694fd602893f4a84f19b4a1354578fee1fc432a825b0da1515611c945382f2001aa28c33f0265507628d84e6995f1c1c6574e25a83a38947a284031e99513e313941aa89750a475b542d8fea1fcca2554298fee1fc4a148669285950a63fb87f12852376aa06c66b281923b63ff88ed09e55136415894d120d200e401882091ff201c47f544b8c5e1c72a24c927288f25bc41f53e3a7c623baa22c09f000d510e02b8006a88318c41e8543f8c5e4bdaa1ec101280204ca49ec957127950ee3fa87f10cae1d2aa1cc3ab073a0b4aa1bc7f50fe6188438f54358d1e079aa19c06d000d50c631b871ea83b3894204941ca85f012c0035321a6420efaa16c66f19d550ae0bc8637032950a63358cc6a84f007471854258fe61fc43fa8e050fee380c308860d087a3784334801b1c61508e29894218fea1fcc3f88e050e5e37f2a0fc0ed0e3950761fe8f5ea8371fdc3fa86110c1a0ebc1d581e5086a193c3475419a82a0ef2a0bc3c1282b4c840c354138fee1fd432781d50d21504602792d0a81f201c412540d803238c2a03c00b000d4ffe965861c91170aac4458828a7c3151c08053778c2218341d783ab00624dda95ec61107620ebc01b80e49bcf18b43fb87f50c9e07443484de58c3a4af4223418d8fee1fcc9ff9407053e1fcc3fb86b904161fc43fa8de71bd23794308860d281a1c140c693c30c3e189c318940f0eaa19a46e3843325ae3d4c9f08f06a81f3c049f48f4c831b1fcca0387f70d7206349e1540da80e1fcc3fb86b90fe21fd46f38de5281a063435954078fe61fdc3f887f51bce37a46f28d7b280e1c1ca068633278550363f987f70d72082c78293c30c4e18c47ba8f4f0cd219aca05c3bd28134c840c254078fea1fcca02c62f0e3d500e31793c2a80320d44b18828a7ff18bc35953fd8c4e4f0a34cc80312551a5e34c861f0d2d38967148e2507f638c2462c92d11894fee11a86b4a7f300a400353f7813a001a9fac00f000d4fce1d783ab25a207b29f8c7f70fea06340c58698a7df201c43553ed81d64f52967d2cf01c54f9e02a8006a5ff191c6d8c3dd1ac70efc684d2d9116920063f887f51b621fcc6d983ab074a342440086330c4e18bc7ba87070576358a6d7c2751b5313343714caf86721eda5a4c94912c3258c4b04853a58207e2400c7f10fea36c44298caf05e21fdc3f986b30d6a34246d987e70c1a0ec41d593eb1b464f9c9f78da90eb61c1c6b188011b5e4bfc5a4801917c203ac08652ff8c220ec41d793ec9b5f1fdc3fa8e111c62141c97f869090031fc43fb8daf04e61fd46d882f11a121f9c00b81c910ca219c4008803125220b437185f5099213340808d99169200d45f04da98fce1fcc3f88db30fea36c46848853195e0bc49f593e71b461fdc6d782730d6629f4308860d0bde14e42a186e31b52366449483c31002189443283e50392005c21a53ef8fe21fdc6d782730fea36c417887f30d661ad468487e70c220ec41d7894b129e2004401892910ce1b8c0e484cd002e2d249f6c07b01c94fae382853f0b2e1d6c279938112914f9e42987f70fe61acc22e86b5041634243f887f51b6236cc6d193e71d0e14242838f751e9a1c1c9f4cd3f07814f9e3fa87f727cb192434853e1877234fe459930d0311214e3fb87f30d66)) (q (ReplayFast.packedGroup 6 0x1fcc5ae81a715c21fdc3fa869703aa00f40038611075e0ec407087f70fe217fc1ce804b009212dc12f86d496bb1fcc3f885ff073a0ec40b28c7b02d201b46f084c9002e069c57087f70fea1f9c75b869703aa00cc5b08275000e4af43f987f10c2217fc1d7839d011a022c6f98d61096e015c12f41a78fe61fc43fa8e0500da069c6f086691d6e1fcc3f885ff073a0ec4675816518f605a400b806d0fea38140d38de10cd213243fb87e71b521a5c5b0802d04ea302437087f30fe21fd470282f30a862d72675c06d0fe61fc43fa8e05034e378433483b10c2218341d783ab01c62d840858c09003638c4341c7f70fea33ac34b41a78fee1fcc3f886110c1a17fc0518b610d06122c1f184b71c1a10ec32481a72771383603687f10fe6028c5b084cd04ea05bc3fa8e050fce005c018802f19e2302433582f10a8e1b845aed4731255069e11d80a30fee1fd4308860d075e0eac1ce843b086a18ac34881a703ca097c5ae8e0d1c524c4c71080c51c8538a671480c51c993836000822508ee020a5aece6f262639a2341c7f30fe237cc97a80a316c20ec430685ff07560e740858165181231ec0468e0d003233c49bb868316b94bd603684bf0fe21fcc0518b6104ea05bc3fa8e050fce0ec42ff839d002e00c40b28cf118f619ac04692bd8dc2032c4a5c92f0f53243441140a3876218441d792f480b31fcc3f887f51c0a01b43f38701287e016432e87a927aa302417985470eb6252c4a68929014651546d4c7f70fea0ec430883af01c600ac0148696814736a402d87f30fe21fd47028701287e1ea49ea8c0905e6016432e87e70a8e1d6c4a5894d1252207c0b6806d01123a1c5b080a3014a35846f98269097e1b82743c275099a03226d4c7f10fe61ea47438b6100da09d43f387f30fe21fd47028701287e4f5460482f300b219742a3875b129625344948da89d0f0ec430883af01ca002407047a980b2197431787010fe61fc43fa8e050fee1f9c30685ff07560e74a379413284a108ca2f87a918120bcc2a3875b129625344949477257a1a443258e86a8ef197403687f30fe21f9ca2acdaf16c11ea63f987f1074a50fc30383b128be0534627816b00b251bca1280170cba18bc3fa8ae10c2200d45b0871d000e515402f8de90f524e8aa2ac06d099a09d43f39454a8eb208c486892f1b5d517e02c946f284a005c32e87f30fe201b43f3805b28be302401a8b6102de09d42669455819a5154411545f8fe61fc43fa8e050a8e0bcca37801702da1c0402c865d28bd51c63fa87f7261d51be02c946f0c9a1fc43f9862f15c21892a37d4250c1a18444608434a8771fd43f8864b0e9120fe3f987f107560e7441f54258fe61fc43fa83ab0c1a016431787f70bfe0e74347864b0c9a193c743c2d51b6614c4227406f80de001a02cce87074a50fc30383b100b205340a48047281b1fcc3f88ae1000d3a1e3f987f10fea38140368e8727bb3784967c6691d6d3a1e743800d27b93a1e3f887f3287e4f5460487f51c0a01b41d886110c1a0ebca128de126ee10ec6788011281a038c5b04059a87e1fcc3f887f51c0a01b41d88611075e01649ea8c091d0e50949678de101ca4ddc5b0940d19e13a1e3f987f10fea3814a1f805900da00349ee8e871bc14f76308860d118210ca967c7f10fe650fc02c93d5181200041d886110c1a0ebc96794251bc210ec9ee801101c60202a12c7f10fe650fc3fa8e0500da3a1e3348e86a59f1fcc3f883b10c2218341d7843d284a37845b08e250022038a02cc7f10fe650fc57083b10c2218341d783ab118250ec086843d18123784a128e2516c24b3c02c543b91821fc43f98c4f02d61fd4702806d0c22183400b946f05e6151ca3886690cd637846788433006e01645b0805b04ea1334a1d4821904251ce496882d01fd51c63f987f10fea3814a37854705e6005c627816b0e02517e3f3945f0eb551be3f987f1287e0ec430683ab021230229eec62f0fea1fcc9ee546d85e20bcc6788039181120fe16b883ea8d7160c22c474d9b661d34227483f889e36ca3d4c7f30fe20e941ce805708a201541908dc30f5238021bfc62902a7192c312412d82de02342e480c9103620844b7892d107e20e40a9837f025951564869439925e1b82a13c06d0fe61fc4308860d075e0eac0f7843b19e2509c6f0532f8c6e4cba402c59f100a5142a1bc3ab074a05e415c943680b301646af444fa8423b0202cc059075e0e942279454a80705b4179854701fa51743ad41318b3e0cfc0984df192d220ee486883a889f05f4003805980b201443178df1089d4fc63f987f10f513b863f987f10c0e17fc3d285889c0725ac0a98807900e211a700cecf061e3b8202cc0591abf1fdc3f9862f0d69016602c81ff1abd370620c803e8fff18d4312444f8c22181c244940280b31ffc3fb87f300b218bc359844f189b1fdc3f88c058ca61b3a3ffd403076201540298611075e013407080050fee1fd43f9862f285a4e8c35a871f0c5e0ebc1d2823926da18949f88c050cae196ca1c88010ffe50a45afcf21059a3dda3ffc06d0fea1fc46ef8b5f284e33ba036c3a500da181c1d887f10fee1ffc626814d287e3aec1d2806d0c0e0ec43f887f70ffe31340a687f31c061fd470087050e0e3702971c04d25c550060b59400826304c4402c8051075500608094010261) (q (ReplayFast.packedGroup 6 0x3c21a8de11c4a1a5c0f2862d0d1e192c298883e834f016403787f30fe2184430681a70012004421a8de10d0638920d3c1a700de0114a0641a78c0e184402c87e7091201bc02881a7001250323f3c7f30fee0ebc1d287e6834f1fcc3fb83af074a069c3f3d4630472113e31986b2834f184402c806f0c0e12240d384a91899069e3f887f30c220ebc1d880e516c2227402cc06f0fe61fdc3fa83af074a069c2278045009e20bc02c87f10fe6181c037844f009a0e941d880450296313c30883af0fea1fdc0d3804f105e03945b0806d02d602243f3865d1b5e24bc48688231d0e0174699805f1bd2105c315860d11ea2d7434893ab26da03da5aec649034d23d60d3862b28e120be315842d0d2e077ca34405980de113c0228e3b00b23a343f987f10c0e01341d283b10296313c02781a7082e1fd470286110c1a0ebc1d580e5021a38445b08c090032006c02f805d19e237846f48d3327564db4675444f8fe61fc4570844f000d17a6323885f0341113e3f887f307620eac037860d0012042c604800f034e19743fa8e05073a0b4c6d9854705e605b43f380fd1d3a20bc166890d12a21d620d3c7f30fe21fd47028ae100da1844306844f034e17a40d3844f0fe61fc4570800700de1fcc3f883b10c2218341d783ab0012003c718843b03da042c6f08cf1003e3022410c007001210ea2f4c6690cd6378467893db0875069e227806f01121fcc3f887f51c0a01b41d886110c1a181c1d28045009a052c627816b034e19a43358de119e210ec01b80171b1600e45b08c09099a0bcc2a388210195148631883ce889f01bc00884238fe61fc457083a5073a001c026804f00a20c846e18e011dc24fc20d3c06f009a3b62037c7f30fe21fd4702806d075e0eac0378521089e069c20b8e750cd219ac6f08cf1083207ba20bc7f70fea193420b8dda834f113c03780590fe61fc43fa8e05076218441d7812d0bd2069c5b080e3084623d20d3c44f1c0e01b43f3865d034e016ca3a8e868e9b50241df41a78fe61fc40d38ae1000e113c2908e630fee1fcc3088607075e0e946fd444f80de0ec430683ab16ba1d34211810b0fe61fc460487f10fe618441d783b100de2d743a6842301c62d842ff83ab073a059463d808b011a35846f983e12876113c70a8db300320b6c0d28cf08e9b2d74290806f0fe61fc43fa8e0500da0ec42ff83af07560e7475b866b19e207bc01b8b6102ca31ec045808d1ac237cc95683e10e9937ee029805518f308e424486b896bb01b43f987f10fea38146f086691d6e23d63fa87f700de1934435c6270d1d17a673b8e750eaa39e2290c86b0fe21fcc30883af076217a40718b6102de01bc1e9860d0bfe0eac1ce810b02ca302463d801b1bc214841f08df3011a3972290c7f30fe21fd4702854705e601641d5839d1bfa171475d80fd104e25bc47a85210e4e1d54a108eb71b66379c16d486b8bd21fcc3f883b10c1a0eac0858c0900da1fc43f98611075e0ec42f480e316c209d407c8e288bd305fc3f987f10fea3814036801718f2362c2f48037006a33c4604866b05e237ec0b68547270e04022f4cc790bd2362c00b87f30fe21fd4702806d0fce2d840b7886b0cd633c401c8c0905e6151c5ae492b8c664c22435c7f10fe62d840b78c790bd2362c00b817f0fea381403687e70dc224ac498892d114e20b44358dfb19e200e460482f327c137ee17881c898f301bc63c806d0fe61fc43fa93dd1c0931e63fb87f50c9a31e2096c65725ad01be72187f10fe618441d783b100de038c5b087f70fea39a4a13862b1cde193c34787f70fe21fcc30883af076201bc0718b611cd2509c721862b0fea39bc32786910cba04b403684cd04ea38143f3860d0bfe34c495a86e1034a24ac6d9892d05ce51944a793ab1bf614fc3ac8727284539be72187f10fe618441d783b100de038c5b094270c561fdc3fa83ab03ca4f92734c7f10fe618441d7806f034e2b843fb860d0bfe0e74734843b1bce1924698825f0d9e510c25b4e69825a1fc43f98611075e0ec403780e316c21fd4702806d1bc219a47348e751c6203147274e699c8618e4a384e438fe21fcc30883af076201bc0718b61113b1fdc3fa860d086a22746f08e250c5a4c3a44ec60d0c2210d43fb87f5284e513c34b412d834e1fcc3f88ae1076217fc1ce812d1c8631ea096c1a70fe61fc4570942f0fe61fc444e8c4f00b601b430883af076201bc0718b61099a09d42ff84b7025a37ca23bc47700960202412c825114e232244ec1a70fe61fc4570889d000d390e9e58162913b1fcc3fb889c80df1fc43f9806d0fea381403786691bc219ac678803716c200e46c580171c5301b426687f30fe21fd47028c090a8e0bcc0b687e716bb0404417890d125e1b7a037c7f30fe21fd47028b5d28da2d7475b87f10fe601bc5b0816f002e38a4486882f0fea38147218cf100724f846044e4383661fdc3fa86490c4e1a42714cb5d0bd2362c03687e7287101be0d387f30fe22b841d88611075e03840378e29286634ca714c7f30fee082c35c406f8fe61fc4570806e9c1b166497e45e9802e1fcc3f887f51c0a01b41d88611075e17bc2f484cd098a2d846f480e1006e00d403d807900b633c46048d33189e0bc46d4c33b25f9362e03687f30fe209cc13a8cf1006e2d82675cd8b0e1237ea5aeceb70fe2) (ReplayFast.packedGroup 6 0x1dca3b8c7f50ee1064e0bc8192832b05e40ca418f82f2063a0c8c1790321065e0bc819682bf05c40af416382e2058a103c17d040d08260be8208840b05f410247e58fe21f923e3c7f30f8d32ae0248caa887305dc21c4c0982ea30226d6c34f2709367e02b845a9b3b20847984d938caa4ad2432c94d10c922961c985f72722229244dc89b0725363e1c988a71149363602280cf0105353e0be941099cb379c01887f70fea1a44a09941a910325bc4404cd5916e212a488c9110c3932a622d811d01851fee3fd844b0abe32a42754cab82fa08ac1034ca98a364b32633d2df089531966b183da96b334241de4b478fe61fc43d2482180624ad44108b4580624c02458c7f30fe23392410ce950c221fc401887f70d9e17fc3688259096e160c6ec480187f60ee20c1c2a503051e4601887f50fe21d2c3a482c50a361b2a04cc09903451b2e3238e2887630fec45a92d90771028e48088b1078100c61d783ab0c4637ec05180310c9a196c6d640318caa00c465483a5073a0c8c41080890c1a17fc32887911bb614c41d88d431c010ec61ce83ab05aa1fd430685ff195614c44008d8d0e56363a018c0a3104237ec31187f50c1a17fc1d783ab073a192432881ed05aa1b2c66a8031076239bc0038cab0a6200a44008b47168a1cac6338f62968b31940468b448763192432886cb19aa00c41d780a30756079c0f6839d05aa20846fd86230c3e1fd43f983b10c1a17fc1d28007195614c4085802909d6353c22b8dbf040e062c9c2871f01de2d6476f4d4f8c0e17fc98a858896b32d644004cd5904202241d885ff073a0592018c3af01460eac0f6839d05aa37ec31187f70fea001c65580311b3e36749678d928d97194441080891bf6188c308860d0bfe0e941ce84b70d9639741048db5064931d67988f3907f63caa5acc7f516b23a445a34b598e5a1ccc63a808d16b132a63f987f1074a0e743d287a30b0a0c823c8c3af073a2084044825f0fee1fc432886d51bb63cf47938d4f1cba090c7c0830f0f2132863fa87f31bba1e046ea40a38caa028a5afc31f0f49028e4108dfb1cea1b2c324865316be3c5479080a319aa124478d8e6f1d95028e3288b5f1e4e19240518f2096bf208473a86530ca21924365823b1bf62d7c7bb8f63194233542488f6d1cde3b7a650cf63104237ec31d83f519563b7c45e8e6f18cf12447b64b5f90420e7473a86530ca21924365823b1bf618ec3fa83ab05aa319c7af8e3b16be32842488f691cde3b62650ce691c51319e1ce865107560b5405182cd1941028e4108089073a39d432883ab05aa194c3658dfb0c461fd41d8860d0bfe001c2988cab02ca028c65488010e56367c5a3cc67011a2d1a6e4c7550e7133563fb8cd51b9619bc3358dc89b971fdc3fa8def0cda372a73ac6531ce939de0df81a09ceb1fdc3f8860d0bfe194436a85311042022430f85ff09d634cc9e14e6f8b06116a6cdcd9b1cd31cac6cf4e5d8fe61fc42c087a29b7f0e941ce84eb1a8616041924db58a62350a45dc3df0e7222ec4a0c9251281256e492895a9b5b07b46d3c00d000d33563fb87f519a932a63fb87f51951353e3f987f1074a0e74191832119cb161c3d14cbfa5824cb2638cce50cd232fa5aacc711a9e022c5aa48218caa2082424c1890c3a4f5c42448218ca6208245ec8bd0345365e95b88aa9b2b22a41e04d478f32256696189589043194472e8649073a0eac16a8dfb0c464fcc4108cab19423ada655ccab1d3932c667787f70fea33a43c18cb11b7e19bc6da4ce98fee1fd43f98ce89a8b21c41ef4cef8fea1fc4036942919de19b46ef4d438b0613aa4aec90107f622c41de487590ea1e6444c895c8f23187c3fb87f30fe2351c6a287811a86113435947898f121e4402c4917922e1872650c7f70fea32846d68d950cd6365a655c2cd1d8132863fb87f5195632b43348ca09b4b4c1c0d04ca99b4a32a43358da69cc71e0c3c0931c99ab335466b8669197133be3fa87f1285233ba721c20b0d6938ee1d5839d05aa2d7c4004e29a62e068a6ecc60d0bfe14c427548c19ef623047a9491b92361872489c9130c3933a66ff8ce90cde3762410cdfb0c46184430688208f1f1e4c3c580588f0f1e3c3c380589c2b117497c4e1188ba1122703c69f26a938161fd83bc9bf737ec027861100ae187c3fb87f30fe217fc32984b70daa380e0ff86b49bf737ec6ed804d1d2937ee02a8e949be7187496583da9bd312143594ddb8c2217fc6ed8653096d37866378b509bb71fdc3f883af073a1b543678dc38caa097a080c16b05de04026d9c01b04da0174a254d8b850203826b0c10301e9042e016810a8873138414480e2886f10dc30584389a67133c9cf4cf189ae168c30a46e18fde1b82675c4df01c131ee38d85ab0f8d05360b9814c989f0cfc3da4c4da88e209a199c5910fd616fc0b483330f160d6470187b498130be40374b5d8c620f32570c54b0baa134430a48ff876e130c23548f58a7a0edc206484782a2159447f8846913b14ec07e483f82de017c2ce8132905f05ac19d805d0265208e1d183a109b601e407247e78fd6165c38587b68d071424274445585e6151c211c5f7289a03f20d3c04b08a901be2a7810880b301bc02c80090845016603781a7009e1fcc3f88ae1000e016403787f30fe21fdc3fa86110c1a17fc1d783ab0022)))) (q (q (ReplayFast.packedGroup 6 0x50cc35c54b991a64b1c225878f03f152de029831f041152d679482cd1f0152ce34f8de4a9634f7c0c254af9226246433b531ba636111aa56cf3f1e761bdc6f954ab901e22faa34c20b03ed37a631887f70fe637a4a3454a988ba1ae2a53c69912e951a63fb87f3075e0e940bc9468a94b073ca4f478d88ba37923c2cf651eaa0fec7bc40598f0a1e3402c4c798fee1fcc3088607075e0e9463c4e4d875e0eac1d2839d1e023bbc1fd8ef89c8f0ebc1d583a5073a393c72683fb1c8d528e1fd940aa943012c23e8456a93f002c0d6549d9042245430e92c71b2207dc79589330779526e982882100621fdc3fa87f30c2218341d783a50c4e1a3c35a86b30d2210d423e81df04714c163189304a5cf0fec5ac4f259a120f6a5accb5907b53b7631986249c6318fc6f94e219dba38c40dd8e209dbb06e40e08f209ca305fc9738f25031a004c72884a71ed539460bd949b1ca24f2c76e549b88ba11847a786312785526617d8776a92f05bc4838905100620ac065838901fd525600080e101be0a140205493828e052c1a580f4a92315542a784e6a91f16b41a2814aa91b16842c4548b802606c2a44c37702c5521e2a8854907d552163aa8672a9070fd43495481818602eca3fc27b01c951f675b8eb5076551ee4b0939ca5ab090c96a5479811e032aa3bc36d064151d628d947389da139aa38c6490c4951be28d946d89da1392a32c51b28c7161427552e184164b82a30c3410641517e2c287aca8ab0d2413b83b2a8a3194c1f7544f8eaa1c3a96ac91512264b1c95b81f704164b540c9544d84164afaa1fc55502111fe648a861d119e21c43fc485b9282216aa1dd38b0eb550e636c8674a867082c0fc54298caa1892a13c491088d50961fe8fe4a6f34de43e8542385fa07b2a10c6d3051202f2157c1dd055e50aa9b9d37311a9506e27484e70a4615daa09c2fb0ee95046a01844aa81b127ca04c41b07dd500e2af84e8a7e714042744e7587ea06cca0547f9892239d216ec7f910990b6616e839705b139d673a83daa7e308ec0d153eb8a360f729f0c9150c3a233c6c8844927bb157c27484ed07814f6e28283ce908f16fc42353d78b0a13a29eac50309d14efe349868f060a1dd29dec1e30ee93e460dd8f908aef15ac2bb8614a773152c27353ad8c8618f492953ab8ad64e8e27f84e8a73f4bec9aa53918abe13aa6a2c61d09223512203c40727114e3e3148624a70f10b49b8538587ea0ee29bec32d11494dde1de8067102a22ca9b9c7fd03ed4da617988a4a6c7104c1f7535583720612999d38b12e50b3e12181a285930b3c16488a4a6272394483530fa7fe0f72985c54d0ee94c261528188a60318ac31252dba5b6111a97ac24303ed4bb620183dca5c306cc0c952d7858a06cc0d752cf88123f8a966c1cf031d4b2e3aa8710a58712449708446a56b0c5c95a52c18c72065a95ec4db01c54ad618e83b2a55f156c07a52ad8562065a798c5b306a6053278dc7db0d9d3c564a489610f653c3606280669dc33bb44524edf83820612765c1b303093b0612d81ac9d7706c40d7823b03663a760fb8e91a6160612746d2ed088d3a1e3aa8913127a1ce273cc90b12ed39d622383f508ba0f32737c179266539a60238135024d38ee24883de9c1b04d407b4db38dbe1a644834caf86c24df2423c169108d32a60b593ba98eb05ac7864c4f80aa32a245dc643117525be2658db288ab05b422a480582d620124b1c7ed28c1255e17b938e92ab1504706413182d604c24a6c7eb27d524de01893129267208463a492d80aa39ba45ec647117904062a0810082170c0c08549258fda500a47ac4c311e922760b6889c91ff165447f491f8fd6313a486c7ed195d1b8e3f786e2920305aca2848fd8fea4ef2453c2fd26c51d6e3f6875a8eb31fb43ac412f82d604ba099c16b02651f3e3f487ce8fa31fa43e847cd8fd21f32063c16f018d1d5e3f68756819b05bc06640c982de032236ec7ef0db91b6e3f786da81fb05b407e40fb82da03ea07fc16d01fd1ece3f587b28f6f1fac3db47b18fd61ec23dac7eb0f691b7e3f786de912f229c44b4885914e221241ec8a71079239e48688fc918f24344734899921a231a422c90d1089222644c8888902b226440a480f9132203a409c90110252036480880c91cb24b447248db925a236a441c92d110521f6496887c91ef253447b48ef929a23ba461c94d118523ee4b188fa91af258c46b48f992de23e248ec925126d24664ab891e9017255c405490f92aa24ca484c9551239187648c861c8bef243c2fb4907921217da482c9070bed240e48285f69147240c2fb439391460e4a450c8a1072506363fb8031031905460b48150829f05a40a740cb82de032a0aac16902a934ce2e78d329c53191c0d14c7b8fe631ea6fdc7f526e5362e0bb8d8a99d705dc675406f82ea01ba6f7c17927591f9e19c87e69bb705bc7434daf8fde36ba698c0311a6137660b993be9bab135c9d14dcb85fa4da2072c17701c9037e0bb80de81c705dc071414982e60522070c17701c1051e0b98146828b05cc0a2414b82e6052a0b2c17102c905860b88160840705f41014dbf8d3e11226dac7ef255d04360ba810c820f05d4083410982ea04220d6c17b03591de63fa8778835f05ec0d741b182f606c20d5c17b03551dde3fa87768eeb1fd43ba47738fea) (q (ReplayFast.packedGroup 6 0x1bd43c48f3f0d3e245496381f704161ae422e88b11bc91e2602c931512563c247c087550cba1fd41d783ab073a364c79494b503ce0b540dd8cac8f0f18bc31243b98f0a016498a8f70823f0c7c6554059823e016434e86310f0e0ed41dc8d3104761fdc3f9944d0d691e1e3c28d31047600c43fb87f30fe218f436793c31eda1ad4245870d88ba082c1f1d373088d016608f80590c1a184432e843303e234c49e383c5000e1dec3c280310fee1fc430385ff089e011c2c486cf07c213aa100cd3100621fdc3f883af073a080412f43c580621fdc3f892b3040312cc367411f80b21974698811f02fa20841008cab078a07fc9ca818c878b1e143fb87f30c22181c35c86b5078a1222100c82102fa34c43fb87f30c22183410081fd0d721ad41e28da708790ee637b8788823f198402c8f3d023e3cec37d862f278611743f880310fee1b3c24587851e6a1a6c6f2411f8df61e1479a869b1a6200c43fb87f10c2217fc3aa811f0d9e122c1dc825b096e0f843c28f350d36245448b88cf123a112c2af878128da1c321dcc48b075e0e7412f84b30c3a533c6ce411f8eaa34c401887f70fe20ebc1ce89170c3a244c4a0887112321cdc33b82c503661b3c245811f04be12cc1ed8d9c823f1fc401887f70d9e1e1469886110bfe096c0d783e3096d01665a387870dee1e1469887f70fea1fcc3f8811f0cc201647a38f6d1e6a1d546ee8ddf0f061dfc6db861d03fa3644a6386b880b3047c3308b470f0e1bdc32e869b00b23cac7a9892b0eaa244c48c86771b264ba47884059823e19845a3878700b21dec3c28d310fea1fc430385ff07724f1c79e844f0eaa2a7c6ef8ca1279616221dcc69b0f0e1bdc3808d310fee1fd43f987f107560e94495884d0eaa37746ef861d0f0636446db81fd0d720aec22e8d710e160ee2426c7f70fe618746c883bd08ba118435c822b1ca9198631e86411e7a364c793411f968e1e1c37b80591a6200c43fb87f303e21a749e383ef0916047ca19863d1ea6113c6dd8f070cc2213410586b908ba3a32330c7f70fea19943308dd69b771fdc3f9863327f5113e3c287f70fe618443038489089e31e208fc0591a624f1c5a387870ef61e143fa87f30fe2181c2ff8f6d0eaa2a7c6ee8ddf0f0632846db8589023e4f2ca298c78968f37cc3c7c6311c8d1e1e02c865d0f0a36e47b58f7b0d361bec31e87871b763cec48d891512224c3446792d90f1e2d1c7a786311c224f0a5a3c7f70fe60ef422e8e51299a1ae23c7cd310fee1fcc2af878f03fa1ae435a845d0c6213a45a38f4e9b7300c431792f7286e18923c7c78f0fe61fc46dc4e47806238060be86249b773c144958f3a9b7336ec3c08db880b3208402c8df39bd2230631880310c491e2637d88c08f0f1a7430e891b11a61ff43c340598f0a20843c480590df618f46f98f351e563cec34d862f0fea1fcca5e871c9be71a743c28d310476244430e891b25b2234c3fe87871e8e3daca3487f70fe61ae4a16845d168f13b41dc47878d3a34c411d87f70fe607dc0fd820b0f1e384435c405990421e14698823b1eda3d8c79e869b0c7e22c4a19878700b24c72458c0310fee1fc4458478990421e1401887f70fe21bdc3c48f6d1ec63cf434d863f286622c624586ce8f131e143bd87f50fe2181c2ff87551bbe32842c487f5153e20843c28d31006218442ff818d1dba12dca658c788f0b3d84410949b260a22c45a387850f1206323c2c9330d3a1e123c4cf6110420e941ce88b106462d1c3068611260a526c21987f30fe237cc3c48dbb0efe36e26f9c48b1ec220845a38617116239247b283db116a4bec96c94c71be61fdc3f986b90d66082c31993091e112d1e7238e5d1be63d84a4d93051c923934410860d0c2210cc3c28b470df2244496c8e010eaa3e0430e88711eca00c43fa87f127d61d22700c3a5073a0c8c3fa8db71c0201542c194c708b122c61d2839d11612d1e5a38e4d9cba3de25a3c821074a0e7431f8f6511632d1c45883209c8f3d84a4d8e471d6e18fc7564e479be61bdc9828f61293634c411d87f70fe6391c31986b30d6a1174105949c9c8f37cc37b8e49260a3d84a4d8d3104761fdc3f992bf0d72117423e94ad12224b641de8e471c9a0844a4e54ad92664f6295fcdf30dee1dec9828f61293620843808d31075e0e9411c94a109164afc6ce893329594afe105823b257d39269828f61293620846f98d3104761fdc3f98f451e563d3431f8e490d72082ca648e5d1eaa1bdc95f54cb816a4f2aa64c8211e561a74a684e49a9924c147798f61293620847958df31a6208ec22e847d1c920844a6594d19cba3d52a65cf4d10423cac7a2863f0dee1a74a4e47358eaa1cd269fcd3f077953260188edc9ec300c43fb87f1094e1b3a6f9c18d094e063424593052992532c7a7882129363d8479d8f7507f618fc34e86ff1be5533e43883daa99b082c0c2487590ea07eaa64d4c929971fcc3fb862f0d6611f46af8031075e0e9476e862502fa08e2a64ce5d1efd531e22e83bca98b34c43fb87f30fe21ae40fe87a49b931bd46e454c3801a0fc2a60c22b00920812a5ccf7f0dea04b47c04edd82f23b72748ce9103f121360c2885129722132a54c1f7041652a2a5fcdaf1296376aa5ec4ed297722a41df52f1a5e221caa19c61d11a6246c3fe87f70fe63794225845d0f1e) (ReplayFast.packedGroup 6 0x422342c6851b5504fe09f80ee9bd3188c31086909bcf16042744ddf84aa53026eec4850799376e024820506d6081a6ebc6e50c9236ec6e0c3790d9d36ee32486e50da536e62d385ad09d136762d185a909d1364e04280810502038a6afc6e50d6d34c6025847b08ad00c6018945499e300c4a0d4577806215da677c031256933b60188cf095c300c45704ce980624e5a453c0312751185601888a6876700c49d7432980621852193c03107650b06193839506510afe160839f057d339e110820499cb117465ac48b08ad32ce057870e85bb0b740c449399b2224e2658d415077d32b624583da9943172c1b388a498f316140914b3b98b22cec5afc08d01160f8a5a3c7a3023a1e925a2c0cf007924de18f8206926704cc6ed892b900620e2460c63d123224f433b92d70e7122c617985470eb21b84435c699129d20960df819e90434cdc3cb47f78c8e067a3fac30f25911fce37d861c8fe301240414791888e234c4284785904a103a3bec91125f6061a386c4611bc9198e00981ae8cc3011c09a80848cbf18fc1ed461187f638c2303c1b90bd117fe3108006889f0154a35441780ae081a1e2c05704110ee600d944a875f124498d43ab8a0e139a1d2c22503250e761b387d084030534090418d82d60cec03193ba825b00249e240af921e2442018c78500623aca036c2cd0d95016618781fa806302bc6988031278e0634259806d2566016422793cb1d9d016669880af031a12cc95988c0806334c4057818d09664acc0189353025a24ac1d783ab040234c4057818d09664acc02c87850c22181c1d2839d091201241dc8eef0812369c70d43b9825a11741dc412d80b2080449583c5075e0eac6c981e7082e0fd4677812d1a621fdc3fa87f30d7253140fe8b4719621e0c336866919690ee66af83b9025a06342458de50d36197c33085ff262a3d52330cd5f262a3dfa2ffc3af1a6202bc0c684b3256618442ff80e101c601246d3465f9b260804096818d091634c411d8855119611142af94670f1e3ca22ffc059040224ac1e283af0756364c0f38417015e0fd497d92d907821c2c0c38e21001a00fa1dcc059040224ac1e283af0756364c0f3841707ea33bc057877d1d290806096806d015e063424583c51e720ee41008d5f195a1c347ba43b9815e063425983c500da3ce46c98f2112560ebc1d581e71e0204b42458d3104761fdc3f9863127861ad422e8cb31b76233495b819f1c4200346e0412d80da02bc1e283b91e7204b465043b980da02bc096866084030f1479c8d9d1e9901b669880af031a12cc95983c50f0a07c49e388210c6618c463c8db90f2202bc0c6848b077234c411d85ff03e2080434f805900621fdc3fa87f30fe218f4331865f0cce01b46738dff034a398c3a58f809043063424589368bff1a7c3f987f10bfd1e46057869f1a62063425992b3091608ec01887f30fe2189431786ff0bfe52e23bec7f30fe21df45af94b88f1f06ec0cf470d99ca37922ffc7a30f4a157c185931c882f0fd43fa87f319d219b43348cec815f0f1402c80af0c6618c4712818d078a01641fa87851a6218442ff83af075612dc0558417016a079c01f40af815e105c0c6460d839e064a20bc7850c2217fca2b84b6815f20841e280591a6208ec3fb87f3075e0e7412f818d278602d435a848b015e117410583e30c1a24ca1e2c05907ea00c43fb87f510d5016669887f70fe60ebc1d2839d078a18c402c8417104237a435a86b3090a08e46f3825f031a02d4057800680b30f143188d310fee1fcc3868e0300b21e147b483c50c623ce434f818d2786122c22e8b45088d1c363c280591ed20f143188d3104761fdc3f9878f104222c479c869f27861c3435a478f8f221e3c1e24dbb8f0a3da422384450d36157ca338f78968b1e1402c8f690d3e0f143188d3104761fdc3f988d50ffa390c0fb47919a624f1c1e2860d9bd2001a1e2c0590c1a2d143c88d31078a4f1c2278db9a7963b62672c6f5025a3dda3c8c059168a183479c87851ed234c411d86110bfe3d7c4588ce50c5e3dd40c684b704b63c843c886471eee1bd41dc4ce580b22d143068f390f0a3da449bc69f1a6208ec3fb87f30d6a1c34359460d9a6208ec01887f70fea1fcc308860d0c4e1a4434781b31b72339421a81df031a4f0c35a848b08ba082c6dd940b1dce24dc77c4dbb99ca3d1449b8f109b734ff422e8b450402379c31387f700621fd434881b30f0a1fcc6dd86b50416375c6dc940b0d3e3bf26ebcf470d3e3caa6ddd3fd08ba1fd43fb80310c4e1a446988b45040206946f393c70fe636ec7958ef31c863aea6ddc7f50fee00c431386910402379c0d987f31c8634c411d8db9264607da6dcd40b1dd52d163c287f70fe618443038b450c4e36e435a4b459abe01645a28f749abf1e143fb87f30c22181c3178d5f1b731acc6dbc22b09112d1602c8f4d1b3a0ef496c8cad168a3ddc65086f5122136763c28f690fee1fcc22e84610d7208ac7274cad8f0a3da434d93151ef132867bb86451b263c825a2c12d1041016602c87851a6218442ff812d031a12dc12d8b4487c71a7c1f14b47841634c411d892b1b263c2479481bb030a2136992819e8f134c6449143b99a6208ec3fb87f30d3e246c6f287fd2951016602c9315077236e47bf43b980b24c547c0863d077234c411d87f70fe6))) (q (ReplayFast.packedGroup 6 0x54ee2a783eaaa7309f412f551d8d3e4b52460c6f511812d860b68b6099431fa46504caf8fd232ba99ec16f267936ce0b78db29c5b18fc7164f4780223d1a0c6c59d031921d634e8874aa2b0d5ca8e42d185c60b429d7c16f2a293cae0b793ae9be719046f94f019e023caaa27c6f5289d521631e9484a5971bd496547358c7a1cd24b7c54512dd11563f68454900b0cfc402496382da258aa94c6492a5153f613a94fcaa3319443c353fb85ee4feaa5cc4752971386e2ce8e1aa9ef0bac44e4e25867a38923c7c6410f1d372631e8dc882631fac098544d8a8e54629b8c64b29ed145e2cf944c83d718d428b83ce83d307ac1d381e8885310a49b84f65844e3d929d4c54727514ba602592e8aa6f0be408455358d3e111aa99c64707b94eb632293aca81b194ca06410b82ea042a48fc59f123d24062cf890091fb0c1447e551f8c66547aa98c37329c112a602884a89e7b196c79e40c18c660302a63c37b298d4e7e1bd939e9c8f15347234dff89c237fa6eec6311bb924de02989369b570c1c6d552b386de4aca997c179265d39367268676aa5f10241df552d89aa0382a95c05708b154a63728690856718dc1598190aa4f0e641d382d2a9fb1334064894b29f954962a186690eb1548e2d287c6aa4309dc12f551f846a064aa8ec32d05c22282a8dc27906e2069412f4891874e0e8415c42d186ca14ec399819b01fe0b444488826aa330bcc3ac55178cae10caa8ac32f04da363aa89c0ff09ee4e044145511899a53f299ec275099a4cf2a87c22704055436025845891831d54460550b8faa1eb2a84c6a70d9d541e0bc93fcaa0b1924980412582e205cc0928e92a9b7013ca6d55038dca192436855018a5a13aaa7fc4ad08b5370e1d6839b1b8553f613a86dea6d337c40994db384ea13346d94b618a8e4da25a6c04b08fa11625a5cb4b0f161e045a64b4b96961e4c5b0492b92560332a7dc5910f16159aa7cc1df032553de314875d0d1d53d612a949ea9e705f431d8624a94706eca5154f1892253be12183e2a9db08ec05c439d8b960e7278acf150eb553ae48288f70a3d53a640188a0a61f191c0d04f1d8b4e0522608c16b02de05a45828035182138b61fd930e9c3b3c7471681bb1c393c760dc81c11e39539e2d5835301d20532a72c11329c7169c0a554e18bb20582a6fc04101c5144614080e48a17142c2888328a9bb11d422c54db84b20822a6cd3cd19da5142a6bc3f109a20fca16ec61b05b953561a882770471534e22c84cf08b553463dc87aaa99b10240e08edf0cea532e48c884aa99313b407b54c78bbe1f927b2c6331ec9531620a83ce9cc7133c6ce84eb1cc613a2a5ec617077a110c1ed537189f24dc2a5cce030b9e1162a5ac17702e60202a56c7d5279d52a632a82550da552760bb817528ce00f2995c17702e24caa254c17702e2004425480baa8cf003430781770c2605d42199467008521360dc884d26a9526e9928184a91706e4a05546d9c2606e474c546b80064d1a796cf2d07fa388a975cdbf0d3e4baaa34d43d02a2511c419546787520eb40f7800b03cd515e415889ea8ab172c1b38154a89b0cfc3d95437835e183c30086590cb614c2a19c48b017550b620483fb1c4d4ad626a92b4a6e710243aa83bf26e619da060c235032d02fe05f80010181506e2d3814ca82b00ec02084df1b154ff63139470a6ef11849bb53fb85ea4fae3198194a78f010401d854b09be0ca29e1c08b27770d8c0aa53af898e165448253a985e61d5a9cfc5df02c94e5e2a8854907e14e56119822d064d31ee1a68c7aa6e736444904ec1801e195476053238c9e1a4a98ec4ad08ad4c562a68770a60b202401152f789be038a974c47d046a020a96dc37b0bbe058a306c00b259a0bd430652d7840a00040d6861f0325094e10382090446087c1298326874b08941d252bf844e18cc35b43a5840a081c6ed83a4a56b09ec05580e0a56717443d087e49f030de41b783c49eff0dc41b483c49ef70dd43f24ced8b9a33b27bcc46107793dde17c82d29eeb089c7b1c6330d750e9611283a51e9a3d8c0cb4f71847608127b2c001040e08140c981971ebe0d047b24f6386823d8a7b6c6530da53dae23092db07813da618f87aa9ecb0dac7b1c279064d3d862d6814c9ebf065c17e81929eab076c0c94f5383b606527a7c40907793d3611283a505fa065a7a3c4eb09d215242984f45818a008a79fc5a906513cf600983f29e77015c22b460d8c1a073c30f81ae821b00cc0864f398e961d442a687789e6b0ff41de4f2b8cb6522a794c5cf0baa13aa793c5d10fc93c862c084ea9e2308241a182049e1309541024ced8a9633b2783c255296d3c0632d80131e013c1617d87870ef13c060d68209040a0da417b8ee69dfb0dcc77cc5d902c93bce1b985dd02c93bbe1b681649dd717742ef86d69dcf09fc1a183269db311741e04ecf8646048275dd39f10a93ade32183dc9d671ad435b834d1d5b16bc3e34e958c7e0fec33a83db10e22482746c5d902bd398e2a48e5d8baa0ca272ac6510faa1d22728c58108b1393e1b685d3023a0582726d2b7116e0f7439781a09c931b3c05586d09c8f1d0ca094e438a9a1dda718c649271d38962cf80631c4304cc6f887b49c37017c0974e118bae0dd43a387e49c0711d422b4dff851203926f9c1bf0cee1e240d04dab8ab6) (q (ReplayFast.packedGroup 6 0x174419453258372061c99287f6ad5b03ac08455a984ae56a2b48d56b2d215aae2d1844d0b11225602b820484931a6444a41cb83960922b50c32d2d415aa62ef8160ad4f16cc0a556a58b6653040a556a38b62052ab50c2e911355a7e0738148ad3b1774054815ead3722144bc52d785120382124c21f04924b5a31ac4e70c6a59d2b4cc37104fa0c9ab4bc5570ee13c6e32984af1e35029604084d5014a364ab4ac6272c8d5a4e31386e50d6e1acc1a885ab0f8d5a462a48e5cad1f16842a4968d8b9a0ca2b45c71d069a0ae2b3ad675079d4abe9578722ad131184224568786da0c8ab42c6950d1e0a1c9cc568386e60b52b40c71f0e3a1d3c1a582f501da0ae2b3fc2c12cfb0c8c1b68122acf7001409a8122acf3175c3d656778c7e0f72b3ac3d119da13a2b39c5d109d559c617b81e4acdf188431182fd06021a52b36ca5514b20f5452e4f3f879e0f342a48f3ea97b0feca5e53bf8c42188c9df5549aa921c3ab35c1210ba6049ab34c17b230d501e0bd9406aabb06e49aa955d033d50ae15b942aa9631904a58460787fa181a9b9c63d26e532be2e18caea5cf18fc9734db38fde36ca99ec7ef2679592632296488e6b1bd439a48058fd6201273bc6411ced582e008960aab1305ecac455298c4e54a25a2c0091689161e02a8586abbb0154aee431380a60c4a741c17502e603c47415667a69a03d2a9dc5592a7559963d480c8acc704d4090566185fe0aeab2fc57d08b5510e0be9442acbb095432a81acacb70d0c190565982fa1e1ab2bc7b90f4552c60dd94b0acab089c9975653894e4f32b28c48b1b750e9602483a4ac9f17543a8564d82fa4d1a9fac17b27e9592e3dc86baac930b3416756478dca1a3ab22c6b30d7a1e8ab21c2270f721ad2a41c647116e4adc1ed94830fed57661fd95d510e23644aec564184161aeab1fc20b2935224e4498310ac7b15243a7563b895a36eab1cd63925361a7c93956398d3a1a6c9355637a3321a748dc55d3a632574ab1ad05307f6415ab19c7b90d650c4e1148313040d58c60dd874cac5f0a14071562d8d3e1a6c8d1562b8dca1a4aa41c1b3290558a617b82d4ac4f010401e828503cd5896115847d0d6d588e3dc8724ac4308ec6dd561f8b4a1acab0ecfc30d363eea975c46104224baa2b8c4790ae254aab0dc69d238158666c8952eac2f3acc0cb56158dfa464a956c20b0476526a7fdc30f1ff5088e11192ac9e0309547804807a68205544038978874b0e9411295b2ac270c0472156118b661ae2af5c6272bd5583e1a082bca75f0b8c9d744878906121a479c39f021120f641e88f2ac1b12c42508328ac1714bc25883f2ac1312bc1f945878b0e1162ae9c1bb2ba5581e35687aaab7b033c04044a5894a15ec2b795bc894b116c2528458ac0b0dc412f560385120a1c01f560185f61de2affc36d02c1319e2488c671c754d168d193452341493e317924eabfb1fbc3f68672abf717ec0b255f9a89a517407f55f7a7165132afac62722d957ce31391baabbf18fcaef55f1a56e38a2a4dc1bb29361e3aaf0d5e10f69577eaef8910abdf05141a2834f040d57b601d8ceb0081313ea6d8259095a313a473c8e712d157ae319917eabd320c44b555e7838e57969f78930abc70a9489d55e192be23e42b355db8c7e576aaefd2d91c0957762c3845a9e4b0ff47924cb588ba32d41ed55db87f622fc45995d987b6339470255d78c8e18fc92655d58376214442e95d3830a55743c755d1819e01fa4aac33112a93cd60dd930e9e4b3c9479a55cf87f63fdaae6c1b30075572e37e86ff2485553e0e0954eab930ff41ed4e75807a39d401d52ed8c7e4bb2ae3c3fd18c9571613d8326ab870ddc0b055c180fe020c2d88148890f121c194548d8b9e5232adfc13501e156f6025953f0652126c22b55bb8c42369aadcc36f0dad1296252953ea57b01fc95e8084ab6f0aec1a580f0ab6b0bfc874c54f269922a6454952ea1bb4374874869d21b556ce0b9817700fd55de1fd9576ab63152428c55af86820aeaad6c3490682105a650c169194156ae0a080f0ab53093419355a78d721ebca2755a5890e050404255a3885e00faad0c1192b39567e1b48326aa7f11c4a9f559b8c3e566aacec345029156663cf9598ab37148c9cb84e6ab330d1c3e3559782ca3b3a72ec45b29a63972acac5f90bf61462ac9c6050c161462ac8c7d50f45563e1bb86d6ab1b0f54856558b8ba6057aac4c00b2795561e37486ceab0b02041a78082ab070ddc0b25581893e1b9c7b6557f82ea05cc077557d84f6038aabdc4e709d6168428c557989aa1b4a4a9c80712a508be11b822f064d55de1fe8fa4aaeb1b1c35c5573a5f64b644878187077e19bc38855718faa1d2aab7c4a708b6536422b556d87fa0efa6c4cd89043555ae2d085a908b155a62a98770aacf1a7c225485b90b63722ab2c52309cd5566aac8458aac70feca99556189ce556c274555f809612742388456a5ff0ff497f555d84163dc2aadc5cd0a6139462c08e512ab3398c22d55578aa6139aaaac5a10651554e34d861caaa321c46c894bcaa9f061c3848676aa9b06ec15281869b2f365c1df554b8a3638b286ec69b0d3e4372aa4c91d109d551e31f83fb2975551618781f8aa8706ec1fd8cb0aa831d4c3a74ddb9b5a081c6ed8324aa7f11ec194553d8b022d329a7d34d269e) (ReplayFast.packedGroup 6 0xe8459381f316462c06a03825e95cf05bc0b4809303e22b9cb618b2695ff05bc0b48b2d08ba00e40e98b2907962bf61db8e6b04863c3a573c87b08ba020c000816f02d22c84306809303e207cc591951b163e00fc2ac953701ce5b64592487b8c1a0be4049816f02d2082c1a78dad10f62cac44b807115ce180c0a0810895cf05bc0b48b2b12fe05240748007165a00bc59483cb076e3b4244bc1f102de05a40a294e30296039c0748b2f0b662c945968b33112e4d7c59348978e1617cc2f683870bca05bc3c587b312be259447c88ef09ee0edc720937729f518360b6816f02d22b94306887b869e01dc3718605029518360b7816902da2b9404981f102ce2ddc43d8b7d03e62de4a8d837104f6097c5ba860d064e0d2c5bd8181259a3b1a306c16902da2ddc17a860d16f6224e0c08ec690f7024c0f896c28fe30d141904721830239941218ee28dc701dc6c5465983e62de2188c6e3028907fe03c96a281273a7c0ff809300a6012402783110cb205a40b6816f15ca4b5c0008721292a181426d814b069e0d4c35c472182d205b40b78ae525ae00dc6759415074258440a5465986223a7c049804f0092014c02b800103fe05b40b7837325b6058c2fc85fd0ba61774a49814b291e0e841a980e116021e9c01e8afb15ea2bbc3c58dd51ede110457943119d3e024c027804900a607fc0b6816b02de05a45b18ae306e64b6c0b192d70bfa177416bc0e104f61b52125c4411edd088601d82f72d81024e049837303fe3a7c1c383830bca05b40b3816f044232ac104820704ee08a419382f705ae53941258aef15f600ec004939f16061e4c18887d1112e25e216bc37302da05ac0b78ae30497029c16b42219d3e024c0ff816d02d6059c0b7824b045208ac110959f0e4219645714721822257bc371d48f01e9196604983731d3e092c1158d4f05af362c2fe816484973a7c049837303fe05f41c7838b070e05b40b58167002e081412582d7014e19645b386e30626567c1938b6b05f60bdc5b98b650302086443d8865039219bc5b6802b000d1b8e1b9815c8cb3029c124c37304910b5e0ff8e9f0bda0e3c1c5838702da05ac0b3816f002e2b8c5748111068a0eccacf82fb05ee2bb457f8ae70302086443d887d10ca259c0e4890d0cd62c0457e85b30d4e1fc40a5424b82da05ac0b7827b04962b8c124c11102b9024e0ff8e9f02da05bc0b48ae504925b5c049816d03fe05ac0b48b63068a05bc5728e9f02fa059c1d9959f05f60bdc5bd8b8b16ea0b5c5bb81fd044e2de432c86e30cde19ac0dd8b7f171200ac67586a9276e3b049b7948f0e423c8a371c16d02d22e2c5bd85f30bda0e2c3718b8d26de2434431cb490eb51b8e0b6816b02d22d8c2fa85f3071e0e2c2d986a902962e24a5b86e10f8e24a4380943a8cb305b40b48b8b16f617d42f6838f0716005c32c81c910c621944b08929121a1b8c5c686a9171119660b68169171605bc572816b16c619bc3358b7f171200ac35493b726de523c3908f0285af05b40b5816916c60d140b78ae50bda0e3c1c58387002e060410c887b10fa21944b381c9121a19bc5c68b7f0b6600ac10dd3b70295024e0b681ff02d605a45b1834502de2b9474f838f07160e1c0b382c5002e016c06780d900ee53041d9959f16ee08ec17b8b7b0182086c5ba887b0302219473281c9038a19040d1893f0125092632c816f03fe05a40b68ae502ce3a7c0b58b6305ae08245be85f30bda0e2c1c38cab040e5b4c17d82f505ee2e2c5ba88930ef609245c6936f16963c52449c16902da2dec5c5816b16c617cc2f6838b11262e349b7890d12ca4e2c3ad8b4b8cd61b145c44893869e16cc3e3814d10d7142407a465982de07fc0b4816d15ca059c74f816b16c60b5c5be85f50be60e3c1c58b8f040e5b4c1a782fb05ea0bdc5c58b7b16ea196444985b30d521f1c5c487010cd61b84435875a912705a40b682fb05ea2e349b78783280a3df232cc16d02d22df42f6838707061dec1248b8d121a224c4af424982da05a42fa838f070e0e0c3548b890cd61b84124831085af0dc41b4820883ff3a7cb6396cf03fe0e541cc8f7f06e20da41ba820900a6012402782d725ae54b436a42d78be617b41c3816b02de05a458280e701d237640a58b25165a2cbc2d885b316962cac59987a71ede1c2c72b846109ee4f8c3d941ff82ce3a7cb6782f902d605bc0b496cd00020b5c582865903fe0d3c193827f03591966b63816f2d9e05a40b582d7160a039c024805305f25b7c32c92cd05a519660b781692d8e5b3c590816b160a039c59282f90cb2080c1a283b302960a1cb08c5b12c2119660b4816f0cb22c7ab6fc16f02d22c8459296dd92ae5b6e58f96d9831e19660c08e9685af000417c803305a609540d6c2d305ae19640d656d785025b5613d8204ada70824103827b069e0c9ab68d40705a55b3e1b98d4f02ba014cb66d4071eed5b1e17c943f2d8d4b5e27092d6ad9730240a385a709c95b2610f81d783ae064ab63cc0909cd5b061a7832704fe5b02b62c1112d870d149af56c1850200eab5fc34f00e205129b7c16d02d24dbc5bd56bd8eaa10246f950e985f243a2b5dc2f926995ae60dd864107f60f6c45a88bf25f64c64b5bc187051a0682acfc2f52b3d5ad64068d91004a0efc07c96b389da03d2b58c0ef01ea16b40a556af8b42))))) (q (q (q (ReplayFast.packedGroup 6 0xdd45c783b316fa268c0398029022e2e1c3c987ad1d850aae0b7816902da04e457289a300e6024c0f882ab00524edc5be83870cb10aae105811501264fec0b7816902da04e45728167031e064c1a5861f169652945bc81f316fa549c1d9411582de05a40b6813915ca268c039809303e204540f58b77055604dc1a2834b16fa2dec0f98b79070e2dd40c08e80870f00a41c3951a8557024c039813902d205b40f8811503d62ddc0b78ae51346059c41a83b32b3e4edc17b8b7b00562dd40c082ab16fd20d60498073027205a40b681f1022a07ac5bb816f15ca268c0b38b7d03e62de45a582f505ee2dec5ba818108230aac5bf802b19d60e1e08b93d2855705a40b68b7502de2b9400b83f511ce01045c4800925ad07ae1a78238839f0f5477a411582de05a40b6813915ca024c1cc83a7050209ec5bb8b7903e62df408a8072827301cc0b382f92d8e04dc0e7802700662d2c208809300e65b1c0e781f1026a04dc0f588971692059c17c8b4b006a009c07480e7020a04e40b483b316e6224c5c1812909b6229c06180e083d718cc57341cf839e5b1c07480e70be617b41c5838702de05a45928b2d16661c2c0f5817f0556223c47884f283d75b1c073816902de2c940e78b3301d22cb4385897f00e604dc09a809303e207ac01693b715fe2c84356c27f047107ae2f6838b070e05bc0b48b1f03d62c840c0888d0f6d07ae0b4816f163e0be404981f10bda0e1c11c839904ee0a0c59887b712ce1a646da8b29005e06b20e7d6c701ce01cc09b813505f2024c0f8816f02d207ac5938b21039e00e401786ad29aa08e4208c3990359073e0b7816903d62c9c59096c701d22cb40738073026e04d404981f10bea17cc00b8b29082220d4356802d039e2e2c02689570d622c8c57e8b2a8d5b1ab40ca441184720a0c13f86b116622c7c6da8b2b0cda24bc1db889908212c9e0f5807305f22bfc1b48115822a5b4257fc20b02de5b1c0b480e7164a024c59381f32dba2c8a473c38f071619b46da95e5039107aeb6380e901ce01cc09b8139026a0be404981f102ce05a4019803511ce063c5a48b4b03d604544498b7283d7059c17c8b4b006a00cc013810501262e0c26d832903d604a41b481ac83d715fca91857d03d62bfa449c169022a01542908b2f15fe224a5a5c3712b892d2601a8033004e03a409c813503e217d42f98169002e2e3402a804d25ae314462b8c5b18ba19b45a48411113224bc6da4b49876a0edc62c8aff89b61222473c2810d5a2b9c11c4897850208e2449c897076e2bfa306c8e70f65045e08b8006813b0da416d407382de05a40398009013a224c3068b4b019e02e4590823b04ee0d3c5a44b4b812607c40398009013a224c3068b8d02d205141a78b4a971b05a40738b4b17160d3c140807700664fac11c4893813a01cc004816d02d2082c449824b0696039cb4f81450b623632449c09d00e6002444980cf1715224e04e80730012024c30682f9171a051c0a580e91716035401a8b8311264fd41ca82d2971705bc0b48b8a971b16c42d6860d013a01cc004809302de05a45c18b8b92fe001a5c1c20b02d200cc01a818f07962cbc5b28b81076e27cc0034b8193ee001a5b2c9f1000d183604e807302d205b44d192d08497268c003409d80e6024c0b6816702de05a4022824b0c1a2b94069809d16f207cc5be83452b3e0c42306c24b041601cc0288045012605a417c860d01a6035404e8033006a0ecc449889716ca05140a3834b0b5a063c1e58aff165e0edc5b9cc6903e6317a5b2c0730c1a027417c8045006600240d683951bb24f540a54b2f9c8a08447764aff98da07cc631489798c207cc635460d82d205bc039824b008a18341a2835316660d2c57f816902de024c59381f316462c941c5838701d2255c5968b1f0e161f9c0c0888d92ca2234155460d8be617b41c5838702de05a40a2814b01ce03a42d885b3164a2cb45958b330e161f9c4b2888d11de0aac27b8181076e2c7c01c8b28849701cc022809302da05bc0b4824b15ca2c841a78dad112e2caa125c07300a2011404981f102da059c0b480d3013e18341a78dad2d7e08e46ec814b27f618cc2d983b3064e0dd43d38ae717062e045c38b8d16fa1e2c1254ae78066039c0ca460d80e60354028804502da05a45bb80350c1a224e2d88147091203a4290460d82d201cc02880450c1a316243dc639032518367208ed508c22d747684073812605a4306887b00e600cc01a8ae701ce03a40c7889300d62cbc62b8c5b16ca0f2c62c83b71d492d9626d81ff07420382597ce9704223902449c16910f61834039802715ce2d2c01980e7031e001c4f5889313c92b9e3068073004e21ec0498ae700d6036459782f9076605a45b281f316d727bc0034b6582d22d2e4f38006965f01cc573860d004e01ac06c8b2f16930be40b38169064e0dc45a44b2f8c1a01cc57380d900d6009c0b48395165e2d264f48006965f024c0f88b0095cf05140a383a10c0a0382039c60d00e62b9c57fc1470b5a5b2a573c07302de05a443d8b210c1a0be404981f101ce03a4573951b164607cc59383450766052c57f85b116552b9e0b4816f164a5b6c590407382de05a443d8b2112fe18345738b2b00e62cbc0738b25000e00b4b6d4b2f82de05a45738b2b00e616c443d8b21012607c4ae0959d072a) (ReplayFast.packedGroup 6 0x23249f78115160e00fc0e981c900162c2c108952116110456736806b012607c40b5816f2a36075408a8b0a827300ac1b981651dfa177403985d305f2073c0ae939f00d6024c0f8816b02de04e401680330072546c58b8b1316322c3c585800707aa046c02a8f57161a1b5422081f316221aac584413980560dcc0ae81650ba617f417c81cf273e025403580930bda0e0c2f2816b02de04e40a28b0f163a2c64017800702362c343c987d112e223ec2b2416785f206b20a2c027006a03846c5827b184e001c61781f3023630f209ccefd06e605942ee80730bfa0254035809302d605bc09c8b07184a308c07083d504f639b40e98c1e82730fd4015837302ba05942fe82f9039e0254035809302d605bc336810f25ae04e401f410f9636009c0708d8b000e09ec616811b186607cc61f4095828a3bcc0a2802b00d605ac0b78169160a30444e180331816025432e866d0cde306406ccc1b0d7e156c782409582d601ac0b4802b02de2c1401980d9006a30440878145012607c400b80950332581460782431ce21b9432486930d2e18a42ad86d10e7e504a04ac16b02d2302c2fa85f3071e0e2c0e3886110d221944b68881113224a420783d902d605a4605848b071e0e0c2f2816f1b6a306436386c3181e307412387d126821a74398809510322452087c14500560be403580930bea17cc1c7838b02d6059c0b78169002e0924013803301b603640878c111386302c60b82d70a9e17549e58329049e071c4348899081e0f4c25b856908f65432127c16b02d207c40cc9605181e090c72f4145805601ac0b5816f02d205141248027021e00d46089451028a3aa40b5816900d600ac0b78249004e043c60a8c170a9e00cc60580d901b60be4049838f07160e0c2f2801705ae093c0cc81a50556071a16bc65d0cde306c3a18e4285570dc4430886512da24a46da8c190d8a307473e9340849f05a40b589c32796305c0f89605181e397c0b3849104863c5c0258d312d1a116a124cb051dfa2c5a0a2c02b00d6024c0f8816b02de05a428d8073028a0004005802f005a009c5828b0f162601fc1b983d52a4239b40e98b0a828b146c039802b00d605ac0b48145182230541ea8ea883a708ec1218f13034b1954a4f41458056043e17c8373039e4f2c0ae407380560be4035800d07da0fcc79e83f50cae5a0c608402b82da01ac0b5816916c601cc1b9815d01263bf45b8939f02ca17f42ee810f008e05bc57180d916de07c40158b0116d100ae0b6816b134205bc5718007280e00340158b6d07aa39b408ac2431e25043e0b5816d02de2b8c069d2d705ad02b6319819281371924349407380d605ac0b6816916c605bc571809b00122684003406b80e60dcc03580ad0696059c17a8327028a034c0d2810f16960a0404981f12d8a04540b681390cb106960b185f90295051604981f100e65b141b9834b02ce0bd4193811502da05bc09c96c1007609e4155413980160b4a056c11500e6024c0b6816f04920e1c390817b028a0d140e98139055602b40034139834a074c0a2839f070e01cc1b98138834b074c0a283450e420e1c124811500e6024c0b6816f034a0aac04d865883a705141a283a104920e1c08a806b00e60dcc04981f102da05bc0e9951b055603842fe8659021e058a0e9c11500d657b20a2c249070e0454035807306e6024c0b681670622051408781d3049e20d4193424f86e60e9c17b841083a701cc390838706e6059c0e982f71d81074e19381d3049e06b2390c72100e60dcc1694835831e069c13d827900751c861c38249022a01ac0398093074e0e7c17b95ed06221c820a2d6b102890c4608883108e4300ec053809b02da19660c781a7834e001a208c1650bfa038401d438784920454035807306e6024c0f8816d02de002c004816502ba17f408882d3074e581407082ab95d62ba40f98aee8493059c04981f100e60dcc0358115069e0924169800b2d81092e30f86b284930e9c9fd8238822b01cc1b982f9022a0b4c087940684431364244411580e601ac1b9953102c217e42e98115028d04e605381ac80d701cc1b9806b05f204e40e7c17b05a504e6039837302724b4c0b2413980e601ac2fd85d30bb254dc08ac0e909c901ae08a816d02de01ac067804512f6001a035c07306e6059c09c80d900d60c9c09d815c80d7024c0398139049201ac03b811502da063c00392b1034f269c0f989a8831f26bc0034139822a01cc1b9809303e205b40b3816f044200ec57482f72a362bac0f98aef02220ecc96d8163050e177436a41158016549c03983730012057409a81650bf654dc09d81110bba174c77e939f0016024c0f885ed070617940b6816f2c0a4e9417a82f7022a2bec57a8aef16062bac3c981f30fa22ba44b8807d11f62bcc2208566822b00340b6807700f200ac0c781a7039e04545e18bc517922f2c09c8bc0839f05b45db8bb1176a2ebc5d6813988820f547ab411582da07cc5f18b99179e2f9c5f28181039d01ce04981f102da059c0b7816900e604e45728115027601dc06780d916ee092c005960516f207cc5be959f005205a40b68b7b16ee2dd40c78720849705b409c8169022a01cc023824a822b05bc0b4816d02722b944d18073022a05fc9fd82ab16ee0a041d9841102da05a409c811527f605bc57282ab16ee0a040b3834f064e)) (q (ReplayFast.packedGroup 6 0x5c40b9817509520a4c6608b9b18a630846628cc3166a06a42a3859f016a32e42e48db287cf0e8c1d680750d5e08e41d4818b0a2607b40ca86090c260ed424486b10d56026c3078779087a00041cd952103520a4c1f3845b05260ed43078613087a0ea40b983a302ea0af407884e30ca60faa1f3c44d07d213aa0d4c17702e205cc0ba8cc11736314c6108cc519862cd464587ef04ea0bcc2cf833f099a0d8c5b0933d0b7e1724638844d1971062e03a83a3075a541c11c409b875a0e8c11c83b50c1e184c0d4818b013610d41f38edc8317062c76e86810e3d06a600083ad074608e40b88173073606a40ca82b70be6160463c85668be700040b8817307460e6c2f941a987520eb40f681a91db9144e3048613076a01d424483a3075a08e422e851302f2183c0bb861302ea18a401e803b000e077c22884331dba0f9427546298d5e0034a35860f0c0214c46a18e7e8beb183c300871d09ce1d0429845f38646048473f45e584861fda289c3ad074608e428982b72afd144e289817702e605d4abf80f11b9613b49c280428a270ed4307817702e6184c0ba957f01e20a7c6e584ed0076010c00684331d7222bc48e86f90e221d4ca944075846a01d216bcc7906410a4ea168e2f07fa3d720cecc6f033a2cfc0488b28833b05dc0b88de080eb01d40ce845d08fa1abc35582d6833b1abc0ce817b285106763048613076a10fc24486ab0d621abc115823504161174300839b0be654842f2848b096e194c0ce8ee51dd253bc733419d887e082c1d483a3075a0e6c28981e5033a3c2c711948b08120fd43498f36833b1a7c1f18e072a6a0c2c465812525f64b642af8189030a0ef41fa869305264bcc333819d1e3d17961da860f0752184c6dd86d30c7619443298777086652742fa85e50d3e18a40fc830b024a157c6df92dd25f2232c27692fb25b21c740c483bd0e0650b47b9462990e621b49638d9125f624541de83c103121c0ca1684ed053e1c8c7b945f59dca3ba473394f11ded17ce3048613076a10fc2448075045608d4105845d02ee05c42f9932b017e02ec11d80111d3205cc0ba85e50d3e07dc439886d1b224bec1e0818509da03c474181b91c1d17ce22e86130c120ed421f8489046a08ac03a820b091612cc2f9823b07c63ba428985e48be712cc245845d02ee05c405c80090be63b947748e191dee1a7c32383fd263517ce245845d0bca381ca9a88cb25f60a440c445e587520e8c1d6839b1c463c2c796948a8a270ed410586010c260e6c2f2851285af0ed410586010c260e6c77d82d70a26002c2f2c00d0012519ca9084b71b75144e0bb81751ce90b5e77d82d702f64d74289456786420492289ce2b076a183c30984351eb20ff4a0581b303824c8c7b342d79c563bec1d483ad03ca3c64a4583f508120ff47b382d71eb11436286851306511266a978939259511ee2d9814c88230c14207c27f03d90fb600493ec871f0c0c037438b8b5a56721c3c3fb1b610e0e23092dc8623524408442d78c9a1a4a155c5cd09d1093e02880c284931ddc7219556836306c400581ee83ab1554b5641d3a88210ca0e3c28501c903ee0b482e528ae03ea0d6c62d29f106962a485ab0651059e1a687c682bb171c3f4827526f5051698887e482731e743f2411b8f3a531a08ac0e900dd043e2a1801d0cde1e14065409f899e025624485af0d6901ae220858f120600be47d8566805700ac017806b06e60be40e78009000e0dcc026953102c201ce2e984ea80d700bc004806b02d605bc0b48b0513864fdc039409387aa103a039c16b00d605a4015816f160a00cc605802f1822002404485f50bca005c0498c19012a238c04f80730e4e3b0416c409f85f20b5c04f8c17182a03661ea849880e705a40b5806b005e00240b78b05138601cc04a897300d605ac0b4802b02de2c140198c110bea17cc1c583830bca005c0d280d9129e1d6460d9341183a1cfc16c40d9918a103c16c83d52682305c3a38c1c812b05a40b5806b005600bc0048c1102de2c140198c0b0be60e2c9c580d9182a069404a82d9183a1c9c39f8c1b0cde1d6206cc16b02d2270c0b794451609027e4e1865d0cde036204ad38b00d605ac0b4802b02de2c140198c0b005e304404482f90bea17cc1c583830bca069416c8727268225d4472849907aa305c16b87430eb2306a049c16b02d2270c0b78b050bea17cc1c7838b0db219b43708007013e305408786d480e7511460a402f805601ac049816b02de05a400b8095005e2c14608803325ae302c60c866d00e63054a9692b50502303c606811510ca24a46da4115871e0e2c0e381c90486084471b40738cda05a40b585f50be60e3c1c58073183a36d4087c37505f224bc498889927de103c0e383d50332305c3a382da80e719b42fa838f07160e0c2f282c5022a1b8434e8927126225b49f79341038e191437d891b26320b3c72c402f812a00ac17c806b012607c41c7838b070617940b5816f002e0dcc0b2939f02ba073c2fe85d3027201cc0a28b0f163a2c6401c802f000e2c1c08d8b0d0f26059c08a810f04fa58140cc87d1038e4fbc4bc41158bea0e3c1c185e50dc2034ea5387d080e70dcc0b285dd0bfa4e7c04a80d307ea04e41b981651dfa1774039809500d6024c0f885f50be60e3c1c5816b02de005c58b8b1307aa392c7368f5b081e) (q (ReplayFast.packedGroup 6 0xff41dd447785b6396c027886888ab04941d1839b0cb20c9216dc1750526111422488d112b63a4c76286ff00a6022422280751d7218bc0be843f02e205cc090830b0f32380422380751d72183c30083a90c260e6ca8c86530c92195475f82db111e12dc29887771b35111e24886531d5511162af87211d250a4e03a8eb90c5e05d44468e5b0526111c2488eab0ca63802149c4451d32115475380751d721ee431788cb25f64b641e084ed0e4a0a7c0c4820b052511560be80751d721ffc31d84451d32223472d8175087e183c30083a90746184c1d6839b10c2546432a865328fa3afc3bb82db1d36079c75584b7037612449618ca50e5e335a222c227052724dc7494175887e01d475c860f07520e8c34f869b1d423b140be862f0f7238c4a8c87770e3e1c742848505057205dc0b986130c124cd42448f7480eb0ea40bb817307461c0414984451c7a01d499a82ba80eb1be42228e3d052601d4025817702e6026c04384551d5e3a8434f845d02ea03c427687031d4e0014000829f07520e8c1d6839b27fa51f423b86331d32505c0d981c10076384a23bc60f0c0218949a3863b0ca614c49c892f888ab111471e8075008e39fa03ac17702e601d4ad984771d4d11162228e5b1d2619642af804d05261c041d4817102e60e8c0ba82bd01e223043818c7909da3abc75386291d89111649c88e7088a23ec02d8293053e05dc0b986130c1205d407886f91d26141c44c8ea71d5e1224249848d08c22c4457983c1115e247438987110b3e115249cc4ed127d1116149870107520e8c15e8e93127e13b40b88173088a1c84029855f02420c7c762850711323a9c757862988c21a6c96e4445913224e437c893f052613b447d8089053e026c22288cb25b2243c38987af0c520f042838ea68c5311747b144459d5e026c0bc86010c26111431484b70c664d224a7c6271c0124fe0b9817501e239ea47dc17302ea239c47d80f092730a4c38083a907460aea47dc8fb1263226474948fb91ce141c75784ed00b6184c3048ea7091211841e088ad258e233c74980c51c2605c40b98445092202340478eab13e6304c6d3805d00a607bc7504445888a54d42af87211d41239e149870107520e8c15e489982e205cc44c40b5845602d2464c48b1259229e0b88173114d23062c18658914f0134090488d809e223244cc58300aa048a23bc4770135224e626814e815b089c056488f9d7e0b3474d488d82e205cc63c8e9290d305dc0b88259017121860be950490bf06e441ad3c90341206632281a08f0b06e40c347419c52191c42f465982e205cc32c4731842252c2254c4a9265901d60bb81732b6601d4040472182e205cc02981228e0705cc0ba850701e11a5e23a8b5c8ccf025c49f819e8cb718f4743462982ee05cc59e8063162506760bc862d268d026e0ce86290135196602681228c53195476e4293aafe39ea0f7c69f03ed067674d81ef0526082c7578ea11d561a7c32386291d7e19440ce4629859a144c72d804d1d2517ce3aa8df28a274bd4254d2b9059d07be0f78e9287cf048c19042938136194c76e41ef82e205cc1d1839b18f23b3a0cecedd013705dc0b983a3075a08e404d80b50c62377404080050c4a0674329860f0c264ff421d419d82ee05cc0408631000a18940008ddd07520eb40ba842d007619540f340b587ce026c1d683a30472016c105860f075205dc0b9861302ea02d40408001000a011431284a9033a00f401d84330cb6079a0cecdc30c76183c30083a902ee184c1d681ef087a194c14984b7033a399c7058e73299a0704a7e8b3489530eb41d18239013605dc0b98081000a4ff21f4d2f103ed0b0e0f28692816b026c1d683a3047205dc0b98081075a0e8c11c80471d9a0eb41d182390c4e011c76b820b075a0e8c11c83e70c5e189c00080471d92187c30783a902ee05cc3098175016a13b407882c307ea10f4219803b0366079c0c2884b1db6139c28d852d11823a3a161c3a907460b0c307877902ee0eb40ba803d03de3b6c70781c10812325c3848cc2816b082c1d683a304720f9c3138001008e0114764817702ea144c01e80b51c160704204874c816b000410583e7075a0e8c3138239008e0114764851307d2187c1f8817702ea00f4313862f04160e6c254852d2a4202d42048e1f0acf090ca4d40b58e9a070405a45138c1e05dc309817507ea10f4ae6874c89530ea40bb83ad073605d401e83f103de37e4a1b43e98c1e05dc3098175086600f4149874d077e07044558e271c5622dc248865e87cf026c1d683a3047252d40238ed28137026c1d683a3047212141d48173074605d4742957f01e2142415d409b81360fa402b8227041611740b8817307ce048c73f8ec902e605d428943e787d2082c22e817302ea113425483e70a2755fc078829f09da4fa2254c09b044e3a62228c4ed282d0fa604d83b50c2618246db41a987fa191c5ac409b81360e8c1d680750c12184c1da8489035208e21f3c92d1cfd06a60bc83a30736001c9f384510acd062e00f8af681370eb41d1807504721abc04d81792851026e0c585130136384c75a81bf1d3506760bb8171033902d630783a90ef205dc0b88e0b1c5e38d4719875516a9026e03a86af0752062c28986090c260ed424486b10d56026c307877907ce0ea41d681ed076a183c309843d02ee) (ReplayFast.packedGroup 6 0x2d860db81b502d60cfc3f582cb167520de6ce86e50d65040646c80f70c421c942da86030bf205ec002817902fa3a247458b61036a06dc0dc8fbf0202272c4f089d703020a843f389c712d6363c1aa8241061a27244e7952104ee0d0c11c84872b79040646c86210e4a06e40db81b51d163a242c5817902fa04c45328ac103020a8451a943d106e20ec415839302020d541658241061a26fc53d8a4d151e0be413b8343045e08e25b7ca07054a2d825b6c8d914ae299419f858b0ef60c5c712891f144625a4596883b00b604ca5b1c3430d7516d646c817b000a2d8c5b68b6f1b3a2cb41a185b50b421eac09391e5061e0a9452945b591b205ec07b85b50ada442a5b7c8d90c422dbc1088a23146a1c2c51685a90d752dbe46c862102f640fc35d85a901ed2db602d86030bf200142438085041623642c582a514ca272c19f8133107625a448f830f0d3a07e443692fb26112d8e46c862102f62d8c89985010e492d8e46c850301ed23666ce88d896c3287409889c496bf0014ae84b599be2145a591c00502fa0d04b3f48d9964623645aac6210d752d2e187906a96932abc4f98a4128aa022404580e1131d2cf62d384e896770e4c59bc83b28792cd65478a8d0e0a2a12591c5a5164500e601c93989643017402f8a2a91b32c843e088d896430d24590817902fa0afc9b383a705fe56ac11c4b338c461b4a46ccb2128062cd446c85b10b46276a46cc17906922c84310871d06020ae43808b330b1600141e88b2d0282020407889d713a61acc59b88d913a12cd60bc83491642188438e830105721c04599858b000a04ac0788b3515a62b042d193a1155a2cb404086b3166e2a8446cc53d076e23fc27b88ef11b12cde3028603006a1a1c21e4b2d8c4205e40be8b2c966b2014599c34902fa016c0bc823905060e9c15d87c116631884597cd9d0d652cb6359828304712cae00b80fe96530c8c0c74b2782fa2b4456e8901107625a448f877b0f160c8c546406b8b7612ec0354b2582fa1dec3c58323139d2c8e0bc93d527e60afa590c1790a02140c15f489182f2224258ec36d28c105de001862102f605e431186030bf64e5c51681770a9a152c2a78527146628a44d382d9144a2c74314803d050a079c17e8d6114461c8c210c709220505de310862300064e5ca62817b02f228bc1f885570842156451981e914062c8c0bb874f144a2c84397866b0cca46b47eb94cd230505de001862307e2155c17a817b05b20b4c1ba8176964705e40bd81e9140628cc516862114461c8c07a870915fa449c0e091589643155c5198a2f0c461d3c512872f23892c760bd817903d2280c337801f1637400c58cc2cd20512c5e0df8e16962709d40654b1187420e9c15e4b0f8a0e003a586ce110dad2c2e2e78328961300149a44b0784224c22582c21103112c0e091834506452c0631f8386910f0b340d1888705392bfe2d9835302912bf67d88afb854a3efa57bd027054a3fda57ac5d70a612bce2ea83cd099e24e2577c4e7291a13aa575c7c10e492ba61cf82fd2d61069e0d3818f124a2a320d3cae9034e07cc4928a3295d326a44928a4a801f003c2734ae78c8e4c5c3fb4ae589a21374a56456faabe15bc1944ae3837e4dca007c00f2ce92b860078b4a927f003cad44939801e3cfa286c00f0a19069600781a49263003cb4c48fb801e5a42473c00f1cb918d6007863491a3003caac48c1801e5aba453c00f2d1d2266007959e890f003c243488f801e3c02446c00f2c19129600784a490d3003c72847ff801e54fa390c00f2add08be007822e8a17003c2854713801e5362129c00f04a51c0e00793948cb3003c7b24629801e4f1a30ac00f19d9184e0078e628c1f003c7734031801e00c2304c00f19e115de00785768c03003c67745f5801e2b82249c00f19d111de00793c088ab003c30a4329801e0ca2193c00f064d1126007861f07e6173ca6b84e72b365552223c05129fd111603d8510845b08b4143887a877701340ac9480875b18f46ca43a98c363daa1d1c0e11b165b521cdc57909d50b6e3ea86510dad0a4e19a8d8e82ef195c3a441758a5a518a0b9c64d260105c64c4819b130904962968f3c816b18bcb25409b80a24c7203ac4611b7d003e00780751d72141449f400f92623abc007845d02ee05cc75384611c7a021c11a80b4801f003c4988eae801f01d475c843f02ea026c00781710f0e003c0ba8ea1087e026c30786010752184c31d81252b66011472d84472a6a233445b92b70caa192432986511d363aac25b8ebf0eee0f7c12182cf0e5e355a0b8c0052b65049604d8dc3008a56ca007c00f05b610fc0ba809b1d4201d475c817702e2184c3048e5b024a05ec32a87ff09122cea092ce5b087e05d404d8ea102ee05c41d6839b1d36097c1218b3716be3152007c29302fe0b6c21f8175013601d475c83a9075a0e6c0928003001e002474d82d303ca51b463e9519111d0a4e21f8175013601d41498eb8824b05d4750817702e20e8c092855f1b7e23543fe8e9303de0134a7643a382ee05c41d1839b06160c84703804d28650b6e71e81751d4210fc04d80751d720844149ce99265e39ea0bac175087e01d475c86010c1218bc1498ec5088a0b6c72d84770022002422a8eab1c26162422488a7119623441858e0125b2256c37f87970f5e17d427685051d4e)))) (q (q (ReplayFast.packedGroup 6 0x187485a905b05322d7c88280ed052a2942155c2ab09cd20fe1df85b5115a4b1c14881f88e9b05ec8c9817923060fd42fe84df09ae14c427384ed106e1d347eb8427085e46b4b1891c48e9b137c26b883709da05ec8c9817923060fd40dc874d107346b42839104906f05f48d081792306001410582110106416a419c17d23421ed40bd919302f2460c01c8003000a188c3de832909a24d8c26f84dd09ae107420d91ad1fae47140f481b913022864507846120b617e4b1f80828f7b000c31185292c111ed62a893b88f1705ec0bc80170036006452a8a070d1a07a22fcc24329f916d699081888b5b2b74560870914c916ae3108179057e0bfcb4545158c42188c26b84d90d1d14060bd81792236447c7d89125081206fc506430d9432286c3348a0c848309fc9cc4141956a0f5454f4133800600140be81590246030c090857f06d604061a38322807305042d586210b5200e408086ba807305042d08503000a16b4093803902f24422080c1410b5a16ac2d485a10202162c31083430a2a1acc596877b0f46016c12086c3026627544f089d3088216ec19c95e0826709040a085ab0b5204042c58337026620e441d88db12d2247c5568ab7088212ec2344241828216b42d585a10202162c56989db067238820a0c24102f223643108725007246040a08101007205f4274856d0ad60b042da8a8f0e162a120a0c8d9007205e40be911d167a03da080c30d0202050459e81410a0217e42b5814109d117e60be82c10ada13a2280c8d90072294c280856b0ada16d6187817923b5140646c8a5314ca00e4002817914be049c3d5878b23b5050601c88d9000a05e42d085ad0282294c09387ab061e476a0a0c8d90b5a272c2d485a10c4216d201cc1410a06050401c810102fa1404af14141807204040be81412bc623643108aea8283236431081408203236431081010bf2050607b8141028616c42d98b2d0d7517e6080817d09d215b4886410191b218842d485ab0b5a16844e581010b6b1ed435d410194be2994002817d14a61eac093878b23e100e66dc80390b6a0c3431081010b52168435d85f90f6b05f41a185150f460dbc5b645f991b200e42da830d0202168452f8a65067e162c529878b0f6a2cdc4b441018b6a0c3401c81010c4205ec0bc817d106609fc2fc8239073e20dc0f345f991b2296c310872514ca180c2fc805b090e1acc47e87bc9067236401c8a5b0c4216d4186872514ca040430186b5144623f410887bd94c61c14402468b82f205f413f868a8dbb05e40be868b868608e201cc30d00722cc20e3c303000a0214040827f00664e6201cc5b5061a04040bd8179050e071c345830300724e640f38aa1006619743448add0a860bb44ce83370b160a943ad8949267e20fc4178aad0d5628d2345c101050e05ec0bc868b0dca079a345c5b5038e0c344df82eb11b203bc080862102f60e7c17b830514f62b7438f85470d1644cc16693a728ba1d5a345c54705d60cdc2c5862102f605e43848ac10b521aec596805b25fa1b9400b81e8838f040414385b5061a18840bd8179038e19740f38397073e0c1409887070e162afc2d485a10d762c9c02d8b2c838f0404143830d11b218840bd8179038e079c18283030e3e03bc302c2a522b1071e08082870b6a0cdc186858b0d121a2c3de8a9f10661b744b28969105620ec0e38aab0d5628cc1088132838f20ec19b86050b1604cc02d805f1336071c00b8033137a1f9e17580fe8dbb18843f3891f157e1dec2d485a115a21e2c36e8a8c906716d419b830d020218142c585370a7a15145648abf137a229c2d4830315a22aac9cc803313361f1448f877b0f162a345aa83430a291f1602f93688f7b0cdc2c5890d106625a42a185470a7e20ec4d88a97060616a49cc8a93006620fc4c645b5820223642c589cb0b6a1ef44f087c50cba1a2434589df13a2150c41947c5820216d43de88630b42276c46c89cb13c20ce43e282870b1605ec0bc81e703d20e5c16f83050606005c59289df13421ed42a38965165f20ac07f486393c20a1c46c89cb0c06162c310817b02f21c944eb88fd0fce277c4b282ed0a7e20ac419865d03ce07a4181801701fe26823dec1010b6a1f1400285a50b5e1aa404289c70f7a084428a81271696273a3e2c28711b2272c2c5817b02f20e7c0f3865d0d121a2c4ef89d10a8620cc3e289e090670bb4486870710c516d6310830d165d0406080830d8b5609062d284e88203236431085b5020216a42d0830d106629944e58a07067e05ac0da81b70376090436ecb630a29090646c8a650fd6162c3bd87a30f6a259c4b586991b1e090451c86c50dba29825b6cb6d064120ce18681010b4216a42da86210d76162c3108343165a145402d877b0f461acc15282a116e204cc4028833155a2b4c46f86c50d8629345b78ab696e31884359858b13c2274c4ed87b512be237c36286c3139227545b7c24316e11456002817d2cfd0c3608085b511b22dbc0db81b511b2162c28a8a651396294c19f830d16e5145628a8a8f139e0a940984515800a168409387ab054a0c3c904851522312dce3f5816b16752dc62dd8b618976110424b410191b204045b082a514b52d8608088d901ee188439285b50b160a9453289cb140e0cfc38281b70372298c5b08a511c8e297429a88d90c06162ca0095371355) (q (ReplayFast.packedGroup 6 0x18840bd817903022dfc3929361136200745c34b7f860a0c1c00789a506020ccc4da897b098216444d982fb135a2d2c3b0876d0e2a03d458c8039003a26c426b8b3c92d7446c0df91248b230c1c18289a5060226ac17d89ad0e020e7c1cb8591000600140be87b906461ede145818e8b2325ec138816f02f205f416f839f074e26fc3f583390b3616444d3823900b61edc4b3896b1006363c064835d01124ac44d4459188ba1884b20400f86662d2c3b5876d0e0205e40be830506020c1c16f839f074e16445bf8a0714222604260800f0472280c19a826d1716283c0308b8d0e2a2e225c6c03901ea284c0a685410b2a271471c8ca8971700e4001862309ae0ca421e843b07860fcc50986150bb2175c2a08a1713ca287c2c68ca0801f0c145bf8a1106662604260859116961dac3b686211716003c5074b8b80b60c144c08301140e0bec504816d16961dac3b68701000a05f416f839f072e11740418b890e2a1ee43548a13064628642a0859514161fbc13a8b8a9713117431086b3171e28725bfcad30b220ccc5a5876b0eda1c04310800506020bec16f839f074e0e5c00c8989130e26445bf805b1712263c04184bb171a1c544ce86b3171f0ce42cd84dd0f6e10f44b383b511b611aa5c6c98702da18840be872513261ee435485410b2a0c8c4cc898b0fde09cc5c5c35726f92e26310800f89ae10f41e1800e96ff261c310817902fa08e4145898b06420c8caee8b7f131e3754b114b7f88ba02d2569c301060e21ac5694b7d83763fd2569cb4b0ec21dac18282fb15a62c645044ad382f22b4c7de81bb1f612c665bd8ad382f63eca2c8cb7d0c46000c1f7833316961d843b5817b060a0bec5698591163228244c0801b1f662dee1668fc0963705ec58d4b798c1a2c6c5afc1bb1ffa0fec7ff4b1982f605e43de860d1f7a2a860dd8fb28c1b3fccae78ff08b230c0417d8a6b14aa16441458a7e8b230c040be839f072e0c8419187b90ef629543808aa10672161454d85910c1a1592569c301060e21aa54bca11141a0f5450a47bd8032007c4c6433386020c1c4358b4b0ed61db401c8003000a05f4182830105f60c1c1cf83970f7a2df419989ad1356269454b871515a60ca4145818f06420c8ca31857915eb175c3d14ad38c42138426d86b2952f1ef44d8803902f605e415589b70652138426d89bb136619b41db924d202a06e491543338c46000c3b6876b16961ef41f7876102f205f418082fb073e0e9c1cb8af5047201dc02d807b16320c8c19987152ac1276e2a08545152d25565038a551396296c00f895486671ef45be862300060fbc38080390c421c9435984e108720ca40448333114e276c5698a552cda2dba569c80514f60a2c54749db8c46000c1f789d116be2dba199c4eb0bb22b4c40289cf13b60ccc4e14b19807218843dc86b309c20ca42bb87db0f452bd63b6876b16961ef4311800307de1d840be830506020bec1cf839716322de419094630b0a4f5c38a8af50f452de61cb839f05f60c04182876b0ec22d2c3b687bd16322dec2c293d70e2a1eaa58cc17d06462de45288a0714a6295400f8b7f170606ec58c4b8382f605f4b34830f200d2de65bc817b02f22e0c5138a6914fe060400f8b879ff20b347f64b8397060a2c5b84b8396fe06041458a2496ff05e40be8ffb1fdd2dee3b6876b16961ef4182830105f62dea3dec03909be1ef421d4b7b96fa14045bd8a0714aa007c7d74b7d8c424f6a5bdcb79030228941458a2696f328245bbc28b14152886502818114412dce166910496e3282400f8a6a96df46948d984091f9d2db60dc8fac96bf27444ec83d513a92b4e53d8ad313fe2a3c4f0859306be0cc4a344b4b8ed61db40018305060e00ec02084df16962d7c282843296c702ac9584b5f8072000c020803b09be1ef63de832896ab17542eb86d696971db401c830700060c14020803b09be2cf61558328966f26940cd89a892ab26ac4aa8a529663289403b89cc8b5f0e7c2d784d70aae0ca417d96970f8e1f5c3a886a70baa1b3a593ccdb0b2a333251ac17b05ee28d2592c287007205ec0bc854f06060ca437581e695d705ecb144ac18b8a172c56648338e120bb43ab474d82f60b621cdcf290e9a0e6c8b8474d8006001456085d90186175c2e68aeb0f5a0c2c3a6883300060014061823b03f621bc95b92c70c4610d41f791b70c8e38a414c891495d717642e68aeb160700140be82c106d62c0a575c5d90b9a00145924ac182f600140be8623158217342ec85d715d61b3c13e825f06d62c96094917095d72b042eb8ad18c461b5a560cac10c46000c1f991b69583191c5608aeb216a2b442754aeb82fa05ec41980050c46146c2e685d90bae1b3c13e825f06d61eb409490c90922319c55c8a830f26482a568c491047616dc3a6883302f6157c2e885d3263e559c55c89f506b2233446a87e926820b6440b92b70ffa25e453780970fee4ebc97a4ac18c461b5c549c5d72ce5299627e84e6946b0dd416a49498a9224369eb816091fb29cc1ea8a6a91b309e412f48638c4654243d1483f8072000c31183f128a2175441cc49f065120ce34f874d82fa468221ac8330f6a00e43a68329055620e40be91a10d3e1ed401c88330e9a0ca415584ed02f6464c8db864702f2460c16c83f5076a10d41df8c65107e3644248820b0422) (ReplayFast.packedGroup 6 0x1e2c00782fb0dca29625a5c5d900e52b6e00180050bbe1b140614a5982f229dc4938ac706661cccb398ada8f17005c08d806b001e00e4311830105f60c1c1d389ab0f16007c4c38a5501c6155c19483c30cba29643438a6094b316dc52c8a510c461b6413984bf0da6022405389eb0dc20d7ca2481548787155c3b8960b0875046e0358301060e0f0c08d89ab0f16007c4c384df14a92a6e0658b2f103d0f0e183830508c60f0a54ac98714b2000c0bd8005147202f40cd808f1f35118e001803b09be010208dc06b00060014311830505f60c1c2318a9525622a6c26f84d709ba02ec3678b4b0eca0a2c08d801916ed046e00280030c42046c0c74b778c42262c08dc11b0d652d2e26f830705f60c1403584630c16003c001800502fa0e7c1cb877115ca0a2c191898b0032063a54dc30705f60c1403584630c16003c1cf839716521dc41458a9a9653188431186eb0d252a6e0be8a9b003e1ef453f84e1295a0c8a54dc003000a05f44d8818f003a0c8c4bd84e129592a5618382fb060a01ac231860b001e000c002817d0c460e7c1cb85af0da61b5c3b884e109ba1f5414587bd16511d9e4da801f1529118e4d68b710032137c4c443c388c601ac435860b0bfa003c0018005072e1d941e186eb0b5e1f949df92b109be02ec24bd46302c1118e231860b0bfa003c001873d092e1dc22d7c6230dd61b4a231c00f0c160f0c3b886e7279d10ce80282a51fd90f0e31186eb0d9d01ae0078305060e0f0c3b387710866118c18284330786003c3b3877100d60c1c4d28301140e0bec504803902f20b7c19485b70b5e1a1c4938a150a760ccc07f8733104e287ca2385df13ca0d7c0a849278c461db62eb86ce8b5f000c2d744338ece0f0c1808305140e003c310862305f610cc3b6476780d60c041828a07001e000c18385570b5f010449344338c16134426986930ee10f0e0358301060a281c18389a5001e05e40be82fb05be0e7c1d3876707861db426a84d109a6133c25c8981141a2864258854504ea2a6a1e1c76706020c1450382fb141200e4001817d060e0e7c1cb8b4b1712010426f832907861f5c1918b7687871d9c01c8b4b060e000c1828b890082137c1948a110eca0c0450382fb001e00140bc8623143e1d4429785cd0866116c50b8b8b0882283c2d783c3143a1e8c07a8781220d2e2e8de82a522f92e260358301060a281c007892696ff14ac1944b4b860a01ac1808a07001e000c183803b124d2ac64c080030076284400289e5017602347ca492782f2237e7e382a51fa901ae1828307134a05b41808a0705f628241cf839716fe2ac450888df124e135c26e8a0f14321fbc9e7873d142a14ec5bb817d06461e843bd806b142d249e4d28ab1142205b4504817d141a151400d898109c2136c50c8a0f0fde0a2c505832106461dec0358585142d237e1828307134a2dfc5588b4b001e1dc4231c4630bfa000c24bd40d0a61118e32e8a11097226940b68623142a170429d86eb0da628649df92b10fde137c26b80891302283c13a8daf124e24bc46f87a91216125c23180c896ff2d2c1808305140e0bec504800f007205e41948b7f1712285419987332ce6287a5c4cb4b001e2dfc3b88305060e0bec1808a070eda00e419485b7134a282431185d90bae17344f28a1f142e0d7c5c48a0d0d0e1b3a5c4c7e913ca284400b816d0c42188c1fa8545003612f43498981087202240aa8843288e211447288a312ee0e742b0849696ff0c1c17d8305169600e419485b7002e269450483a70e4e1d945bf852f0e7a176421d8a1f13ca28341b0801b1302038c403c089100d2dfe01c83290c4659cc3a8476d80720ca431184772c9e1db25a5c017060a000c31086230a9a155c2a9876f141a0fc41e78ad396de0ff420191a88edb282401c8179065211dc2ea8a1f142a1ccc199d183054a4722007c039060a0c1c3b6800f066626945698591156313542688a5f93021d8600d8a0c8963188435b4333801e2d2c3b0876b0eda0c1417d8307074e12c452f83329537512c02d823894bf135426887bd10d512c6258843d135912c601c8329087a21ac00c8b71131210ec25880e290d705ec0bc886b1fa510f60bd8179087a2c6c435cfc703763f2221ec17b02f210f48ba87b78382463a21ec1b90879164679483288667003c26784d509720c1c2c889b2801f1d84310830506020e5c00785b7066628442e385c10b76287c50a8a9b142d0cce00785b70ec218841808397066629642e385c10b76299c52e8a9b14bd0cce1cb830705f60c0418287611696003c199876d007216dc194839f0f6e2ac42e3886a956305f4537828b16322a0c07783210232044455885bf13e921ae00785bb0b820bec18287610eda00e42db8329072e0c1c1808b4b06661edc5bf886b16312dfe3108a7514fa29cc54dc7e50f36138c39247b7803e00643db85c70b762dfc26f8b7115462a6c14592b314fd2dfe4c4899f132e0a2c959898a8f6f2a5426f8990887b06fc166923c8667000c00289ad135626d42e385bb138226e495987b6801f2d2c3b0876b0eda05e40be830506020bec183839f074e0ccc00789ad134a25ec4da84c10b2226cc5bf89a7047201f4242848301de10f458c8b87803a26c25bfc307001e0ccc4da897b098216444d98305134a0c044d582fb135a2d2c3b0876b0eda))) (q (ReplayFast.packedGroup 6 0x38b487e852d0a4644143b883290eaa18f46dc93e11f5a0edc20e8d709be7440c1da95732a8e232c6f990fd0896139cabd848b290d37e688183b509d213ac27695952b2655cc0d28df30d3e1a6c87c8f69220d37ce48895470c7a37c687e852d2209378630f8edc9bb30f7430e4dcb8dfe1be495347fb89221fea6e1d46327ae146c2768c6307f638b42218c649b7f1bfc37c92aa9b7310240e08187299619da6dbc25500a608126d6c2cd0be50f764388d9107ba366e28d9473077d362e34d927c9aaf1244973493b8c7a24423c8c3a1074e0aea3bec63f038224ec3be43d79a7e06241eb87909a630c7ca6d4cf188ba33be20481c128313396245845d25cd33164388d9107b633941de4cc390ba2154438880d1b2224241ed9677004600941de83bf0cee19d42e085470b2a36ca65ac9132bbe22dc65a493b8c2e07042018187109622dc40589192cee009401186750cee14e417980fd2a221a64416400b91f6002c31891a691f7160c47d84ea926b1bfc37c92908cc70344040400b8c62002c31391a8815f15b49ea400b8c5e002c6628cc30c6246943199179015e46b4296946309d6139c8d785790ada112427e869b0652004c8c486410376215c24f86e704763db2057c62f198a330c31891ab0c6645e4152863d0eaa198ca3184e7235e13b434d80af0e21198e317800b198a330c31891ab0eaa18cc8bc82a5234a187c28d85290a4633bc27484ed0e2224d449d893d261a37240c382c5059a06cc331918899df18f42af85850ada46bc194869b1222212497c890f0416117437395a699db18849e5800700a64142675c52d19d3004c22484ea8017002c662c63121f5002e3178cc30c6246ac3199179054a3314276800b0d3e1a6c8cb91af19af24dc18f85852c0d002e31f86211222187497d890f10e2061c38881bb038219bc8c48fcd07b6002c24893c52155331631f84e709d24f5c28d855f235e1a6c4888c6725f642ac0c381b303763b048c44cc38dfe1be48d591cb1983141c9eb4ca58dfe1bf49494c7d8cde59da638d1bf0a5a46c2631c3fb18c63812637c50927ad31b6a4980f098d70c3c9754c698c3a100c438967691f7160c02a88fa98c73424b3b4c618a9e03c2052c1350149317e32081bb2962061497d82991221317606a80ba98b30fcca6b847691f723ec2744c5784f64bda62ac37b2d51314e57f81490b4e1e9a5ccc5c31731086e1a385b3043524aea91816706a603da417c82f00ba24aa628cedd047131363ea86d081b312f406c4c3f82da16642114c3d8e120bb2619cdb5003a19b4af34c2f8bae04e2616d6a50581309e9a0969b048d30962de83610e5a1f3c99987589847006c172854501fd308619282c106d6081260fcb7321ed30761bc87e496131acca6a86b68e43194c3128b0900061c8260dc4a708b6114c0008b0908f211bc35193cd28a23c6c60cc54b0651305e1a383269297132c2a2801b05d6512a1c8cdaf12962c4a1c6d497071a0e4454d4c15860a0c9a609c50909cd304629e83b72705303e3438dfa85db0bb43ad4c0d8e2a1de2605c05f19512f9e3b183288d431a843124be5906203f25f1c35902a92f3e38a877490670b9407f453f8a7e20ca5e5c3070ab64d325e4c5a909ae0ca2222c4db08892ede2ad83070ee92e6639987ce971f131436f40d98b8203625c6c73d261504e61b78138962713345894b898a9e0ca25c3c775166f14ac2754adb86822a561b58326911f014c4474a21ab6a03c2493c6e50d9d237e14f96b28d2f380c31894dd09261a5a3dec4f9065118d6282863480d71924313962a801f003c794806a898305ec260876f8ece3f22260c17911be29421e1c55703931344194406b801e01ac01c86210c460c141838a590652135426884d308c61a4c0b8c03b10d5046e0bc89ab137626c43368af680771ef45c3897a801f0f0c01d806b10d600ec08d800f0072000c311830505f60c1c02085572d2e0ca43f0852b0ea100ee1e1811b00d6003c0018179060a0c0417d830705be0e9c32e8765007605c42608687008203943b389ad14a229ac57e854501de03fc095882d1662219c0c0826b0391130608d876f09811d9e1668fd6898300e4493832882e3046c01c876f06520f0c0018623060a0c1c0b880410d0e1db401c8767065105c60bd8fc880770f0c001817b060a0c1c01d8fc90006046c01c876f065200140b88b4b017505c603582fb256205c417d806b25622b6c18383050f16000c01d865d0786003c0bc830105be0e7c1d384c116661a1c5108a511476023c7d382a51f312886138817902fa2a540cd8a3f0a8a03fca25882d00b6219c11c8a2103912b6e537819b14851e2e59b89ac8787046c035800f0072000c3118307002e296419483c30f1625ec00e89b115b61a1c5c48003000a188c05d85df0d9d2e263118b65a5621b4a3c5c11b0072296419483c30f16005c035800f0006188c17d87bd15b61d94343876d003226240bc899506661cccb39899e95b71dc421d852f07e529662a6955687870f0c36c8927924e1d9e31196730d9d0ce61968339151d0f0e2fd83a70236005c071808900d6003c00180050c460c1417d830714b21dc41e187270ece2e2400f8b71153a2b6c36b8aa3014e0d849a18b7716c92e2604489ad13762b6c4e08b4b06c24d0c4d18b7792ee2114a2a4a598eca) (q (ReplayFast.packedGroup 6 0x243e055957c919709e40f2839704bd22be31e86f50eaa52ba0f7c21103dd223e17a82d5072a0aea427c053044e02b41038205032e3d7c13c8ada8feb0b3473b477f9ebe24fc102477d8d2e11d404d4735926e4ab4a5b47118cca1e3c14a93268d730a6414a83dc8ccb06ec304c91312224adc97d96b68a1b23dc4b9449b879a0f3c267850c893316c40784451a7fe197a1c3c63f07f6330a0d7c6ff0fe90496a558024814b02941fd9424814b4b3c8fe404980ae21a2009d5b701e9002e00580130c62459a009c00b014a45ac317916f0df2188430f95f50c6645841528125035e146c009869f0d3645948b9838722d214b48b887551b723f146d3804920961184224916304aa527cac081b308a21822224c1bb059a0f769ef8186870f1a7c8b2863322c2318c23084432096377cb5c9162835f18cc8b095f521e6187c27584e709da13f4ab989110d3e1a6c8b291730aee1b9c0d7916907f61df4aa18cb11f8a458c0d994f4835f139c27684eb0892003424f8fc5295a12648b84125801618cc8b095f50c2e190431f801322c633a48b440a58016187c0528edd22c10296005863122ce06bc27585750ad243cc27384fd06523c848b984ed0c5e45bc37c82a52bea0294ab99547122245a4320863d0936458c0929170835f002cafa851b0c5e002c8b786f90c66458415280130c2e02948b985811bce13b41c38c1b22d1029630b863322c2188434e916500ae02948b483fb0efa33147e295d5280e458a052c4a71b4e115c6788fc4802718bc005916f054a146c37c861f1c5a45a429691710c7a1d5448989111b7224f497d8fc51b92061c00682c5059a06cc0d791628017187c76e88fb0c5e004c8de86f9001645f45c588fb2be60f748d880a51096214442792fb127a364448e86b909da139c332893b18e11ae68d8861f077e4b2ca9783f518e2530c7e84665a7ae139c8e0851b18e2513c3bf8734814b23ec3108189030e07040dd8fd1231a02946d343dd91f657cc31f83fb0efa0f747e888510312061c0dd918d280e0296ac4805320aa08448cd4013801618bc05295eb0cca1be4009863322f618fc6e183fb230a0f74aa946658c664602009c0a52bd6002c33286b90a5a518c27584e7089213b4009800d0c6646148ba8fc70d36190445446b98c66460a332c0a52bd6002c317863d1bc2460435c91750cca146c27584e7089213b40068ae31f8d1ae631080132796413423093e10d3e223c8bb46658c7a0b346e4894512824c6448b81a30d3e1a6c11d9177296e46122dac4091b590f5e37e86f923910ea62718874814b35c4005862f014a186437f82950dfa1be48e591c928c64f5c2c2851b0a5a14ac29284ed0a0646d4332832920b20ea41c3848b23861baca5640a58c4e02946b8800b0c5e18848e183d70b6a11742309059279619841058c5f2322004c8da863f0d72551a2dad3e12bbe190431e91b5232233ac8e443d78d3e1a6c8cf8cd7239502966b8800b054a029427484eb27aa13b427e851b07ae199431385b50416232c45588b3115e364496c88b7261a24740c38711121e11841088c7d233246cc02995d519de462ca038fce98fb318c8ce8053126e08148e382550d36463c3238910921f415c63e90529197232c1df45b5831216d44288d9111970f0423096348ccb011c09a8e6902460db42ec8165065203449c98081041611749f443d789d213f427693d509d61884294852d0652199431383d690eb048c77781268ccb011c09a8e6925ca3bbc09143d787ae11841e09417116622bc986891d0312082c1088665233a24dc487470f8d36471a332c1bb2596464c44791a087af415c82d9573093218f47c38911001a1a7c67640a5854a05fc6b8800b0c5e157c2c283d70cca1a6c96e845d08c221d431380a520ae55cc46589110896190431e848b209e049482d40a58c42187c02393cb026a56ec972870f010202946c984e309be0faa43ac00b0abe0f5c6b882a50b0a199434d92dd08c2117431788750c4e15b42bc817f20ae46cc02381350e1e198404084fd04160ca42da80db07fa3f4a43ac00b0abe0f5c6b882a50b0a199434d92dd08c21174ab9954711962444829844b0c821984245918b0d4a21d2332c627238e55cc332962d00a636dc8dc877d2a863f64a0391949b6f014c310888f1b4e46547ec96192ba9199646595471222112c8dc86410c7a122c8ca812523990f5e2c2817f1ae2002c31784ed09ce146c38783d720ba11846fd91b918c6189c8e343d789da139c2c2856d0af219941eb852d0a460ca4487c6e7093e37cc7b643d78d360a946b8800b0c4e0f5a387c4e70ada15e409a8e0d01e25244ada81030652036c9b3939287af13b427391b30d72191c8c7870f20ae11841eb820b042236dc8ce470f826a3834ac48a208d734f8430e83b707b9199634d84ed09ce146c1528d71001638b46fd866527c2212422e846104161984829466580161a6c28d8e2d0ada15e42af82a50c8218f48c591b70a4a0ca437388750916133c22588cb25f6243c0c481870416199435c87af0e1d21d630f86d329521b3c11d91990f920c3c43a4dfb89da139c2c2856d0af2187c296852306521b9c24f8df98da637ce60e8c049ae323ec005862f0c3e43fc88186f91bc20afc87a82a50c4e44046fc855f0af215b42c291070d3637cc27684e70a36) (ReplayFast.packedGroup 6 0x2fa419a81810b2a171c25d81c51dc600ac43341c586ca1fa418385ed114a219429981c52932219e0cd8bda8bd709ac1328cf4852705b418387171916005c33882e9052637146888dc71a921f9c19a882b0bd90a4e0b683070e2e322c00b867105d221dc3f3882b0526352c6e68d13066a17b2149c7e7106216542a0816d09760a4c43e8d5085271f9c41688670a8205b4174829310fa345c0c085eb038a1c040cd877305f6366243ec7e90b8e17da43bc0431a2a21f4410c05b01c217c60048040852705b441885f10fce374468a836505251f9e2a087e68be317c43f346719ade2f446b98d6d1ad615040b682ef0fd212ec234c5c70b2a17dc211c83101fd0e36220846880330e346b78bd11a6a35cc67f8d6d1ad615040b682ef04ca0d943f484bb0b8e16549d889030bee2294483890b11ae503c19788e512ee1f4437d8019168637fc21c805b011211a45b084431042245200cc265003251e21c6c6d910ee108c1c6826b0ce10e3668a8b391a2e33d46898d110a82006404784bb0b8e16541c64671866a0604440888b1ff23fdc7f98671124221c4a0e8eb6911705b4174818b0032222c2a08b57167e2d445a784f10fd20d9425d85c7114922067f8922b037e483a211cdff00b6108c135887c884705b41748d151a2e344c68885410fd212ec2e38595084521fe41580fc90fb0ba419a8181043a21fc43e945b110237442a080fc910305b43f488a106ca35346a48d4b0a82165425d85c7121521de1748bc1175a2fbc5f58be904ca0d9419a81810fd222745788dff0872016c044821d10ee21e4440939d048e2c5c77f489d89760994174816f011e0184b328cea8bd70ba419a81810bd5222e174801916ae2cfc59c87e906ca0cd40c093748f833ef45508fb08ee30ba45fa8baf17860d9467546738ca2322c1d38e4309cd17b63f48365113d17ae44587e6881b1fa49bc42158ca20c1c645830503a62e6c38b863b0c3e1b6435f86a70d521af436086530caa0f240c885eb0a9a17b410a8cdf192232746428cdb04c60cd46578ca705f6092210ac307191617b464b87170ea6085464c8c8d173a32046688ccd05d6098c19a87e906ca227c153c82b113908562618595054e08546718c871926327c66987e906ca171c5a942158b2a130c206821507aa320c66c8c8f19360cd413182eb192908561db9281244e4a0c9258f430ce6248c9869319042910362e085c319b108562ca83b7098639744838185118a061c19a8215081a0b2473b42a78b2a0edc2618b95173e2e445d28b931746171c13183350fd20d941ea8905114a489c47782a709ed17b60b68b9f17422e745d183b707aa3d022f5c3071916325c38b87770ee2526416f87010f820ca463f84c30bd62c9c0b4816d0bda2dd45cb8ba1174a17641db8e57174517ae3f485eb19be2e941db8e071e86100c7a54b27898616dc64b8c110b6e322466f8c91193a321419a8263164e229264bc53d0a8a2e82593c595199e329c2e68caf164d31fe2db8c89199632646468b9d199232046518cd10a7a05b425e8263066a32bc3f488a5199a173466741d38ca2322c2ab86a70ca6074a182c6510e2e187c14386a90caa0c125cdcb9b0d4e32da5cdc651060e2e6c6458cbb0a8205b438b85950d7e1aa435e86c118fd322e38a95688e2f0c0438b8772860f156c1838776860b0c140cb81e698ff31fc65c8cc71916325c5cd85c709761fa41b28b5384c60bac5a94c958fd20d942e188a4991332241b0835d1929398e2618c118b2a304272fc33503023b8272ec5950a7a241c46d88fe9cb7483c90a83fb24212d4e19a88a48317396c0c58b529cb7007400c8bec9683010c6a68c91168200747e78fd307f63f326d1ccdf0336368a66ec1b90376403a659c6f9054a32ca3e9c3610fa51436286851e999f333c2c7859519b9333e667858d1995396600f80fe9caf170c3f483610e663d449d84e518fd2170c39993b09c970c0438b82ba8f9f0d9c3e74b5996b22402722d075207e41e463790609c8318542e68481127138f62a5854d2d2938de2eb96569c6b14aca568e3389b20ca2717c46d065138ae80583b51fde59a40bd900f03d210dc0dd8e2787f62832712c62f2c45388e32081bb07b91fce32187f29c4319244934411856e4cbca1584110e45387e3158b0e9c3304d40774d09877e342475b4e1780a221a2709c4eb09d214a4707c4ff065120be136882e9b63594c329800107d62f2422b46198c3236c26b1c3fb1ac6558a705c7dd0f49381e2a095129bf70e5c1cf83229be7134426f80ba9bc3054c31286570875377e1fd8d9b2ac537262c188d09b8717647774db98af22cda41cc4af1071243e26a890e9b6f148c1944da78b9a16226c9cadb06ee04826b8c2b1064d021e04386bb27662bfa0ecc633294211f411a92e9095a10e435b419383b2064a3c6c4910f1a0f42678c60b26fd33be13b94a1047133b62e994888b43195c29684eb09ce0fcca6b85cf0b424e5c1944ceb84d60cd41c94ce9868a0464b5345218ab2155430586030a42122266bc2e501f91ece3d98cc3a7c613ca658c36b0c1d315e01a8c56894b012c25248998682226263ec5cf099e0ca2638c5570ee9318e2ea893898bf154cb1e4c1b872a0e8412f4ae38ca231324a2c49107b52506a6096250d8e528249dc4e909ce15a448ec5250651)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aec3d8862512be19e44b687770e4e1f3a01ac4d90a66168c194857b0b9a174c2bf8c7d0bde179c18087010ef614f42a080350f6225944b3896911de200c41d84f5076a122402d89010e2e5a7c0ff8bb5170a2fe457c808d04da032238bc9d91882189460786872a2d00d61808dd31a5a2b2c6008c0f1bc25a7c01a8017189620bc5ad46a18d4202d431787b90d6a136438e87170b461f4e0e983288f6716642cb8c4a8ee713cc47588f112da25a43d88c77073a37f23b8c62f0f721af435a47179c4a0ad431787b90d6a1c74180965729a20dbc10146a18d421f6cb2b46a18bf618bc3dc86b50e3a389418087010ef6173433986250cf254643bb467395762b2c517833d0b2e1eca338c01f0caf220480a81bb1ff917fe9b5944c87d7195c29683ea8bdb15e419445eb8b9a14c430185888b670ff4a99458b9442139a27bc58108a5126e82382a52079075617f81d488d30fec31f8cb48097012c0bc951f27f24ba2233c6330749108e18d832687670adc07b438d8c7a100ca6787f286b704d49c94305859a206217dc5ff09350aa605d95c3017902c60be8053063e52dc003812901620aa2095c81125b201a41e0812b29910aa61bb8ef8848b06e40e0913084371ccc3e942198996240a0d8c1b103cd08560b7816b162904c638581308427084c10a85970b32311210ac2131886167c6f142138b2a166c2ce8c4884071ba419341f3869a392a0e9c54d09cd006600c81c5838a555c0e2800f181a139a0e2c00f007215346068b3c832303e452f8ab081e70a1c0f3402b801e092200cc6a10c3e194438b8c8b060a074c10a86730d7e1a9c35486bd0d82194c32a83c903220064015816d05de151400f81c503e603cc6808d071a0a0d6c68140f38e2e322c10c801f0a8a0bbc0b680f304061fa41b282131a36348426185c7043622944838337065a236c6158d0f0b663cc4ad0805b071a34a210dc3650fd2162c2c7859d1a5230acad08aff1a1e044cb508c5b288e0244a2a42138fd215140b687e728b620c41c98337065a084c68c8c291a1612f443e85b32b42163468e4213876e165470382a9223d080e68f8d2b076e450489681bb223d03ce2a2816d19161c5c18380f301fe209c414882d105620c44b688d7270223141018d1f1a4a34ac1db859511ea13dc1ea8701262a34ba101c3650bda0cb410182131a163434261859510f9084e3f482131a32130c2ca88ff120a016c2de8ce91a45084e1a984bd0b8e21f43e885950b1a1dec2348d1c84070d4c68d8d211a1e130c2e3887d0fa2163c3bd84691a5107ce0e287171916086400f854505de084c0c08e5b0c1a086c1228c8b1b4637b417d8e430ee637dc3e183d5064e0da41018dbd03e64872122c33502da2cbc2f64213803e1514177816d19161c5c18382131aee36146be84c30fd20d942e382450766108c43e43b38b16163c2ce8d83187256847988d6900b60cbc0f98d88848b1fa40b680f301fe0d4c413945b105625b41c989050fa20cbc2c7877b1ad211a46c14213803e1514177816d19161c5c1838245104e20a4416882b106225b446b9381118a084c079835307660d942f6832f08ce35d46b284bd10fa171c2c687d11af21dec234c1191859119e3f484c30b2a23fc43e890500b6359c2de8ce91afd0ece6bd8d81076e165447a84f707aa1c0498a8d8684270ecc6bd88ff00c6084a1d9c5ed06760cbc10988ff1aea30d46b284bd10fa16ccad0858d1af1091600f854505de03fa10ec4bd0fd2171c72e421380b63cc461b8c3b186a0d943f48595076e130c2e3887d120a241c45288851186236c10988f508ce124412241c58e2e322c10c801f0a8a0bbc0b681c5043a34f469d8d371a720d6e3f484c308d1087600f854505de05b464581810c1a086c6a98d5d1aaa130c2e380ff0fd20cd40c0882928b620ac43c8ceb120a08741ad858f0b3a016c6a08d5b19d230c210dc30700860cd40c087e7105221e4410821c838b15140b681c48433007c2a2816d04d609940e2ccfb19ee33e46798cfd0fce130c2ca883110f900ae183802b04d609945d3402b99161c5c183802b178e2eec5e68bc3174e2f1429e82e90fd2130c1db85950b8e397c10c8e5d06c20d6c0318bbd177e2da417d83b28057322c38b830700560a4c70e821b03022ebc0e28bb284372f5c10d8bd285272204306840907fa48c210dc4c3076e220410c81c503022f645ea87e90b8e397402d806101ca2bb20e2c595098614f45d48bb917620ba43f483650b8e398c15488a48057322c38b8307008600ac5d48baf17662ee45d882e9098614f41db85950fd20d942e382191cba229402d8337065a03845b38bab0012086a015cc8b0e2e0c1c0158bd717b22f4c5ea83b70fd2130c2e381c51cba08667768f0f03763d220e2c821008500ae18382e9066a060472d819b052607145ff8bdf17ee1fa41b282fb0056363c9ce8e4311d221e410c8bfc8527066c0c0833505d20c1c5fa8bf117ba1fa41b282fb00561dc49ce8e43118e21e45f9821981b2090c10c41c58a7a0c1c26183b70b2a3bb49138ef1038a2f845fd82fb07aa390c60141c586ca325445285b70b8e2fe42a6853080330c1430f86510e2e19cc354819103a6322c35383c90caa194c36086bd0d7e0854183863b0f5e1d4c00c80170ce20ba42f5829317822eb45f68bef17d6) (ReplayFast.packedGroup 6 0x6d40bd81790c460fc4020803d050a079c17e8003000a0b344f689ad14f229ac52882a5124a19a453b86c50d8628ec0618a6f0122563243ec0170c461d3c41d81b50c4205ec0bc918322fe0b344f689ad14f228242e2853b05e603fc3aa88272302511c43e828503ce0bf438f879b09d521f64f6800302f600140be8989278628ec1bc86cd04f202ec12f4879800606cc3db8041036a00e43da967306511ede0bd886b0f6e21e228bc51703691ede0dc87b690f305ec0bc886b22ea06fc8bf48778c42188c34a84dd1bd1219e0bd817910ce06fc0e090cc90cf05ec0bc90cf0372434a41dc1b50faa1594543817b05b20a5c539482182fa59a416691a08f9f18840bc834b0572507c15d4771a2c6165e16691708acb06d43d084ea8a2f05ec3ea82d8836b05ec0bc87710f9e06d456682d914e61cb4564800f0a2e29740f988770f49145e0bd82d9051a29ca0dac7cf036a2b043b8817b05b21cac402883b10ce1ccc41087010a2e1e7c38a8a7514e214d42c6856511d613ca2b2c77b11f2159228bc17b05b21cac40288670e66165c14f88210e02003c01c86210ef61e8c3928a7b0aa6304c08495a1135a273428b95e929ed165e39983670e5620140078ac102f21dec52886a103e61c643808a7b14e2165c4b887d08b2f14d42cb88ec90cf05ec16c872b100a003c53e82cd10ce299c43bc6a10e32139a433c17902f645d41528c1f1826464241dc7cf0ee205ec16c872b100a05e43d281f3107629f454888658516299a41dc7cf0ee205ec16c872b100a05e43d281f30e6629a4418c29114a1208600795570ee9206689082a52295204623f83cc8e571cac3978a7c900b2b7c3998a788fe30bf435047e789c21b3a3e0c0030c461f021cdc39b237d1f061f885590f811f7e15287568fb315dc27547cf8ee2518c8b8477382f605f41b58c1b064106d63b8817b0ef627e450082d913da0d845cc8973105606d44d1823d8a76335a0dac771140251cc4fb877313f21dec0bd82d913da0d845cc89790e661fa40ea89eb02f60b644f682e102f205f475e919323060a846c791a1047a08340da89e913ce27941818cb08ee727e4500877102f60b644f6873328e627dc3b987a48f8300e4001862329ae2c2c1f94773800a000c5b5817b05b227b40bc828b13d645c438d82bf01da048204ec17b01391dc63118749001e1d443b88371039d167e29a859f15311dc631187730e921dc43118c4d09a61b9400c47b38c420f345578aa3158600d61db80348ee7188c3a887730f630dc436b47738c461d2400781cf0ea11dc63118749001e1d443d2873b86d2073a38bc17d02321fc2378c4d5007d1b864c2808d14851a860bc95ae8b3f14f429b8aba85a3128c19442938b3616744f0424984d6103210ac2f5039d062e3f787ed15ad00d60bc817b052600d40e081b9249900d60bd81790bce4052018c7010ef61ee4712862f0e3a0c0401a834900621aac141832706aa1834350831b06de595c1b688990492173c26986bf1cde189410a8c512882000c01c805b06520f0c372855b0a9a1d7c0d880f100820fc403b818b14d610f4506418b8de21b844b8859f14262d0455d8a71136e062c16846f182f6287c53e803b16f11b863e8839d0b8627e22cfc96111ae167c47f8aac849300d4018862f1c4a0d243dc871d06020a0c193860d049108763128c51141e28445098a0d143e016c10e46a18f72382a306c37906d61e92124c62f0f721c7401886e51c4a00d41a4830105060c9c3ee86d70ca209222f3cb5f0c1900c62f3803127f919e613986e0849f43dc5b690f480fb002412740318f7218bc359871d0bce1da435086791c4a00d403e83010c461a4c26b832908aa00c46dd44558f5617443d2407d8ed219743dc862f0d660c04380868108aa3804312936d00b601ec243807d0fbe1e940188717100a27244be89d50de2277238bcab715b2267452686f1811e52fa350c03927f919e62678c7d08ee595a339c16902de2c7a018c36b006117be7cd8fa503763e622f3ce250c5e1ee438e85e72c26139a2f3c7b90c5e389401a83490e3a0c042f383270fb21e9456d8ae28bcf00d413b8ae2848b1f04122896a8b3f165c3d8457f8b96398a10cc16f0a6e0862286c03f179513d62d185cd06510a2637286b4806b507401a4203a36e46fc24890b483ff1ccc286821a806b02d431787b90d6a136438e8e25060200d40ff85a304060ca42e887a5068208543118679268e1dda101c62f0f721ad438e8e250e021dec299854d04060d043d286bd0ce61892101ce250c5e1ee438e86b5006a07fc1808203042b39bc15c42038c5e1ee438e854d0aae156c29980b50b461ad471283010e021dec3b887a52b42080c19386bf11322b6c1b682891bea37dc6938d591b9e2ff46238deb1b4231cc19f82630b3e0852144c7b30ee5085625e82e51941080e130828704fa0a2410187b3042a374c6968c0119c22d6c62582ef003e01746d4421599861ec2101cdf5042a37dc6938cdb1ab22ff462387eb067a0bbc1b2947b123d07fe180965729a20dbc1a08202806b02d431787b90d6a136438e8e2506020ad43508533006a595ca68836f064e1bc43ed877706521cec01c8624806b1a842f385e30a66389415a80b50c5e1ee435a84d90e3a0c04380877b0b460ca42e885d30b9a00d46fa8c731bee)) (q (ReplayFast.packedGroup 6 0x28646d7892f28b6308a483c17b02f2241a57cc17b000600f40bc86210c461a3c0f4817d0d66240c35b87bf18a21e440778967848a259a526c5470b76199a24bc17903e6003c0158b47092e2e3220dc02b0bb200e42fa841b073227840b2449782f21c640f9889f01e1106e01585d90072152c19484d709ba17d40018621000a188c24b8531083a106c57280bd05520ddc3678a4d185e1aca578c9bf16b22682526d3d70b0a05ec0bc81e904f600143d58127191629341938aed061203b438d82be95db03a40834ae5805617640af939f1dde517a24bc02b0bb200e424b427b8056176401c817b05b209ec24bc54b15ca0ca213dc02b2a6205ec16c874712020dcc16982f905ea03bc2ec80390e86149419493d712ca1884408959280e7000c31184a107dd00aea31827b007201cc19484970056001431184e714ca154c72a89d302c23154aff839506ee1b4439587a518a61b5c35486a7010a5a7446d906895c705f41908345068203ba56cc62102f605e4311939903d20a1c3474ac9802e007c00d8a07130e0a149cc4a218c4628843684ab1939a28945358a711312132c2cc801b105d2ab64d089a700ba25ea550c16f02da25ea533c6c5017929361a9889e94431aa414186010f49278600180050c460944a1049d382f65a0a039c0730055271e31186ce936b25ac3b0c03b13021d844d2499d82f605e4122496b8c42188c34a817915fa298c5038a550cde3f924b4c9ab136e268409889be92cf18843118695000601040bc89a5140e2834186898100362bda4b2c6210f721c7a4b0c6230e9e258453c8a5114e21c248ae496182f62dcc8c9495fa36e0cccb36492389f60ca2485c74905b1125e1cf83a702fa00ac1cb817b0c46125c2e985df0f5a0c840ac825f1dd5125e0158397092d241e7c68f911f1520163d28e4f0f4509ee373827b100a00aa474c17d0d621e943d1836d023a596a46dc8e911b628aa482c17d28ed240e31096329203044c08887ac900b188c2fe86d10d9e128cac1472b8e562014564472b8e562b343968a7291f323e456b866d153d23e6335866f153917fe17985fe91ef05ec0bc901f16fa400247ac4cf096123c633588b0834f000c00281a691df00143cd879d024d236e47488db138d23a6477805d11d123be4be806113a523b64c4828b131523ae50c8a091416281c3f79514806b18841e8898f131a00d44c9489f8226227a474c98f11b72c840318982918f2c8449948c59306006c4d3403382f605e4142803303c9024e29b80929143016ca7e489d800605ec0bc889c913f04443d5489d860600f40f447758f6e26020dac6eb0c1618843118775277e4f940da84d1111709e4369488584ea066c1718c32906f05ec0be862309aa050436946e1859653a2333cb610b1e4c4a17dc4a30006001431180bd09c21b4a06bc4a30006001406b427b8bfa00ac1bd849681af094406b80bc836b1bac310817b02f2188c9f2868f085e0792015c0030c4606d4015860b29ae0bec13d800f0cce1ddc8db88850a7242d42bb89e9106e134c27086e0906f05ec8c98179230618843118b330916133c26884d5290620dc349884b1d95221600283790d9a21f459484d708ae10d243ec00302f600140bc817d04f2079462e825e90f321e44f4808f12fd21e6048808d130920ee0c889a48d13003c0bd81790d1203ca3efc00309c2137401f456581a22c2213dc2fb005606d4001862102f600140bc862304f637cc29c8e5509461b1405d868f01aa47143db81e9061909ee17d802b036a05ec0bc817d0aca0de412f8e550d9a09e413d9183232642d443b91c503762794508808d130115962b282fb02f6199c16c857714760a5c51e46678faa06d22bbc17b02fa46848c98243216914e6001800501721354061451d89b21b4a28bc5930b1e274a17dc02b107606d4a3184eb0f421c9c0bd82fb059a458a20fc621099e134c35942fb82f60b64001800513da29a417d8a6f0d9a135451d89890172022c85142fb93da0d640bd817d083e428c04882fa883f27b42e28003000a02246f9815514d6210429b83d511ee147217dc08d147626241bc814184f6097a015c02b292221e40da402b836a00e40018623005605041f8841f18b105063ef81b50a2e00ac17d865d10761884311888b0d2a15dc0a085390ccd05062bb87df0c4200ac311888b0d1e06d428b82fb107605ec43e8141231521f616691b702831b0c0a04667836605ec0be872f05ce46848c991b70eb20b2c3238947288e17fc4d189b10b8a0f540aa889d0486199a2bbc7df0056197428b81b502f226b453c84eb09ce1e6c2bb8a7b09f6299415f8a510e0e249243cc0390fad10d621a91be8fbf06d401c95570faf1f6c19442fb8072188c3eb8be70e9d00ae28b81b50072188c17d802b0fae0ca462f84e68a3f000c0bd81792c4d0bee41d851702f605e443c82fb03d228244f28a1b134a0d7c29c82e70a3e209c07e451f8b8a511c0a842fb82f60beca31916285f7005c43c86230a2e1d3c41d8003036a05ec0bc887d110a471444583f1008200f48db828503ce0b7c17e82fb0a7603fca2d89510a3e27f43ef89ea85f7000c00289b107aa0fec4da91ad220a176c17d451f8b8a14ec07f88272662147a44ec155278602344d486cd13692216442888b89d61ed42bb48858a2e21e443e883b0006) (q (ReplayFast.packedGroup 6 0xe41b68ae32b39051e015889f028e138c3d187ab06f62b8a0a3c02b0a9200e431081472b3a14643d58e4107990586001803d005600e4310817b02f203d439281492b3a0e841cf87a503ca2e344da405d8006106c01e827b00561764310800500ba016c040807f02c203bc1dc84830e4a1aac07782c304c209fc0b14483805600e431086230a920ca424084d92b261c7c271800f0f46090439e86930eed0ee6002805d00fe1ac404041638c46188434980ef000600f40bd8179048a26945048a19141a260464b82e509920ee20b0c00500ba01fc04086b10056176401c8161092e05742a4848306510576310817902b9058601585d9007218840bc81610f56120c19488a70a9a0576078871d057d0176015803902f2057402e81610e320afc636816309c61eaa0b1c02b0bb200e40ae817900ba1c6415f8c6d0a920ca420d8003007a166c0b1827b0c4205f431181f30d2a1b9c585803b11f23f2c48382111fed05860be8b1c80bb106c13d802b01de058402e87bb00620b0e001803d0c4205ec0bc862305861a3c0b8881183d20c22161c62102f605e4311800f0a9a0b0a3ddc0ef083600ac2ec80390c421524194871910221462161c2c30ef11c6601585d902c6082c0db405d81de057420d802b0bb200e4310805d0a920ca426c83cd09c6146438c871f0f76241462a87ac8e3300ac00285d90072152419484d309c6000c38a87ab0f46299c9a5405d806201740b1820b04f6106c55882e501de0584001803d02f605e438c839706da0dec0f287a50d4e236c24d89548e330574370d4e1005505860ae802b0bb205820b8c003007a18840bd81790c462b6434a896682c7057401585d902e2058c0b0c39902c116ee07780390652133c20f8af912061b820b8c05d02ba106c13d802b0bb22894001803d036e05c4501859b01de16ea0b8c1b7130628a4265854505ca2314015803902f209c40b882bf18da512c07f854911b620b4194869909b236d451841b7805600e431087b9006202d435a85491c6505c651488c5000600f40bd817901de16ec1228fb312ca1d745bd416380ba0574001841b007a00ac0bd817902fa188c0b18c510dba03bc1cf87bf03ca1e943d58171171a25ac01d8a5e82e300ac4b280310a9a1cf44538b290eed01760ae8003083600f4550827b005617640bd817902fa188c3bd89ad136225ec4d0805d134e058c4d582e1066e05c462886dd073e1efc4d781e5137e0d5c4d287eb123e09c4a3d417184c209fc13b8283134a1e2c61989ba82c705f40bc802b0bb200e400180050692241411c83990f2209dc448828302c600c4a688903017a143c63e405d936225ec26589a1000600f4550805d02e2166c4d2803b05c606da2cdc03902f605e417e8ad903ca1e44448871918d905c64bd89a100ba09b44d884cb000600f455080ef13563e1401d89a502e24e641cb839f001e058c48289bd011226bc3f680c9100654520b8c3a1120a0a2c4d7415d8006106c01e827b02f605e40b8800f092e03bc0ae89ad12f626844d582e1066e166c02e8f850076269434481e503d209e44dd865d13520d7499e459b883605c424b80ef00561534001803d0b35057620d8171092e03bc015854d000600f413d815d0b37166c5a387b90dc3003c001803d0c42188c3bc85bb0d52090434945bb800600f40bc8a291446231457e459b8056176401c854d0652003c20d86210e7a23bc3bb8b290dd6090435a449782f2125c15f871927ad05762ec80390a9a0ca425c800f000600f4550815d14aa29444e5898715920b9402e81b79c12166a0aec00f000600f40db815d13a201744c6415d8bb200e42a683290416236c26784d9066a0bac07784b9154225bc2a285bb003601744928b1913aa277416582cd0e7a05744f145bb866a25f44cc89910fde23b408e89970b2616ec19fd389287906de19a82eb01de000c01e817b02f20cfc4b78f85003e006c4c0897d03ca09840db433f866a0bac0bd8a6b13a2263413681b79c7240fc1658c7482e3000c20d803d04f605ec0bc817d0c461dec0db8171067e2b640f48287073e0bf432e8c5101de1b844748a9f136229ac4e8898d00ba17fc81f48e984f6106c3bd81b702e20cfc001803d15b20bf40bd817903d219740be82870c460e7c62886e1137226f44cd88e914c609b44a549b984f6000c20d803d0ef606dc0b8833f15b20b7c17e817b02f207a432e817d050e188c1cf8c510dc225bc0778543162a2ab44d5828b135e04744dc8c25138223bc5788707137d2c560bd817902fa17fcb34903f0422446a2ffc2cd0bfd25be4d6898912de2732492c17b02f205f4b348fed04223e323e2c2cd2bf11b860778003007a05e45198a291446269c4628fb1054a249219fc003007a2a8450d8a09141a26944c089c50fda0bcc00d84cb0b360cfc501459b82f60cec136805d019a1b847c6433f8d521aac50e8a0f0b360cfc3e2891e91d3266c4ef805f00ba2aac3558a3282e3000c20d803d0c42188c0d9869502e106de001841b007a09ec310817b02f205f4311868f15f22c2c01d88f9120e400c8078ff7036e084458b88e91b6a2c5449489bd135a4e2c166952491d309ec53588e914512c5e13d8a77146223a658d87d511d12c562a28db5125e516c07f4b0b82f6000c01e81790c42188c34781e9141228344d28981061a) (ReplayFast.packedGroup 6 0x152c2a7803d00e61d84310854d0c461a54299817b02fa0fa4b0286c70f6e058a178c761130a28fc52589a9140a09c426582f12895106e015806f0a9618842a686230006153c01e80730d2a0174002848b01760fa450288790306106a1f4c17b02fa188ca90860d0fba0b5635486ce830728fc525866f14090326001854b0a9e00f42fd86210c1624e42a6817902fa188c03980c90d2a1d84245900907de38aa064c0030a96153c01e854d0c4205e40be862300e61a543b0900f011633747f7408b94222814363830c80e705ec0bc86231c7a07a2037c05f04160174015851b0072000c310817b000a05f4311806f0f5e1aa40398355019208eca9083791bae0dac3dc848b0bea17543d6883f0d261a3c2af856f03661d4c16a83e915ce11540c1808b24dd1156045929687d305ec0be96690306022c92c42d582f605e40be82d515ce59a40c1921285ab05e40be922f243a060e34f83e8819300ac01c86230da61b4462685f508ee4efc267890281171be41529549030501ce03786a900ba00ac01c800302f600140bc817d0c4601cc13f81e7072e22742fa82d480e7022c03783510d52017c105805d005600e4001817b000a05f431180c906aa548436986d1189a17d43cd807308ee00fc41f88e7099e02042748149191603a447c84550ec223dc58d9029201e400c34f93ad0a250d5605d84b505a10326045806f0d52017c02d805d005600e400186230ef60d541cb87dd0da21b3c3dc86b106d60dc42fa85d50ef21eb401f883f11f20ca425c84e3006a1ecc13880c912ea200c34c80cd0cf2007454e40c9873a1f344fe872d13d9022e03786a900be016c02e817b02f205f43398981143209d404582770f721ac45078b8f29fa1a640449521256258141b5936711d5022e50c84cd04ea01744f2877b140a022c064881b12da511c288879b142e16fc9dd4511873a287a037c03905d20ca437382e900de017a16ac0bb2a421b4a141c7a30e2e1e9213dc49f0a6101be31084870d65017e02e8039000605ec002817d0c46017c35586b105d201bc13d8329083e02ec369860d2a4109ee037805f02fa05e435882830d5600ac2a4854d0a9e00c413d815d0f2207aa13dc0030056153c01e854d0a9203d413d406f82f205f4140889705aa07ac1a4806e850700ac2a58282892f149c19444839272122222ac8f908350ba601585cd15e90b5602f86b100720a0426d86dd08aa0ca213dc96504f50a0e015803909ae185457a832884f718840bd81790c461a3c13d406f82f2017c355802b0c4205ec311860b0a9215342a7854b006203dc347806f0a2209ee0f4896680df000c0bc817d0a3e00f41cf889680bf05f40bc805d0006001402f86a905062cb436e81eb072a0e7c1a487a50d8a01bc96b86c3018501be3d287ab08aa0174001800501720484015803902f605e431184e3006203dc5c6806f05aa1b9c37283290362153c2a595ed136901be07b803900061494194806f09ba00f456c87611f5d017e0be8179005618843118b0900be1754369426190f227d44c8808b1485017e0be862302f21884359835118a20e9c13d8903005600e402f8329034a15342a7854b15f2004c0a6405f82f205f448186230c421acc1a88c510f2209fc130839900ba000c584800504f602e410580390972182c241965b0296125c02f859b0bfe0ba44bf8999130e05a41ac87ef0ddd0ba602e8879005600e42dd83590116272451c8a4914860cdc17485f5267a19b451f45bb80ba00ac01c89eb13ea17d42dd828b2d7627b2377c2e9065a1b8699d86de8bff27bc4c5808b1479166e0bd817921763e5c0dc90b880bf27944c08a05141e28645038a0b138a022c196859d00be24ca24bc003005600e4311803f0bea1b4a241c17902fa188c31086b306a231441d38b0900e6288220dc8671f4901ce02e80050f3a1e6c094405d80e6161402e412f9052516c99f8951025e272c4ef8c3d13ad0176015805d1d190ee6194854f077101ce02e939f00e50ee607080df050a18a20a0c17b02fa0502039c05d0056370c3d6405d805601cc2ec805d06f6252213dc17902fa0d4444b405d80ba02a431180a70dad01ce02e80a70056176401c82fb0651017613d802b0bb200e4311841b00ba153c19483b915ca01ccab88530877300ac2ec803900ba153c1948003000a0ee474684a30551031e06394bf103a2a7455e8aa911ae23fa1dcc1790056017420d854f077220140f98003179600fc6d5800f120203dc60681e10c02517a1dcc5d906f60ee408dc73d0a61017602e811b09060d2c01c817901da052415f871b113d120e0bc811b00ba0d2c241839700620aea241c02b0bb224321dcc5d900720ca4039816486db1884311966f2d09058e0bd817903d226945048a1b061a0bcc3e290028107001435486a70105046e0b1811b27ad051e347889c823701740b1890106f6051c1a9841b04f600ac2ec81a506da046c0078b8c8237000c01e862102f2188c1dc868f161600ec47c8af70236298a1dcc17b02f21bcc3778811064d046e001803d0c4205ec0bc86230d1e2c2c01d811b15ee400c2ff8a5086db1ee40a3416380ba051c0158aff02c603d4370837b09c61eb20a3c05d0006106c01e802b0bb200e4310817b02f2227c0b085490652051c38f800f02c61e9496d873d01ae1ddc0f28b2882c7)))) (q (q (ReplayFast.packedGroup 6 0x29f2155c841108a20ac4bb839d15be27042a380fc849305e43c8805d005605ec0be86230ef616dc2ea85cd0bae0ba402f81630dae07cc56d836b04be1a9c017c089005e27cc5578b770739058601a805d005600e40bd817d0c461dec0b085f5055617f42db85cd0bae0ba402f83e702c61b5c1b5827d124e1a9c193825f00320b7c044802f0492295a017c02f070a0554421884511ca25dc3e88ab916c22b52017c9f513f6163c5b08441005e23821c2c169070a0d9c1af8ab915be2b5453e84bb0cce0be42a389c0849327cc5158aaf141e05a419a836704910aae01581610a9600e401a86210652135c26e86b685031c2c2d6416182c21ba41558161074e0e84140802b0072188c0b18329005600e40bc85fb0a92153c064801302910aae0b083a7050217f430583e882c30a0401581610a9e0aac1cf83e707d1117e001803f0fbe115606a883688371b4426986d685570a041558160881700d431086230dce1b3c178c4cf0d6d0aae015854f107e0bc41cb800f061a14c417482d50556539c0748ddd2b290c36311957085ab0174015800502fa173416a42f18056188c1f483270baa175c02f82c386d61b5a0b0c281005605e4311830d02c2004c2a483e90baa175c02f83e7152a1b5a0b0c2c305020c34193802b07ce000c1f480c906a6188402082f1006a4f5c0b088230d750fa601580390c4620fc194853116521f5479c43e785d20d1c02f43e386a60a0a186c00f06110bc601580390c42152428c883f079a138c3098e350a62175c43142c3850200ac01c86210fba0b0c17885490a320f3427186a70f450b0e00180410c461b3c368890f05850bc63ee83970502188c178806b1e710bc63ee8397072a017401580390ef64c2c1788149a7ae0522140c05d005600e40bc86230ef6391c1868395072e1f741b883690f4a1b4436b805f0f5a134c14088a718120bc49eb8f1c861b00ac18683e721d20f8c07a43e7800605ec7bb804087c700ac2a4830d02f65aec07783e309c60b640028869006a00ac01c862102fa188c3a3852b2b22542c194835306421b9c09a86cf013e1ada1f1c621161d0c3601580390c4205ec18685490a320f3427186131c6a0b62186c00300563024020830d0c42188c7238695058a146c0bd8179079e26745038a1b14262bf438485012266452c3039142861b05ec41f852705b10bc631083cf00060104311869502f605e41228501140e28344f28a1f271a284c4e28afb0c0a102c64b81690b960e742cc8e7885ab0f9c02f4281865206942a7801284ef00ac0bd81790f220bd4447889905761d1c1a687a4846f05e415f8a5708422aaa067c03f0c5213545c440c98a92153c0bc80f10a9a00e4001862102f6188c31486950a4a091460f8a088117152c26f832880bf00ac2e69678806b00ac01c8623006a017c2fa854b09be0ca42eb82d505d101ee4f68a6f012228ea02fc05f006a01dc03d802b0072000c31083cd0116036c0648237019e147c02082fd04ee03bc4b295b084ef000c067808b0082032428f82f7006a0bf416f805f00ee01ec06d8237002e082c01c817b0c4603c415583290a6609dcab88c1e84ef016c5988a6d135a29442ce833725f9033e02f80350116036c067802b0072188c2a783290baa0ba41f486a90da508de0158039001e15345bf8e428193017c01a808b01b6188401580390c460324347854d043b0ca40b1c5d50ed9032602f80350116188c01580db00721aa41748e3d0651022e0bd81790c46022c0f48241001e5a52045c05f006a022c48783e901a200ac01c86210c46032434986950d52153417483288193017c01a808b121e0fa4068807b0c420f3403b802b0072188c0648a0d141e058c72485d7065215242a6854f01e2284c06383b72281058e02f803500ee022c06489c502d6243c1f480d100f60a04015862102fa188c35486c5046e1e8c453821c819300d448783e900be034403b802b007205ec0bc81630d521b1417487a30652229c064416380be00d40688077005600e40bd81790c4639242eb83290a9203262a780f10489022e01a808b00be00d403b807b00ba00ac01c80030c4205ec00281790c4614e406185d5065215242a6854f01e201cc34a824501e218841e68a13141a283c1db91411f6e100c259913e81170a0431184392af2038a037c62102f605e431181e90482003c347403580ba000c0028035047602e4015806f0a96153c01e85fb0c42182c49c854d0a9205e40be862300e61a543b080c902c6031c354808b0e3a1aac36b83ef08ae09843ea8f9d1f423e7c7cc8fa31f4e3ea41fd81bb0d3e22ba0b1d00f04863e92064c02b00de153c2a58003007a01cc3b086210a9a188c34a805d000a00d411d80b902f6400c7cd8261018e022e015806f0c4215342a7854900be00e400281790d521b0c38e86ab0f461e9404087172b420e5c0094035800600ac037854b0a9e00f42a6805d0c4205ec0028623006a01cc20d86950ec2022c80140c791f20c3201ac003005601bc2a5854f007a153402e800500e6106c01a808b8116060c47c86c701760fa201ac41b005601bc2a7854b000600f403987610c4215343118695019217ec30589390a9214cc02f805b0416017428d8005202a0bc40b18089017612b425986c7203e406c1f18ae708ba117c063803482c709dc001802b00de) (q (ReplayFast.packedGroup 6 0x11cb31450f88123d12280d4d308b211e419444cd89560ca225dc69d0d3e4a32259d30d2ba5126e61082068893162c07b44418ad20ca221ec02b0ca61e1a210c403037e190c48c8e4c883706e41ee440d8aa22302069c0d32a21102e1fd880128ea59da1f4c1c1030d0f9e2d2892a87c70d9461343bb8a8230fa1cec64508910e4e1cc8d92870b1bf4443433d8a1e4aba190c6f50cb50c3626988f48163161405842e9894e36c20ffc5c303fd06be34e81ae85cb190433242d78bfa0eea087c4cb021d08de276823685ab164ca1e42c389da167a15dc6491c790aae319884e85031bf46df426b8aa62f3a124c659288508763249694841f173cb5541b78b4631f20dac551179105de2d2959882e31d3c2eb874a806f137c01b962e82db05e432c8006824b100c0df812525d9058e9e487f682c3153419441498c822092086c6210c46147c07dc6c70d1d032600b801b003e243c56c898080ff01744d189b1136e301c4e0857f136500d617282f314f100be1078d8e805700bc01580350bf606da015c02f006a00ac05a405f82f605f402f402b819200bc015803900fd032601580390c4608742fe802f006a06da03fc4d9065213d471b405f86d654e202ec16902da268a017c0c9005605ec0bc8623005e01742a6830d2a4e0bdc15d405d80be03ec064805d050601fa02fc02f01f6032401586230baa058c36b868912ae0c32017c05f01f60524064805d005605ec0bc817d0c461dec0da810d00fe0a0c2db85d50b9a0ba40b186d7050e0dac12f86e50d4e00bc0f34149872a0f8a086c02b0a96153c07d80c9000605ec0bc86231c7a07a408686cf0a3e00f45b186d0821b05ec06481790c4600ac01c8e3d03d2152402f828703ce0bf46b0814881f7017c064805d005600e42eb87dd0faa03ec1d3839f06060bf412483290a9203d40a440fb80561f540da810d019228d43ee85d700be00d402e862102f2188c0bb85490a9e152c0098ad9057e05c400b851f064e1a3c19583530d8a1eac0b0858501f6445411bc2810b5a1c1453140fb945a27dc53889b7148a0d7c13180fa82ef00e4311832904d605da0dac00f261504363ee817d00be0d1419087170faa00ac2eb805d007204341d3824904de0ca2086c7d50056175c06480390006188c3008279050a0a1c36985f515b200f42a781b480bf00ac02f810d0f4208dc137c54909d106c60f386c30d1d0436311802b00ba032402f81b1021a09bc141854b0a9a05c40bd817905560e5c15d42ab819200ac02e805f04de0a0c2a5810d036215340b8862302f605e415582bb9c7a079a155c05d000a05f41cf82d6850700e400180050c460ca413d841b04ef05ec0be827684f7128c3f38354821b06c402f80c900ba00ac01c800302f600140be86230a9e0c0c11b810d06aa09bc59286d104ef0dac46c426f8056188c2ea83e705860b520d8c0c900be1fc4015806301de06c411bc0c900ba00ac01c85d70fba1f5413783288363001406483030066000c01c805d0056018c1aa82370362138c02e800502fa188c3d18123068e4d7c3b995031e7106c6002800300720174015806301920c0c0198355046e05e40be8623013a138c3d18123068e0c843b983992a0606c211bc0f101ee0bfc35040638a92318202fc02b04ee01fc2a7805f0a9203c202fc02b04ee01fc2a587ad0f4a017c064803509c6018c002886880ff017c01c840b0651018e3108039000a188c305854d0a46149413d806309061a9c724807e80c705ec16c8179057e018c1418a8480c700140428179057e08dc0318a330842288a031c17b05b205e415f8c1f14a22734031849a8507296c1458a7084f7182c0bd81790c4612dc36b86cf256238f40794277819200ac02f803900ba00d43ee87d504de0ca431082770a9213a43cd86b484ef00ac02f803900ba03243ee87d504de0ca42a4800315d6153c078800502f61b0c36280c32122307c03d417182f20afc1d38285050e05c2137c6230c160924135c6ed04f209ec36942498c1600e4001817b000a05f413581b5907e14c20bbc17b02f206d40f341618fd61fb456e40c9805605e4001805d02c20afc13b80c905760d3435087ab0f4a1f540bb854f072a09243c8803902f600140be826b07d105de271801281930584124817904ee1e4402e802b0072000c0bd800502fa0e5c16f800f05fe0c3431480c904d659bc0bb826f0f6e2822137c169006a0d7c3db8a0d1406286c4d285430fda03f4a2d826f07260cf41978a1d0f3a282a137c26f04c628643628a0482ef05dc4f2426b8bea152c04583290a6202ec26e825f1ed905deb3787b68193000c0b08249007200ac17f862900ba09dc007830d05be1dec06485e302ee27944fe8a0113da268c39685c706c21f344fa89730bea20ac72c89f082ef00e42e485cb1572287c53e85f52cde10f2064c00302c2092401c802b05fe18a402e8277001e0c3416f839702f21e4401a862102f605f4311877b04d60aac1c2808904be1b4436b84390bea134c63187612cde0ca42a480c90506020c35394930b0e2d2425b8177124a1e2c3b38a0914d629c41db8670870b1dec0b0827705be003c17f838504d7058417f805d04ee0b7c0bc82bf006a1dec4f389e5140227b44d1826b06c205b4206833d065e0cec4ff89ef13861e7c07684e8870b0aac0aa945506be) (ReplayFast.packedGroup 6 0x2a2c3558a890b1e131410680d3131508363668a9102fa05ec9588c1b09aa315c57081ff14fe29a42ea859f150d034e015817d058200bc3638a8b0d562a242c7845d0d9a2a441b385bf256200e4a488aef09d220e42fa8a7f1b66034c1fc84050a861e048fe8a8d151e5a4c9b8826a83ff00e40018623065212dc2a7855907e103ae2e7820c805f1c5c0ff800501d6115c017846f041900be075800508b600bc16a421b8ba21b5a106c03904075244194402f800a03ac22d845703fe188c10186cf005e136427a42038ba252442d8402f805605f41608a87000a000c075845b19da2dac0b4817902f6306c6778a270c462a4422987e906ce29a43a88733043620848c9918312f20834163802e81d700ac0be82c1150607fc01c862301d6162438987c10ba22a1c548833908a629a43a8873304050ce607580390056162416ac5d115a103ae002802b02fa0b04001870916d62a0c0ff803909d6153c07585d706520b5451e80910072153c19480030c4205ec0bc86230da62c942d784d909ba282c3ef8867079a0fbc53f85e71f490b562eb800500062dac541802b25621b1460e837915161cf40a0887d151a21dc29d898a81d707fc275854f005605f41608a8915060014001870916d6172401c817b15222b441b38c1b2562114c534866b12e24cfc08484e90d0603ac07487c714a6273c19c82d48cd700ac0be82c115121f449a087810e4e1cb45478a8d04d613a229dca0b011a219c335839088a705ec0be862318364ac449886ce83ff114c015817d058200e400180050c461c5c0c787191512162438985d1150e2a4429d86d70e1607fc534471ba1524664248919a8e3300ac0be82c115061c6c2af8719005613ac3118b0c8e37157c015817d05821c2c38cca6902f645ac3b890a3092254048b4470b82f605f43854717805605f48b2830f22e51c4e01580391b4d1c2ea9396048e13562c74684ea8e0b124436546f382f605e41228fbd1f72389c7db4453800a116c22b857508a616c2376c7611f29114e00284570072114c27e847d18d9114e00284570c4205e4311845309f6139c2a687230e3a0d3415c86a716c9114e0be862300061ed41f7802b08a61414305817b02f20afc37684e72cda154c14586ef05b2549c3a4837505a60bdc02094df0ec22bf2377c8fd14dd1bb6229852502f60b640bc82bf183e20c2229c62300061ed41f7802b02fa0b040bd8a7f15061bbc22983d5150e149437646ef8c1600ac0be82c102f613ec1e586ed85b2307c53446ddaaae0ca207dc6210c4603ea34cc00509a21a62358c00511a11aae01580390b9e1622266ca8315721e0c55b445382f20afc015817d0582141420cc81914a5105632a817b0f0d104e8cc92e521510f9611a852a87c31d24b008750879724ec2ba84e88757114c24e84cc8287141c1d583cb0832105428385290796104c1f083e51c260ca42d381428d4b138405e44939e76124ca9544ff89fe110419483eb09d5195e22b8459093a1102326c02b28e1105627c8415079516a62d487bc8af72964194452f8582393c6cf452d9186238a282d1e9061e480a059c0a9016600f227bd2c11ebe583a253c5491c1d12960bc817b03d1125e2978496839311cc27f84f703920f32239c4731c5d109e015864d26c90fae2e685d508a50d6623f842716b90ba611392c0859f141401841c18a5636ec3728dd704b21c0c58440998d3e090c16784a9013221741ac88d32ace54d42c78846836b195c44084a5038249320a1c0f7028603c2006c00d094e194ca4381b50002116c2ba84e305d1003600684a70ca61a942fe852d28a20fac000857b08ad14b62fe800d094e194c26e86d3180a139c2968c1c8d4b1a9427444418aea1102352c5750ad21a922d8c4790b611a96ab283288b6311bc19441b5894e194c1f796530a52138c0da84528af713646fc400d8d5610f43908631094e194c1f796530a9600346f3935109ed003625384f72a7a0032252c1b91101126693192671b5a499220ec1bf0c8219d2006c6ab0019050e17f934e801b00340a184a72bba594c2d895b5093231b2006c4a7001a594c2d88de68287129c32984a5073e1a9407a80f72a760d141a98143083a4d3400683ef0e26135c3eb87a6883b194c253953b08ae114c000857b07de0ca420e934c8d4b129c35586a4894b1294355c00110d1129632984a5094e1a96b2984f70b63194c1f785290369129625395dd01ea03dca9d84a50296538c2d884528d431d940f1952880cf090c0a4401d842211840f7887310da204c6c892fb00ce0ef400e81848be303842f880e48a8f09fc60a41c38a8e4e2c415944d038603fa34cd56b0aa20ca233cd3071c5119ce32081a110ba21c46c88dde8ce31bec34d891a8cdf06ec320824310ad0fa61f4866799aa4bb2332cce7064d178e25685e28cb71a7434d907c8cb31a7465f46298d3a0b3418784a88c2b015443446138a0e1e32306c51b0abe319a303c6fd0c862442302c02b268d178e30f804f04b2081435286d2877f13bc1fc83be8b77214442e955c8b4b155457644f58a9e13d22d1c36b182d167e29b8e508b37281400345938b9205522c5c5450a7632f22bfc04d018515be31787250d7613b476c452b8c4e357a293c47d0135111602b8447013612b4a6d82591c9e081422280be8a27191498382ce8a23))) (q (ReplayFast.packedGroup 6 0x133c26a8157023a0444524803f130a0c8c52389c90a2e0c0c307832b118d02de01c8003000a02dc055803d0a9e0d52069c4a30baa00e419485230072175419485490a9e15340618155147a02ac069415580721754194854909d2153c2a6862118c600bc0bd81790232018c0cd81e9038602ac0aa41c396de28fa0cdc62102f20db407d8723103228e20c7c39f039d05563b086c702a905a60bd952705b21d0c06a872700563844044802f000605e40598041007a4f4c4ab82f703ce13544538a4b1352293c4f4865d13b60bcca2a89530eb103562ea8039000618840bd81790c46153c87482f9065203542699435007d059e2a782d08187030c0754155818e406a075c02b02fa466418791b881a7000c3108179007a3f3c3b084a506da03ec51c80f50e462062061c0390a462232017c717005d022e001800509a61a92017c02f005605f41608003000a059c04580d315161b0c62a80c281a7034c31180eb0072059c3f0802f01160bec1948c5f0db21b4c25686ab09d1022e0b4802b02fa0b040b386cd1506022c54385c101a61f8407587e3028a29a401780890072000c0028b6b06be055442188e501b229fc2ab8df30651022e015817d0582059c3668a830d8a2a2c06987e101d629a4393802f011200e400180050e7a2a34173816916d602ec2e4835f011629fca928947288e05520b4cc5502cf00ac0be82c101d6034c017862315221d440cd8a3d04ba538407580d30c461d2c3a8854d005e00e4001800504f62dfa075c0d30e4e00bc015817d0582000c0bd800502d20e041c48167151a03ac708953115222dac0cd85cb147a4d0412e897305a6255c17c8a0b0386063a0b3c0d3005605f4160873f02ce2a42075c16901a600ac0be82c10c461d4c3a480eb0d9a1b0c51e8269151503ae06986230ea61d243f18169005e00ac0be82c1000605ec00280eb05a6030c17b86c5141609cc5454169805605f4160816915223154015817d0582034c0b48a910fc6073c002802b02fa0b040018b6b01a605a4548873f151a38445438727005e022416f82f905ee063c50581ff06c628f436686c515062a2c25f88f083ff17140aa82a7108105a60698727005e00ac0be82c1000605ec00286230f921fa40cd8a3d04ba059c54687492a622dac0b485cb06ce4d044b9896d27160b4c16f82f905ea226c0c78a5305464ea20b3c02f005605f4160819b147a09740b3419b8f9200bc01c862304760bec36b84b50af600bc01c84b50652034c31185250e91034e017802b02fa0b0431180d3298e07fc36b84ad033629a4a988aee833700ac0be82c101a6531c548862303fe1b5c01784ad0d562a242de8a3d0152262c133816f00723bac17d83290a660d9436887e902f605e410682cd058e066c9a08a0b12e625e434482872716363c54687590eae197415181e705fa294a106c02b02fa0b0406994c71522188c0ff86d7005e12b43558a890b7a28f4054898b04ce0bec775808900720f8c396857b151907fe069802f016e029c001800505522d2c069c02b02fa0b040698a9103fe2a4c60e41ff805605f416080d3152200140018b6b005e00e451e80c3017214e425684b50d8611dc3558f7b0fca2a2c2998a89072e0e6413485bf005605f41608a69147a0d8c0178089000600140bc81551082210c4158883048e0b1c0cd8a0b00664e6c595818e81a700ac0be82c102f607fc0698005005605f4160800316d60d9c2e587c9005e022401c86230e661cb4a2a8a87151a21142a6800f12ee09ec19485cd0cd507fe002802b02fa0b040018b6b06ce172c403802e82cf003c0e740eb82f60b643118c5506e61d2400782d281a70b6453440c98072000c00280c30a721754194402f81a6000c015817d0582001438b818f03fe059c534802f007217d453f85d501d605ec311849d065215341068a3d25621b3408680c90e961dba106c02b02fa0b0438b81ff007200bc2ea80eb093a0ca42a48a850a9a18842fa8c6300060014069818f02ce29a453f817b041a15dc35882cd041e46241db8a80841b2a3431187270e961b0c54582690419059e0698003005605f416080050e2e063c017803903fe17d453f85451d1a2dac2ea80eb02f6384438582d90e862a4451e8727151a0d942e582f3093a4d0419489730a924e2c54287570a7e1c0459a816714a507fe075802f095603ac017802b02fa0b040ff84e70d321c5c5438a7f04d600ac0bd9169214645cc8b183d905ab1bfc32c426b82fa4592106c4c90cd222c20ffc0032ca603aa0afc647262e4c3a075c0eb005e00ac01c8f2915de36dc25b40eb8006034c01784d509a200f4269830d00de1d847e240d3805e034c2ee815e81a7034c017849d01d61ac2069c02f005605f416080390006001435580d30e2e2dac5448a3d02d216fc1b1826b2186432c0aa8e610ac2511c7948aef041a07fc2fa90c1097213542698a7f1146262c545840107fe0e42135c0d3005605f41608717005e17fc79484d503fd034e38b80d2841b12bc24f81fe81a705f401786c700561b3435582c100061884002817916d62a245488a8b02d20d9c069826b08ba163c262820d1316544449788dd08d6016c584426b805605f4160826b005d034e015817d058200bc002800316d6034c135ca81099e3ca40ff40d3805605f4160802f0d9a2a441b381690d8e) (q (ReplayFast.packedGroup 6 0x1cc194854f0082188c310854d0d2a05f43b080c90d8e3f4c0c18fcb02f63f241218f9481931d8400180410c46188434a810e80e700ec2ea802f005600140bc817d099e13540398081061a107c1a882390732565a039c06f09aa17543108af30076182c26984cf00e61d84001803f0c461a4c25c802f000a032402d95852766082c067841f005600e406687c6819f05ec0bc817d1f3e40547fe90090ace3fc2066c761000600fc31086230d2621ac3808761005628344d28a19141e26042a28275076e0334509881f18f61c549c58a07018e0bb450d40c980de13542ea86210076182c26984cf00e605ec001803f0c461a4c017802b007200140bc817d061a07ac1a7841f0732549c0a68165064604a427180f503e61edc5854073800600fc310802f02f205f49a68107072e0e9c1cf819b02ca144411c86b680df00ec31085d5007205ec0bc862300de153c181832909a6133c03980850d1e079c13f86b6810b0c0c26784d3021200bc0bc817d010a04dc09a86ad096102160bc80f703e6107a039c5d5005e001408a83a880df18842ea8039000601cc19484d3099e135401e806f0d6d01ce01d85d5005e00e4001860b0a9a152403995bf01ea0ee417e803d15b101ce2a4854d0a66182c039803b0c421754017802b0072000c002817901922b6400b851f007a19741dc805b010a05941ca82b90e461f1c067887501a6084c09780d512d1033e0b4802e810b00ac2ea86210c4615340648ad90a3e1a3c36180390076182c001803d0772016c0f0865d021a005c2a4807302f2033c042839505721c8c3e380ff2b4213a207fc5490a9a14cc01780050246034c10981c3025e035601a80fe810b00bc00283270c1e0d14091808501a7148c69940cf805e0014090837d02a903262a6803b0c421754311839702ca0324b2384a4819300e41cf802b0a9218842a682fd0e461f1c002802f03360484094941b0c16000c01e86e300f21aea039c6210baa00e40bd81790c460b64a93874305ee079c34784d3123900ee0bd8179007608ec03982d92a4e1d0c06a80cf05ee079405985250191033e0bd807305b21d0ca9380d50baa00e448e807f8c46188434a80030082134c26a80c70ec23f4a039c5d50072000c06980cf00fe188c03986890d861d2a039c0d300e6175401c86210c46128c194854d0a9e1a3c28f40d38baa00e4069854d05a1053e5358a090cda29da069c07f00e61884311874b15b21a5406986c3021f031c7e940d38c4618840398ad90d2a034c03f8af300721d8426a84970f6e2b4c506407f80e600ec04486210baa00e43118167065214cc2a6854f00fe2b6434a810f03fe08341ae814f0f6e26920a7cad90c46188434a80350f6e27940a7887f108108365b889ac83ff188c3108695011621ac504410f80e600e42ea81670652153403f8ad90a9e00ec044862115e602a43b081ff07a6022c504826514d629e4504810f131107fe2a686230c422b6434a8549005e13a408980630de5055609d8326816f1b0c03b80790d6d01fe01c85d502ce0ca42a7854d00e600ec11d86210c46147c059868f02aa01fc361837c80ff0e54310862300720ca42a6854f0a3e1a3c00180410cba2d1400b85490a6602241b780b70fe21c0438e86a700fe00d407f882728b6511c4a8875b15be51544fe40b780720ca42a4854f0a9a14cc044802f0056188400280f50e4605343e381230b06120c0e1803501fe02dc41380c3288e515453e41c3936e08dc03f415580e600e42ea81670652153c28f802b0fca00ec11d9502816f000c00289fd170225344ff4073807608ec2ea802f0072000c002839f033601cc05b81670652153c2a480b300822d1409082fd01ea0532039c0d30336003c1d3803b04761754017803900061884002862300e61a540aa81670652152405580632b7e17c405c8169822613a2055c17b02f209145058a0916e602aa0b3c5d50c1612842984155807608ec05bc5d500720bec48e408b82f61dba039c00f007608ec2ea80390c42188c252868f011601cc19440ab82fa59a4015817b061e465201dc03b147e02ac05b80d31352059c51d815502d20bf40cd8a39051628f20aaca3f0baa00e4001862102f60014311859b02aa007c2a6832909a62924349866d200505a6015800302f205f49cd839907420a141918985147a006c5c1416782f605e416c95270e8659c40aaca3f000618840bd80050c46166c34a8183003e400a07dc19b0e7502de01d8a3f0112000c0bd8017016e02cc02089a913d215140618a3b02d20da417b82d281870d7c4498832816f005c01d80890baa00e4001854f02aa0ca451e816909a6133c26a8a3b149229044c2803f0fde09d4589816f071e2074401933f2a2a386c51c80e7139102ae06185d50a36122c01c800315ce06cc067851b0916030c57381b30d9600ec51f85d50072188431180d3135202ac26a83290a9a1a543db40ab803e15141718089130a132c1388a9a8077030c2ea851b091600e400186210c461b3405580b70d962b9c16281b3007e034c01d87670e96153419484d30d261eda05bc0ab02f602dc06980fb0ec23f2207dc17b02f2129413c80fb001e0792069c5d50072059a061c0d3018602dc51e8155016603240cd82bb0a3d066e015817d1bf5055604485d5005e00ac01c800302fa153c19480c909a6) (ReplayFast.packedGroup 6 0xd1c09081270ba615ea042c7611f0900ee11b803b14b501ce17b8ad880df0e641d0832280c300ac0be8341064500ee11b85ad0e0e2afa019c03309a200e42c887b5006700bc01d8073010a02a41818033016601bc05b868b0172031c54c8995159a2a9c51784c70fd201842e7811d023227e44ec8ac1031a14cc1414061860600cc4ca8aa700c21fa4263816f158a16f42c78e5d15764d64a1f80e9002e20bc4ec40c78d160c0c01980c7155e2a8c4cf8a37098614dc03084eb005e047408c8a0113c6171471f818c818f1a2c3118751060600cc01780c70e6613ac08c88db20b5031e2e187e914d626245368a250a6e130c0b78061031a397406440b9815201bc0428073060600bc015803902f600140bc817d099e02e419481b70bba048c581834506460e64a8181e6816f01cc0548303005e00e405b84cf0172042419481b70bba59ea05cd49100e502de037807301520c0c0198623000600ec1f8802f000a071c9d98111023204d465880b908b233c4084406f80e602a4181802f00de02dc0e38135062101be03780730072133c10140b7807651cc0598073016e29b45408aa503aa0a2c52b40b7816e01cc054830300660214063898d133e262c4c9853709861fa42e181d5287e03a44c3897d065a05ac2ce833e818f02cc0398085018e29f45618a9103aa2192063c0b300e602a4181802b018e16740649491021203344e7829313ae31ec14589ca819b039c0748a850516296a064ca71139a03a4a1f40c7816e170c3f480b300e602a418180c714d629c410c943f01d24cfc70d89cc818f02dc263816f00e602a41b09491018e167c53f40c78606042414580c701ce03a452d40c786064d3400b84c702fa031c0ea936d145a20bc4eb40c78b861fa42638a55139614dc1988c0a816f01bc042803b0c4602cc3a8807301520c0c0198039132a29cc5668aa7150e05bc3f48361016e2aec2aa81d5287e0ca452e80e909a60b8419689d9158e167413a8b3a816f265454c84cb154e18841e6817902fa0b0c2ca83b7016e28bc13f936d047207ac1a88a5d13b204c456540b78fd205bc015817b00c209b4197908120de420c3e582c8816702a40428623007605ec16c89570e921a2436840a980e600e40019491015203ec17c806f016502a605b80850076188c3a880732922000c01780390c422f2c6d58307007e1a4c26a96030652173c2ee967b015102de042803b0c461d4403994910072188434a872b016e4d340cd806f0652134c06391c4816f01cca48802f005600e4001800502fa00fc26a83290b9e1774037812303360d140848323026a0e64054c4b501c102160399491007601cc2ed808501520e5c01c800301670ca4378934c815300ac054814505f2073a054c0390ab62f2c22f8328810b176c039803b005600e40bd8303010a11dc2ad80a905a60512054c62102f605e43118399036102160548073060600ec01780050c160424042837b024203a4273408580e60c0c3058109015200ac36685db007600bc0bd800505a6051417d8165010a03a409040a980e60c0c015862102fa0dbc30786c306460d1c35a407f82f60e6c8c9401b800600f45288a551356261c00d808a80e701cc3108623015202dc03f84d309aa051a03fc0a90c4600ec03980b705ee1d3c17e807f09d600bc2c184e71e52000c1f8803902f212dc1948a6509f602cc04580c88167066c1cf802f007200145a280b3040102de05480730c46188456c96470a3d02a6039800300761884007868901a6133c26a803d04821ada03fc03b00e6188400b807f001e1a24069824105e101fe0398017094a188c310964680e7188c001803b005e18840bd8005008201cc06682d92a4e03ec03f876109aa02a407280d3024202dc3a4407f819a01cc01d86210c46038c06a869500fd035600780d3039e0dc429c407f8076139c06680fb00de05ec16c8003008200ac01c817902fa188c03f874906521b0c53284fb018e0afc06a40e38076139c27580cd01f601bc0bd82d900e6000c020802f005600e4310817902fa188c0ab811305a6003c17a869500fe1d2407783290d8613ec06380d595fa40ac807830f14a50336039808900060104311803b019a135405480d50f6e269450489e50b16030c07180d30e9d038e01d8a15141a188c00183f101c61cbc0698a1a81c7471420191b681ab00ec06684d50c46188434a80d380723ca436e40cd80e6000c020803b0c420014311876101a61a5434980cd0d8e02e2066c4d3001e00bc01c81790c46056436180cc81a71d8403980890006010401d802f007200140bc86230eea034c05c815901aa1d3c3a8800f0d860bec1948c5f0ebe004c15f8afd14a2281c52a8a39110a298206ac761000601040458a09147629ac4d6826505de15142658a9a81a7000c020803b0c461b3436387510116053c7e940738006010403987610c4600ec1f8802b02f605f47e78fcb1fb23f247ca8647019f0c3c16a40cd86521d443b485530116004c15f80c995fa2942039c623000600ec1f8802f005600140be84d501c60e641d0832300de12dc0b28583025101be01780050b9e1774094403b805e00ac01c80030c4200140be85d5007601bc03983290a9a153c2a4804101920ee407184392b7e0e641d0889102ca0c8c39181290f8e034c35940c9807601bc00180390baa))))) (q (q (q (ReplayFast.packedGroup 6 0xafc01980030c460fcc5038a971031017600d802f0c4600143a7805d02424acc03cc72b22090176311874f0032006c273802f000600cc1f9802b0c4205e408c813b00ba17442068145072e0ae438f807901d6106203cc03302f6307c37740738066000c31183f302f2257a02ec6230e9e000c01983f3003200ac01c817d00fe1cac19491b7234247342a8830f099a29fc1ea8a86803f0dd41cf82d280370064017802b007218840bc817d0c46007c09b813500ba01ec00d80730e3a03d4009879105ea0e5c11c80830e9e01e4793872a8107173460c4073803601ec01c8551114e103403f8328803700bc00f807b022604d400c80330006188400286230036010434a807301761d84041826125621f3c07a871f114e1c2c3a784c0810700ac0bd817902fa3e747c18f991f563e6c7d2821103761a741878e9080e700cc017800301be51fc2bf401b805e007c03d811300ba04d409b80190066000c310817902fa006c142889701c215fc03988a70e3a03d417e801280e700ac31189570e9e01e439585d11839006e017801f00f6044c02e8135026e00cc001817b000a05e40be8623017600f403988cb15b207a413083a705fa197411c80f5114e1d3c85290a9034e0a9400d407b80ba00e4030832904de299203cc02b02f205f48e691a12306416c1878211144d01860178005169604a202ec02f003e04dc019802b02fa188c088811906462c0cadc401f805600e4077801f065200d40308b2306de173403f4035805e0014b35401f89fa03c200cc01900f2007c01a8039065200ac3f286230a4a01743a7818f0f8d01763da8525292213ec2ae40358bbe1744042401f803200e400f805d00f6020c2ec83290a96153c01784e902260244078862300661d2c5b98a6f135a29e453e8a7114d6273425e80350fda171c1dd409181e205ec87b408d8c8e4532041c4e700f7017400c801f00f61cac01980030c460fcc0158c7b0e9601e405b817902fa47348d091b7061e2a1c5418a5307aa0ccc53f808d010610d2046c0391245017600f8079003205ec31181cf00ba242c03dc5d90349017601580390c420e7c17a87230f8d007e03c80b7003200bc01580390c42001409083530f8e032419480cd034a1c8c10a8621007200ac002802f016e04841a987c70e4603342a7854b0a661c0401980d300ba023403d801f156a1cb455c401f806605ec0be8623003e022404880ab2b0e097a03dc9fd0e5a280200fc35700f6164c4a9801e811b2a343968a9080f72a7c3968aa2803f188c001803307de01ec4de80c3002e007c1b684a5143501ee39682e70eb62704061840301d5017602e80390056001401780b702420d4c3e38701006629bc4d68a7914d229f44f68a7114d6171c01a87ed097a01ec5f18841288e4e2c451875b0b2a19a4071407b93da00cc5378089011a01ec0a0898881a7188c3a580850abe1ebc06980d481c729b43538a7681ab05ec8c940d38c46000c01983ef005605f48e691a1236e1a7437f830f0f2e191c4ac40cd8e0200cc015800302f600140be86230e921d343959491239a46848c9830f151a26bc5438a6916d62a0c9d485c10596254c0a840c9805e01e42bc8084816f00ac0be8100810b00bc015800502fa048c0948353064501e600c8033005e00e40028623072e0e6404280790652031c05b807f82f6188c3a482d900fd031e01780050ba20dbc09440b78b9a04a42d186d68157293c525872d147501fe311817101061cac03f4079807200ac1ca87c709f6021403c803900560e543e38399072e0064019802f000618840bd81790e460ae4adf87b50156038401e81e506da1d8405b837904c217bc41d40b782f205ec1cb8399000600f40f287610066188c3d886230e9607fa055c02f010a00cc00180a984ba15fa042c03306f6188cac74079807200bc03c815b040501e61cb801900f250fc03c8399072e00cc01780050c4603a409085a32b7101e601c802b072a1f1c1cb8033005e188400286230e4616ac07383932b72048200cc0a90e2a00e400c8557167901de58486d2803300e405580a90e2a05e40f9800f005e18840bd83cf00ee156c194808300f21d7400c80b703ce09fc35b8085091102de01c855b0652020c31083cf000605e40be80b709121adc44b850c816f00bc042ce0d1b5501e603b80ab060e01e40358307001e00cc05b4083806600bc002965e80f32f2c03bc039015602a438a817903e603d4042847b038a1da4194808300f201dc29540b98c46000c01983ef01161bbc7e740838c46000c019862102f605e40be803d010602e434988cb0da502e6019802f000600140ac80ba810b05e40f980a90e2a03d431083cf0c46000c01983ef001e00bc01c817b010a1d7c3ae83290a3e129400c82450b6e04cc3798a11134a27145098a07141a28643b084bd0a8a166419b87ef01be016c654408581521c5400180330156003c0e98777010a010405bc1e10167375c1934085805e00cc01c817903e602a438a81d3065204cc007877701ea18841e7802b015600140be808527320a14344824107324e4c35b8323091215f409340858c420014311869308721aa4353808111b60212055c0a90e2a05e40f9800f005e00e40028353068e03dc09081270ba60ca42ab855b0ebe1da44e9851f094a02aa054c02f005600e400287c706a6) (ReplayFast.packedGroup 6 0x1b3c3698379003218840bc817d00be136c2b2883680bf017c01d80190c164d340cd82ff05f21edc5048a0b0516281a02fc0330c461b3c3698379003217f40bd817d00be560ca90806f00c226940c884d7096101be31180330da600640be86cf06f205eca90862100de1d82030c17b0066188c36786d306f205f402f952100321884030806f89ae1ada02fc05f0066001400c80d70c461b4c36783790c4201cc3b084d700de1eda039c05f0032018426b886b0032035c31180330da61b3c1bc8621000a01be9f2800f064e56140e040618c461884349886a80bf006404480330c461b4c25c8a19130209d402f80cb0f5224bc36f405f9302286400c862102f205f43b084d711422c22020c0190066000c311940880770064305934d17960c0c43b40398032000c0bd817909ba13843ef803d060603ca01ac23b003200cc31186e70da5007e248931e8037006406e800303c2568a00cc019003600e400f8035273e080c2fd88f3007500d603c801b003e00649588310803f00d400c801b006600e40bd817d0c46040c08283290082306c00f85df06ee1b3c13e8326803f05ec00c817d0082306c01c803500360414194801f006600bc01d85790bc1010601c80350036041419480330c4600bc002804100be086c091405f807200d400d8105010a0ca202ec2cd237d010601c803500360414194802f026e010408885d300c1010601986230dae00ee017802b000a05f406385d127a100d600d80390076155419485550b4a4d340cd80348077139c00fc02f0072006c2a783290bb200142e681290066188c2eb802b16061b5a00cc01b006600bc01580390006001400c854f065217642e6857f160604a200cc02f0032006c01c800529220ca40ac85790251006600f805f0336006c00c8033005e00ac01c8621000a05f431180fb0e9e010436b872b06d62b6c191871f068a0d0c02e811d02b2029c22d832927261554290803b11b6423202ec02b0066188c00f80fb0e9e010436b801b005e00e458194910bd90106019802f0056000ca6392b3160615fa00fc01b006600bc01580390006156c19481590afe2c0c01780390036156c2f6401b8072006c00f80410d1201bc03f805c80df006c020801f00661a2431182770da5017e015817d00dd010600d803900ba000c03d80410c4600cc1f7801f0036003c31085fb00e602743bb86930106017c21c8761011629bc4c48a3b011e3e845aa86ee8107007c0018033005e00ac0ac857f0af22c0a03fc033005e00ac00180050c46056405d857f16061744724407b8036003c01c8557065201ec039877680f7006c343801f006600ac0be862300f60c8c1b786ce80f7006431083430d69007e00d800f005e00e40018005003e04a403d80830652177c039877701220104343807e8123006c00f807b0106003c0178005025200e419480730eee05640ad812700061a340f0803d064e04ec0704083805e0014094800f006600ac00186230aae147c02087630d12531c367407b8036003c03d8689273209e431180330da501ee0178005003e04a4019801b001e00ac01c80030c4601ec194815b02b2177c2ec8073039e0fcc03f8c0f08721d840458a7d14ea29a43778793203901fe01989c680f7007c00d854d09d5007e017807b0226006c01c85d30652020c00f80190aa603c42ab80330006188c1f9802b01221b5c36994c70d121d7c3b1807e8123154c07885570c420f3c0078033000605ec0bc9583014e278401e81e50ec2024415f87690de5024607886210e4a3efa03dc0390036020c0078033005e000c0028623024202440e780a90ba21d4436b86cf0d1209f46078041064e01ec09d82d6815300e400d805d8652154c02e4091805e000c01980a90732000c01c801b0066188c04885d106f20ca42ab86d30d12537c02082610dd902461cc80390036020c019862300f20dc403d86ce810717340b0407b80361a2400780030c461d4460794df00821d8405c407980662b42039cdb9005d007e00d8701003e0176017803909d215e43e9401f801e00e42a9801f170e0ca200fc02f0072154c2f6401b803200bc01c80030c4205ec0bc86230036007c02e837301f60b6416982f705ea1c7c0398159065201e401d85490aa21a54020824500f501e629986210e3e1c9c015817b02f205f489d913322be449c1878a8d135e282c0dc896280e705ec16c86231dfa4e7c3a4405d803e006c00c80390c42188c04185d30652024438f8079012200e400f80830ba60ca4727801b003200aca638073114e0172039c6210e3e1cac4b0855100e5024601c801f0106174c194802f0226006c00c8179057e13ec0ae4083803e020c2ec84ea80f3317c03c40858c463baa041c039065209bc275401f806600bc015800502fa188c00f812302522c0c1a295b90645007e00f88a7003205e400d86210e3a0afc03cc03b22050176311874b02f2188438e82bf005601745b98a7914f629a453e8a510e0e1e0c8af405d8c421c74015817b02fa59a48999135061e2cd200fc01b0c46139c02e801f0e9e01e4311874f005e00ac00292b30ba204840a283951ec1007e017817b000a188c07d82d902421d2400f8f6080bb006400d84e7005e000c311862102f600140bc805d01f60b64a9381210e925a0409d8375081a0c9c17b869500ff01043db807b82f2)) (q (ReplayFast.packedGroup 6 0x7bc439886d1026364446992fb00d246a20b9d055016e46ea04cc6470922026434f824305320a5c964417182c201840b880b120a105c60b8816100c2002c0b980b102c20184326919708c24f5c63784ed078222cc986919d2a9a467a0b9c00b23360c7ca5b85851c021b243d64171a07205840b8824321fe07bc439886d1026364446992fb21f601a6108846100ea062403483c1077a163415282a1287a14f441e84f282e30584030803521f21cd488040b18162518a0b5c631161d05a631883c882cf01ac2a3821c82c321a402a816122c10026004844482c3385ca9e861502c2428c82580b7006a45b20b0c04922c905761de83c107ea13b42ae415b842206e475d85e482ab4c1445a4153880610720a8c1bf0a1d051e1fe8cc4828b17e4011414387ea197a09bc3fd198a16ea099c6472bb104c6004800482031ee435f824a817b160427584e90a9211d41f581c8817706e499440b78422159a053c04f04b20812048c65102850186075803b028a0184048865523c61bec8f24091a2d600ec0a2806101221a6c32a91e4812301840a3803b22d6029c099814500c200ec32a8090814f029c09b4061828e04040a2803b0c3e45ac0888061161e445c01d861f22d605140a381010222018458780bb0076187c8b5807b028a051c080811100c22c3c09780b680c304bc03080bd2415018609781bb0c7604c48fd869b00c104c609781bb059a0b9434d8673240504be37e86ff2415040601d81310076187c8b5863b028e05148ed91d90ca6475408086fb0d3618443f98913092221c46c88421217204bc7ed80cb20bd051601d80930caa458a049c03b0ca2051c01d9161012606ec30f81450c76187c16683dd054a054488782cf22290546587814f23ed024e01d916b22c2051c0a091610ca6165c0dd863b05ca06840a8885d012648020a8c1bb073a0c14152885d10e23644a5e911123fe053e2848030828f01ec8b64145a3f22c3c88b41438ca6480209dc13b02830a5414c8e2282771a7c17241378caa194c8ef41338caa4772053c3fb0c761874aa3887109da2514273851b25da195405341018202474a098c655239d04be230840a825b1bf4166851282531bf48f1410987fa042208ec4911175046e2428d8c822f53f401141158b460a22089c6671dbd0426632810907b50446005807e821f15ac9ea410d8cbe3194084c8b909da233ca084101961e442207fc5d107c103eeb4993b481e7432c0798fea81ef1be437f920881e7032c83540f180165932075c00b019903a631380cc81cf191c32091fc8007000c20940e580064b8a071c00302590386001817281bf000c1f640dd8006045a06cc00327cd035e00192e481ab000c0a940d380065462066c003268d032e00192d28193000c34240c780064f12061c003279502e6001938e8123442c05c8090817b1a6c17240bb8d36446205bc64512264adc16680b70376444a048c50701224ce205cc1430a0e4ce46ce84e70a52162205bd30f222102ce03593bd043902ae001935281531e0c14e40a79fba42ec00192d300ee418204ec461284d024e1fd9550812317ac273408f88c23652045c4611c0901ce0018072810b1a6c34f91f081070a740c08da480ff000c9a4407b80064ff203cc4611aad01de23093e080e743047f192d320c900ee001803a80df000c7184061859a369202fc1b91b4901060019364807f1ebc3ca403d873e4d5a01dc00b0c4900e60018624806b002c3264033855a3d4a017c00306fd006628d8018805715ac9f9401b800650ba00cc4ed1601003e0018786800f4c3c1fd8d96800b001c001c62302f200140bd80030066006425c85fd0c16003c00b801b09ae136426d83ef007a00fc181802b011202f413c81e70d9e087432e803a8057000c00780190036135c26d803f09b200cc311888b0032006c0158003001e135c26d803d007e0c0c019817b02f202cc0f3402b803605ec0be8c1b00c1006e00d8623006600d436986cf06f2003c22a80188037010402f828b0056188401a80390c4600cc36986b3005e000c002817b0d9e0de40be9521017605e45848081022613a463d808900362984a7e898680bf188c01980350da605f40bc862100722c243678379045e017c0bd95210112006c53b94fd1311017e007801905f2255c23140418c4600cc01a86d30d9e0de431080390d6602dc0bd817d2a42022400d8a8b29fa262a01cc4b1006b003c00c86eb0071006e00c805f00361bac01a401b801e006402f842f0082197400b860b0bfa12e4019862309b2136c28a801b01121b3c01dc11b00de0e444c6899100762652037c00f003210bc32e8017097200cc54e8ab3158e00ee06c852d0125006e00c84d9001e017c00d803302f605f4311803b00c3188c019851d0031017e00780190066000c0bd81790c4600e401a84d709b600f401f83031116079a01ac05f00b600d4310817902fa2c24520405f80b600cc310817902fa188c22e80768077370412f400f80321b9c00c85fd097200cc017802b000618840bd800502f205f431186d30d9e3074393805f094a232c13c865d007602249cc800f0a2a1a3c26f8df31542018402d8081022601bc03986db29fa24a44bd95f7133501ce0c58019097200cc4dd8ab315ae2934567406f955253f44c740618032188428a817902fa2c2202fc0330c46) (q (ReplayFast.packedGroup 6 0x18548e741f98c2238b4248851b1e42484a01fc33f007e1a748c2403fab960ce41a28915266e4b1c372862724320c3c0d781f90476082ca8186b50f9200fa19fc1f1067e1a740ff9219245a490c91f8243059a0fec8ed88c911790cfeae58339067e0d16121812d035e490a19fc3390222483c72d8dd88673191c3219216866f04448bd430780f645fa132c111233107ce13281f324f1071e183869b038d0c1e812869d201905962e98164821b18fc1fd810c858722cc45f82c284c3488c183911c83ff07fc130869d24750cce4968ce5089d0cc6321891a865f18c43fc425f887e1a7c12f42798c7e09e2196c0550d2d0cae37f91068643304c3068682862301ec8d4430d819a4412183c5070c861e32181c47505390bee6f382af1e410bde81583fd251d0bceadf96611c190bc62848448810f1a0c94b4037806e021a177c63b00710bb608888fb22d10b9e4a0862f05050ad623a8586827f0ad409f42e38162012403042d589d60b5427442df8caa02aa16ec1af220d0b6e32d908885af0ff4a3193d705ab146c276861885a71bf437f92a8827b15cc300813c8077195401d42d1a0163d3c93642cfa53a3d3c80e403d86460d0401e423984721a4a165c3fb07fa407a164c6330e061ada163c5530e910b0e1fd8d9b2ced0b066dc832885731be437f924084ef0ff413b406d84860ae403642bb87fa3762020c64f00810ae6a328060855f146c2768d088553122c22e8f24854f4ffcae442a389c614c42ec8122854348ec0c69238853b141ca20429789f21f6200ccf210032379a141c28319550a4e02b877c851724fc33242858b62195a0d8c4750c620d640d883d08507528423e94c1169a08ac13fc1772ae909f6a488c6c84f713f41e5427587f609d471642798806114213bccc50c3909d6a3a94ba812b1b9404a852a813f027c295427385360a642544271842207e2137d2770d3a4a9a09ec13d024d09b6b16919a84d7196c83f4269881211849ec42679b76307471042658d3e1a749544201840249d2130c1ff243d097e6c59276848f1adc35982332a450916058916a8483066411b41d58d3a075211ccc710d2108de8be80112319086e284814880b34aec02c42198366369210ac639161d084e0ca840f032d083e1138467013e4afa106c2ad1bdd080e34f869b24d1080634d927a83ff1a7c34d922483e71a6c93f41ef8dfa1bfc87841eb8dfe1be48e541e78dfe1be487741e5a35a0c848d541e19ae2065a0ecc6fd0dfe47320eac30f0422214a0e7c63103932c3c87b41c78d3e40420e2c62d056e0abc284833d2ccd070e37e86ff24b9070631c84f6836313e427f41a78c8e31920d2c4930799066e1cb8392832319141c2418f86062ba205ec63101790636322862880b31a7402c418b8c5e590a0c0c64b129d012e02581d8802305fc00841498c6e10420a2d69309c903962b693a2813306fc2048149028a107201acd3100c10046008807b006a058404c80610302518c9eb8cc101c6146c27691a925fe3f4a04cc099006a004403d80e523650606008817d80f6440204cc16100c100460088099006a058487f806128c631bc071851b17160fa47e84011802202640b081832335004601a8161013246c400880d70b42415402e8730813305f40c5813b037643e40c084030132468416685f30bd2467c28d8c12830304ec0c5803502c23f2c0718060813304ec0be818b21f205ac8cb96b90132122c0c0417d827600d40c59199002216848d082cd1c460a940be418b82c2060e0588060830308ec16d417d887a467a0bdc6490071028e23080a282f3084423093e882eb1ae430441418a2202841ad40e18c8e244c96492b7052e068a05bd2b725f6557204cc3fd0372191c992819f00d30a7cb5a885c806b05840308069013200d405880b701c21a7c005817502820b920bacb0f213903862c29339213502de2c293392129026603481610ef602dc070809902bf002c0bc412b859a216cb2440e1816e01a40b08061006a0384005815f058a0b3414680b10016191c3bd812b0376061c42588b71c76146c9a2415f82c203840588491025606eca32815e82572c3c89c40e18b0a02c499c9136816f01a40b08061016e0384095817b001605d4587910482f71bf400581790d3e19bc587910082f32c3c87f412b8256002c3028b0f229904ae12186fd2c922164963800b02561a7c0f7866f210a05c48a4412b961e451a070c16101c218ac09586051c3e4532095c12b02e71a7c096412b9c3e05e205bc06902c20184058800b161e43e2034c0b7215604ac0b9816100c202dc857817b00d21be40be903718de40b20bec21105360a5416e40698d3e191c00582e500d2193481a412b816e42ac0b08061016e04ac0bdc171212104ae0b9816100c202dc857817b205e1a7c108846102fa0a7c14881f9025621b20bed3e909da4f5a034c69f1236187440a930d1b22234c034417b82e6058403080b7215e42640bd86fd02ea427a0bdc69f205a05d403b8645213d05ce05b816100c202c485440b7816e05cc0b0806102f61dec04c869f025a0584030946302e237c20bdd0ff02e304d4023817082f3109c8a34173816e058403080b1008e43e409a858528c631e42ec887482e31614a318c791b8639a205bc16102e200d40b980b70d3e090c82b81bb0c821c4205bc243016e) (ReplayFast.packedGroup 6 0x11840d441a7805a069c039802d037a079c7c18fab08c206bca5981e1847659420dec27325a901ce1aa8f9d00e63e3a0d3c1a70212122c24881e72c4203820d3c355032b0ff4084861d092236447bc903080430774016802121ba071c1fe80cd03e60b341b481b3106a031416d4021805a372c010891325aa038445b8fa304765944ae440219d3e49dc86d8f33201a41f41fe80c512360a9ca5d880f092a123c27884ef004600842fb81bd17c9063e0ce828081b3044406c4155855a063c0ca40ff8bf6173407f414b80a60d4a0a4c2cb07f61a6c17b412583c258ea07cc0910cc2157c70a4091826a011cb3e8e68811f0ac4118819680e71244386402d8c660664016807280e336444698074805b043c2848c6f265e50ac15b8371023a052407a834f029601c4016945280e701cc30283d680e718cc03985810d063c8428d86151c2e012401c864d011e0de430a8111215a47fc8fe812b0121023e32680731bce13f4087808f1e42146c6f384ed0b020eac22e80f90c2a45b207cc3b12ac5023e3268073007216043418f210a36185470b804902d60dd43288615217e18548fa91f7025647e2039c63305de023c03980f90c9a044408780b1074a088c0a5811d1c0207948ff91fd012216d47f140f9811e01cc058811102d647ca076c1bf02a9023e087807301620e94111814b023a03b4047864d014618140f280f9218e431486481f91f2d03e6058810f022212440528945034e22d427692d918da139c7bc80f90a363e240929066823b14241d940ed80e602c4326860503ca05ac0cc8377023a03b20f2c2230066094449f831b2a1d04768fa91f703f23f82076c16b23f1028e027816c811f0914039c08f01461934302811102d64694076869f2a3a244c30e92b71b22234c03a807327ae13b408e88a903ca038c7e741e5822205c4819411d822246ca039d20123fa1fd403940ed82d6044432681990c0a0ddc051808f234a4a5494b92990b6a40648b5946301c6146c09590e2811f023c051407588c24f7403a4067837e0e1c033408f833219343028377022204749eb946309fa146c0f2825d0d3e38b41be82cd06f6023c02682a301da08640ca408fa7ae13b40b8808f20690df634f951d057643ac071902884bb1934302819906ee4f5ca3181e50a3613b46b1864d2375079628d816b04ba1a7c8d682cd03ca05ac8d4437b84861c1212ec16b250e4a24945825d0256038c86f411d8c9a04748b5869f04ea45b208ec16b22cd028e0cc864d0c0a0ddc088816b023a49ac92f926d24e249bc16687550b6a402c1bc93d728c6038c276851b02e21ce483d80a312850de608891e8823b19340cc860506ee0474326916527ae518c276851b1ac646721bbc50918260adc39181491ac2390a08ec16b0c0a499c166864d24c64984932875503f240241ba946301c6146c08e90d686eb05ac8f34373822245a21b8c50928560adc391868100710db60ef836980d631c4a944151a4ea40340a890da86cf063c0f6425da5164a240fc901284a3088cb648033064d07860ee862d04ba094438181e0845b18e424282352a3e3d7c35b822d03d9011602284810cc50d96318860486c706cc0b143618c72191ca8e40d9802a03621afc48507c90d6696a90c086af245496381f723350d5637f86f924f90d4e00a8004843f190432391b28327087c0c94345a7fe54ca19fcdbb0bb6540a0aac0c502aa251206bc0d7019610ea197c47f084a2d72162c2c50ca206fc20192ed065e19da12fc64504bd0ce66a78444865f146caa0426f927e014c3bf8209043e0c64193425f8c8e4a8209ec39f0279083612f826e83bb0774106403f807e4292130c29d04c10a8624892f2853b12ac37286272a5201ac2ab83c30b62587c28042619b3e099c2e88e20807f00fc19b41ff8ca200e40ff83cb0c1611b432b41ff89f20f1c32b406d8956367a01fc06d007e11d4227829d221103ee23a80fa83f3100c6d6406d807e18c40fc8b0f00da02c488441f9a2fa00fc0fc869b02d644aa0fcc03f0c620334ae5803b06720cba036c03f007607e419c8631067e2c3c891863103fe2c3c88e8491161e01b489441ff83fe0984150921e84c3572c318834504c10cfe3188339241a484c90b869f0dfa184c88d41f98ca202aa01fc337007e00ec0fc833f02c20124906433f83f20cfc0058604867f07e401f833f0306486a19fc1f9030607e401f922300f648841fd806127ae0abca31433389fa31b20fcc0eb22f207e40b9803f067e488c921869b24720ccc8ec835104ae192400786e50c4e015c2b88313125a113c3e3848b0956117435a82850352059c2188ff8866748f419991d886a336eca8184ab1f021f9219fc03f02e607e48bb803b067201ec166833f22fa23ec8b0433f89221a6c91f83fb128a22f445a823b25b253047bc906c83f300ecae5833903f21fec8e988fb245107e601d803f03f201ec19c833f2b960d4402b846911a2160c8eb435184ea48da19fd5cb0ff507e6ae5921b03f2487c47d91d083f31244308807b244105ce01d917481271a6c3fd403f807603ac088803f242248cc049923502c205cc917409382220634908403f807e01ec0fc824302c20cfc34f9229246e48e41fd82cd0e825194049433f83f2058419c833f025a48e219fc2730ff507e69079217242a1bf40fc869f2426)))) (q (q (ReplayFast.packedGroup 6 0x38c8b3409d82d600b405292d5232d01ce001803300b605ac0398223011f09bc8b3407380b601cc016816b013101ce00180df00b605ac03992d5215501ce02d808480cb46e434d91b080b7002c001805b005a59540f58223006601941378249005a45cc34d916a80cf04140854065833202b415581b31b4a03343b8405b801604740168067005a047408b80030196027402d811d011e000c065809d00e6031c96a8065215d047604e8073005a047434e869f2381047601680dd03d6000c04e8073023a038c30e916b00e2412a08ec09d019a0542085c60306650276132800b013a01cc001802d0066045c085820d2a3e030411a80cd06da06cc75981f304021b6418287892909045e15b80c0821700b41aa8003013a032c039919b0ff642a204ec2650016000c04e80e322c9027601680dd00e609b404e40dd8a120adca158683023a0cf40a580f50216037204ec073005a0d5430e919b11a642a404e905080e7002c0258072818f4b5485140738006037c01680c700e6045c02dc61b00b5045e06380730006037c0668117018e00b40a880ed0d3a472c85b91cd0256146c6a1917282a300b496a8125a16e055c85a4117800600cc1b640c78d06160c0a5407391f6459202dc27303cd00866d292d5059a4322001c00300160792001c0210146002c001802d02d601cc02d8098814b080c25d9260813346bc34e919680e7000c0168067ac5a012c04c405b80060084052819900b600b408b81c7041a01cc06680c703e6019c16696bd0d3e46ea08bc4ad0136111c2378479088213f4496827c81db467434e91c681b324b4227848b08ba06a2052c02d2c5a049404cd61b233501ce0e381112c7203340f9820d03f20544100405b838a086a001c00301460082001c00b02d60664001821b005a016c49a81111236244c98c88b7123246a48d28fcd235607e473b82c52359016e0cc8003043600b40f5800300e6029402d81111236244c4079319123203648d980991f9d036615d80cd03250296010807300b60664001821b0112044401683551236244c4078919233a46647e58153081206fc08b40738332000c10d802d00e60dcc07b8111014a3762039c1990006086c0108111005a01340c780d900e646e41878149034d03660cc821b005a07ac07680d8831f0664001821b022200b41aa90510c3a36448ce91991f96102413b8f792335000e0b58003005a071449a9197235e0c3c0a4819d2359000e0e2802d00060dcc0ce818f0576064a0a5d32f0d06047411994e2800700b40e280210296063c0ce80890222064c15d91b9236e055c001414b804207140ee8111005a06740c780ed0326052c8cc91b902ae46da0c9c02d1fb23f2c7eb8157861e05220a5c02d0c3a364448988b707fa0a9c2d994bb077a122c28d84ed08ba139412383e71bfe1aec105870302ae02fc11d80e106ae118482840d98c3a234c6c882bb01b103b62c1844681b33f447c380751f9500863198020813f169c6d340218042036404f8f4d02a9027e06c8199013e086c010802d04260e9411380ad1d660a1c1b340d983320364010409f83ba00841118193064e05ac1d28249044e1b9404f8dd681cf45ac34d8fea81b304440a54021822205ac01080d90c8e469206cc021022200b40b5819901b2086c07381950d3a033487080ed2525065601080f902d600b401080d90332086c0ca80e681db06349429017252207e494740e78222498c92f90090806033424c40d9804200b40b5819901ce03b425d869d01b247ea0cac93525a905261668da525c2214a076c02101da03e60b590aa81db05ac010802d038a24d496a80e7804202160b5919680430084088808501ce191c3228111033a4802042c021022200b40cc8085043603b407b814901da0664042821b004200b407c81518d3a481c9048feb019a16d490540f9805a066410d80f725aa0aec7cb40ed8332021410d80211fbe47ac8f685b5019a47ba042c1c50042044401680ed010a1a7c07b8359005a547434f90cb1f2e06bc0f082a6810b00840768111010a03e48f44085805a021207cd0bd092204247ef40ed8042044401680ed01ee03e40a4c1490d3a480a0a4c11106b103e60ee802d0292067407c869d21961a74121906b1fd603141fe836306d10526016891325aa22dc8658f972b9207840d740ed804203b407cc04b22d503b6010811123d242f47ef9063033a07741fe80c506d206cc41a82cd23dd033e088821880e71be437f929e80cb1a7c016823501f1008601080650185019e10681c7040251ac2da81f280cb0664088801480430664010821b00ca044410f4065833200b406c8021022205ac03380650d3e01cc0de81e721ca3e84134903280e71a7c01681bd03ce246c489861d101e4c6448c8d912aee3de481a80991f05019608880652c7243740e3814904d603b4100406586aa0444032819500e5019e088802d1b96033c0a8823121ba071c34e8067254908c61658dd882a341f40a89275101e0b0a010c1110332008410cc015018500860e2819901b200840f2c6450c8e069e08880cd236d0086088802d004258e40678065037a42b2032ce9f06aa436483d8f2f24e6402c23080c525f2379448d861d0ac2158c24688151b223c340328f790676101ca1e40cfa4d64a6c06790e28043008401681a721ba071c34f849104d6) (q (ReplayFast.packedGroup 6 0x23ec8b940198076461c00c8114822f0a5c27341158d3e463200cd1870d3a045400c86151fb9006600c86150362477200cc00d0c2a477c03d801923c1045647d91e4816701ac10e80b303be078c2a9855b0025042e9c3842d043a154c05940f98022000c8bb80358006004401f843f0069036606c8011000600fc21f803501b20376008800322ed0366b1680a50d3610fc00180d90016037403080530626045c07c810b0626014c34d845d0886033408a82050d6e1aec36c86c12cb2046c3e3908b2b4a456a08dc1bb1d290456105822b2116423c16694b081f31a6c07c845d0a5608ac82e40f98cba000c21f869b00c20c4c06e80f90476095c08a4117800610fc34d80610626014c06e8461021703e411d825702160456005870f0c9202e4084820b02ce0fd41de8d3f11560a34af8410b92ba5752084c2891d5a14aa07cc003087e018434d80dd0016014c102820904160c64a5180cd238e03a619f87e52a050376001918481b3044421f8064814b1a6c06c407380e605ac05240d9a20e05ac8d740d18c3e5912041c69d12360b3418787fd1112020caa2407d895a01f205ec111231502d6088918b0c7e190c8c780e9232502be609868311f6019caad409d8c2e113c154892c812b3f340b58fac80ff084474e407180e2187203cc13501c60bc2025c0a101a217b4091402d80f6415a010d0f50007000c02580208053093408a402183320084001811d0c6e089c04e841700ae596402488fb18420e841cf95ad0f860acca18868103d9000e05780210c6e01fc03d8003033200b4a8f81b3005201e418290fd22024c6416190fa80f3008431b8003061900b60888021022e00b401580950006008408b802d005601e4821914f227e118437f869b016901e60018117005a0aac0b6804f017a443c8898079212502d600180f927c1025611386370dca14ac04a820f0bfa135c9b882668057089c0c5802b044202d2016c635004304440168467004100b6016824900410276b648895082e3d5456d8196811b11b42d4809c805b000c8818633000643f40468003005a43fc37c8021000603346a780bd01b21a6c0928461044e0aac0d690931aae444a06cc6470042000c48d9319015a0aac0d98305222d02f6155903a811b18cc00180dd017a008406c91471f7244fc066808d229a0b342da91490c9a453c33891112632014c7b881a281b302f400180dd21fe191c01080a700061be408480d90c8e0084001810b0922046c34d812508c23c92092d10f0162451208dc491054e35141508de504f2443c28d855f08ba450405881448217425c84983fd019a02c47bc909f2142364434d87f281b33edc7c9846101b212443268de50d363f0a084cf85208240b4248810920761a6c058904881ef11842488f2481bb02f4960800303322c4443d942310c2008205ec227004100260048c4e80db15d4036405b8d821ad2016c6390042000c01c822705d207047af950f057a1b04092402180420034319800302160084025802c806f23ec07b4029805218e4a8f8235090a00dc6ee40218042016a014c235023602f2010c0dd015e18cc095869f023a000c060951f046a06cc0ed82bd069600a4065814b019a00820a5d51f046a030400181db057a0d2c014834d068203dc11a814a8053030c014939282973b743d286bd28b104ae319812a8293157c16a412b823a000c0cc80c12a3e08d476e8b1105fa508c15e867d024b0d3435a411d8222045e01686330006042e066808c81bb191c06e40ff864e1ba416440f98c82191c8a4408d8c8a0232063c633018d039646688b70b65037e07f8b3681b311847de8d571f25031e193870303ad02f61af822c80b3138c1638518805b002c01686ff0dfa000c02c9106813b0f441e7842b08e500b602d800b0222027406c80bd005a1a7c057c00321fd00b6063802d01c64b540019090813b02740019119061e1a740668149222d027606c802d0006038c06f809d015d037e071832c815f033406c8003024a02bc1b080e522ad02be057914e81b3044400190fb01be000c06c80f902161a7c18681170c2a0bec1fd9112822f45ac8a893d728c60fec157410b82560474085903b022e4112095cf210c2a146c7169112823b45ac8a88117aa96518a085c4612bbe440207cc64d01bf000c88380030d3a0c3c0a4830c80670c04a94402d806618cc08880df005a000c881800321fa1814326910503f2440202cc605220900b602d80df005a000c02c90fa81cb06348aa40598006440c00190f30006441c87e830d059a07e402c910104760cbc214833f01ca0ca206fc635005a000c87d402d805a037608880d9800643f2057c18d229900b6019802d015e0b5c063c00321e502be0168003065500b6019802d00b6000c15d869f21fe1854879402d800600b40578f85038e3ed47dd84612bbe3ef407081e11bc902be016800300b60aec04ec69d0d3e455a039d13d0d3644da02dc00321f100b6016803380063eb2016c02d00661a7406c8003223100ce0168003054e03842458277048624b40289092805b000c7da800301b24432001c00b000600cc01686470c76023c088821f03be1b948b486910d2631c42178431015e0b02016c02d011e05ac02d893500e5023e31b811701b901ce319800300b601cc111803302d6023a039c16b00b601cc001809d01f2) (ReplayFast.packedGroup 6 0x8e3199616803718cc1139616803300049ec40138002244a006c63f0013000413a40078006004401f40018002003434d80070222002401d9256801304440048001000e02c401d91de80130004006869f04c90006009800107fa003400c8443077a22ac48c848b00120f4c34f843f000e185c8c3871b0caa3b0412d81b31b761b4ca1c919c80330024000801307fa003434f80070c2e571cae484ed116a4bec484962d230e00c432a919f00823b748ce954f22ed002600c80090076000400983fd001a001c30b904f22ea11847bc8f251166122c248930d214e029c12c820b1b763b7c8c7401980320024006843f023e018200cc00d0d36001c00ac03b2329002600a822708ce004c006869b087e001c00086170076029c83c80f70011005611384670c66004c1da800d087e001c49b803b21ee088c0aa893f2a1e0334087831b01da03fc3748489041e1ad42fe8032802700ec00381cf2311003601d800d0026001c00a9187000e1a748ca4015800e18548b14013800e4632006c007000200ec8c68057017a1df48c4809d22c5001e003800d02d601ac87f400d80d6003400380490022470434e806704d90036003804900220034009811100c9004e00380490022004c03591c0802700041fe8007009206e430b869b0d3a466c75885bb10e220346c895c90b66008c012956d077a17042a08f2b105603f411e82eb083500360038049002202948d340078002012430b800700ae16ec0068147002623ec8b340138002185c0038057009216ec006801110e205ac70194b908ea122c24e83db07ea100c0b491010a165a4a006c00d002643f418191a48027001c0008017088a0b9c024861700ae16ec406800d037242b4829850f00f646ca003c00d0092004400a801b0d3a001c6c88013229e439c293809b02d6421c22e9285042200a400c823b2c75004e00d80070d3a012400880010c2e441c03e814700aa01440094007800201240dc8617000d01f6024801100361a7408d401b801a3a7c00a8049002258dc85490f900a205ac04c811d00f6467200ac00d009200440cc8001002e022400a963700fa3a7c00d80010092004487c816b01320ff475181b90c2e4144062885f02c6008c1ae823f1016202442588ab116a4d543c2956d077a57242d9821705c214d42ca8465092a229203ec1990002005c0068089002a0124008869d02b6006c82e40498002005c001803f00fa1114024407d80d201ae34f80d880d3000c8be4049800645dc34e869f230a01cc8be403382721b52009c69d000206e430b83fd2196090c0098069017500a6000801705a21a7416740198002185c42640138486067a004d0d10d364352003c85110ba4d540fa819e800300640f8800701b2001c000803b0d364652003c0070076004c8c64007800600a403e8013000200640308313000e189c024893f0d42078c03595290ed62edc084822b001200cc87f40099baa5a4a003c0132376004c0058003001200fc003820b2962033402e40078006002401f807d0032004c25981bb0052057c8d38061062604441028207047624fc3c7885525f6061c14f828d054a001c1619146800f040c07780070232021a024c049041100a600981150052000c004803f000201f400c80e7018e05ac8098111203203a4057901e81d300a400981150032000c004803f0016033481182cd0626000430b86490172408408482a504160f740c481b310960da495b839727e203a208ac029003207c406c40af89660b0a03ec0130032014c03e8060815b014c030407d8032000c029803b000201f434d91e480fb004c00c806780a645aa014c03b0026000405690008027004c1738018802700ec0148fc9003201b402b82850c16180c0888029049200241d190f704f6041427e8067015e03d4496858300260bf427285f5008500a6001801900ae00a4149800d001200fc47d9167026645a2014c019000201f401480571b9245b2014c1150d4200a402483c4822b015c1a8802903c60982014c2570c4e015c14582290052105a03ec003003201b4004803f00ae01f4aea8871050a04540998fcd1c0604942458142824b11d427c8168822b00347e7407d80f623ec7f24049aa060dbc02440098012006403e804f02623f42074d5290eca03a203ec019007600040f8869b01b24652004c0190002045400494db04b212b4297807c822b111400c40c780025872056c69b200d012631380cd01d100060008049003101ce00181608003031c03980190002076c0564001818e000403980030032089c2338633126e05547d940c780e6006406382272a1e24fc3df94590d823b72063c01900e60c5418d80c700e6000400c831f00063f72000c0730032072c000811501da094a08ac001003201cc1cf81cd0caa3c2412a8f070356089417a82f92d6243ca000c01900e6000408a81cd2cb9045600c8073039603b4a878255003103b618a842280e7060c00c4033802603d40f180328033006403980dd0d3e000c0b0824080e70454136807b00e6045474f8019000645dc07681112c6e047402a9164823b0fec0dd86172bb63314986931912424c0c0c2878f034257f433a82e12d720cd4131835d097e1b82003c1bb1c46237c0034073822a01cc08a811d201205ac7da411d836223ec8f3411b822a49a40b59106822b1a7c34e91c10d3a))) (q (ReplayFast.packedGroup 6 0x19c85380a7001e463416a855f023a0222043c067214e013c09880a7001e463404c900307f602e47f682251f1a027404340b9810e1bfc05c9194810f019c853804f0262026480180a7001e46340628461010d02e60bf82e28133019c853804f0262192405c9191019e3fb437c8098819f019c051c0a3214d026632480b900ce429c0278131014e082c02c817f0866026204ec14902390226115800b019a1bf483b408784563e32033c059001e46340338051828601448c8406da0e6009c8f04067801e463402c8127001e4634248810d001e019c05891132a0e0182033c0f10385016600594f2809701bc889400f8096003c067404b8c765964025400f8076015c43491950dfe00946c8800f0416016410388fb09360d1cad6856e801f019c01d805710d2465437f809d12b6026402d829f23222344007862f0abe15d403685b108823cec26982910112092a036c4fb03a61c8a033c2490061016e152809880b3082c02c8e0100ae081c10288d102ee016a02cc03b2322015c43491950dee012c03382490c3e016403680872922034406b84fd01b6037c105820501b23074351844d0d9d037e04c829f01e9036e2f1803e81b33cec02b820504fe081a06bc03b21ed034630184e909d613f4ad8408780ae0a1202cc04b00764644067806700ae21a48ca86f700ae23442b4855f0c3e189c06f82850c1609ec1e584ed00b202ec3e4845d01ce3cec18586cd0789012e067803b00ae21a48ca91910dee019c088863b29e6189c47d804b00da0a1446885250c06182c13d94910abe139c62f855300b23dfc3e480871e761b341e28f110649021e02b845d0d5e057410388ad06164cdc04340cf8076019c47d91dc8193009c7d9404ba75a012c92a40838df6020a015c6350055030e37b81d4818318fc0a340ab814208da025c64700950286001918c81231bfc0ea408d960e464203fc0030dfa572c07c9238808f190c06691e280630ce401f401b8dca006a014c07b022200ec30a803127ae518c28d802900060044023917909da000c6b1917e808f000c8bd403180fe02342c28031008e009c8c886f9001a002c3269130811b00a403f8027225900c6018946309f6024203fd0f7011a01fc8c68029231211849eb8edd18de13b431d91910df202ea046c07f231a011c014877b20de518c76e851b0c76391437c812d00aa429c0718f8c80ff413c8c6800b22ea1934014807f23220234637912c80ff011c01486f9054a01fc066804b00ed023601884ed0f72011c23083c1023e22b496c855f258e0424a68830b063e0494ac8924880ff575c04c820b042224dc9224047822200ec04692110c6600a4925861527ae02c42c294631dba463427692470c76011c838846101424644b2b874500de495437e807e81431be40384047a7ae518c2a485850c6600a40138047046a03040488f5f1622146409e82bc811b00a4925861527ae02c48c684ed248e02340bc9071004e44ba048c7b9001e595c2eb848701a10236152912f029e4642025c3d3275a18fc92d402980760ad4046804b06ca00a2025c00700f24632014c635010218c458782bf01564f5c27c93ab28c6044401d804d01c6012c298810705460b6418b831d0bfa05342428ddd01ae032433d867f061200a2046c1110c622c3c87e408185be085400190f680ff494c06c80cd24a901e631a9191214e02ac31d80518df2049a025c11127ae518c03f84f90a6100f696f808c804f030c09a804700a2140c27e80270096020401e8159090d00f602381350186014428184fd004e012c040939301c6144463c8123036e02fc0fe836b0079012e023804a804f014427e8503018604d40238171014201e40678081004e036c70c8329069215e41158090819f014403c84fd020a08ac0b880cf06865a1a067c0cf1cd1041627e8135008e048c067c579090d01e6023805109fa140c088813500f20ca42bc8b37054613aa050c03b019d01e61ad84db0cc10146050807902a204d4adf82f100a208ac0a940a188ce014670695bf05fe030c09a804700a20d6c33080a109b6048c27a84e680a3014409a844880a34f5c7068349012215b42bc95bf0186044409a80470196009c0828081065234cc26c805103360504288836f0da901461918050814304d4023835b02a6028495e934d073257ea0a0d39f0da901e670695bf05fe030c03c82f326ce0d040a040898f5e02220a9c04706b6009c0024151808e0bcc09a8e0d072a0d04028407f8af205649e94001800201fa038c00100e1052e00082a0828f00046344145800209da0a1c001064104e60008330821b0004086412d80023512095c00104f1049e00087fa824b000413841218002376208fc0010705047600092ee81c30004070411b800204b203bc00100ed0456000817480bf000402f410f8002509a084c0010c0d040e0008cb281ff0004b4440fd80021c3207bc001071903be000885281db000417240e980024b22073c0011a8d036600083ac818f000463340c58002577a05dc0011b2902be00083ae814b000448d409d8002245a04dc001122102660008848811b0004225408980021e5a043c0010f3101f600081f680d700040fd4067860643da032c00b00da0ce404681a480ab000415d4051824e059409040498002191c1a240338002191c33c4029845e1ada012c0010c39) (q (ReplayFast.packedGroup 6 0x2431a8111005a00c46098683011e009c28d855f007e45ec0718173209a3f1c8bc80e501fd00c601690f50006105487b402d805a00ec87b813b02f900b663780270d06157c31a802d005e00ec8278c6b232900be01d9188805b1a0c2af8635027600bc188813b022200b48298c6b237100be06981d8805b191c038802c801300840098635000a044401d90f918de009c0049199230e468c82886470dfe01da010c0052336004c0888021007600968c6917d015646c487f91c10c8e009c04890548043023c87f401380c2023c8794009a32e001601a80050042004401880590012004c0a1832b024d004e0099103004a00c401a80090922004c002802100220164001843f03d646ac07e803d20b100960b58013220500260048025001605ec8584025804a01e401040258012004c8598005004200440f786ff005e0a5414c8e2321d900260108059001200dc0278039004900de0028021002207ac37f8635235d00260278131004200d402c8037001201bc0288fd2806f0084009805900a23f52012c1310129004e0108035006210fc02c800500061be4152809b25f6010c009812700c2014c01b8021004a061a01bc16b026242aa012c021000a06e404a40138df2008402c805b0416001404d92fb054a1e1401a8031087e00dc0128d91077e010c0018205040e002c11d830b00c20644066803500b208ec0138031002642d40718fd6802700944698013102e22dc248814b1c762514087809701fa16e41fb858f02de394ca75404380b2008437c8031087e03c401b805b0416081411d80050df2004c95b8b73034500d600280210022044401a914f0dfe010c8a5806f01da4522021c059000a00840088111006a453c37f80a5006210fc152805b006e12cc10582072292002c102830b01aa08ec0c8914c806f001400180ac806b00d40188059022200dc03b9053004e0dca01bc0050042004408886ff237100d608890fd02d64692010c005000600d4010816b22f100860108004806b0014018843f03e200dc01a8042806f0014001803f00ce096403d94c1006e00c402c80251b2240f40459124806f07c40028031087e000c0338035008600fc03d804f026200dc02c80251b2201247fb808b1f1501260f88005006210fc03380350086016402a4043800601fc06982b8806f00140018031087e00f2018c005000601240188005009201cc01b804300960a0431a8ca48097010c01b804900ae0014039804b03fe24d2021c0430097012402b88d10b0618d401b91668087012402180650092010c02c8079000a05ac02b8073007203ec7de40438092015c01b800500b201e408a9167235206cc14e892c806f012419c806d000a012402b813300b200dc034916d000a016403680490096017401b8069022a06cc0058057026e018c0128cc507ea02944448013127a035432486950d261d4c5db92d700863f9c7f482a502060b34054873680d3004c45b892d089e160c245845d07be51bc05d4063800a01cc8b9403780ba00140248073006d0176024805711a2160c0368005026601bc8b6404b80da001402480570266017446885830096012402b805d11a2160c2ba800500e601b402c8c130a3601a400988b707be122c79d84710ffe13d4031813f1bb501a6024805711a2160c00280730dfe45ca02ec28300910026002805900120b0c986931926060a3c79a404980ba18bc066806900ba01ec0438005002201b416980490a36304c03c9150810f01ec02e863500da46ec1fd91a680bb0014034801100da01640018dcb00264adc03c808700b6082c0308053040a08ec714805d030246ea043c06d010e02241fe83f500d200140088dcb00f2454c9519021030202ca044c05900da01a400280111b960484043d1a7000a01a40088dcb00b205ac31880cd00f245440858005022a06e47dd407981da0012034c069000901b61768111236100e601c800480cf0014001833680a30014022c1b9022900f601380608073026c05b8012800b00ec002402b81923e3200dc06d2261003e87b8027209d0016088918b007a028c01c800500a2019c007918d0922006c095924c803700f4015862d0c9a006a01ec02b232200140338059001e463407892510dea00f409390a6807b01640159191000a019c07892510dea0294986920f014e082c984403980561be48c8402b800a019c380924f000a014400b806700b20444007918d019a05ec01c9251249a10dc201802b241e07a40da803d0416029c8538491015e03dc65c845d0202465201ec403030a044c42592fb1232026c39486768057019c00280cd24a20e9402c800f231a00ac1139195014e1bec04990a6800b014400b8059001e463403c8089007a13a42758005094612d4253400584b2029c1b2804f008a1f6c7a38004808b1e8c35486d4807b02c412c94db0abe1e84022851b007a122c043403d807a0f7a043c259014e536c1158086808b1e8427381170a0e0e2c02284a3010d0226007918d00a201e4a6d80170112141c99c844909ce046404f408980b218d48c891950dee0094438800f231a014403c80a729b60c2c12c801710c244c420180c10a3613ac2af80e704561f2465680878daa37fc72780be80a3003c8c6808700f2021c853806700b2003c8c680512259021e0338d4f1ffa05ac7d9406780b2021c02a808707fa) (ReplayFast.packedGroup 5 0x222002c0008003000e002400690fd017a46c4013808f236a1be400880050e4e069a002c11126b646dc0078111234a414c0029199236618f4038401181020002006c03b0019003e0e8864f0dca08e2006c001000643dc005800d161e4622006c001000643dc04791910df2001c0078005230e0024050800b08c203148c7864d232a0c3c05a86e501de082c011400991f6001e87980010006458c003804122d9001e0058007161e459a003c001000e1be4047916e800f00341b94001822200048b4800122c203ac000800522ca00ec000806100160024008953d008e04a483080070149002601d8001022204bc004919504be482c16680a50236017c00380f28013000401d9163000204bc076800900f64812004c64701050006088800121fa000419b800b161e002400080270222414c8d2800711aa22cc03a88fb23610026000800504c900060008009000a45da004c001000a002404290f88013002432381150372000400280dd02223f2c87c91a301c6009c37f905100d21c6c07e919a8013000401d8005230d0006005803b000245d40078007019a585409c9192800f4c343fe8b0505220492000c0010486191c004803f000e424485b8027012240ba004c0090c8e00ec088804d01c60054013816b002646047e3904d22f21be41fe8145003211840124013802204540dc8fd51fb2030c7c340098c8e004c00b8009019643d400890390122441a00bc6470076002400ad0f5049e0452009c0010486002484840018002006c0098015000a3f2a009c0010c8e001400980168037038414d8299258a01aa00bd0f521f2004416e40138002038c0038013001207ac07040098d06160c004401381c60004323800500261a0c609855f0b06146c85480c72335004e00080e3000e00fc005800506aa03b401982cd233a03548d04001802a00ec0028017230e006c0158fb3002621b497d8b07232218d43418c6f1ffa157c2c1800125d6463200dd0f70052009c8ca830f00d621b497d801b231a160c82786830119006e8ca830f00d621b497d80e3214e007c2af868323222c1c0074017807e038c7f64015807600548ba8015007600148c38015002e00ec00580210c2a46340e4918905ae003400e864d003500563238045000a45dc87a816b22f2005416b800d060d00563238017035e0052010c03b22ea00ec000806b10da4bec87b803b001e2c1c8c886350d0600bc2c1801d2319005608891b9000201ac43792b7007646547148647053203a2000c30f002a0a6c1878003000a0444070901d0a0a453c91a8027037200048434013842201f2004c0130042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41159 : (runProg 6 (evenMask 217) (s41159,get4 s41159 0) p41159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h66 h75 h89 h105 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s41159 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3333,Z6810,(R u65 Z24 65)⟩,⟨Z1082,Z4250,(R Z7459 u13 13),Z1082⟩,⟨Z1827,Z5045,Z1827,Z1827⟩,⟨(R u112 Z2476 112),Z5870,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3536,Z6999,(R Z295 u66 66)⟩,⟨(R u96 Z1241 96),Z4518,Z7735,(R u96 Z1241 96)⟩,⟨Z1963,Z5318,Z1963,Z1963⟩,⟨Z2663,(R Z6177 u10 10),Z2663,Z2663⟩⟩,⟨⟨(R Z591 u10 10),Z3756,(R (R (R Z7182 u10 10) u11 11) u75 75),(R Z591 u10 10)⟩,⟨(R u96 Z1452 96),Z4749,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2168 105),Z5434,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z2946,Z6380,Z2946,Z2946⟩⟩,⟨⟨Z894,Z3986,(R (R Z7317 u11 11) u75 75),Z894⟩,⟨(R u32 Z1629 32),Z4928,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u105 Z2338 105),Z5631,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3108,Z6712,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3395,Z6860,(R (R Z163 u2 2) u3 3)⟩,⟨(R u118 Z1125 118),Z4314,Z7506,(R u118 Z1125 118)⟩,⟨Z1853,Z5078,Z1853,Z1853⟩,⟨(R u113 Z2510 113),Z5980,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z331,Z3617,(R Z7052 u10 10),Z331⟩,⟨(R u25 Z1312 25),Z4582,Z7796,(R u25 Z1312 25)⟩,⟨Z2010,Z5353,Z2010,Z2010⟩,⟨(R u118 Z2771 118),(R (R Z6246 u11 11) u75 75),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z665 u73 73),Z3799,(R Z7206 u10 10),(R Z665 u73 73)⟩,⟨(R Z1513 u89 89),Z4769,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R Z2214 u11 11),Z5481,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z2995 u121 121),Z6428,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4050,(R (R Z7341 u11 11) u75 75),(R (R Z960 u3 3) u17 17)⟩,⟨(R u96 Z1649 96),Z4945,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),Z5687,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3147,Z6739,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3463,(R Z6907 u10 10),(R Z191 u66 66)⟩,⟨Z1159,Z4386,Z7565,Z1159⟩,⟨Z1873,Z5151,Z1873,Z1873⟩,⟨(R u49 Z2579 49),(R Z6041 u13 13),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z351,Z3653,(R Z7073 u13 13),Z351⟩,⟨(R Z1358 u89 89),Z4666,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u48 Z2039 48),Z5378,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2820 119),(R (R Z6288 u11 11) u75 75),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z715,Z3855,(R Z7251 u10 10),Z715⟩,⟨(R u96 Z1546 96),Z4819,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),Z5535,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3033,Z6533,Z3033,Z3033⟩⟩,⟨⟨Z1005,Z4118,(R (R Z7376 u11 11) u75 75),Z1005⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z4969,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z5749,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u118 Z3201 118),(R Z6762 u10 10),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨Z263,Z3508,(R Z6933 u13 13),Z263⟩,⟨Z1201,Z4454,Z7644,Z1201⟩,⟨Z1931,Z5226,Z1931,Z1931⟩,⟨Z2635,(R Z6111 u13 13),Z2635,Z2635⟩⟩,⟨⟨Z403,Z3682,Z7136,Z403⟩,⟨(R u32 Z1414 32),Z4730,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2076 112),Z5406,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2865 u55 55),(R Z6348 u13 13),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z773 u75 75),Z3874,(R (R (R Z7293 u11 11) u13 13) u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1579 32),Z4903,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2303,Z5586,Z2303,Z2303⟩,⟨Z3082,Z6592,Z3082,Z3082⟩⟩,⟨⟨Z1034,Z4182,(R Z7417 u13 13),Z1034⟩,⟨Z1796,Z5001,Z1796,Z1796⟩,⟨Z2453,Z5788,Z2453,Z2453⟩,⟨(R u119 Z3254 119),(R Z6783 u13 13),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3351,Z6819,(R u65 Z115 65)⟩,⟨(R Z1094 u117 117),Z4266,(R Z7487 u13 13),(R Z1094 u117 117)⟩,⟨Z1834,Z5056,Z1834,Z1834⟩,⟨(R u112 Z2480 112),Z5955,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z300,Z3561,Z7015,Z300⟩,⟨(R u96 Z1247 96),Z4534,Z7745,(R u96 Z1247 96)⟩,⟨Z1972,Z5328,Z1972,Z1972⟩,⟨Z2672,(R Z6221 u10 10),Z2672,Z2672⟩⟩,⟨⟨(R Z614 u75 75),Z3761,(R (R Z7188 u10 10) u13 13),(R Z614 u75 75)⟩,⟨Z1463,Z4753,Z1463,Z1463⟩,⟨(R u105 Z2172 105),Z5453,(R u105 Z2172 105),(R u105 Z2172 105)⟩,⟨Z2962,Z6400,Z2962,Z2962⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4002,(R (R Z7322 u11 11) u75 75),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1636 32),Z4933,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2345,Z5649,Z2345,Z2345⟩,⟨Z3114,(R Z6716 u13 13),Z3114,Z3114⟩⟩⟩,⟨⟨⟨Z173,Z3433,Z6872,Z173⟩,⟨(R u118 Z1130 118),Z4330,Z7523,(R u118 Z1130 118)⟩,⟨Z1858,Z5093,Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z5996,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z335,Z3632,(R (R Z7056 u11 11) u75 75),Z335⟩,⟨Z1325,Z4606,Z7817,Z1325⟩,⟨Z2016,Z5357,Z2016,Z2016⟩,⟨(R u118 Z2775 118),(R (R Z6257 u11 11) u75 75),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z670 u73 73),Z3828,(R Z7213 u10 10),(R Z670 u73 73)⟩,⟨(R Z1518 u89 89),Z4774,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u105 Z2226 105),Z5489,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3002,Z6448,Z3002,Z3002⟩⟩,⟨⟨Z972,Z4066,(R (R Z7356 u11 11) u75 75),Z972⟩,⟨(R u96 Z1653 96),Z4953,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),Z5697,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3155 u117 117),Z6746,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3488,(R Z6916 u10 10),(R u65 Z226 65)⟩,⟨Z1175,Z4406,Z7576,Z1175⟩,⟨(R (R Z1896 u5 5) u33 33),Z5176,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6064,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z377,Z3660,(R Z7080 u13 13),Z377⟩,⟨Z1369,Z4682,Z1369,Z1369⟩,⟨(R u48 Z2047 48),Z5382,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2831 119),(R Z6294 u13 13),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z720,Z3859,(R Z7259 u10 10),Z720⟩,⟨(R u96 Z1556 96),Z4848,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),Z5542,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3046 u121 121),Z6545,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z1015,Z4134,(R (R Z7395 u11 11) u75 75),Z1015⟩,⟨(R Z1759 u97 97),Z4973,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2410 48),Z5764,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3211,(R (R Z6766 u11 11) u75 75),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3514,(R Z6944 u13 13),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z4470,Z7651,(R u32 Z1210 32)⟩,⟨(R Z1948 u54 54),Z5258,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2645,Z6120,Z2645,Z2645⟩⟩,⟨⟨Z498,Z3688,Z7151,Z498⟩,⟨(R u32 Z1424 32),Z4736,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z5413,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6354,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3878,(R (R (R Z7298 u11 11) u13 13) u75 75),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1599 96),Z4907,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2326 105),Z5601,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3092,Z6608,Z3092,Z3092⟩⟩,⟨⟨Z1038,Z4198,(R Z7425 u13 13),Z1038⟩,⟨Z1809,Z5012,Z1809,Z1809⟩,⟨(R u48 Z2462 48),Z5816,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6791 u13 13),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3372,Z6828,(R u65 Z127 65)⟩,⟨Z1101,Z4282,Z7492,Z1101⟩,⟨Z1844,Z5063,Z1844,Z1844⟩,⟨(R u112 Z2484 112),(R Z5964 u10 10),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z320,Z3572,(R (R (R Z7037 u10 10) u11 11) u75 75),Z320⟩,⟨(R u25 (R u9 Z1260 9) 25),Z4550,Z7767,(R u25 (R u9 Z1260 9) 25)⟩,⟨Z1990,Z5333,Z1990,Z1990⟩,⟨Z2676,(R Z6228 u10 10),Z2676,Z2676⟩⟩,⟨⟨Z647,Z3765,(R (R Z7193 u10 10) u13 13),Z647⟩,⟨(R Z1490 u13 13),Z4759,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2179,Z5464,Z2179,Z2179⟩,⟨(R Z2970 u50 50),Z6412,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z931,Z4018,(R (R Z7329 u11 11) u75 75),Z931⟩,⟨(R u32 Z1640 32),Z4937,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2351 48),Z5662,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3120,Z6725,Z3120,Z3120⟩⟩⟩,⟨⟨⟨Z177,Z3439,Z6889,Z177⟩,⟨Z1138,Z4354,Z7533,Z1138⟩,⟨Z1864,Z5108,Z1864,Z1864⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6008,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z343,Z3639,(R (R Z7062 u11 11) u75 75),Z343⟩,⟨Z1350,Z4630,Z1350,Z1350⟩,⟨Z2021,Z5363,Z2021,Z2021⟩,⟨(R u118 Z2780 118),(R (R Z6263 u11 11) u75 75),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z3832,(R Z7221 u10 10),(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1522 32),Z4780,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2240 u75 75),Z5505,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3011,Z6460,Z3011,Z3011⟩⟩,⟨⟨Z988,Z4082,(R (R Z7362 u11 11) u75 75),Z988⟩,⟨(R u96 Z1657 96),Z4958,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2389 112),Z5706,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R Z3179 u54 54),(R Z6750 u10 10),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3495,(R (R Z6920 u11 11) u75 75),(R u65 Z233 65)⟩,⟨(R u119 Z1184 119),Z4422,Z7595,(R u119 Z1184 119)⟩,⟨Z1906,Z5193,Z1906,Z1906⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6092,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z383,Z3666,Z7099,Z383⟩,⟨(R Z1385 u11 11),Z4698,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2061 112),Z5389,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z6309 u13 13),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z3863,(R Z7266 u10 10),(R (R Z747 u11 11) u13 13)⟩,⟨(R u96 Z1560 96),Z4860,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),Z5550,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3051 u121 121),Z6561,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z1019,Z4150,(R Z7399 u13 13),Z1019⟩,⟨(R (R Z1763 u66 66) u97 97),Z4981,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2430 112),Z5773,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R Z3235 u55 55),(R (R Z6771 u11 11) u75 75),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z281,Z3521,Z6962,Z281⟩,⟨(R u32 Z1218 32),Z4486,Z7658,(R u32 Z1218 32)⟩,⟨Z1954,Z5274,Z1954,Z1954⟩,⟨(R Z2649 u50 50),Z6145,(R Z2649 u50 50),(R Z2649 u50 50)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3713,Z7172,(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1431 32),Z4741,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2153,Z5417,Z2153,Z2153⟩,⟨(R u118 Z2879 118),Z6363,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3882,(R (R (R Z7305 u11 11) u13 13) u75 75),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1603 96),Z4915,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2330,Z5614,Z2330,Z2330⟩,⟨Z3099,Z6628,Z3099,Z3099⟩⟩,⟨⟨Z1042,Z4214,(R Z7433 u13 13),Z1042⟩,⟨(R Z1815 u97 97),Z5021,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u48 Z2466 48),Z5834,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6796,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3385,Z6848,Z158⟩,⟨(R Z1117 u54 54),Z4298,Z7500,(R Z1117 u54 54)⟩,⟨Z1848,Z5069,Z1848,Z1848⟩,⟨(R u49 Z2496 49),Z5974,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3613,(R Z7044 u10 10),(R (R Z326 u3 3) u5 5)⟩,⟨(R u25 (R u9 Z1270 9) 25),Z4566,Z7774,(R u25 (R u9 Z1270 9) 25)⟩,⟨(R Z2002 u55 55),Z5343,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2680,(R (R Z6238 u11 11) u75 75),Z2680,Z2680⟩⟩,⟨⟨Z654,Z3773,(R (R Z7201 u10 10) u13 13),Z654⟩,⟨Z1506,Z4763,Z1506,Z1506⟩,⟨Z2188,Z5473,Z2188,Z2188⟩,⟨Z2988,Z6418,Z2988,Z2988⟩⟩,⟨⟨Z936,Z4034,(R (R Z7334 u11 11) u75 75),Z936⟩,⟨(R u96 Z1645 96),Z4941,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),Z5671,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3131,Z6734,Z3131,Z3131⟩⟩⟩,⟨⟨⟨Z187,Z3455,(R (R (R Z6901 u10 10) u11 11) u75 75),Z187⟩,⟨Z1142,Z4370,Z7544,Z1142⟩,⟨Z1868,Z5120,Z1868,Z1868⟩,⟨(R u113 Z2558 113),(R Z6035 u10 10),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z347,Z3645,(R Z7068 u13 13),Z347⟩,⟨(R Z1354 u89 89),Z4646,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2030,Z5374,Z2030,Z2030⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z6282 u11 11) u75 75),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z704,Z3848,(R Z7232 u10 10),Z704⟩,⟨(R u32 Z1532 32),Z4803,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),Z5513,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3023,Z6472,Z3023,Z3023⟩⟩,⟨⟨Z992,Z4102,(R (R Z7369 u11 11) u75 75),Z992⟩,⟨(R (R Z1733 u33 33) u50 50),Z4965,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z5715,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u118 Z3189 118),(R Z6755 u10 10),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨Z244,Z3501,(R (R Z6929 u11 11) u75 75),Z244⟩,⟨(R u119 Z1190 119),Z4438,Z7609,(R u119 Z1190 119)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5213,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u113 Z2616 113),(R (R Z6105 u11 11) u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z391,Z3674,Z7109,Z391⟩,⟨(R (R Z1410 u75 75) u89 89),Z4714,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2070 112),Z5396,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2840,(R Z6328 u13 13),Z2840,Z2840⟩⟩,⟨⟨Z765,Z3869,(R Z7280 u10 10),Z765⟩,⟨(R u32 Z1575 32),Z4891,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),Z5566,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3077,Z6570,Z3077,Z3077⟩⟩,⟨⟨Z1028,Z4166,(R Z7409 u13 13),Z1028⟩,⟨Z1773,Z4990,Z1773,Z1773⟩,⟨(R u112 Z2434 112),Z5784,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3250,(R (R Z6778 u11 11) u75 75),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z288,Z3528,Z6970,Z288⟩,⟨(R u96 Z1232 96),Z4502,Z7665,(R u96 Z1232 96)⟩,⟨(R u118 Z1958 118),Z5309,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2659,Z6164,Z2659,Z2659⟩⟩,⟨⟨Z565,Z3733,(R (R (R Z7176 u10 10) u11 11) u75 75),Z565⟩,⟨(R u96 Z1445 96),Z4745,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2164 105),Z5423,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R u49 (R u25 Z2902 25) 49),Z6368,(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3886,(R (R Z7310 u11 11) u75 75),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1607 96),Z4923,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u105 Z2334 105),Z5620,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3104,Z6672,Z3104,Z3104⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4230,(R Z7451 u13 13),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1820,Z5030,Z1820,Z1820⟩,⟨(R u112 Z2472 112),Z5849,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3322,Z6804,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3335,Z6812,(R u65 Z26 65)⟩,⟨(R Z1090 u117 117),Z4254,(R Z7460 u13 13),(R Z1090 u117 117)⟩,⟨Z1828,Z5046,Z1828,Z1828⟩,⟨(R u112 Z2477 112),Z5871,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3540,Z7000,(R Z296 u66 66)⟩,⟨(R u96 Z1242 96),Z4522,Z7739,(R u96 Z1242 96)⟩,⟨(R u118 Z1966 118),Z5319,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2664,(R Z6182 u10 10),Z2664,Z2664⟩⟩,⟨⟨Z605,Z3758,(R (R (R Z7185 u10 10) u11 11) u75 75),Z605⟩,⟨(R u96 Z1456 96),Z4750,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2169 105),Z5435,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨Z2956,Z6389,Z2956,Z2956⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z3990,(R (R Z7318 u11 11) u75 75),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1630 32),Z4929,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u105 Z2339 105),Z5633,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3109,Z6713,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3397,Z6861,(R (R Z164 u2 2) u3 3)⟩,⟨Z1126,Z4318,Z7510,Z1126⟩,⟨Z1854,Z5080,Z1854,Z1854⟩,⟨(R u113 Z2514 113),Z5982,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z332,Z3618,(R (R (R Z7053 u11 11) u13 13) u75 75),Z332⟩,⟨(R u25 Z1314 25),Z4586,Z7805,(R u25 Z1314 25)⟩,⟨(R u119 Z2013 119),Z5354,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u118 Z2772 118),(R (R Z6247 u11 11) u75 75),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R Z666 u73 73),Z3800,(R Z7207 u10 10),(R Z666 u73 73)⟩,⟨(R Z1514 u89 89),Z4770,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u105 Z2217 105),Z5483,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R Z2996 u121 121),Z6437,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4054,(R (R Z7342 u11 11) u75 75),(R (R Z962 u3 3) u17 17)⟩,⟨(R u96 Z1650 96),Z4946,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),Z5692,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R (R Z3152 u117 117) u121 121),Z6740,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3464,(R Z6908 u10 10),(R Z193 u66 66)⟩,⟨Z1160,Z4390,Z7566,Z1160⟩,⟨Z1874,Z5158,Z1874,Z1874⟩,⟨(R u49 Z2589 49),Z6052,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z352,Z3654,(R Z7074 u13 13),Z352⟩,⟨Z1359,Z4670,Z1359,Z1359⟩,⟨(R u48 Z2041 48),Z5379,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2821 119),(R (R Z6289 u11 11) u75 75),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z716,Z3856,(R Z7254 u10 10),Z716⟩,⟨(R u96 Z1547 96),Z4828,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),Z5537,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3035,Z6535,Z3035,Z3035⟩⟩,⟨⟨Z1008,Z4122,(R (R Z7385 u11 11) u75 75),Z1008⟩,⟨Z1749,Z4970,Z1749,Z1749⟩,⟨(R u48 Z2407 48),Z5752,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u118 Z3202 118),(R Z6763 u10 10),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨Z267,Z3509,(R Z6934 u13 13),Z267⟩,⟨(R u32 Z1203 32),Z4458,Z7646,(R u32 Z1203 32)⟩,⟨Z1933,Z5228,Z1933,Z1933⟩,⟨Z2636,(R Z6112 u13 13),Z2636,Z2636⟩⟩,⟨⟨Z404,Z3683,Z7137,Z404⟩,⟨(R u32 Z1418 32),Z4733,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2110 105),Z5407,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R Z2866 u54 54),Z6349,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z774,Z3875,(R (R (R Z7294 u11 11) u13 13) u75 75),Z774⟩,⟨(R u32 Z1580 32),Z4904,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2309,Z5597,Z2309,Z2309⟩,⟨Z3086,Z6596,Z3086,Z3086⟩⟩,⟨⟨Z1035,Z4186,(R Z7421 u13 13),Z1035⟩,⟨Z1798,Z5002,Z1798,Z1798⟩,⟨(R u48 Z2457 48),Z5800,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u119 Z3255 119),(R Z6784 u13 13),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3352,Z6820,(R u65 Z117 65)⟩,⟨Z1095,Z4270,(R Z7488 u13 13),Z1095⟩,⟨Z1837,Z5057,Z1837,Z1837⟩,⟨(R u112 Z2481 112),Z5958,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z308,Z3564,Z7026,Z308⟩,⟨(R u25 Z1255 25),Z4538,Z7746,(R u25 Z1255 25)⟩,⟨Z1977,Z5330,Z1977,Z1977⟩,⟨Z2673,(R Z6223 u10 10),Z2673,Z2673⟩⟩,⟨⟨(R Z616 u75 75),Z3762,(R (R Z7189 u10 10) u13 13),(R Z616 u75 75)⟩,⟨Z1466,Z4754,Z1466,Z1466⟩,⟨Z2176,Z5455,Z2176,Z2176⟩,⟨Z2965,Z6402,Z2965,Z2965⟩⟩,⟨⟨Z920,Z4006,(R (R Z7323 u11 11) u75 75),Z920⟩,⟨(R u32 Z1637 32),Z4934,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2348,Z5652,Z2348,Z2348⟩,⟨Z3115,Z6717,Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z174,Z3434,Z6873,Z174⟩,⟨(R u118 Z1131 118),Z4334,Z7525,(R u118 Z1131 118)⟩,⟨Z1859,Z5095,Z1859,Z1859⟩,⟨(R u113 Z2551 113),Z5998,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z336,Z3633,(R (R Z7058 u11 11) u75 75),Z336⟩,⟨(R Z1333 u10 10),Z4610,Z7852,(R Z1333 u10 10)⟩,⟨(R u119 Z2017 119),Z5359,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u118 Z2776 118),(R (R Z6258 u11 11) u75 75),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z671,Z3829,(R Z7214 u10 10),Z671⟩,⟨Z1519,Z4775,Z1519,Z1519⟩,⟨(R u105 Z2227 105),Z5493,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3005,Z6456,Z3005,Z3005⟩⟩,⟨⟨Z984,Z4070,(R (R Z7359 u11 11) u75 75),Z984⟩,⟨(R u96 Z1654 96),Z4955,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2386 112),Z5701,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R (R Z3156 u117 117) u121 121),Z6747,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3489,(R (R (R Z6917 u11 11) u13 13) u75 75),(R u65 Z227 65)⟩,⟨Z1177,Z4410,Z7588,Z1177⟩,⟨(R (R Z1897 u5 5) u33 33),Z5181,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2603 113),Z6065,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z378,Z3661,(R Z7081 u13 13),Z378⟩,⟨(R u25 Z1371 25),Z4686,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u48 Z2048 48),Z5383,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2832 119),(R Z6300 u13 13),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z721,Z3860,(R Z7262 u10 10),Z721⟩,⟨(R u96 Z1557 96),Z4857,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),Z5543,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3047 u121 121),Z6547,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z1016,Z4138,(R (R Z7396 u11 11) u75 75),Z1016⟩,⟨(R (R Z1760 u66 66) u97 97),Z4974,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2411 48),Z5765,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3223,(R (R Z6767 u11 11) u75 75),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z275,Z3515,(R Z6945 u13 13),Z275⟩,⟨(R u32 Z1212 32),Z4474,Z7652,(R u32 Z1212 32)⟩,⟨(R Z1950 u54 54),Z5259,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2646,Z6129,Z2646,Z2646⟩⟩,⟨⟨Z501,Z3707,Z7161,Z501⟩,⟨(R u32 Z1425 32),Z4737,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z5414,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨(R u119 Z2872 119),Z6356,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3879,(R (R (R Z7299 u11 11) u13 13) u75 75),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1600 96),Z4908,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2327 105),Z5608,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3093,Z6620,Z3093,Z3093⟩⟩,⟨⟨Z1039,Z4202,(R Z7428 u13 13),Z1039⟩,⟨(R Z1812 u97 97),Z5013,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2463 48),Z5817,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6792 u13 13),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3378,Z6840,(R u65 Z130 65)⟩,⟨Z1103,Z4286,Z7493,Z1103⟩,⟨Z1845,Z5064,Z1845,Z1845⟩,⟨(R u112 Z2485 112),(R (R Z5966 u11 11) u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3589,(R (R Z7038 u10 10) u13 13),(R (R Z321 u3 3) u5 5)⟩,⟨(R u25 Z1261 25),Z4554,Z7768,(R u25 Z1261 25)⟩,⟨Z1992,Z5334,Z1992,Z1992⟩,⟨Z2677,(R (R (R Z6234 u11 11) u13 13) u75 75),Z2677,Z2677⟩⟩,⟨⟨Z648,Z3767,(R (R Z7196 u10 10) u13 13),Z648⟩,⟨Z1500,Z4760,Z1500,Z1500⟩,⟨Z2180,Z5465,Z2180,Z2180⟩,⟨(R Z2971 u50 50),Z6413,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R Z932 u66 66),Z4022,(R (R Z7330 u11 11) u75 75),(R Z932 u66 66)⟩,⟨(R u32 Z1642 32),Z4938,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2352 48),Z5664,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3121,(R Z6731 u10 10),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z184,Z3451,Z6892,Z184⟩,⟨(R u118 Z1139 118),Z4358,Z7537,(R u118 Z1139 118)⟩,⟨Z1865,Z5111,Z1865,Z1865⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6018,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z344,Z3641,(R (R Z7065 u11 11) u75 75),Z344⟩,⟨Z1351,Z4634,Z1351,Z1351⟩,⟨(R u119 Z2022 119),Z5369,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z6264 u11 11) u75 75),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R Z697 u10 10),Z3842,(R Z7224 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1523 32),Z4782,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2242,Z5508,Z2242,Z2242⟩,⟨Z3018,Z6463,Z3018,Z3018⟩⟩,⟨⟨Z989,Z4086,(R (R Z7364 u11 11) u75 75),Z989⟩,⟨(R u96 Z1658 96),Z4959,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2390 112),Z5707,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3181,(R Z6751 u10 10),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3496,(R (R Z6923 u11 11) u75 75),(R u65 Z237 65)⟩,⟨Z1185,Z4426,Z7599,Z1185⟩,⟨(R (R Z1918 u97 97) u117 117),Z5198,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6095,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z385,Z3668,Z7101,Z385⟩,⟨(R (R Z1407 u75 75) u89 89),Z4702,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2064 112),Z5391,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z6310 u13 13),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R Z748 u13 13),Z3864,(R Z7269 u10 10),(R Z748 u13 13)⟩,⟨(R u96 Z1561 96),Z4861,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),Z5552,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3052,Z6564,Z3052,Z3052⟩⟩,⟨⟨Z1021,Z4154,(R Z7401 u13 13),Z1021⟩,⟨Z1765,Z4982,Z1765,Z1765⟩,⟨(R u112 Z2431 112),Z5777,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R Z3236 u55 55),(R (R Z6773 u11 11) u75 75),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z282,Z3524,Z6965,Z282⟩,⟨(R u32 Z1219 32),Z4490,Z7659,(R u32 Z1219 32)⟩,⟨Z1955,Z5292,Z1955,Z1955⟩,⟨(R Z2650 u50 50),Z6146,(R Z2650 u50 50),(R Z2650 u50 50)⟩⟩,⟨⟨(R Z508 u73 73),Z3715,(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),(R Z508 u73 73)⟩,⟨(R u32 Z1432 32),Z4742,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2159 u10 10) u41 41),Z5418,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨(R u118 Z2882 118),Z6364,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3883,(R (R (R Z7306 u11 11) u13 13) u75 75),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1604 96),Z4918,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2331,Z5616,Z2331,Z2331⟩,⟨Z3100,Z6662,Z3100,Z3100⟩⟩,⟨⟨Z1044,Z4218,(R Z7444 u13 13),Z1044⟩,⟨(R Z1817 u97 97),Z5023,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u48 Z2467 48),Z5837,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6797,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3392,Z6850,Z159⟩,⟨(R Z1119 u54 54),Z4302,Z7502,(R Z1119 u54 54)⟩,⟨Z1850,Z5070,Z1850,Z1850⟩,⟨(R u49 Z2499 49),Z5976,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z328,Z3614,(R Z7045 u10 10),Z328⟩,⟨(R u25 (R u9 Z1273 9) 25),Z4570,Z7775,(R u25 (R u9 Z1273 9) 25)⟩,⟨Z2004,Z5344,Z2004,Z2004⟩,⟨(R u49 Z2698 49),(R (R Z6242 u11 11) u75 75),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z658,Z3774,(R Z7202 u10 10),Z658⟩,⟨Z1507,Z4764,Z1507,Z1507⟩,⟨Z2189,Z5474,Z2189,Z2189⟩,⟨Z2991,Z6420,Z2991,Z2991⟩⟩,⟨⟨Z941,Z4038,(R (R Z7335 u11 11) u75 75),Z941⟩,⟨(R u96 Z1646 96),Z4942,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2362 48),Z5681,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3134,Z6735,Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3456,(R (R Z6902 u10 10) u13 13),(R Z188 u66 66)⟩,⟨Z1148,Z4374,Z7545,Z1148⟩,⟨Z1869,Z5126,Z1869,Z1869⟩,⟨Z2575,(R Z6036 u10 10),Z2575,Z2575⟩⟩,⟨⟨Z348,Z3647,(R Z7069 u13 13),Z348⟩,⟨(R Z1355 u89 89),Z4650,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2032 48),Z5375,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z6284 u11 11) u75 75),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z705,Z3849,(R Z7235 u10 10),Z705⟩,⟨(R u32 Z1533 32),Z4804,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),Z5514,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3030,Z6484,Z3030,Z3030⟩⟩,⟨⟨Z993,Z4106,(R (R Z7371 u11 11) u75 75),Z993⟩,⟨(R (R Z1734 u2 2) u33 33),Z4966,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2403 48),Z5716,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3191,(R Z6756 u10 10),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z247,Z3503,(R (R Z6930 u11 11) u75 75),Z247⟩,⟨(R u119 Z1193 119),Z4442,Z7621,(R u119 Z1193 119)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5215,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u113 Z2617 113),(R (R Z6106 u11 11) u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z392,Z3675,Z7110,Z392⟩,⟨(R Z1411 u75 75),Z4718,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2071 112),Z5397,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2861 u54 54) u55 55),(R Z6338 u13 13),(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨Z766,Z3870,(R Z7282 u10 10),Z766⟩,⟨(R u32 Z1576 32),Z4892,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2287 112),Z5567,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3078,Z6577,Z3078,Z3078⟩⟩,⟨⟨Z1029,Z4170,(R Z7410 u13 13),Z1029⟩,⟨(R (R Z1788 u3 3) u33 33),Z4992,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u112 Z2435 112),Z5785,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u119 Z3251 119),(R Z6779 u13 13),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z289,Z3530,Z6973,Z289⟩,⟨(R u96 Z1235 96),Z4506,Z7677,(R u96 Z1235 96)⟩,⟨Z1959,Z5312,Z1959,Z1959⟩,⟨Z2660,(R (R (R Z6170 u10 10) u11 11) u75 75),Z2660,Z2660⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z3735,(R (R (R Z7178 u10 10) u11 11) u75 75),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1446 96),Z4746,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2165 105),Z5424,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨(R u49 Z2904 49),Z6370,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3974,(R (R Z7311 u11 11) u75 75),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1608 96),Z4924,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2335,Z5624,Z2335,Z2335⟩,⟨Z3105,Z6704,Z3105,Z3105⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4234,(R Z7452 u13 13),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1821,Z5035,Z1821,Z1821⟩,⟨(R u112 Z2473 112),Z5852,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3326,Z6805,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3337,Z6815,(R u65 Z29 65)⟩,⟨(R Z1091 u117 117),Z4258,(R Z7477 u13 13),(R Z1091 u117 117)⟩,⟨Z1832,Z5053,Z1832,Z1832⟩,⟨(R u112 Z2478 112),Z5872,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3543,Z7003,(R Z298 u66 66)⟩,⟨(R u96 Z1244 96),Z4526,Z7740,(R u96 Z1244 96)⟩,⟨(R u118 Z1969 118),Z5320,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2670,(R Z6194 u10 10),Z2670,Z2670⟩⟩,⟨⟨Z606,Z3759,(R (R (R Z7186 u10 10) u11 11) u75 75),Z606⟩,⟨(R u96 Z1457 96),Z4751,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2170 105),Z5436,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z2958,Z6392,Z2958,Z2958⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3994,(R (R Z7319 u11 11) u75 75),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1631 32),Z4931,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u105 Z2340 105),Z5637,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3111,(R Z6714 u10 10),Z3111,Z3111⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3399,Z6862,(R (R Z165 u2 2) u3 3)⟩,⟨Z1127,Z4322,Z7511,Z1127⟩,⟨Z1856,Z5082,Z1856,Z1856⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),Z5992,(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121)⟩⟩,⟨⟨Z333,Z3619,(R (R Z7054 u11 11) u75 75),Z333⟩,⟨(R u25 Z1316 25),Z4594,Z7807,(R u25 Z1316 25)⟩,⟨Z2014,Z5355,Z2014,Z2014⟩,⟨(R u118 Z2773 118),(R (R Z6253 u11 11) u75 75),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z667 u73 73),Z3823,(R Z7209 u10 10),(R Z667 u73 73)⟩,⟨(R Z1515 u89 89),Z4771,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u105 Z2218 105),Z5487,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R Z2997 u121 121),Z6440,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z967,Z4058,(R (R Z7353 u11 11) u75 75),Z967⟩,⟨(R u96 Z1651 96),Z4951,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),Z5694,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R (R Z3153 u117 117) u121 121),Z6742,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3465,(R Z6911 u10 10),(R u65 Z221 65)⟩,⟨(R Z1172 u55 55),Z4394,Z7568,(R Z1172 u55 55)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5163,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u49 Z2590 49),Z6061,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z354,Z3656,(R Z7076 u13 13),Z354⟩,⟨Z1360,Z4674,Z1360,Z1360⟩,⟨(R u48 Z2044 48),Z5380,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2822 119),(R (R Z6290 u11 11) u75 75),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z718,Z3857,(R Z7256 u10 10),Z718⟩,⟨(R u96 Z1548 96),Z4843,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2260 48),Z5540,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3042,Z6536,Z3042,Z3042⟩⟩,⟨⟨Z1010,Z4126,(R (R Z7386 u11 11) u75 75),Z1010⟩,⟨Z1750,Z4971,Z1750,Z1750⟩,⟨(R u48 Z2408 48),Z5754,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u118 Z3204 118),(R (R (R Z6764 u11 11) u13 13) u75 75),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3510,(R Z6937 u13 13),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),Z4462,Z7649,(R u32 Z1206 32)⟩,⟨Z1937,Z5252,Z1937,Z1937⟩,⟨Z2637,Z6113,Z2637,Z2637⟩⟩,⟨⟨Z405,Z3684,Z7139,Z405⟩,⟨(R u32 Z1419 32),Z4734,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5409,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u119 (R u118 Z2867 118) 119),Z6350,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨(R Z775 u75 75),Z3876,(R (R (R Z7295 u11 11) u13 13) u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1581 32),Z4905,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2318 u13 13) u41 41),Z5599,(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3087,Z6600,Z3087,Z3087⟩⟩,⟨⟨Z1036,Z4190,(R Z7422 u13 13),Z1036⟩,⟨Z1799,Z5004,Z1799,Z1799⟩,⟨(R u48 Z2460 48),Z5813,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3260,(R Z6787 u13 13),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3357,Z6821,(R u65 Z118 65)⟩,⟨Z1096,Z4274,Z7489,Z1096⟩,⟨Z1840,Z5058,Z1840,Z1840⟩,⟨(R u112 Z2482 112),Z5960,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z309,Z3566,Z7034,Z309⟩,⟨(R u25 (R u9 Z1257 9) 25),Z4542,Z7747,(R u25 (R u9 Z1257 9) 25)⟩,⟨Z1981,Z5331,Z1981,Z1981⟩,⟨Z2674,(R Z6224 u10 10),Z2674,Z2674⟩⟩,⟨⟨Z617,Z3763,(R (R Z7190 u10 10) u13 13),Z617⟩,⟨(R u25 Z1477 25),Z4757,(R u25 Z1477 25),(R u25 Z1477 25)⟩,⟨Z2177,Z5456,Z2177,Z2177⟩,⟨(R Z2967 u50 50),Z6404,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z927,Z4010,(R (R Z7324 u11 11) u75 75),Z927⟩,⟨(R u32 Z1638 32),Z4935,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2349 48),Z5657,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3117,Z6718,Z3117,Z3117⟩⟩⟩,⟨⟨⟨Z175,Z3436,(R Z6884 u10 10),Z175⟩,⟨(R u118 Z1134 118),Z4342,Z7530,(R u118 Z1134 118)⟩,⟨Z1860,Z5098,Z1860,Z1860⟩,⟨(R u113 Z2552 113),Z6005,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z3635,(R (R Z7059 u11 11) u75 75),Z340⟩,⟨Z1347,Z4614,Z1347,Z1347⟩,⟨(R u119 Z2019 119),Z5360,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u118 Z2778 118),(R (R Z6260 u11 11) u75 75),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z3830,(R Z7217 u10 10),(R (R Z692 u10 10) u13 13)⟩,⟨(R u32 Z1520 32),Z4777,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2229 105),Z5497,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3006,Z6458,Z3006,Z3006⟩⟩,⟨⟨Z985,Z4074,(R (R Z7360 u11 11) u75 75),Z985⟩,⟨(R u96 Z1655 96),Z4956,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),Z5702,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z6748 u10 10) u11 11) u75 75),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3491,(R (R Z6918 u11 11) u75 75),(R u65 Z231 65)⟩,⟨(R u119 Z1178 119),Z4414,Z7591,(R u119 Z1178 119)⟩,⟨Z1899,Z5189,Z1899,Z1899⟩,⟨(R u113 Z2604 113),Z6068,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z379,Z3663,Z7082,Z379⟩,⟨(R u25 Z1375 25),Z4690,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u48 Z2050 48),Z5384,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2833 119),(R Z6302 u13 13),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z723,Z3861,(R Z7263 u10 10),Z723⟩,⟨(R u96 Z1558 96),Z4858,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),Z5544,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3048 u121 121),Z6548,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z1017,Z4142,(R (R Z7397 u11 11) u75 75),Z1017⟩,⟨(R (R Z1761 u66 66) u97 97),Z4978,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2428 112),Z5767,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3233 u55 55),(R (R Z6769 u11 11) u75 75),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z276,Z3517,Z6958,Z276⟩,⟨(R u32 Z1215 32),Z4478,Z7654,(R u32 Z1215 32)⟩,⟨Z1951,Z5261,Z1951,Z1951⟩,⟨Z2647,Z6133,Z2647,Z2647⟩⟩,⟨⟨Z504,Z3708,Z7162,Z504⟩,⟨(R u32 Z1426 32),Z4738,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2136,Z5415,Z2136,Z2136⟩,⟨(R u119 Z2876 119),Z6361,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3880,(R (R (R Z7301 u11 11) u13 13) u75 75),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1601 96),Z4911,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2328 105),Z5609,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3094,Z6624,Z3094,Z3094⟩⟩,⟨⟨Z1040,Z4206,(R Z7431 u13 13),Z1040⟩,⟨(R Z1813 u97 97),Z5014,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u48 Z2464 48),Z5822,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6793,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3380,Z6842,(R Z139 u75 75)⟩,⟨Z1107,Z4290,Z7495,Z1107⟩,⟨Z1846,Z5065,Z1846,Z1846⟩,⟨(R u112 Z2487 112),(R (R Z5968 u11 11) u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3594,(R Z7041 u10 10),(R (R Z322 u3 3) u5 5)⟩,⟨(R u25 (R u9 Z1264 9) 25),Z4558,Z7770,(R u25 (R u9 Z1264 9) 25)⟩,⟨Z1995,Z5339,Z1995,Z1995⟩,⟨Z2678,(R (R (R Z6236 u11 11) u13 13) u75 75),Z2678,Z2678⟩⟩,⟨⟨Z652,Z3769,(R (R Z7199 u10 10) u13 13),Z652⟩,⟨Z1501,Z4761,Z1501,Z1501⟩,⟨Z2181,Z5466,Z2181,Z2181⟩,⟨Z2984,Z6416,Z2984,Z2984⟩⟩,⟨⟨(R Z933 u66 66),Z4026,(R (R Z7331 u11 11) u75 75),(R Z933 u66 66)⟩,⟨(R u96 Z1643 96),Z4939,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),Z5668,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3127,(R (R Z6732 u11 11) u75 75),Z3127,Z3127⟩⟩⟩,⟨⟨⟨Z185,Z3452,Z6895,Z185⟩,⟨(R u118 Z1140 118),Z4362,Z7538,(R u118 Z1140 118)⟩,⟨Z1866,Z5118,Z1866,Z1866⟩,⟨(R u113 Z2556 113),Z6022,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z345,Z3642,(R (R Z7066 u11 11) u75 75),Z345⟩,⟨Z1352,Z4638,Z1352,Z1352⟩,⟨(R u119 Z2023 119),Z5370,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z6270 u11 11) u75 75),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z702,Z3843,(R Z7226 u10 10),Z702⟩,⟨(R u32 Z1530 32),Z4789,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),Z5511,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3020,Z6464,Z3020,Z3020⟩⟩,⟨⟨Z990,Z4090,(R (R Z7367 u11 11) u75 75),Z990⟩,⟨Z1712,Z4960,Z1712,Z1712⟩,⟨Z2399,Z5713,Z2399,Z2399⟩,⟨(R Z3182 u54 54),(R Z6752 u10 10),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3498,(R (R Z6924 u11 11) u75 75),(R u65 Z238 65)⟩,⟨(R u119 Z1187 119),Z4430,Z7603,(R u119 Z1187 119)⟩,⟨(R Z1919 u97 97),Z5208,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6096,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z386,Z3670,Z7106,Z386⟩,⟨(R Z1408 u89 89),Z4706,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2065 112),Z5393,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z6317 u13 13),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R Z749 u11 11),Z3866,(R Z7270 u10 10),(R Z749 u11 11)⟩,⟨Z1572,Z4865,Z1572,Z1572⟩,⟨(R u112 Z2281 112),Z5559,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3054,Z6568,Z3054,Z3054⟩⟩,⟨⟨Z1025,Z4158,(R Z7402 u13 13),Z1025⟩,⟨Z1770,Z4983,Z1770,Z1770⟩,⟨(R u112 Z2432 112),Z5780,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u119 Z3248 119),(R (R Z6776 u11 11) u75 75),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z283,Z3525,Z6968,Z283⟩,⟨(R u32 Z1221 32),Z4494,Z7661,(R u32 Z1221 32)⟩,⟨(R u118 Z1956 118),Z5300,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2651 u50 50),Z6148,(R Z2651 u50 50),(R Z2651 u50 50)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3716,(R (R (R Z7174 u10 10) u11 11) u75 75),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1440 96),Z4743,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2161 u10 10) u41 41),Z5421,(R (R Z2161 u10 10) u41 41),(R (R Z2161 u10 10) u41 41)⟩,⟨(R u49 Z2895 49),Z6365,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3884,(R (R Z7307 u11 11) u75 75),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1605 96),Z4921,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u105 Z2332 105),Z5617,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3101,Z6664,Z3101,Z3101⟩⟩,⟨⟨Z1046,Z4222,(R Z7447 u13 13),Z1046⟩,⟨Z1818,Z5028,Z1818,Z1818⟩,⟨(R u48 Z2469 48),Z5841,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6798,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3393,Z6855,Z160⟩,⟨(R Z1121 u54 54),Z4306,Z7503,(R Z1121 u54 54)⟩,⟨Z1851,Z5072,Z1851,Z1851⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z5977,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩⟩,⟨⟨Z329,Z3615,(R Z7047 u10 10),Z329⟩,⟨(R u25 (R Z1276 u17 17) 25),Z4574,Z7786,(R u25 (R Z1276 u17 17) 25)⟩,⟨(R u119 Z2006 119),Z5345,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u49 Z2699 49),(R (R Z6244 u11 11) u75 75),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z660,Z3793,(R Z7203 u10 10),Z660⟩,⟨Z1508,Z4767,Z1508,Z1508⟩,⟨(R (R Z2211 u11 11) u41 41),Z5476,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨(R Z2993 u121 121),Z6425,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z943,Z4042,(R (R Z7337 u11 11) u75 75),Z943⟩,⟨(R u96 Z1647 96),Z4943,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2363 48),Z5683,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3135,Z6736,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3458,(R Z6903 u10 10),(R Z189 u66 66)⟩,⟨Z1149,Z4378,Z7555,Z1149⟩,⟨Z1870,Z5138,Z1870,Z1870⟩,⟨(R u49 Z2577 49),(R (R Z6038 u11 11) u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z349,Z3649,(R Z7070 u13 13),Z349⟩,⟨(R Z1356 u89 89),Z4658,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2035 48),Z5376,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2818 119),(R (R Z6285 u11 11) u75 75),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z707,Z3852,(R Z7237 u10 10),Z707⟩,⟨(R u32 Z1534 32),Z4805,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),Z5520,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3031,Z6488,Z3031,Z3031⟩⟩,⟨⟨Z997,Z4110,(R (R Z7374 u11 11) u75 75),Z997⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z4967,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),Z5737,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u118 Z3192 118),(R Z6758 u10 10),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨Z261,Z3505,(R (R Z6931 u11 11) u75 75),Z261⟩,⟨(R u119 Z1194 119),Z4446,Z7632,(R u119 Z1194 119)⟩,⟨Z1924,Z5218,Z1924,Z1924⟩,⟨Z2628,(R (R Z6108 u11 11) u75 75),Z2628,Z2628⟩⟩,⟨⟨Z398,Z3677,Z7117,Z398⟩,⟨(R (R Z1412 u75 75) u89 89),Z4722,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u112 Z2073 112),Z5398,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2862 u54 54) u55 55),(R Z6340 u13 13),(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩⟩,⟨⟨(R Z771 u75 75),Z3872,(R Z7290 u10 10),(R Z771 u75 75)⟩,⟨(R u32 Z1577 32),Z4900,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2292,Z5571,Z2292,Z2292⟩,⟨Z3080,Z6578,Z3080,Z3080⟩⟩,⟨⟨Z1030,Z4174,(R Z7413 u13 13),Z1030⟩,⟨(R (R Z1789 u3 3) u33 33),Z4993,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u112 Z2436 112),Z5786,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u119 Z3252 119),(R Z6780 u13 13),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z293,Z3531,Z6974,Z293⟩,⟨(R u96 Z1236 96),Z4510,Z7686,(R u96 Z1236 96)⟩,⟨(R u118 Z1960 118),Z5315,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2661,(R (R (R Z6172 u10 10) u11 11) u75 75),Z2661,Z2661⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3739,(R (R (R Z7179 u10 10) u11 11) u75 75),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1450 96),Z4747,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2166 105),Z5430,(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨(R u49 (R u25 Z2908 25) 49),Z6372,(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3978,(R (R Z7312 u11 11) u75 75),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1624,Z4926,Z1624,Z1624⟩,⟨Z2336,Z5625,Z2336,Z2336⟩,⟨Z3106,Z6705,Z3106,Z3106⟩⟩,⟨⟨Z1070,Z4242,(R Z7455 u13 13),Z1070⟩,⟨Z1822,Z5036,Z1822,Z1822⟩,⟨(R u112 Z2474 112),Z5862,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3328,Z6808,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z3339,Z6817,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨(R Z1093 u117 117),Z4262,(R Z7478 u13 13),(R Z1093 u117 117)⟩,⟨Z1833,Z5055,Z1833,Z1833⟩,⟨(R u112 Z2479 112),Z5882,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3555,Z7008,(R Z299 u66 66)⟩,⟨(R u96 Z1245 96),Z4530,Z7742,(R u96 Z1245 96)⟩,⟨(R u118 Z1970 118),Z5321,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2671,(R Z6212 u10 10),Z2671,Z2671⟩⟩,⟨⟨(R Z613 u75 75),Z3760,(R (R (R Z7187 u10 10) u11 11) u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1458 96),Z4752,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2171 105),Z5442,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨Z2959,Z6396,Z2959,Z2959⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z3998,(R (R Z7320 u11 11) u75 75),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1634 32),Z4932,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2341,Z5642,Z2341,Z2341⟩,⟨Z3112,(R (R Z6715 u11 11) u75 75),Z3112,Z3112⟩⟩⟩,⟨⟨⟨Z172,Z3432,Z6871,Z172⟩,⟨(R u118 Z1128 118),Z4326,Z7522,(R u118 Z1128 118)⟩,⟨Z1857,Z5092,Z1857,Z1857⟩,⟨(R u118 (R u113 Z2549 113) 118),Z5994,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z334,Z3620,(R (R Z7055 u11 11) u75 75),Z334⟩,⟨Z1322,Z4598,Z7816,Z1322⟩,⟨(R u119 Z2015 119),Z5356,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u118 Z2774 118),(R (R Z6254 u11 11) u75 75),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z669 u73 73),Z3826,(R Z7212 u10 10),(R Z669 u73 73)⟩,⟨(R Z1517 u89 89),Z4773,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2223,Z5488,Z2223,Z2223⟩,⟨Z2999,Z6444,Z2999,Z2999⟩⟩,⟨⟨Z968,Z4062,(R (R Z7354 u11 11) u75 75),Z968⟩,⟨(R u96 Z1652 96),Z4952,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),Z5695,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3154 u121 121),Z6745,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3467,(R Z6914 u10 10),(R u65 Z225 65)⟩,⟨(R Z1173 u55 55),Z4402,Z7569,(R Z1173 u55 55)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5172,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2591 49),Z6062,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z375,Z3658,(R Z7079 u13 13),Z375⟩,⟨(R u25 Z1362 25),Z4678,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u48 Z2045 48),Z5381,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2823 119),(R Z6293 u13 13),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z719,Z3858,(R Z7257 u10 10),Z719⟩,⟨(R u96 Z1549 96),Z4846,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),Z5541,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3044,Z6540,Z3044,Z3044⟩⟩,⟨⟨Z1014,Z4130,(R (R Z7387 u11 11) u75 75),Z1014⟩,⟨Z1755,Z4972,Z1755,Z1755⟩,⟨(R u48 Z2409 48),Z5760,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3207,(R (R Z6765 u11 11) u75 75),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3512,(R Z6940 u13 13),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z4466,Z7650,(R u32 Z1209 32)⟩,⟨(R Z1945 u54 54),Z5255,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2638,Z6114,Z2638,Z2638⟩⟩,⟨⟨Z497,Z3686,Z7144,Z497⟩,⟨(R u32 Z1420 32),Z4735,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z5412,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6352,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z777,Z3877,(R (R (R Z7297 u11 11) u13 13) u75 75),Z777⟩,⟨(R u32 Z1582 32),Z4906,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2319 u13 13),Z5600,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3088,Z6606,Z3088,Z3088⟩⟩,⟨⟨Z1037,Z4194,(R Z7424 u13 13),Z1037⟩,⟨Z1801,Z5006,Z1801,Z1801⟩,⟨(R u48 Z2461 48),Z5815,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3264,(R Z6790 u13 13),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3359,Z6823,(R u65 Z126 65)⟩,⟨Z1100,Z4278,Z7491,Z1100⟩,⟨Z1843,Z5059,Z1843,Z1843⟩,⟨(R u112 Z2483 112),(R Z5962 u10 10),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z310,Z3569,Z7036,Z310⟩,⟨(R u25 Z1258 25),Z4546,Z7758,(R u25 Z1258 25)⟩,⟨Z1984,Z5332,Z1984,Z1984⟩,⟨Z2675,(R Z6226 u10 10),Z2675,Z2675⟩⟩,⟨⟨Z646,Z3764,(R (R Z7192 u10 10) u13 13),Z646⟩,⟨(R u25 Z1484 25),Z4758,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨Z2178,Z5457,Z2178,Z2178⟩,⟨(R Z2968 u50 50),Z6409,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R Z930 u66 66),Z4014,(R (R Z7326 u11 11) u75 75),(R Z930 u66 66)⟩,⟨(R u32 Z1639 32),Z4936,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2350 48),Z5660,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3118,Z6719,Z3118,Z3118⟩⟩⟩,⟨⟨⟨Z176,Z3437,(R (R Z6885 u11 11) u75 75),Z176⟩,⟨(R u118 Z1137 118),Z4346,Z7531,(R u118 Z1137 118)⟩,⟨Z1863,Z5105,Z1863,Z1863⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6006,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z342,Z3637,(R (R Z7060 u11 11) u75 75),Z342⟩,⟨Z1348,Z4618,Z1348,Z1348⟩,⟨(R u119 Z2020 119),Z5362,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u118 Z2779 118),(R (R Z6262 u11 11) u75 75),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z3831,(R Z7218 u10 10),(R (R Z693 u10 10) u13 13)⟩,⟨(R u32 Z1521 32),Z4779,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2232,Z5498,Z2232,Z2232⟩,⟨Z3009,Z6459,Z3009,Z3009⟩⟩,⟨⟨Z986,Z4078,(R (R Z7361 u11 11) u75 75),Z986⟩,⟨(R u96 Z1656 96),Z4957,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2388 112),Z5704,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3158,(R (R Z6749 u10 10) u13 13),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3493,(R (R Z6919 u11 11) u75 75),(R u65 Z232 65)⟩,⟨Z1180,Z4418,Z7594,Z1180⟩,⟨Z1901,Z5192,Z1901,Z1901⟩,⟨(R u113 Z2605 113),Z6080,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z380,Z3665,Z7089,Z380⟩,⟨Z1378,Z4694,Z1378,Z1378⟩,⟨(R u112 Z2058 112),Z5385,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6304 u13 13),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z3862,(R Z7264 u10 10),(R (R Z745 u11 11) u13 13)⟩,⟨(R u96 Z1559 96),Z4859,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),Z5548,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3049 u121 121),Z6560,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z1018,Z4146,(R Z7398 u13 13),Z1018⟩,⟨(R (R Z1762 u66 66) u97 97),Z4980,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2429 112),Z5768,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3234,(R (R Z6770 u11 11) u75 75),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z277,Z3519,Z6961,Z277⟩,⟨(R u32 Z1216 32),Z4482,Z7657,(R u32 Z1216 32)⟩,⟨(R u118 Z1953 118),Z5269,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2648,Z6136,Z2648,Z2648⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3710,Z7171,(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1430 32),Z4740,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2150,Z5416,Z2150,Z2150⟩,⟨(R u118 Z2878 118),Z6362,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3881,(R (R (R Z7304 u11 11) u13 13) u75 75),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1602 96),Z4913,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2329,Z5610,Z2329,Z2329⟩,⟨Z3098,Z6625,Z3098,Z3098⟩⟩,⟨⟨Z1041,Z4210,(R Z7432 u13 13),Z1041⟩,⟨(R Z1814 u97 97),Z5020,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u48 Z2465 48),Z5832,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6794,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3384,Z6847,Z141⟩,⟨Z1112,Z4294,Z7499,Z1112⟩,⟨Z1847,Z5067,Z1847,Z1847⟩,⟨(R u49 Z2495 49),Z5973,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3596,(R Z7043 u10 10),(R (R Z323 u3 3) u5 5)⟩,⟨(R u25 (R u9 Z1266 9) 25),Z4562,Z7773,(R u25 (R u9 Z1266 9) 25)⟩,⟨(R Z2001 u55 55),Z5342,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2679,(R (R Z6237 u11 11) u75 75),Z2679,Z2679⟩⟩,⟨⟨Z653,Z3771,(R (R Z7200 u10 10) u13 13),Z653⟩,⟨Z1502,Z4762,Z1502,Z1502⟩,⟨Z2182,Z5472,Z2182,Z2182⟩,⟨Z2985,Z6417,Z2985,Z2985⟩⟩,⟨⟨(R Z934 u66 66),Z4030,(R (R Z7333 u11 11) u75 75),(R Z934 u66 66)⟩,⟨(R u96 Z1644 96),Z4940,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),Z5669,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3130,(R Z6733 u13 13),Z3130,Z3130⟩⟩⟩,⟨⟨⟨Z186,Z3454,Z6898,Z186⟩,⟨(R u118 Z1141 118),Z4366,Z7540,(R u118 Z1141 118)⟩,⟨Z1867,Z5119,Z1867,Z1867⟩,⟨(R u113 Z2557 113),Z6029,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z346,Z3644,(R (R Z7067 u11 11) u75 75),Z346⟩,⟨Z1353,Z4642,Z1353,Z1353⟩,⟨Z2025,Z5373,Z2025,Z2025⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z6272 u11 11) u75 75),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z703,Z3847,(R Z7230 u10 10),Z703⟩,⟨(R u32 Z1531 32),Z4799,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2247 48),Z5512,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3021,Z6470,Z3021,Z3021⟩⟩,⟨⟨Z991,Z4094,(R (R Z7368 u11 11) u75 75),Z991⟩,⟨Z1723,Z4961,Z1723,Z1723⟩,⟨Z2401,Z5714,Z2401,Z2401⟩,⟨(R Z3184 u54 54),(R Z6754 u10 10),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3500,(R (R Z6926 u11 11) u75 75),(R u65 Z239 65)⟩,⟨(R u119 Z1189 119),Z4434,Z7604,(R u119 Z1189 119)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5212,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u113 Z2615 113),Z6097,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z389,Z3672,Z7108,Z389⟩,⟨(R (R Z1409 u75 75) u89 89),Z4710,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2067 112),Z5394,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z6326 u13 13),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z764,Z3868,(R Z7271 u10 10),Z764⟩,⟨(R u32 Z1573 32),Z4867,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2285 112),Z5563,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3075,Z6569,Z3075,Z3075⟩⟩,⟨⟨Z1027,Z4162,(R Z7405 u13 13),Z1027⟩,⟨Z1771,Z4984,Z1771,Z1771⟩,⟨(R u112 Z2433 112),Z5783,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3249,(R (R Z6777 u11 11) u75 75),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z287,Z3527,Z6969,Z287⟩,⟨(R u96 Z1229 96),Z4498,Z7664,(R u96 Z1229 96)⟩,⟨Z1957,Z5301,Z1957,Z1957⟩,⟨(R Z2652 u50 50),Z6160,(R Z2652 u50 50),(R Z2652 u50 50)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3719,(R (R (R Z7175 u10 10) u11 11) u75 75),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1444 96),Z4744,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2162 u10 10),Z5422,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u49 Z2898 49),Z6366,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3885,(R (R Z7308 u11 11) u75 75),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1606 96),Z4922,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u105 Z2333 105),Z5618,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3103,Z6668,Z3103,Z3103⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4226,(R Z7450 u13 13),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1819,Z5029,Z1819,Z1819⟩,⟨(R u48 Z2471 48),Z5842,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6800,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3394,Z6857,Z161⟩,⟨Z1122,Z4310,Z7504,Z1122⟩,⟨Z1852,Z5074,Z1852,Z1852⟩,⟨(R u113 Z2506 113),Z5978,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z330,Z3616,(R Z7051 u10 10),Z330⟩,⟨Z1307,Z4578,Z7795,Z1307⟩,⟨(R u119 Z2009 119),Z5346,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u49 Z2700 49),(R (R Z6245 u11 11) u75 75),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z664,Z3794,(R Z7205 u10 10),Z664⟩,⟨Z1512,Z4768,Z1512,Z1512⟩,⟨(R (R Z2212 u11 11) u41 41),Z5480,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨(R Z2994 u121 121),Z6426,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4046,(R (R Z7340 u11 11) u75 75),(R (R Z959 u3 3) u17 17)⟩,⟨(R u96 Z1648 96),Z4944,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),Z5684,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3141,Z6738,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3460,(R Z6904 u10 10),(R Z190 u66 66)⟩,⟨Z1154,Z4382,Z7556,Z1154⟩,⟨Z1871,Z5144,Z1871,Z1871⟩,⟨(R u49 Z2578 49),(R (R Z6039 u11 11) u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z350,Z3651,(R Z7072 u13 13),Z350⟩,⟨(R Z1357 u89 89),Z4662,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u48 Z2038 48),Z5377,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2819 119),(R (R Z6286 u11 11) u75 75),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z714,Z3854,(R Z7248 u10 10),Z714⟩,⟨(R u32 Z1535 32),Z4816,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2254 48),Z5531,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3032,Z6492,Z3032,Z3032⟩⟩,⟨⟨Z999,Z4114,(R (R Z7375 u11 11) u75 75),Z999⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z4968,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z5747,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u118 Z3193 118),(R Z6761 u10 10),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨Z262,Z3506,(R Z6932 u13 13),Z262⟩,⟨Z1195,Z4450,Z7643,Z1195⟩,⟨Z1925,Z5225,Z1925,Z1925⟩,⟨Z2634,(R Z6109 u13 13),Z2634,Z2634⟩⟩,⟨⟨Z401,Z3680,Z7129,Z401⟩,⟨Z1413,Z4726,Z1413,Z1413⟩,⟨(R u112 Z2074 112),Z5402,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z6344 u13 13),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R Z772 u75 75),Z3873,(R Z7291 u10 10),(R Z772 u75 75)⟩,⟨(R u32 Z1578 32),Z4902,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,Z5583,Z2295,Z2295⟩,⟨Z3081,Z6580,Z3081,Z3081⟩⟩,⟨⟨Z1031,Z4178,(R Z7414 u13 13),Z1031⟩,⟨(R (R Z1791 u3 3) u33 33),Z4995,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u112 Z2437 112),Z5787,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3253,(R Z6781 u13 13),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3533,Z6981,(R Z294 u66 66)⟩,⟨(R u96 Z1238 96),Z4514,Z7687,(R u96 Z1238 96)⟩,⟨(R u118 Z1962 118),Z5317,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2662,(R (R Z6174 u10 10) u13 13),Z2662,Z2662⟩⟩,⟨⟨(R Z590 u11 11),Z3741,(R (R (R Z7180 u10 10) u11 11) u75 75),(R Z590 u11 11)⟩,⟨(R u96 Z1451 96),Z4748,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2167 105),Z5433,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u49 (R u25 Z2911 25) 49),Z6377,(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩⟩,⟨⟨Z883,Z3982,(R (R Z7314 u11 11) u75 75),Z883⟩,⟨(R u32 Z1627 32),Z4927,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2337,Z5627,Z2337,Z2337⟩,⟨Z3107,Z6708,Z3107,Z3107⟩⟩,⟨⟨Z1071,Z4246,(R Z7458 u13 13),Z1071⟩,⟨Z1826,Z5041,Z1826,Z1826⟩,⟨(R u112 Z2475 112),Z5869,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3331,Z6809,Z3331,Z3331⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41159 ok41159)
