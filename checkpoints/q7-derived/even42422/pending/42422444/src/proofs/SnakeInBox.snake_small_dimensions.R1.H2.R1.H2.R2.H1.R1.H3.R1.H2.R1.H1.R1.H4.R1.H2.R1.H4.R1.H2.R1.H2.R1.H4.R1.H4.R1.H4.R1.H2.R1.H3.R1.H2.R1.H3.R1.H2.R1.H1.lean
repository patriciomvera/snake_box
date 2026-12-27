import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s28525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 7527109337371195686940) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614601) (lf 130851279847436) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584194637) (lf 909818391442309158) (lf 7584194637) (lf 7584194637))) (node (node (lf 1400971) (lf 981874339165716504) (lf 1400971) (lf 1400971)) (node (lf 8781505959233624260750) (lf 8855401020266358947884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465225) (lf 738668411193950222) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672215) (lf 8781596046065551425610) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1220755) (lf 819750800632234030) (lf 1220755) (lf 1220755)) (node (lf 1107989974220161190) (lf 1056876) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 6567806583544469602324) (lf 1777753) (lf 1777753)) (lf 2105599)) (node (node (lf 1288063580436160526) (lf 1080981569252753494) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 8523341883) (lf 7748380183268449107976) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 13288407110) (lf 1826911) (lf 1826911)) (lf 3522863))) (node (node (node (lf 2483101701) (lf 3244411) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 8043555127638289121320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1053962173398212746) (lf 7453250294686092181516) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1648386740299874350) (lf 9224173771055123808298) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 112711552966797) (lf 1080953531236483100) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686289) (lf 7527109350565335220276) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 7453286324582622838798) (lf 14027399313) (lf 14027399313)) (node (lf 1153058410315055288) (lf 1126030756914511976) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117110136316053) (lf 927840490224205876) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622761) (lf 630578721601978376) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 945837292856688660) (lf 16711885013) (lf 16711885013)) (lf 3514795)) (node (node (lf 1319057) (lf 6198808649475800924176) (lf 1319057) (lf 1319057)) (node (lf 17114325151) (lf 9224263824355973709832) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 884840) (lf 17114587351) (lf 17114587351)) (lf 3408193))) (node (node (node (lf 891803995215036551) (lf 3539327) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 846773498580123812) (lf 9371873823335123632168) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232104534087) (lf 945832894810177548) (lf 52232104534087) (lf 52232104534087)) (node (lf 111225898279995991730552880) (lf 7748524321546269409330) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113811198697611) (lf 1116982328389730334) (lf 113811198697611) (lf 113811198697611)) (node (lf 8929061901273685835922) (lf 9371909858729212428340) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972369429) (lf 945833994321805326) (lf 48933972369429) (lf 48933972369429)) (lf 9298289549712696230074)) (node (node (lf 972865490711117960) (lf 1116992774085738550) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 16845873339) (lf 6567707497755597504520) (lf 16845873339) (lf 16845873339)) (node (lf 122610245066955) (lf 115459727441956) (lf 122610245066955) (lf 122610245066955)) (lf 3195157)) (node (node (lf 1324087980348211239) (lf 7600869285471334072336) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105533) (lf 5460875833932270125068) (lf 2105533) (lf 2105533)) (node (lf 1810641) (lf 7305676355290286866468) (lf 1810641) (lf 1810641)) (lf 3342667))) (node (node (node (lf 900812294652502150) (lf 1116982327450206224) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403519221927) (lf 6863008545114027376684) (lf 131403519221927) (lf 131403519221927)) (node (lf 113813078204559) (lf 91268994875406) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582613) (lf 1125997771565629490) (lf 16980582613) (lf 16980582613))) (node (node (lf 97316511015053) (lf 1134999476013858856) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685058197) (lf 9371927887421373104206) (lf 12685058197) (lf 12685058197)) (node (lf 48934106587207) (lf 111060607123476) (lf 48934106587207) (lf 48934106587207)) (lf 140204578889951)) (node (node (lf 981886983952629898) (lf 1135017068199903304) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 8389107757) (lf 130851011411976) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 108863060230186) (lf 6241820749) (lf 6241820749)) (lf 3440927)) (node (node (lf 8486322024707295297670) (lf 7600815248872875294748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1468220762757849094) (lf 6272559594774731063308) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16577781959) (lf 9224281854147646013476) (lf 16577781959) (lf 16577781959)) (lf 3359067)))) (node (node (node (node (lf 155655) (lf 3539313) (lf 155655) (lf 155655)) (node (lf 828755251310133384) (lf 7600977378459460927516) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 972891882211819656) (lf 7305649320498383061004) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129722466349) (lf 8781596026274342125606) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740957921293) (lf 1144003925751349272) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703087) (lf 7527082325669036064814) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 7305658328797149446158) (lf 5436448785) (lf 5436448785)) (node (lf 9372063017957968363702) (lf 1071967769371443274) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14161436819) (lf 927837191689322542) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 90167201529889) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 7453286327881157722132) (lf 5973401625) (lf 5973401625)) (lf 3162371)) (node (node (lf 12819095695) (lf 1080983768276009050) (lf 12819095695) (lf 12819095695)) (node (lf 4228243487) (lf 9076545756577952743432) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 137452242026566) (lf 6376087583) (lf 6376087583)) (lf 3309875))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 33538124898341) (lf 9371756729744811786280) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710733) (lf 7305712370893166362636) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203907735727) (lf 8781559999676346351658) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 918828892453707914) (lf 774708756708950046) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16174686353) (lf 7600977391653600460852) (lf 16174686353) (lf 16174686353)) (node (lf 50033618231379) (lf 8781451897892126474254) (lf 50033618231379) (lf 50033618231379)) (lf 68727731871803)) (node (node (lf 954862087250813074) (lf 1080962877555081268) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16711622825) (lf 78074452492296) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 1125981278891212820) (lf 16711884953) (lf 16711884953)) (lf 3178765)) (node (node (lf 1466531) (lf 7600761199080276983824) (lf 1466531) (lf 1466531)) (node (lf 516145) (lf 945830695518486536) (lf 516145) (lf 516145)) (node (lf 17114587295) (lf 15972810860) (lf 17114587295) (lf 17114587295)) (lf 3522881))) (node (node (node (lf 40133852274697) (lf 756694357259911184) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580074636) (lf 6862972516317008347180) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556239) (lf 1071933684510949388) (lf 61028197556239) (lf 61028197556239)) (node (lf 140753663295664) (lf 7748542335944778924082) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 7600770206283894702214) (lf 783718705078321192) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538661834773) (lf 9150512902146787754038) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564368595) (lf 1071934784022577166) (lf 14564368595) (lf 14564368595)) (lf 114852675792889672121417788)) (node (node (lf 12550660253) (lf 918836589504331834) (lf 12550660253) (lf 12550660253)) (node (lf 16845856947) (lf 666607518889443336) (lf 16845856947) (lf 16845856947)) (node (lf 14967070923) (lf 135250937036836) (lf 14967070923) (lf 14967070923)) (lf 3424537)) (node (node (lf 100617059377319) (lf 7600896307069098344464) (lf 100617059377319) (lf 100617059377319)) (node (lf 1450145) (lf 6272532573176966791180) (lf 1450145) (lf 1450145)) (node (lf 1990887) (lf 9076563786369625047076) (lf 1990887) (lf 1990887)) (lf 3408207))) (node (node (node (lf 2885787659) (lf 734173610880778264) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 7600896322462261133356) (lf 131403384971431) (lf 131403384971431)) (node (lf 131406606491847) (lf 111060204470286) (lf 131406606491847) (lf 131406606491847)) (node (lf 138555110080724) (lf 9076870038840868192306) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 114910844559503) (lf 819749701120606252) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339772796967) (lf 738667307118895116) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 130851816718356) (lf 119311441748167) (lf 119311441748167)) (lf 140204578693311)) (node (node (lf 10478020867438799912972) (lf 981896879892283468) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12685107357) (lf 6272631650169745866760) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 11409391658) (lf 6241755165) (lf 6241755165)) (lf 3211559)) (node (node (lf 22542605918217) (lf 7600833263271384809500) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 666609717644263436) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584161865) (lf 1107975676206317604) (lf 7584161865) (lf 7584161865)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 32438747504683) (lf 9371864809538799108124) (lf 32438747504683) (lf 32438747504683)) (node (lf 1486230763086635018) (lf 8781388846397831544844) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68726792233005) (lf 1071947978162143270) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 80999653353768227677749252) (lf 783715955829489692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670225) (lf 9371765740242601426990) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 8781397854696597929998) (lf 14027448525) (lf 14027448525)) (node (lf 9372058511608756486326) (lf 1108000964973756498) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29138736029701) (lf 1080959579020197934) (lf 29138736029701) (lf 29138736029701)) (node (lf 8120639541) (lf 5239505895649074839560) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 891794097059708948) (lf 8120901705) (lf 8120901705)) (lf 3260675)) (node (node (lf 999903581619609742) (lf 1117024659922944112) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819325103) (lf 8781415865796572561416) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 130855440597066) (lf 8523604047) (lf 8523604047)) (lf 3506485))) (node (node (node (lf 4764852231) (lf 3506557) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 7896107275837910876200) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738507) (lf 801717706734059532) (lf 14832738507) (lf 14832738507)) (node (lf 9372026984762366017742) (lf 1071950177185366058) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 43432789811215) (lf 837759151492251678) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439150206995) (lf 9371864822732938641460) (lf 32439150206995) (lf 32439150206995)) (node (lf 1522266157846519826) (lf 8781541969884674048014) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 140204713140443)) (node (node (lf 48929945329673) (lf 837769597188259894) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064487979) (lf 7305550239107557474312) (lf 33539064487979) (lf 33539064487979)) (node (lf 52232909905995) (lf 9076870022348193775636) (lf 52232909905995) (lf 52232909905995)) (lf 3244303)) (node (node (lf 3557105701) (lf 9371648630159615164432) (lf 3557105701) (lf 3557105701)) (node (lf 1564861) (lf 1071931485487693832) (lf 1564861) (lf 1564861)) (node (lf 1056863) (lf 137454926381166) (lf 1056863) (lf 1056863)) (lf 3260743))) (node (node (node (lf 79791760605869319544422404) (lf 819744752043212816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 25841409253391) (lf 9371729710346070769708) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300615) (lf 1107962482066817036) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990835) (lf 9076707909254282559538) (lf 1990835) (lf 1990835))) (node (node (lf 7600842271574514024582) (lf 900812295390167080) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11363464596172608782356) (lf 7822338323837052616762) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14295916693) (lf 1107963581578444814) (lf 14295916693) (lf 14295916693)) (lf 1153060609606779068)) (node (node (lf 12550643851) (lf 1116994973108994106) (lf 12550643851) (lf 12550643851)) (node (lf 4094124085) (lf 91268592222216) (lf 4094124085) (lf 4094124085)) (node (lf 16846119123) (lf 111061815083046) (lf 16846119123) (lf 16846119123)) (lf 3375389)) (node (node (lf 127004935774343) (lf 8043708236831480463376) (lf 127004935774343) (lf 127004935774343)) (node (lf 1671368) (lf 639588119879991308) (lf 1671368) (lf 1671368)) (node (lf 1990819) (lf 9076599815166644076580) (lf 1990819) (lf 1990819)) (lf 3227987))) (node (node (node (lf 5033517067) (lf 810737553325326360) (lf 5033517067) (lf 5033517067)) (node (lf 131404458746023) (lf 7600977387255553949740) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297862) (lf 130851414065166) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 138555109834932) (lf 945864780647383110) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 7674566190327676371080) (lf 927836092177694764) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11437512784544570728498) (lf 9932382228) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 135804116164807) (lf 6567779561946705330196) (lf 135804116164807) (lf 135804116164807)) (lf 9445881521099734106334)) (node (node (lf 85837127663781805736230924) (lf 963883580894396494) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091061) (lf 7748371176069194350600) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 111062620389426) (lf 16980353243) (lf 16980353243)) (lf 3326247)) (node (node (lf 26940786647049) (lf 9297933718055750565916) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035945575462789254) (lf 9224038646573628030988) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500509225) (lf 9076870031144286797860) (lf 66527500509225) (lf 66527500509225)) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 1342104577880973322) (lf 9371927859933582409756) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 129207314800843) (lf 747674511205515276) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574767) (lf 7748434245155675324458) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552835723) (lf 918823944650850332) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702697) (lf 7896134300734210031662) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 765690008958222350) (lf 14027432137) (lf 14027432137)) (node (lf 13872528070709319761976) (lf 1126015363751706706) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 83418980732527781374738436) (lf 819754099167117364) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416639157) (lf 6124949611188743929864) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 909808495837659156) (lf 14564384969) (lf 14564384969)) (lf 3350935)) (node (node (lf 270353) (lf 1144050655733727352) (lf 270353) (lf 270353)) (node (lf 12819292319) (lf 801715507710803976) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 14093746258) (lf 14967070927) (lf 14967070927)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 9371864816135868874792) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832738445) (lf 7748542315054057996300) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762097385646) (lf 1107978974741233706) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 81605370723245044522893318) (lf 954852741804097566) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1378133375436873746) (lf 9371873829932193398836) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1089988771796639890) (lf 909805197034340366) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9372081034555501134042)) (node (node (lf 101715094446217) (lf 954863187500105782) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751533025091634) (lf 8781289765007005958152) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12765696389844770185290) (lf 93469494558756) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3440913)) (node (node (lf 98967322140834) (lf 7600833256674315042832) (lf 98967322140834) (lf 98967322140834)) (node (lf 2105535) (lf 1107960283043561480) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 747687705345048612) (lf 1827037) (lf 1827037)) (lf 3195211))) (node (node (node (lf 110512261243017) (lf 927831143100301328) (lf 110512261243017) (lf 110512261243017)) (node (lf 91277957943850287122137102) (lf 7822230229749414133804) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 7748299121773691174926) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315699) (lf 9076743938051301589042) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072140) (lf 963862690173468712) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622757) (lf 8043735291414593568844) (lf 12416622757) (lf 12416622757)) (node (lf 1810645) (lf 90169885884436) (lf 1810645) (lf 1810645)) (lf 115457138711704186634616894)) (node (node (lf 14698373279) (lf 963880282359513160) (lf 14698373279) (lf 14698373279)) (node (lf 4094074925) (lf 111059801817096) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 130853024677926) (lf 6241869909) (lf 6241869909)) (lf 3490077)) (node (node (lf 6715398561535624495238) (lf 7822176175558769311768) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 47834058006599) (lf 9224011624975863758860) (lf 47834058006599) (lf 47834058006599)) (node (lf 892965) (lf 7748542328248197529636) (lf 892965) (lf 892965)) (lf 3375445))) (node (node (node (lf 13624254603) (lf 918823944382414872) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 8043708252224643252268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125265038) (lf 6272631653468280750094) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528440148023) (lf 1126008766681907270) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1204243) (lf 1116987276527599660) (lf 1204243) (lf 1204243)) (node (lf 855785096552530086) (lf 1319016) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1108007568621101266) (lf 9076536755975767752724) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1056895)) (node (node (lf 12684861581) (lf 1135020366734786638) (lf 12684861581) (lf 12684861581)) (node (lf 1564735) (lf 9224110701968642834440) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 130853829984306) (lf 14832803997) (lf 14832803997)) (lf 3260715)) (node (node (lf 97318121824421) (lf 7527082315773431414812) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 111060070252556) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250187) (lf 801732000116785190) (lf 16846250187) (lf 16846250187)) (lf 3244399))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 6789194545579406164104) (lf 7600896313666168111132) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502125705) (lf 135249326424076) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584194605) (lf 8781559997477323096102) (lf 7584194605) (lf 7584194605))) (node (node (lf 1663115) (lf 1080953530968047640) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 9371909854331165917228) (lf 1450033) (lf 1450033)) (node (lf 7583965263) (lf 738668411462385678) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672183) (lf 111057923014730) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14161191059) (lf 837765199141748782) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 2105452) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 765693307493105684) (lf 5973401685) (lf 5973401685)) (lf 2105597)) (node (node (lf 1288081172622204942) (lf 1117010366271782998) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 4228309039) (lf 747672311913824264) (lf 4228309039) (lf 4228309039)) (node (lf 6376087639) (lf 13288439878) (lf 6376087639) (lf 6376087639)) (lf 3195187))) (node (node (node (lf 1409392645) (lf 3277179) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 9371720700947792756776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 765688909715030028) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 891806191687614506) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 774704907479523466) (lf 1134996726765027356) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16174686381) (lf 7600896326860307644468) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 7748434229762512535566) (lf 16174948497) (lf 16174948497)) (node (lf 2056315) (lf 1126035154961088616) (lf 2056315) (lf 2056315))) (node (node (lf 117110136348821) (lf 954862087988478004) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622745) (lf 630578721870413832) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 8781596016378737475604) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 1351843) (lf 6641530507245635469328) (lf 1351843) (lf 1351843)) (node (lf 9371806279240076607646) (lf 909801898499457032) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967038111) (lf 15972810856) (lf 14967038111) (lf 14967038111)) (lf 3440961))) (node (node (node (lf 1122313) (lf 734170311808974864) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 8043735271623384268840) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 61028197556295) (lf 8781596011980690964492) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279994892218925104) (lf 891810589734125618) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113810124955783) (lf 1134996726899245086) (lf 113810124955783) (lf 113810124955783)) (node (lf 1482805) (lf 9371927873127721943092) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731860) (lf 8781596013080202592270) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 9372076526007534436538)) (node (node (lf 972878685320454292) (lf 1135007172595253302) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325099) (lf 7453151213295266594824) (lf 12819325099) (lf 12819325099)) (node (lf 138003676356819) (lf 11006705700) (lf 138003676356819) (lf 138003676356819)) (lf 3277077)) (node (node (lf 1324083581899038726) (lf 8043591143241168617488) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1515697) (lf 78074720927756) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 765702103586127908) (lf 1777873) (lf 1777873)) (lf 3457357))) (node (node (node (lf 900812294652559497) (lf 1134996725959720976) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 131403519221903) (lf 7600878308063751618604) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491851) (lf 93468018163726) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980582581) (lf 1071954575231909938) (lf 16980582581) (lf 16980582581))) (node (node (lf 114908697059469) (lf 1144006675268616232) (lf 114908697059469) (lf 114908697059469)) (node (lf 12148056213) (lf 9371927890719907987540) (lf 12148056213) (lf 12148056213)) (node (lf 52232641470535) (lf 115458653700116) (lf 52232641470535) (lf 52232641470535)) (lf 140204578889919)) (node (node (lf 981886983818330250) (lf 1144024267454660680) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 8389107741) (lf 135249057988616) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 111062083518506) (lf 8389369941) (lf 8389369941)) (lf 3473695)) (node (node (lf 1384489) (lf 8043537106642709839900) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 6567707499954620760076) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781927) (lf 8781596025174830497828) (lf 16577781927) (lf 16577781927)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3211639) (lf 155659) (lf 155659)) (node (lf 828759099802173576) (lf 7822338307344378200092) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1663051) (lf 7453223273088327909388) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 91266713714726) (lf 8389501005) (lf 8389501005))) (node (node (lf 42333143965709) (lf 734173611149213724) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288703017) (lf 8043591159733843034158) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 7453232281387094294542) (lf 7583965257) (lf 7583965257)) (node (lf 9372063017957968232630) (lf 1107996566927278154) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1220629) (lf 954858789453594670) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 1071947978161569825) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 801722104512135188) (lf 5973385289) (lf 5973385289)) (lf 3195139)) (node (node (lf 14966579343) (lf 1117012565295038554) (lf 14966579343) (lf 14966579343)) (node (lf 8523341871) (lf 6567806576947399835656) (lf 8523341871) (lf 8523341871)) (node (lf 6376054863) (lf 115462277578826) (lf 6376054863) (lf 6376054863)) (lf 3326259))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 7527109343968265453608) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285802504204) (lf 7453286323483111211020) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132507191861423) (lf 945849387216158762) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 918828892453732493) (lf 783715955963707422) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8855234388183685070992) (lf 7822338320538517733428) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1522266157846528083) (lf 9224173755661961019406) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 69827243499579)) (node (node (lf 954862087519248530) (lf 1116991674574110772) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711622809) (lf 6051171642093026263048) (lf 16711622809) (lf 16711622809)) (node (lf 9150562459341049888920) (lf 1071938082557493268) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3244301)) (node (node (lf 1351717) (lf 7822122127965194256400) (lf 1351717) (lf 1351717)) (node (lf 1056831) (lf 945830695786921992) (lf 1056831) (lf 1056831)) (node (lf 778333) (lf 16509747308) (lf 778333) (lf 778333)) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 774708755769425936) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 7527055302971760164908) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 1107962482066784268) (lf 61028197523471) (lf 61028197523471)) (node (lf 2023667) (lf 909824988243640370) (lf 2023667) (lf 2023667))) (node (node (lf 7600842263877932630150) (lf 810740302842593320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 9371873831031705026614) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785941) (lf 1107963581578412046) (lf 121510330785941) (lf 121510330785941)) (lf 14020102025498287898684)) (node (node (lf 14698143901) (lf 927843788759089210) (lf 14698143901) (lf 14698143901)) (node (lf 16845856939) (lf 8781316786604770230280) (lf 16845856939) (lf 16845856939)) (node (lf 16846151899) (lf 93469628776486) (lf 16846151899) (lf 16846151899)) (lf 3473689)) (node (node (lf 96218610196615) (lf 8043618164838932889616) (lf 96218610196615) (lf 96218610196615)) (node (lf 2105521) (lf 6567680478356856487948) (lf 2105521) (lf 2105521)) (node (lf 1892515) (lf 9224137738959569895460) (lf 1892515) (lf 1892515)) (lf 3457359))) (node (node (node (lf 5033271307) (lf 756694357796782104) (lf 5033271307) (lf 5033271307)) (node (lf 105015105904783) (lf 7822257251347178405932) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439662223) (lf 115458251046926) (lf 122609439662223) (lf 122609439662223)) (node (lf 138555110080692) (lf 909835983359918150) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 97316510998665) (lf 837764099630121004) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638307680295) (lf 76973061971980) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415303) (lf 135249863294996) (lf 135804250415303) (lf 135804250415303)) (lf 140204310388959)) (node (node (lf 10478164982626875768844) (lf 1080976071694614604) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16980091067) (lf 6567779555349635563528) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 130853293113386) (lf 8389369885) (lf 8389369885)) (lf 3227943)) (node (node (lf 57727112241189) (lf 7822194192156302082076) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575865450695) (lf 666609717912698892) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66528037642313) (lf 1071946878650515492) (lf 66528037642313) (lf 66528037642313)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 1342104577880981547) (lf 8043708243428550230044) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1486237360156401674) (lf 9224110704167666089996) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 13429788193594314162220) (lf 1107976775717978150) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 81000834017446539126980612) (lf 810737553593761820) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703081) (lf 8043618181331607306286) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 6567806580245934718990) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 1126015363751673938) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 1116988376039227438) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 5460866824533992112136) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 891794097328144404) (lf 5973286937) (lf 5973286937)) (lf 3293443)) (node (node (lf 270367) (lf 1135039058432458864) (lf 270367) (lf 270367)) (node (lf 12819325087) (lf 7453286321284087955464) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 135253487173706) (lf 6375989279) (lf 6375989279)) (lf 3359031))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 7600977385056530694184) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980237) (lf 9224173754562449391628) (lf 13758980237) (lf 13758980237)) (node (lf 9372026984762366017710) (lf 1107978974741200938) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 43433863553039) (lf 900809546275553310) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439284424723) (lf 7822347327737772490804) (lf 32439284424723) (lf 32439284424723)) (node (lf 120410953392339) (lf 9076689875064563744782) (lf 120410953392339) (lf 120410953392339)) (lf 140204713140411)) (node (node (lf 10330573028833030774804) (lf 900819991971561526) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 34638576115755) (lf 7748272096877392019464) (lf 34638576115755) (lf 34638576115755)) (node (lf 67626341195859) (lf 9224443974938138624020) (lf 67626341195859) (lf 67626341195859)) (lf 3293455)) (node (node (lf 99517413531813) (lf 7527028265980833103888) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 1107960283043528712) (lf 1564857) (lf 1564857)) (node (lf 778273) (lf 137455463252086) (lf 778273) (lf 778273)) (lf 3293511))) (node (node (node (lf 110511187370119) (lf 837759150552727568) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049810471) (lf 6862999537914772619308) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967755) (lf 1125976880844734476) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846348531) (lf 945853785262669874) (lf 16846348531) (lf 16846348531))) (node (node (lf 1187857) (lf 918826693899681832) (lf 1187857) (lf 1187857)) (node (lf 11363464596172608667668) (lf 9371864826031473524794) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1777877) (lf 1125977980356362254) (lf 1777877) (lf 1777877)) (lf 2089087)) (node (node (lf 14698127499) (lf 1144016570873266234) (lf 14698127499) (lf 14698127499)) (node (lf 4094124077) (lf 93467615510536) (lf 4094124077) (lf 4094124077)) (node (lf 16846119115) (lf 115459861659686) (lf 16846119115) (lf 16846119115)) (lf 3391773)) (node (node (lf 100617059360903) (lf 9371927853336512643088) (lf 100617059360903) (lf 100617059360903)) (node (lf 1736904) (lf 639588120148426764) (lf 1736904) (lf 1736904)) (node (lf 133056612319394) (lf 891802893421166628) (lf 133056612319394) (lf 133056612319394)) (lf 3277139))) (node (node (node (lf 9597722763) (lf 819744752580083736) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 9371864818334892130348) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 135249460641806) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 108858899759174) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252850316) (lf 954857689941966892) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437512784544570728486) (lf 9933168660) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 135804653068487) (lf 7748371182666264117268) (lf 135804653068487) (lf 135804653068487)) (lf 9445881521099733975230)) (node (node (lf 10537312397) (lf 981897979403911246) (lf 10537312397) (lf 10537312397)) (node (lf 12684992669) (lf 738665112659066888) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 115460666966066) (lf 14832853149) (lf 14832853149)) (lf 3522857)) (node (node (lf 57727112224777) (lf 9371720694350722990108) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575865442438) (lf 93467883945996) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846282987) (lf 9224443983734231646244) (lf 16846282987) (lf 16846282987)) (lf 3539297)))) (node (node (node (node (lf 89070240874630) (lf 3539321) (lf 89070240874630) (lf 89070240874630)) (node (lf 129204361732267) (lf 6862963506918730334248) (lf 129204361732267) (lf 129204361732267)) (node (lf 981897982156300426) (lf 8781397853597086302220) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129856700463) (lf 801734199140040746) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95118293082253) (lf 927831143905607708) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702673) (lf 9371900848231422787630) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 765690009226657806) (lf 16174948557) (lf 16174948557)) (node (lf 16712130777) (lf 9076870056433054236754) (lf 16712130777) (lf 16712130777))) (node (node (lf 83418980840616371454885892) (lf 837768497676632116) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416639145) (lf 6567671468958578475016) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 8781559987581718446100) (lf 16711885015) (lf 16711885015)) (lf 3416479)) (node (node (lf 1319071) (lf 5829855753602429288464) (lf 1319071) (lf 1319071)) (node (lf 17114325175) (lf 8781451894593591590920) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 130855977467986) (lf 17114587355) (lf 17114587355)) (lf 3506491))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 7822347321140702724136) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 909804097522712588) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9372022478413690945710) (lf 1125993373519151146) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 96217938927759) (lf 963859941058854942) (lf 96217938927759) (lf 96217938927759)) (node (lf 8929061901273753084066) (lf 8043735278220454035508) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089990970819895442) (lf 909805197302775822) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 9372081034555501134010)) (node (node (lf 119307280490633) (lf 963870386754863158) (lf 119307280490633) (lf 119307280490633)) (node (lf 11585104751533025091626) (lf 81372987424776) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 138003542139091) (lf 97867541135396) (lf 138003542139091) (lf 138003542139091)) (lf 3457297)) (node (node (lf 98967590576290) (lf 8043555114444149587984) (lf 98967590576290) (lf 98967590576290)) (node (lf 1548473) (lf 1125974681821478920) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 8781397866791225835556) (lf 1827033) (lf 1827033)) (lf 3244363))) (node (node (node (lf 756688309946753158) (lf 963859940119330832) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318524510351) (lf 7896017206044386557996) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 666610817155891214) (lf 131405666967695) (lf 131405666967695)) (node (lf 16309182643) (lf 97863783481394) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072136) (lf 981877088682983464) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622741) (lf 9371900864724097204300) (lf 12416622741) (lf 12416622741)) (node (lf 14832803989) (lf 91269397528596) (lf 14832803989) (lf 14832803989)) (lf 115457138711704186097745982)) (node (node (lf 837756402579685514) (lf 981894680869027912) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 4094074909) (lf 115457848393736) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 135251071254566) (lf 6241869901) (lf 6241869901)) (lf 3522845)) (node (node (lf 8486322024707362447522) (lf 8855211858086892765208) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1468220762757857351) (lf 81373255860236) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16577847527) (lf 909817291662245924) (lf 16577847527) (lf 16577847527)) (lf 3391829))) (node (node (node (lf 1171595) (lf 927831143637172248) (lf 1171595) (lf 1171595)) (node (lf 8781442908838841073806) (lf 9371873825534146887724) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092016033906830) (lf 7305649321597894688782) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826975031351) (lf 1071965570348187718) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3422724115) (lf 1135001675037114412) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 2105448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068102) (lf 747678908983590932) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1056893)) (node (node (lf 14832345229) (lf 1144027565989544014) (lf 14832345229) (lf 14832345229)) (node (lf 4228341815) (lf 6567788562548890320904) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 135251876560946) (lf 16980353229) (lf 16980353229)) (lf 3309867)) (node (node (lf 101716168335525) (lf 7600869292068403839004) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399367) (lf 115458116829196) (lf 14027399367) (lf 14027399367)) (node (lf 16846250155) (lf 801732000385220646) (lf 16846250155) (lf 16846250155)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 828759099802173604) (lf 8043618171436002656284) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027399305) (lf 137448349712396) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930637) (lf 945847188192903206) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 1116982327987077144) (lf 13624500363) (lf 13624500363)) (node (lf 3288719401) (lf 9371927868729675431980) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 8781388847497343172622) (lf 5436465169) (lf 5436465169)) (node (lf 136905775308983) (lf 1071967769371410506) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1466515) (lf 900815593925050414) (lf 1466515) (lf 1466515)) (node (lf 3825655861) (lf 16509747233) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 765693307761541140) (lf 5973401673) (lf 5973401673)) (lf 2105593)) (node (node (lf 1288081174635479071) (lf 1135024764781297750) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 4228309023) (lf 747672312182259720) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 130855172161606) (lf 6376087631) (lf 6376087631)) (lf 3227955))) (node (node (node (lf 2483134469) (lf 3342715) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 8043564134837543878696) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 8781415867995595816972) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090831) (lf 891806191956049962) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 918820095555379338) (lf 1144003926019784732) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879653521) (lf 8043618184630142189620) (lf 11879653521) (lf 11879653521)) (node (lf 8855378520966094717072) (lf 801718805977251854) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827377979483) (lf 1108016358136594540) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 810733705035423890) (lf 963869287243235380) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16711622837) (lf 8781280757807751200776) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 1071938082557460500) (lf 16711885001) (lf 16711885001)) (lf 3178761)) (node (node (lf 1368227) (lf 6862891436130552741904) (lf 1368227) (lf 1368227)) (node (lf 516157) (lf 909801898767892488) (lf 516157) (lf 516157)) (node (lf 17114587343) (lf 16509747304) (lf 17114587343) (lf 17114587343)) (lf 3473729))) (node (node (node (lf 13745036271621) (lf 734172510832263184) (lf 13745036271621) (lf 13745036271621)) (node (lf 846773498580123788) (lf 9371927866530652176424) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 43435743043599) (lf 9224317869750525509644) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663541456) (lf 891810590002561074) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 113811198828687) (lf 1144003926154002462) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339638579237) (lf 9371783759039157452854) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544200349672429731860) (lf 9224317870850037137422) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 14020102025499227553884)) (node (node (lf 972878685320454280) (lf 1144014371850010678) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 138001528610987) (lf 7748299118475156291592) (lf 138001528610987) (lf 138001528610987)) (node (lf 14967070931) (lf 11006738468) (lf 14967070931) (lf 14967070931)) (lf 3375385)) (node (node (lf 1324087979945549830) (lf 9371756716550672252944) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1515681) (lf 6051171644292049518604) (lf 1515681) (lf 1515681)) (node (lf 9445732885817342951584) (lf 765702103854563364) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3490125))) (node (node (node (lf 1138699) (lf 1144003925214478352) (lf 1138699) (lf 1138699)) (node (lf 105015105904807) (lf 8855256905078282829868) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439694991) (lf 97866064740366) (lf 122609439694991) (lf 122609439694991)) (node (lf 16711852213) (lf 1107983372787744818) (lf 16711852213) (lf 16711852213))) (node (node (lf 97316511015049) (lf 783720904101576748) (lf 97316511015049) (lf 97316511015049)) (node (lf 6936804533563976614036) (lf 630578723279699976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003847) (lf 9932963860) (lf 65426781003847) (lf 65426781003847)) (lf 140204578824415)) (node (node (lf 981886983952547978) (lf 927853684363739212) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 12685107381) (lf 137448081276936) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 115460130095146) (lf 6241820701) (lf 6241820701)) (lf 3490079)) (node (node (lf 26940786663461) (lf 6862963500321660567580) (lf 26940786663461) (lf 26940786663461)) (node (lf 113812943986823) (lf 7453151215494289850380) (lf 113812943986823) (lf 113812943986823)) (node (lf 15503777959) (lf 90167202086948) (lf 15503777959) (lf 15503777959)) (lf 3539291)))) (node (node (node (node (lf 1161938600137375748) (lf 3252619) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 828759099802157192) (lf 7896125283639350624284) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 50033081294923) (lf 738667311682322444) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389500973) (lf 1071947978162110502) (lf 8389500973) (lf 8389500973))) (node (node (lf 42334217707533) (lf 756694358065217564) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288702993) (lf 9371756733043346669614) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 747675610448707598) (lf 5436416017) (lf 5436416017)) (node (lf 9150697582724241866934) (lf 9076870052035007725642) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29139004497941) (lf 963865988708352046) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639465) (lf 1107983373526024242) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 801722104780570644) (lf 8120901717) (lf 8120901717)) (lf 3219847)) (node (node (lf 14966841503) (lf 1135026963804553306) (lf 14966841503) (lf 14966841503)) (node (lf 8523341855) (lf 765686710423339016) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 13556842570) (lf 8523604055) (lf 8523604055)) (lf 3391797))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 7600896320263237877800) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027432139) (lf 7748434228663000907788) (lf 14027432139) (lf 14027432139)) (node (lf 140203773452495) (lf 945849387484594218) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1171471) (lf 810737553727979550) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 7896125296833490157620) (lf 1466419) (lf 1466419)) (node (lf 1522263958689046546) (lf 891790798524825614) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 1702429936701104186)) (node (node (lf 1253401) (lf 1135006073083625524) (lf 1253401) (lf 1253401)) (node (lf 9150418326558640242840) (lf 6124958618387998687240) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1794139) (lf 1107966880113328148) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 29140078370853) (lf 7895909104260166680592) (lf 29140078370853) (lf 29140078370853)) (node (lf 499769) (lf 8781596009781667708936) (lf 499769) (lf 499769)) (node (lf 778329) (lf 16778215532) (lf 778329) (lf 778329)) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 783715955024183312) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189349415) (lf 7600842279266732589100) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 1125976880844701708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056435) (lf 909824988512075826) (lf 2056435) (lf 2056435))) (node (node (lf 7600842271574581174410) (lf 819747502097350696) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 93089501971846011145191444) (lf 9371927874227233570870) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1745107) (lf 1125977980356329486) (lf 1745107) (lf 1745107)) (lf 16980599005)) (node (node (lf 12550643859) (lf 963872585778118714) (lf 12550643859) (lf 12550643859)) (node (lf 9224227824150620029098) (lf 9076464691784659927048) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855819) (lf 97867675353126) (lf 138003407855819) (lf 138003407855819)) (lf 3490073)) (node (node (lf 100616656707719) (lf 8043699229632225706000) (lf 100616656707719) (lf 100616656707719)) (node (lf 9445588753034933305504) (lf 7305550241306580729868) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990891) (lf 7305712384087305895972) (lf 1990891) (lf 1990891)) (lf 3162451))) (node (node (node (lf 2885804043) (lf 774708756306296856) (lf 2885804043) (lf 2885804043)) (node (lf 131404458746027) (lf 7896044227642150830124) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532684431) (lf 9530310670) (lf 131405532684431) (lf 131405532684431)) (node (lf 136355683926196) (lf 909835983628353606) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 114908697043081) (lf 900814494413422636) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633258023) (lf 738668412871671822) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976631495) (lf 137448886583316) (lf 122609976631495) (lf 122609976631495)) (lf 140204310388927)) (node (node (lf 10478164998020239958036) (lf 1135019267223158860) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12685058221) (lf 7305649318299359805448) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 135251339690026) (lf 14832853205) (lf 14832853205)) (lf 3260711)) (node (node (lf 31338833174537) (lf 7895981168451274506268) (lf 31338833174537) (lf 31338833174537)) (node (lf 963883583378350214) (lf 8781316788803793485836) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66528037642281) (lf 1107975676206350372) (lf 66528037642281) (lf 66528037642281)) (lf 3440993)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 1342097980676988938) (lf 9371873816738053865500) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1486237360290619402) (lf 6567788564747913576460) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1957999) (lf 9076870032243798425638) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136196747268) (lf 819744752848519196) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7583703057) (lf 7822338317239982850094) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 7305676343195658960910) (lf 16174948559) (lf 16174948559)) (node (lf 13872528070710259286072) (lf 1071972167417954386) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 46732801187861) (lf 1135002774548742190) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639529) (lf 76974940848136) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 7748542319452104507412) (lf 8120901657) (lf 8120901657)) (lf 3318163)) (node (node (lf 270365) (lf 1144046257687216240) (lf 270365) (lf 270365)) (node (lf 17114325179) (lf 7748434226463977652232) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 137452510462026) (lf 8523603999) (lf 8523603999)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 7822338313941447966760) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 891789699013197836) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855513644349823500462) (lf 1125993373519118378) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 43433863667727) (lf 918823944785068062) (lf 43433863667727) (lf 43433863667727)) (node (lf 1378131176279400466) (lf 7896134304032744914996) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 1089990970954121427) (lf 9224263827654508593166) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 139105067032763)) (node (node (lf 10330573028833030774792) (lf 918834390481076278) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 67623924949035) (lf 639585920856735752) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626072694859) (lf 9224480003735157653524) (lf 67626072694859) (lf 67626072694859)) (lf 3375377)) (node (node (lf 810742502202319010) (lf 8043537100045640073232) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1564849) (lf 1125974681821446152) (lf 1564849) (lf 1564849)) (node (lf 1056861) (lf 6272640672762163413028) (lf 1056861) (lf 1056861)) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 900809545336029200) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026049810447) (lf 7527082324569524437036) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300559) (lf 9076870017950147264524) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880275) (lf 945853785531105330) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 927833893154439208) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170917) (lf 7822347331036307374138) (lf 12148170917) (lf 12148170917)) (node (lf 14564368533) (lf 9076870019049658892302) (lf 14564368533) (lf 14564368533)) (lf 69827243729007)) (node (node (lf 14698373277) (lf 918844286085726280) (lf 14698373277) (lf 14698373277)) (node (lf 4094124061) (lf 97865662087176) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675210) (lf 11140923430) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440925)) (node (node (lf 127005875364007) (lf 6420178589958019465240) (lf 127005875364007) (lf 127005875364007)) (node (lf 1736908) (lf 8781289767206029213708) (lf 1736908) (lf 1736908)) (node (lf 893033) (lf 8781541981979301953572) (lf 893033) (lf 893033)) (lf 3293523))) (node (node (node (lf 1155211) (lf 837759151089598488) (lf 1155211) (lf 1155211)) (node (lf 131404458745999) (lf 7822347323339725979692) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781587041621250719886) (lf 137448483930126) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69827109511255) (lf 1071965570348154950) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252850312) (lf 963864889196724268) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802102669479) (lf 11408850977) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 738671709728833556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445881521099197104318)) (node (node (lf 12684861589) (lf 1080977171206242382) (lf 12684861589) (lf 12684861589)) (node (lf 16980091053) (lf 8781388844198808289288) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 11946229810) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 89464347826477860678582280) (lf 7527055294175667142684) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1646665) (lf 97865930522636) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 9224480012531250675748) (lf 16040943819) (lf 16040943819)) (lf 3342701)))) (node (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 7527046293573482151976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1053955576194228362) (lf 6567806579146423091212) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 69826438094895) (lf 801734199408476202) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112710479126669) (lf 954852741669879836) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 9298239972726016966702) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 8781415869095107444750) (lf 14027432081) (lf 14027432081)) (node (lf 16712130745) (lf 9224444009022999085138) (lf 16712130745) (lf 16712130745))) (node (node (lf 99516339658901) (lf 900818892459933748) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639129) (lf 7453115184498247565320) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 9076707892761608142868) (lf 14564384921) (lf 14564384921)) (lf 3449251)) (node (node (lf 1319069) (lf 6420151563962208682000) (lf 1319069) (lf 1319069)) (node (lf 12819226783) (lf 9224173752363426136072) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 135254024044626) (lf 14967070879) (lf 14967070879)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (node (lf 103915460010125) (lf 7896134297435675148328) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 909804097791148044) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 9076870034442821681194) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113810124972175) (lf 981874339568369694) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929043885775664726162) (lf 9371900851529957670964) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970954113170) (lf 8781559984283183562766) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 9372081034555501002938)) (node (node (lf 119309428007049) (lf 981884785264377910) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685107371) (lf 6051198663690790535176) (lf 12685107371) (lf 12685107371)) (node (lf 138003542139083) (lf 108862657576996) (lf 138003542139083) (lf 138003542139083)) (lf 3490065)) (node (node (lf 1368103) (lf 9371720687753653223440) (lf 1368103) (lf 1368103)) (node (lf 1548465) (lf 9076870015751124008968) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 9076545771971115532324) (lf 1827025) (lf 1827025)) (lf 3260747))) (node (node (node (lf 900803498022609030) (lf 981874338628845584) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131403519221931) (lf 8043591158634331406380) (lf 131403519221931) (lf 131403519221931)) (node (lf 122609439695047) (lf 666610817424326670) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980582643) (lf 1071954575231877170) (lf 16980582643) (lf 16980582643))) (node (node (lf 82209907429036952849055752) (lf 1080956280485314600) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103915996881045) (lf 8043735292514105196622) (lf 103915996881045) (lf 103915996881045)) (node (lf 1745045) (lf 97866467393556) (lf 1745045) (lf 1745045)) (lf 115457138711701987074490430)) (node (node (lf 981871590655541386) (lf 1080973872671359048) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 8389107765) (lf 9127657480) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 137450094542886) (lf 8389369947) (lf 8389369947)) (lf 3359007)) (node (node (lf 8486285992611741450374) (lf 7600842268271616311320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468216364308684806) (lf 6051198665889813790732) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16040911047) (lf 909817291930681380) (lf 16040911047) (lf 16040911047)) (lf 3424597))) (node (node (node (lf 11476787339) (lf 954852741401444376) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 8043735273822407524396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 7453223274187839537166) (lf 1712209) (lf 1712209)) (node (lf 1684412239320891446) (lf 1107994367904022598) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 5570207763) (lf 1144008874291871788) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974287311026) (lf 884769) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1108007568621101254) (lf 8781397857995132813332) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1056889)) (node (node (lf 14832607389) (lf 963886879429279828) (lf 14832607389) (lf 14832607389)) (node (lf 4228341807) (lf 7305658325498614562824) (lf 4228341807) (lf 4228341807)) (node (lf 14832738461) (lf 137450899849266) (lf 14832738461) (lf 14832738461)) (lf 3326251)) (node (node (lf 92919941079177) (lf 8043591149838238384156) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270279) (lf 9396092940) (lf 14564270279) (lf 14564270279)) (node (lf 15772246187) (lf 8781451911086266007590) (lf 15772246187) (lf 15772246187)) (lf 3309935))))) (node (node (node (node (node (lf 90119) (lf 3506545) (lf 90119) (lf 90119)) (node (lf 792726454291169416) (lf 9297996768450533867548) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14564270217) (lf 6125057699778824273932) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930605) (lf 945847188461338662) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 1134996726496591896) (lf 1155085) (lf 1155085)) (node (lf 3288719377) (lf 9298239971626505338924) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 6567788565847425204238) (lf 7583965261) (lf 7583965261)) (node (lf 9372063017957968363734) (lf 1107996566927245386) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1728659) (lf 918829992434565166) (lf 1728659) (lf 1728659)) (node (lf 3825655849) (lf 765702099425329185) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 8781415872393642328084) (lf 8120901719) (lf 8120901719)) (lf 2105585)) (node (node (lf 10551960982613844549646) (lf 1144031964036055126) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8523341879) (lf 8781397851398063046664) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 135253218738246) (lf 8523604059) (lf 8523604059)) (lf 3277107))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 9371729708147047514152) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458688525) (lf 9224137725765430362124) (lf 51132458688525) (lf 51132458688525)) (node (lf 140203907735759) (lf 8781541985277836836906) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 918828891648401546) (lf 756694358199435294) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16174686377) (lf 9371783757939645825076) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 801718806245687310) (lf 1728595) (lf 1728595)) (node (lf 69827377979451) (lf 9224480053213180903534) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 954848893111279762) (lf 981883685752750132) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12416524441) (lf 9076428662987640897544) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 1107966880113295380) (lf 14564270233) (lf 14564270233)) (lf 3211529)) (node (node (lf 1400995) (lf 7526974222785304559632) (lf 1400995) (lf 1400995)) (node (lf 516153) (lf 8781559980984648679432) (lf 516153) (lf 516153)) (node (lf 14966972575) (lf 16778215528) (lf 14966972575) (lf 14966972575)) (lf 3506497))) (node (node (node (lf 22541666230281) (lf 734173610343907344) (lf 22541666230281) (lf 22541666230281)) (node (lf 846771849111306380) (lf 6641611587432091074604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232104534031) (lf 76973062553612) (lf 52232104534031) (lf 52232104534031)) (node (lf 1153054011731607728) (lf 8781541989675883348018) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 6420178585566483398790) (lf 774711505823563816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538661834789) (lf 9371864823832450269238) (lf 33538661834789) (lf 33538661834789)) (node (lf 1531274456747122708) (lf 78072574181390) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 14020102025499227422780)) (node (node (lf 7969822190145161560200) (lf 900822190994817082) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16845889723) (lf 666607518621007880) (lf 16845889723) (lf 16845889723)) (node (lf 138003676356811) (lf 130852890460196) (lf 138003676356811) (lf 138003676356811)) (lf 3408153)) (node (node (lf 1324087980348203014) (lf 7527109330774125920272) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 2105529) (lf 6124958620587021942796) (lf 2105529) (lf 2105529)) (node (lf 1925351) (lf 8781415881189735350308) (lf 1925351) (lf 1925351)) (lf 3359055))) (node (node (node (lf 1006739467) (lf 734172511369134104) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 9371765739143089799212) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717199) (lf 108861181181966) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980287669) (lf 1125997771565662258) (lf 16980287669) (lf 16980287669))) (node (node (lf 114908697059465) (lf 810742501865848876) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 666609719321985036) (lf 1499191) (lf 1499191)) (node (lf 12618104422856315822150) (lf 9932996628) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 140204578824383)) (node (node (lf 1286173) (lf 963882481382768716) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 6125057697579801018376) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 11409358890) (lf 8389369933) (lf 8389369933)) (lf 3522847)) (node (node (lf 31338833174565) (lf 7527046286976412385308) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 7748299120674179547148) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720617126) (lf 1071946878650482724) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3309943) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 8043699236229295472668) (lf 1400875) (lf 1400875)) (node (lf 1486237360290627659) (lf 738667311950757900) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7315497005) (lf 1107976775717945382) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 774708756574732316) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 7600878309163263246382) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 747675610717143054) (lf 7583965201) (lf 7583965201)) (node (lf 9372063017957162926262) (lf 1071972167417921618) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 46731190542357) (lf 981880387217866798) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 945866981079924810) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 9076599806370551054356) (lf 5973385241) (lf 5973385241)) (lf 3227907)) (node (node (lf 122608365592719) (lf 1144034163059310682) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325111) (lf 765686710691774472) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 13556875338) (lf 6376054815) (lf 6376054815)) (lf 3424565))) (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 9371783751342576058408) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082829) (lf 801717706465624076) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773255855) (lf 93465736970282) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 25840603766799) (lf 819744752982736926) (lf 25840603766799) (lf 25840603766799)) (node (lf 32439284441139) (lf 8043699249423435006004) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522266157712302098) (lf 891790798793261070) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 1702428837122097210)) (node (node (lf 31337759285257) (lf 1144013272338382900) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 6272532570977943535624) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 1125981278891245588) (lf 51133398278219) (lf 51133398278219)) (lf 3211535)) (node (node (lf 24741763391493) (lf 8043483056850111528976) (lf 24741763391493) (lf 24741763391493)) (node (lf 96718788214909369626001440) (lf 9224317867551502254088) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 135255903092846) (lf 778321) (lf 778321)) (lf 3227975))) (node (node (node (lf 79791760605864921497911300) (lf 810737552788455440) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34637770743847) (lf 7822203208151649861676) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 1071933684510982156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990867) (lf 8781560004074392862770) (lf 1990867) (lf 1990867))) (node (node (lf 7600842271574581174406) (lf 837761900606865448) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11363464596172608782372) (lf 7600977394952135344186) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14295916693) (lf 1071934784022609934) (lf 14295916693) (lf 14295916693)) (lf 16980598973)) (node (node (lf 14698127507) (lf 1080966176089964602) (lf 14698127507) (lf 14698127507)) (node (lf 1548349) (lf 90169080578056) (lf 1548349) (lf 1548349)) (node (lf 14698569931) (lf 108862791794726) (lf 14698569931) (lf 14698569931)) (lf 3522841)) (node (node (lf 127005875314855) (lf 9371864802941729341456) (lf 127005875314855) (lf 127005875314855)) (node (lf 14295867593) (lf 7748272099076415275020) (lf 14295867593) (lf 14295867593)) (node (lf 1925283) (lf 801730900605157412) (lf 1925283) (lf 1925283)) (lf 3195219))) (node (node (node (lf 5033287691) (lf 783715955561054232) (lf 5033287691) (lf 5033287691)) (node (lf 105015105872015) (lf 8043618180232095678508) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606491791) (lf 9530343438) (lf 131406606491791) (lf 131406606491791)) (node (lf 138554707181748) (lf 945864780378947654) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 114910844559497) (lf 918828892922937388) (lf 114910844559497) (lf 114910844559497)) (node (lf 93696104730989123407855654) (lf 1071934784021995534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068499) (lf 6125057704176870785044) (lf 135804653068499) (lf 135804653068499)) (lf 140204310257855)) (node (node (lf 10478164998020239958028) (lf 1144026466477916236) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685058205) (lf 7453223270889304653832) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 108863597101106) (lf 14832853197) (lf 14832853197)) (lf 3309863)) (node (node (lf 57727112241161) (lf 8043555121041219354652) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035941177416278150) (lf 9076464693983683182604) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129453998121) (lf 1125990074984267812) (lf 62129453998121) (lf 62129453998121)) (lf 3473761)))) (node (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 1342104577746755594) (lf 8043735265026314502172) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 120410416455883) (lf 7453232280287582666764) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574799) (lf 7453286339975785627690) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95117487743115) (lf 900809546141335580) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702701) (lf 9371864819434403758126) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 7453250295785603809294) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445145505848) (lf 1108000964973789266) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46732801122309) (lf 1144009973803499566) (lf 46732801122309) (lf 46732801122309)) (node (lf 8120639513) (lf 6051162634893771505672) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 909808495569223700) (lf 14564384981) (lf 14564384981)) (lf 3326211)) (node (node (lf 270361) (lf 1135043456478969976) (lf 270361) (lf 270361)) (node (lf 12819292335) (lf 801715507442368520) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 14093713490) (lf 14967070935) (lf 14967070935)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059301) (lf 8043699242826365239336) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432077) (lf 891789699281633292) (lf 14027432077) (lf 14027432077)) (node (lf 9372026984762365821102) (lf 1071950177185398826) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 81605370723237347941498886) (lf 927831144039825438) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1378133375302656018) (lf 8043708256622689763380) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 981902380739747986) (lf 7748542316153569624078) (lf 981902380739747986) (lf 981902380739747986)) (lf 140204578660539)) (node (node (lf 84628054252200188107194376) (lf 927841589735833654) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 94905178124558541550665770) (lf 639585921125171208) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844770185298) (lf 91270471270436) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3408145)) (node (node (lf 94569275629730) (lf 6862963493724590800912) (lf 94569275629730) (lf 94569275629730)) (node (lf 1564833) (lf 1071931485487726600) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 6567788577942053109796) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457353))) (node (node (node (lf 110512261177481) (lf 918823943845543952) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026049777679) (lf 7600869300864496861228) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 81373390077966) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315731) (lf 8781596032871411892274) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854089) (lf 954855490918711336) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973625493) (lf 8043735281518988918842) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368533) (lf 9224443971639603740686) (lf 14564368533) (lf 14564368533)) (lf 115457138711704186634747998)) (node (node (lf 14698143891) (lf 927851485340483656) (lf 14698143891) (lf 14698143891)) (node (lf 8389107771) (lf 108860778528776) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 11140956198) (lf 1810525) (lf 1810525)) (lf 3473693)) (node (node (lf 127005875298439) (lf 7600770210677578252312) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 9076437672385918910476) (lf 1630279) (lf 1630279)) (node (lf 860197) (lf 9076689887159191650340) (lf 860197) (lf 860197)) (lf 3342675))) (node (node (node (lf 11476770955) (lf 900809545872900120) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 7896134299634698403884) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125297806) (lf 6125057700878335901710) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69827109511223) (lf 1107994367903989830) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252833928) (lf 1080958479508570156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322663) (lf 852001) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917878962176198) (lf 738671709997269012) (lf 999917878962176198) (lf 999917878962176198)) (lf 9445881518900173848766)) (node (node (lf 14832345237) (lf 1117005968225271886) (lf 14832345237) (lf 14832345237)) (node (lf 16980091037) (lf 9076536749378697986056) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 11946262578) (lf 16980353237) (lf 16980353237)) (lf 3244331)) (node (node (lf 89464347826477860678565896) (lf 9371729701549977747484) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729259986953) (lf 108861046964236) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 765703203097755686) (lf 16040943787) (lf 16040943787)) (lf 3211631)))) (node (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 7600833269868454576168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053962173263995018) (lf 7305676342096147333132) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1648379043718479918) (lf 8781451913285289263146) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 112711552868493) (lf 963859940924637212) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 9371765743541136310324) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 7305712371992677990414) (lf 16174948553) (lf 16174948553)) (node (lf 16711884985) (lf 1108016358136594536) (lf 16711884985) (lf 16711884985))) (node (node (lf 117108525703317) (lf 918833290969448500) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622839) (lf 7748263089678137262088) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 945837292588253204) (lf 14564368585) (lf 14564368585)) (lf 3482023)) (node (node (lf 1319065) (lf 7600743184681767469072) (lf 1319065) (lf 1319065)) (node (lf 17114325167) (lf 891787499989942280) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 137453047332946) (lf 14967038159) (lf 14967038159)) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 8043708250025619996712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523139655) (lf 945832894541742092) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991998988336) (lf 7453376416366379712562) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 113811198713999) (lf 1080953531370700830) (lf 113811198713999) (lf 113811198713999)) (node (lf 8929061900174174208146) (lf 8043744285419708792884) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1744981) (lf 945833994053369870) (lf 1744981) (lf 1744981)) (lf 9372081034554964132026)) (node (node (lf 828750302635262088) (lf 1080963977066709046) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 138001394393259) (lf 6124985639985762959368) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853195) (lf 111061680865316) (lf 14832853195) (lf 14832853195)) (lf 3178773)) (node (node (lf 30239724216359) (lf 7527082309176361648144) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548449) (lf 9224443968341068857352) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 6567806592340562624548) (lf 1810649) (lf 1810649)) (lf 3293515))) (node (node (node (lf 900812294115631238) (lf 1080953530431176720) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 97318524477583) (lf 9371756731943835041836) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532717255) (lf 90169483231246) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309199029) (lf 1107983372787712050) (lf 16309199029) (lf 16309199029))) (node (node (lf 79724190736521) (lf 1116985077504344104) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058213) (lf 9371900865823608832078) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 108861583835156) (lf 1761367) (lf 1761367)) (lf 140204578889967)) (node (node (lf 981886983952629906) (lf 1117002669690388552) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 4094009373) (lf 9127690248) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 97867943788586) (lf 6241869853) (lf 6241869853)) (lf 3408159)) (node (node (lf 8486322021408760414342) (lf 7527028272577902870556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1468220762355195910) (lf 6124985642184786214924) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040911015) (lf 8781559996377811468324) (lf 16040911015) (lf 16040911015)) (lf 3359063))) (node (node (node (lf 13624270987) (lf 963859940656201752) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 9371900847131911159852) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465229) (lf 7748371179367729233934) (lf 5436465229) (lf 5436465229)) (node (lf 1684415537855774774) (lf 9076870049835984470086) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 5570453523) (lf 810743601377476654) (lf 5570453523) (lf 5570453523)) (node (lf 1107986675685277862) (lf 1319020) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1108007568553951430) (lf 9076545763175022510100) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1056881)) (node (node (lf 8117414157133615890572) (lf 981902377450422358) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341791) (lf 7453232278088559411208) (lf 4228341791) (lf 4228341791)) (node (lf 16980353181) (lf 115462009143366) (lf 16980353181) (lf 16980353181)) (lf 3506477)) (node (node (lf 97318121808009) (lf 9371756723147742019612) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512009) (lf 9396125708) (lf 13490512009) (lf 13490512009)) (node (lf 1126030764498567338) (lf 8781541983078813581350) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p28525 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x69c10f46f58e021bd2379c7010de51bc638086f08da31c0c3684f9383423e82788c19f1f253bf60428efc9d070ae43c382168f530ebc2db8f110f5100260048ddb8bae176474140098012376a785c5d51ca51e7e3cf83ae9dc30ebc3d587a88f0f3c2c3c3400b8baa002a75fc5dd08da11ee01e83f288eb01cc06f80a6801717646a140098bae17546ee400789ca14d40058007001210543e884b08017139429a847500163b8223ac4e50a6a3afa140c47b0b7a11d213dc27b076a0a027e2c0ff09593f0e0188ebe8e231c440064fc181aa02da7dfc64f0ba51cce3f38732959319d433d8ac88e1f1c3c0064fbd886610727ddc0370035208e3fd88229f733ad43ba4fb788460f427dac7af0ff320343fc4fb39d921052389c00d0e261dba7d8c3e10f5b00343d6881f0e15058640f81608dab1b5431047f7903e1fda7d7c4df07c13eb62f284709d833b0410b4fab8046024a7d4c049051a022439c4fa7854203ca7d2c61f08221efc3fe4fa39d62084a7d0c4a3055203d27cfc3770da13e7624c856f0b89190637f86409f371284079417f833a05fa7ccc2a104893e5e1b186c89f2b1d743a24f93863a3e227c8c5b90b7a10ea7c7c5190b3e124c2e247e5832611fc05a873b8b6e1cec0c34767830a14dc3f287669f1b14240994171832a0d7c04481709f1701e420d4f898a3a050a18ac03501ca07fc02f41f7862a07da7c3c43300f20292403c8070e7b1fc439e4f85852a123c06c4f5780ea3d5a7c1c3ff07a13e060d18f6a9eff065c18b851502663dcc34c47218ad60d8c3904f7d90621d663f887589ef7192c2e94ef187fe0182391c7230ecd190e778864293633dec4d8808f13793dee045808d13e51f7601a8f528e3b1c743ee84c682db0654085816c9ef306540b647a3875e04d43d18749902a1d227bbc7a3075d3d3e7a783ae8e73065c09b80dd0e92205439c4f7582e6049a3c9c8370f251d4e3a9816e9ee720643a6c7f10e993d8603f8f608e771d743f4471f8e3e1cea3f2c7230fc91c8636588310e421d640b6480190021d7641b875c9ee312fc1ea480b903e202a7b7c1fd03713db63b68ecd05693dae080801a9ed3174433541b9834606e27b3c1230cd10b4e0ca82d29ecb13741ea4f6380ea006a401c71f10051ede40287b69ec300ec00d47738e461dca7afc083003520a604c801a8e9f20ac41446398e461d3a31bc6390b8e18da160c1a90cb20d2408282c09ebb01bc2084f5b80f605927acc34d02c91f4e00687d30ff61c4240ec5db0c611c962ee83f280a300340288709103a1c927abc10700353d560838f5380f6006a7a8c535095d281e38085a50b8927c6503835706a627c2503c9e506c2281a7a7c8130f453d363a9817082a305440a6801a9e9701d40534f4989220f42791c5b71e46131a7a3c5b71dee20d43f44f459e3e1b727a1c4dd020204a27a0c11f07a53aae1e183b31d55275605980b113a93cfe32685d29e7b0a5c12241618f5a0f7a0afc161002a057a347c4930d1d3cae28f83d49e331c1c78c46498e0e1922347c5991e763cac347851f0b893cee2b6856f07a93ce6080812493af275c05789dc8f431e841d74f378c7a187a795c4931e56171279ac41708753cce2938f318a460f4a78fcf1f075d3cbe0d2801a9e5b068c0d282029e570ff4239468f882e0f521f2c3e500351a2e34585c90d1d3ca603a80a29e4f194c3434f25866a0ae2788c7230fe507260e482f890271c7440947538b6e1d4c41587ea82d33c440b444c38b06130a78ec37b1e39130e28184a90b6e130c791c7eb0fb720ac3ed47c589260f94204423386c208ca3bfc5bb08e508ce2b38611046610ac3bf87f10f893c861d78ef71e3f1e7c41ac83710693c761a88305055e0ebc78e82cc8f1b20ac3c64f1d8f1a20ac3d04f1b8a4a1a8278cc49f0c910b4e0b882d30eaa1e3e40a878e9e2f194c2e94f158bf6174a789c5e50ba504fe0cf813e9e231d641d787210f4d3c3e01f801a9e1b068c16b81fb03713c1e0928f0702553c2e3fd87789e13108c2094f078a463c120a2c19f0a4e0512782c19f02891f463dd87d09e071da43dc4f018bfa174a77fc5f71df51cc640687309dfb17f42104efb8bb6174a386c7ad0e1a1ee42084ef98dbe176c3484797906e1e5a36ec6f90b221b7277bc6f90db93bd641587529de71bfc3208ef1875e200c40287a4904320344104eef80ee08e405147df906e1f7a3e3c8370f8d3b067608ec29ddb3b143ba4eeb85c606ea38dc5db0d1916d63c6878f0e361c743d08755075e16d40b847b38fce1eca774c4151d820862773c06d04a208623bec40907a51c6638c877c9dcb1dec38ac00d0e271c543894ebb9d760f723b8c7190ee11cbe40f872e9dc70fd41e84ee189623b7e1f08edd8f5a207c3e747bb901a1eea76dc2ed05713b6621983d48e7f207439f47d58fce1f5276bc7fb0fa53b5601981c49da71f543f387889da300bc12b81c69d9f071c3b487828e5320743944ecd8ff61e1a765c4131d9300343dd880d0e1d3b1e06f803500e6032a762c76903853b0e03884129d5f01c47574ec18ef61efe3f387be9d7f105475ec3e11d773ad43dc4eb980e6006a75bc77b04313ad640f87ac8eef20343bb4eb3838e3ac63ba8769903e1da2757c44308293ab601981c69d5706940d382769d53122c14985ef0c81) (q (ReplayFast.packedGroup 6 0x8947f44e05853e0912402c4cd07a606e433683290e0919fe2a886c2895712ac33f90388f7b0db414b83cc8edb17741f7467f8cfe12ac3de800b034601c440281e30baa3dfc737803303861dac3b687771d9a085411281bb1dd60b0c16a8d1f1ca603ec8254805801619fc25587bd00e206dc0dc8225042a1dd42ea87691efe0b547378e5305da3ab233fc4ab001617542f98fdd1c0912ae3de84ab00163f8c03885d50cfe078c0e08f1b1cb919fe0dc82d520863972255c7bd207e3f8c01984e50be6002c038867f03c6070c3b7876b0f661efc3ea87771fee0f8410a821907ea12ac112832f07a63b0c0dd852d0c9a199c360467fa07e13940058fe30f7a17541eb81a300e2083c0db81b9044a0db410a87750ef63ad43ea8ff7100a0fd41e983d1097e12b407c801b01323cf433f504f9dca0852826c1e30f0d412e17682b4a07f3f8c3de903f0bba002c038904b03c607042ea8f1b1c85070607f82ed03821dac3b687771d9a08544eb82b4a09701c40dc82d505c617546888e4301fa4102824c5d51c85411e81882a707a2411624d8648a08703fc820c2ed0f0d40fe005903d8346402a3c3c1b9036e0b0c11282b50f0e08527f1cfe31f1940ee2918142a05b03ec5f35023858606e241bc03120451ef681687bd101f17546cb47bda05e3f8c7c682510496175433fcc6d0baa002c7f18f8d034601ec00d8fa701f219fc3d987d5207519fe7f18f8d0baa002c0d1807b0036041481f80f90f7a3e9c2f9880f1dae19fc019903d0da620dc31b80cb0552128c324503f85da35d281ec81f00153b5e2ea8d808f7b3e9c3dc87bd1d6a3b5c81dc4ad097e0f4c1fa8ff71b0120de038843d20763ee441b4ff789ca3fda81dc5c90be601c421e862d08221054211852d07aa1b0c35c832f042e089433381ba9fbf03f40158fdea07317547474f1f9e3e1b6a81bc321041540d616a82bca067175466450319e320a9c15181b6a05b40b4817c5d51b4540b67bf800aa05718d415480caa0530b640dc5027893a3e22049c22f0125401680287c09f4b01c47d286010c1e187c10a87190ffd40967668710a03340640525023888a20da810c2170f0e0ada80fc42307a9407608384baa03712d426f83d307ea3fda180c93b05ff0c041d982fe906f20dc1ee501986e6090280bc4cd07a51d9e2c487668a870bb45aa453b8a76150c2e25015899a0f52809c6570979404607080a2a01f0b6c336500d882a1f44257500b8be63cfa804c7d108291cce399877aa00f1f4c2564fa580e210447d287c10c06401638c8214a0070ffc1e95001862e1ea235fc3fb07dd1af635f85cd0d793ffe2ea8d429ffb095410a43db88860f6a7fdc765075d3fe6128802f038d3ace75982149fef00cc1ef4ff581fa2f8a3f5c7cb0fd53fce1e983d10a2e15d42e24ff1895a3fbe1fa84bf07a519f633e85f103893fb629684129fd7094410a44ab884610341ea84bf09553fa60f181b69fc717547f14fe78c1e3b0a7f2c77b04293af601884451d7a10427e2c3d107aa0fd425f83df1dba3f127f1cfd91b453f8638a878905693f7e00f87169fbb177c40f4fdb86360bf27ecc5df0be6069479f434786820d1a7ebc64d0be61b0c36086e70d9e0f327eac2d903f606e27e9c2b502263f121a3c34707993f46294812885bb0b740dd4fcf8bbe09847e6c1f903b93f2e21c83d49f930e640c84fc789ca34f27dbc4951f530a9c3244fa789ca3602396c72d0ef53e8613981dc9f3f145c1e94f9b8c9a1b343604f978052035400e870f0e56024a7c6cf6b1aad3dfe2f985dd103d3dae2ea8d549e9b0d9c12247e587121f9278dc2d50cb20d2408282be9c17085c15b89d7844a275616181ba906f1044415c3f51f6d05860b0870a900b00c4402481f83463cfa40ac429082120362ec85d71c15201622283e08ff719fc25886d30a5a1b0a3b3c1930ecd1fce0ca8f4c82d306540b447f1891a3ea2169c35b05a516d60ca85b48e43065439047ef93aa275a3f6c6fd1efd1f9e0cb8f8c8f571bec7cb479d80ea3daa0e4c31b03911a6637e86988d2f1bf434b416f832a05ba0b5c19502d51b6637c86d88db71be436d46d78df21b5a34ac6fd0d2903760cc80dc81b3066406c4137832e04da099c197026504d60cb81348d8f1bec36346cb8df61b2a362c6fb0d891b2637d86c88c7f1bfc31f47818f561e023adc7ab0eb51d963f887648e2f1e7438b478b8f3a1e2a396c7e70e591f2e40287ca8f8720143e14795902a1e523f1c82b0fc51e6641587988fc320dc3f047438ff61d0a395c80d0e551c9e40f87268b6f1fcc2db47eb8fde16da3f4c7ed0b6d1e9e3f585b68f4b1fa42db43af8f4e0eba384c7a5075d0036384800c8e2f1c5c006470b8e1600320c1c193030506160c981848303064c0c040db8332036a0c3c193030d1c163828f1a8e071c0c7cf4f8983423e9a7c2c1a11f353aa60cf8f888e0f06647c240f7834203da078c1a101e103d60d080f481e7068407941918336064210ec1a70439191e38386468c8b1c1c32247018dfe3aa20a3c19f028d05060cf81408287067c0a141d9834a07620eec1a503b9077e0d281de83c306940f041db834a076a37bc7010ded1a8638286a0836f068c0db41b5834606d20ddc1a303750af60d482bc857706a415d42bf83520afa110c1a70441088e0d38222843f) (ReplayFast.packedGroup 6 0x45ae0b7875701b145a618e81de819f0c8418c81de819b033400780cea2cf056c8b2c57302fd091e02d806109423e22121c243077a091a8b1c06100b6146425085c4a2c30a54247864089ff0e742d486290ded13ee27f85bb09f5457e057915d8712061a8adc3170d2945662d48190a2af10cc1e851558a3e145c1f844778b72170423b5153847608f41e6515187fa0fc28a7c07f08c210727d0c03b0bbe3e82843d11d0c8e128c02f4f178bc63c5a7e7c2a1036d393e2ef803703fa41fc8318fcf037209c41dc8e47806e391c19181b89c8f016c7c29086993f327c7238449089638fa723ce4f088a391a8a6c5710da13ede2ef8fb6a2971b4433751498442088c11b8235228f09941e64c9f9952327c2218ca0a25308e410f8221219244a28a2c59b0d6e1bca8a1c5fd073e0e5484a51418a4a44fe29083d2a27b17f41cb838f212944ee1cf905aa25702142fe9123037606dc1108365225544e604285fd225e444a89bc6310c760a7432451358b2e1714899c5191f3d44c67c7859f07a6145c2e2512f87aa107c1e8851f0b3215b424985c4a20f165c88351298472422c88f91290375403629a900ca2530d94894512d8bee087a895c5fd212e087c1c8912985320f32893c57d02fd44962bc817ea24706ec19081b6840308040db5121840206e288fc23921160c840dd50ed807e43b288ec49f0c8d446e0fe9116a23300ec2ef827303c1445e0db836d0371445601f83f2a227021420e51118a6a12c2887c49108ed44362d286f4a0b7169482d50518bca4142885c5990b3e12f2884c3750799441e28c8f9ca20b10c41fe85c4a2070c6c87b5101844643dc10f50ff8732168c0c850fd8726064287dc5a70b5218ea84bc5fd212d43e621e80d3019543de14f8367079943d60ee81d90b8e0e3c111419f8342067c01b81fd00b543ce0368716a1e3196c25c50ef892a18ac82950ed8bca0fba875c49b0c8d43a628b90e78b3e1712872c5db0dbe1a1a7dbc6330c763edc0ee50e38a9a107a870c7130389428607b80f10536428286fc631017e18ca86ec51b0d41436e28b84b309f1436608687e6a1af0dec18287a0a1ab15ac047861102de3df436450d386221a52868c28f0c7d05ae045816aa19f068c00d50cd86ea1b42865c52902851cb611780930e5a418277dc6531df5432603b821f07220882863c39f0c6143162b7857509751ef605480a5054203d2265c4cb0256049c1918f0487730ee43de4fd787723f5a7f9c3b91fe514ee1dc853a868f0ee41a34f9d87723e727c7c3b91f1d1a3e1dc868e8b8b0ee42e243cd87720f32861c03107b9430601b907f03fa027c02f50bf8a5a10f42104f01834e3c02109ce6f04253d860d28f60a17b118421050bb845e418285cc38d0db542de2ca838d0f5142d63298f14a16720d436d50b1820e15440ae50af829e006a856c1550d7542ae2e785d10d72056435d50a981be0172853c5fb06960882383c16f0e0e1d5e38f8756960719041e5c803102d0f1e1ee882b20dd0f0626783d487730f2c1e383c107722c0c543506d8bf641b2852c22f2009428e03b80a6a14301f410f509f90261fa284ec03f03bd426e03680b6a13305cc080812a9eab00d47aa5097810a088284ac08504453ef603c8fbca127012439c509187ea423e22280311d763d72846c03f07e1422e11c81b696071754581508988760f423a9c08b0ea5421e01b81fd00c142160bf815a9e2b069c78a5083832a0d7c0478752a1031c7c3b1507f83fa06da83ec22520c13ba60388ee89e5f00ec03d8f2ea00b01c4802502383c6408a802d005082141ee12b802f038541e601c83f0a0ef23744718619119141d648b8617122141ce3a787a6a0e304147a9506f80e21042836c0810696088a835c4170aa93e5e0338f96a0d306440af4e8380d23a0a833c8351ded41963ae8184a0c707f401b81dca0c301a410a505f80d20cd4741505d805a40fa82dc62f0ded416618f86a0a0af01fc00d505586e60912829c29d0c8d414601f81e0a09701641938146a0830ff41e9501d8cae154480e503f8f5a0f7281cc31d05f53eb606880c91f4f0a6c07b4fa580562d5a57dc44308212be612984431f4918062d28470895717546cb840ba07e04142ea8d75001640fc00a80f92082175425590431f4e07e40fd90470c2a01c4205903903760b0c16f860120960b9c57d8c6d15f22a1c1a3818904de183c06383a303c2125c2d28faca09731b415a87890f7e104421e860f150f2bec57c83cc8c1f062413780d08c0306ec21186010c16183c1ea8667150d40e600581f903f6083c339903915f631b457c8347047a2bec57c904b04de0f32825c23d15f62be41e68189018e038c04d809f02be0f5479d854b09a617127d3c00b036e06e41b680710c9a3f546368fa705ce076457d8af904de097c1e64fa783720b0c0db82250f0e3a0c15a824b065e1e0c3c481dd10161f542e385e51f4e1fea820c00b09561754038904103c635540e0c253038141060388d5504a6410281fc4ab2086175481f5043889209547d2503f8016068c00d807b18d940e632681b3048a1b3c337866b09a61a827f4c0ff20953f8e1ab86c71fbb1d3c3d04f1b99ca007c5ae48059dca085a255c4ab001619cc32b81a30816133440282d907a60f5438284990cd21b347ab843a9d5b154408390129cdf))) (q (q (ReplayFast.packedGroup 6 0x84e7d182c3056e1e0c3c287690eee084c0e14fa3837206ec0f182251f46070a940c5170d1949fe0dc81bb03f6454a93ec2f704de078293dc6f90df61ab287ad0f5079949e61538646a4ef17d48d452758c963c02939c64b1dfd473e8e7906ca4e30a9407a526f86360bea936c3a10ded49ae3268f14a4d3018402e8f0d854a0812768c7131da10b7616e8f0d0799499e1768ed097e7019c5f9526584a63262774c5f9103d1f7e29a83351dd1139e3ef84e6882b01c420a518380de460a931cf4f0d2949863b781c4a41301b49045229a4521a1a92fd0231fd12de619a8b788f7b15e43de525d8bf2108216ec23705b9418e0cf9062a4b71c8c42042b98572092c1979094a4b305ec3de524b820a357a0d0c1a12495495e12982151cde070a92ac2390375494e2fd8222a37719b48dd866aa4a30f348bd8343043914fe29f841aa0c7446c83181fd20fe077c0dc8297072e033c1e6524f819e0ee24eac9d5056d49361cd82f8a49717dc8945249a252068611c81a0a48f08dc922c2df0375490e3378669064a4372904c02f241149060828d3aa47f0e7c317910ca47b041c6cd523b9dca3b9a90fc225243d48e61dd8142a46f11ac22c85c4a46b13cc23583f2a383470402f5233876a0902918c553083d473e89d8553239d48be0348c2aa4131c54904522d84aa413a915c39704ed489e21092270839472e8e581c6a4531a341cd910ca44f105c87691072229489627583f0a44707bc0e14fc3888a3f0a910c3450445487e211847484330cd410c521d8202338290cc10724313aee75d841095f71f0457d521b845e085a90cc10119c53ebe21e8faea42f041c0828c2ca42b016c7c28060a4270a8c32446398c7220ca905cda308ce31b2404cc4908ce2f42380c3f5241507d638081f50ee62022908c0670e293db67b681c4a41f147c29190a8a41b154c210520b81a6017a904c77b1fd5481e0f0831b03b9481606f805a9f4307f47d04edf9dbe12b2901c2f503c148060808ce6a3ff3ad48fec4e507bd36de6e781ef1b6d47ee0088015082e055c06451f981be004485491bfa37e017a8fbd1f100b547d60168b5aa3e709a40f043e189ca0f828f8c13f0286149c02f51ef8b7216fc27b51ed85460aa405351eb86da0902130c26103b542de0c990b69da73b4c25651e9873e1a228e4c38f079910be21791c89fb707847ed81dca3cf0e3c1c89050a1cf10848c390e6a3cb0f6463351e3814a0dcc05351e1888632ea8efc39d0321477614d80f4a3b7092c0ed51d9873e1bd28ebc7231035475607d82b6a3a7041415e51d18ada15d420f50bf87c242fc25850e38a9a438c8748420a39f0d2c36151cd80e2085a8e5c32f0496088a8e4c4350b89471e14e8276a3671f4c257483780de20da800c197200142de37c90b69ff7065c7fd47478a1e1d1a3d1c1970f45190e0cc86428e5b01a439650838ad2420a8d5c37b236546760cc91aaa13f065c84f512f80f24672723c1fd1c8d393e0cf8e4ea1af0d4486b510587f644127ebd12f0839024e03480929d7b01bc75e419b83363f5a3f8c5130fe1471624891b88ff30a543fc51b1851246c28c0c1a323013b060388ec09df717cc77d416b8ad205aa86cc30f21b143d613290f4a143464485050d586c24352390c6fb0e411a5e28a8696a34b123c8d2516d8ad645b2104c4dd07a5081e10483c3040d20762f9881ca2b714548ad517780f245da86dc59721b5438e2fc90e29df3194c77c50e58ca643928e1c03303853bc601c8ef08f5715ac3d541c9872e07228dec5fd2379464e1b99192a22b179488a517f874245fa8acc3a122b142362f2908ca14f020485350f1821243c2865c32b219545161ca9144a19b15ec86650958bfa4252825c52720951c0e2bf87029dd7068c775514783be07840fd81f9228d470600d805d020246fe1938142a37b021420f51bb86ea15dc3684f13834a3c4a8dcc49307a146de1da83c305f11fe624780d9100e46923b5c7f90ed546d614b8276a3670d441828708a363186c3204793995a33242218cb885e704d417987930e8946be2e391ad885a0f44249841c8d2f0c5c34b51ab86a60a347704747821e04dc26387db0e8d1e8e28a83170f45190e14a848f0c85416e03c841e9f8b13947e249bb8d821af4329905a833b26ec04589ee8337066c0ce815ea353176c7bd51a788ce45d28d2c2950c7d400628a90008eaf1d5c06e50058892095480250b98b2a42e28d1c6810d41468604380dca13f1bf418b8515213e1a5a8cfc71f0e113fee1848ffb030d46762198fbd083e453c34783d08e1b463401987b507b90f6e22183d307aa0fd4211870d07b5092614b82489f3715bc7cd4fa580663e927f5c06d1fd51f762e587dc812306540cc80690121466e19181212333148c0a3519784aa187a8cac06101e9444e2fe9112a32702848935191854203da8c7c4d309b217128c6c0330e2d462e1f8849307e546261b682e4a30f107c2488420a30b15bc21d507987fe41e28c1c02908923eca8c0c1a7048623ba8bfc5a90de545f62b783d3093244d28bdc26b04b60f328bcc5cd0cd20c9433751778866106a881c38f0376440c0dc50e98922195c8628657202643a425d51758bea10828b9c64b0d21207636f881ca2e30cbc15b41a1834206740514f778e923dda8b7c595071a061a8b6c3630d8d) (ReplayFast.packedGroup 6 0x3f2c1215331a6560f52997c1a3034e090a996c0170352069c1a68162a5d7161423f92eaa65717042dc918ea65308ac71d53278352068c1de83c305c94c965c18bb305da2e5a991c29501b54c86191813e8207040c26792a8a63f179488a918b263b16642e2531b82ba0da41a64f0f834a3c3a7e9c0fd0f061f3c7e94a8789ca03e43c187891d6a1f5454353198b3e0f442488ff2a62f193c26692a9a55212e2848c3d507a6108c8485315802a004406549558926127c40e43b792aa174a15fc3b7057d4aa61db92a8a49f0edc927425d876e097226dc3b709b544261db9108a5eb0edc97a52bf876e4afa959c3b72565439e1db90e6a58b0edc96252c1876e4b0232dc3b70cb509b61db826ca57b0edc95e51c9876e47222dac3b70b6907fe1db81fea5b70edc96d527f876e49fa16ec3b705b949461db9250a2530edc8945227876e489a91bc3b7246d438e1db90e2885f0edc217518f876e463a8a3c3b7228d44be1db912ea2a70edc8a95149876e45228b1c3b722c545ee1db917aa20f0edc883517d876e45f2881c3b7220543a61db90e8a2030edc88050f7876e43da89ac3b7226944c61db9130a2570edc8955139876e44e2882c3b722093f5e1db8fd687730edc1dc4ff3876e3fca29dc3b70a750d1e1db83469f3b0edc7ce4f8f876e3e3a347c3b70d1d281e1db8a068b8b0edc2e243cd876e0f32989c3fb085a0f42988c3b7007a01fc1f692bd0841469e03f91a6a61f027c8c8530d80f6062c7d6530b80de11143d6c0310f5a430a971c0f31f124b8a838c1a91ebd0f8e1f183d0882f105c1e846578cae12d27a9c1011ea53fc62fa8ff09d6f1c5475b4ff1810610727e0cfc10e1d3c5612888e495ff09a48964a879fe247f21e4c0310e290f160d49070877f3e540c043b7878a0efc1e483b7150e175457f48158bc23c52393c06b1029013e393804e9ff300cc38991c29dcf3fe4773530988863aea983d025056d4c1611582cb11cd4296214825121491c9e393870aa6073fac7fcceb11ff1136e26a84db0b89415e14f820aa06b00d482b46518ca240d2884c1b9037607e48844fd1a2821a827e7c5211fa107fe97c81e1073a0f32031c1ff1f9e018a2dac1b921ee06ea166c5b505994c0603f80d0a5ff1a8486e92fd8a4212e297dc1e1006e083297cc1df05320782090c52302414b4e15280f69917076c0ec85c725a532266458c910886322297bc1b30cdd4bd628b85770b893c862c886f9052a185c790471b8dea1c6c37952f3864604740a152f18d661bca977c6b322fd4bb608f8ea8a5d710342ad87a716131f8c29c43f987b20fe2227c3d9089d2bae03c801a8ee71dcc40d4ae995d22c241158aeaa5d306a40d282f8a1e321d400d457982fe449c2bc83d4a15f0a8411f415382a642ba574c22d045e2ba2458c8b100350bf687884b50caa0bf2973c09b1f114b9624e809d0afa10ea971c29b043d4b8603b823904394b7e11a926183fe06da16ac02f2422498215fc65105aa0afa908c02f24214b7626e8128a5b70dcc1e6829f25b5415614f9054a5b70a8402d52d986de05fa8e4c31923914b5e12981c29f9b00ec2f1825f1f9919f640587691d6a00cc27282ed0cfa3fda96ac1bb036e0b0c0f18f6c84db15b42cd85c4824304840a1425d84da0972969c00f0445196e04285fd2291042632d810909754afe8e892bea5a302142fe821ea59f13ec27c851907dd4b362df84fca58f07e496352c986a24b22965c4a30c8d4b26186879e8f031e0442052c7846a06da15fd103057d4b163278011255212e2961c64f09754b062e485c7083e12ec25e8575257f145c873505d87ee417295ec56d0a2e165c2e252bb8cd20dc417252a9a5520f4a95cc96d2302181c4b552b79fa219b295ac39905f54ace8c38a0708414ac633586690d1a0dbc18c812305c937de294832b0d4136d60d281a31b6a175c6fb52af869a0e4c0ae52ad8032005c0b9815ca557168436152a987aa441c25d52a7923a24841ec8924a54b056c2ce81629c13094412a8e08a5472444472860712293eee0d28fba9da3019c7684e1f84a2095c70f4fc18e623f02950c5a708f1473e8e7920ca53f17847bd529d85c606e294dc46124194a6606181648573333c0338c4e838f1dbc3c482b9038d4a5e3da87d7217d494603d92509ff70e147fd47e58b261f920cfc037033d473e2fd91ce9f8701bc7e147478aca1d1a321c6ff0c85448603b91209dff069c77f5063806e418a871c5f921c5391e1e18e46a2fb45f41ea527d8bc649f2901c5e3240548d601e9234a3e7177c8f951b1890646c2854c035215148c60419230a41b020c906529581be00d402f5293807a415a948c54908414a3e13485df03b94a362fc8f17834a3c5a7bdc1a31ef5097612e83cca5170a7c1ba8244a5131754628472588be1c92894c0772251068603b81a0844301f41105273834e49ca23dc46108f54a1e0828d4ca50b04146ba524985da3fe27dac10117b53cde79b8fb507b944862fd92489d9b0b6489047b18f621ed476687711fd23e8c76d50f5806612b476e83de833f446c0cf81fd20fe08d487a52318bf248c2906c5f9241942d62f190b49da7139476984ad0f9e1f5c3b4878b1f463fa23cbc79706754a0e0198253042504660ca81189f470b0c15781b903c63b5208cc19702313b4e2728ed31db5)) (q (ReplayFast.packedGroup 6 0xbb40f58b76a6ab06940d18b670bae2e0a9a9c2cb05da2d32992c1a503524c929a8c1eb167d2dee5bd8b6aa69f011c02688549b9f168435c4b7b834a06a45bd4dcd8352068c5b58dcd07ee373a9a6cb7705da2d9a5bdcb7b03d62e5a5bcc1a90346069c5b48b7916d5121e46481ad11c903de215869f01c20f0c243849d0b8a03d40c580f6a6930bb46754cf9919a013449940f788561a7c243849d00260ecc1e180f701ea006404e80e10b8a069400b81a701a209e467c859b02b933e624e85cf0b9644da679c0e10b8a004c0d280170b9e069c2e585a30b42034489b82789503165c0ae4a6590f6004c0d185cb07e621fc204887707b234f2243c48707a1276e2d184f4913b23c41ec88f48f87225c44f83d911351d1e089810d1139121e215869f01c2174400c8013002e173c0d481a70b960eec1d984a10b8a10241f983d50b2e168c2d0866119f110ae34e869f01c2004c0d28329064a0c7c195830307760f0c021805b00c212842e285810e8e19846798ef1079e133426e84fb269229942158985110e23842848cd9026a06fc3a289150eba3aac05d80ad11860e140c3442b8026018402d83bb07860d74540848710f221ec2b3847f2696276c365842b0f8620ba4edc1a3034e18143088f190482276a9a5c0e10346069c043823f02fe21b40478866950303840d181a707760f0c4b889670ace11fc54086cb105e1f0c2158087047e05fc47a808f113d2a060d181a707760f0c30286111e3209045404487832e010c0d2830307760f0c2848cd9026a1d2424385670aba15ac4698969113206fc8b2890701be3aaa243c6fb0fd23c642438965090625aa243c47f090e25d2532c1a3034e21cc49a8943127624dc0cb856708fe1bec1ae85090f4e1d3c36586050c223c641208a64a693174400c80170b9e06a40d383bb076616642d385a519f14d1e05f8eaaa4b7168c2d08cf98d723d62679c0e10026018402d84a10b8a0c0c465892d0df621c40cb89190b02010c0d283cf07fe133448f84fb0ace249428481350e9233643f481bf08fe121c47f892121de24a266ccd4f1ab613946a947478d3e0cac194869d064a0c7c3a383d4921721ac0df886e91e723a404d88948e8f006409480e10026018402d84a10b8a4aec02181a3034e0c0c1dd83c3121608fc89383ff24b613ec3a3892311e621f444e810d035a33623a3c1a319e61d1c4478893035a48ec66c4cf3834621c4436887f247606b467c8fc719e5242e009805b0606021c04f809d01be3aac485534586aa0d7c1ad8a52921700640948043034a496c9a2890b1272248c43e889d037e043466d5345834a4d144488895112606fc91d8cdaa68b15943a3887110da48ec9a1c1ad05a5496e46b886b0e8e22322cac3330b2a496a2b8c1a5034615c2937c1a5035249ba92dc335030a496c36c53418b1e16544c3533f8352068c08e82e4a67b166c0b253398032005c0b2533782ca4c6e00c80170352069c1c8931aa66709446395331a4b63bda994c5d100324ca27b6c0fb05963db26e4c1a7034637242eb8e32a65724ec1ec8932a653147c28c84b88edb038400985cb07e21db42cf84570b894aee2e880190972165c25d52af834635242eb8da4804307a40108ff88d9312242b380d90d921d3c39b523b822a044c43350c58ba206a40d18323257540960d181a5040d3e6e46e88df0bd623427bec5d10346069c8f5824106ea19aa703c97707b2257a700c36b069933de67b822f17b92e1600b81a3034e090c1b38b849bf73df47bc4dcb8c4e4432613c231085246025c2c0a505420902390c08f184515c6193820481c315c4070457786ea068c0d382a3048115c62bb857b07a910d600c80170352069c95741af88fe1034226416d834a069c14b827881c303842e085b90ba2463c33740e1a67205b499e822d2652309c00c93310b9e372c7cd81a906ca15c42e8932b034619a419282e5024e042c0d280e1183206bc390933707a506be0f58c4681c34ccc61385d100324cc486285cf1b963e6c1b28571265619a4192856f0d720e541e6932926724cf40b6822d1c0e06a40d182e502160cbc16181a5002e10d405180e1054a03ac39081af247637ec7008c8f170a03fc99d80710052409291dc1e9174a2e6459b807101fe00bc91d472191c21c844464e07834a005c7038c410146038414d82a501d633045d5825103d2232299ed3292656069c99e8fcb18454cf62ec9338a67703fc15b5339a6724cac99481a31f96303a99cd3292656068c2ea8fcb18194ca60b69329045e08ac0d18d44a6534ca40d381a31a714ca60d382311ad1372e998856f184e006400b855702c505b6998856f184e4ccc0b68dca9bdf3df48b645578032005c0d481a71bdd05b6999857111f6309c4478363266217449958669064a155c2e781a903461a8c7cd916d06ca20c4172875902d9372e00c80170352069c6e588eb1bdf0d949574dcb8032005c19781629827068c0d3894912de1a9c2bf8c13046208bc6e5457f8346069c2bf93291bdd0cee0b7833b045e08ac6f7532d8c221c82613c5d10ae24cac33483250352068c1b7817705c9304e0d181a7182608b4613457f8352069c6298c31066a308a2b8c571002e00642bf932d02ba0e4c0b1532d803215c436683710afe4cb299bc059040d4cd6044808b11dd4cce99581a3034e) (ReplayFast.packedGroup 6 0x69c194831f06560eec1d9869f0d3a03dc09b86d309662334435842b0b6217142cc85a70b3e236c25e88a711b219ec6b68d7b1b3a165425488cf11ae0d3433086b88b63125c24985af909216b602488d088570ca4259813701ee10ac34e869f01c20c7c2d785c5092e16b22d7c8cd0b3e236433d8b628b5b12cc19480f70856068c0d383bb0786125424882410b57234c46e8849002e029c463808d0c122c8a259c0f708561a7434f8329063e0cac1e191c50965143e1658b72896712cc2348872896703842e28469088e011c67c8851081211ac07a4447834a068c2238b5c88d306940d181f1264a111e5a781eb16a107c60d281a90346143c0f88d37052307cc6aa41f183d221da09bc0f708561a7434f8329063e0cac09b81f101c2174400c81a50b8a281c2cc859f1112251425e89870522102466c8963009a2dec1768b628523169c46281a5034e0f0c1d9846908d609e407a891710ca06fc0578047165907c68e280f6826f038447191c5140d03de34e869f01c2174400985cb06520c941d980f70b02171409b88d50b22162c2c288e311b2236c37986b10cde12cc35f84f4826f1a7c07080f70b0217142d985b10b561a742e880130b960c9418f8303076604dc48c89210b22162c2c2892f124a249c37991450d621a8c48d866f125a0dec1ab84b30d8e13d441983ef1dc21284148884e826f0ecc181832b063e0c94194869d085603dc0f8869f01c216042e28887088e164409b444796f6006449b82af14ca252c0928155029225cc2c488b6826f10ac18f83290d3a03dc34f80e10b0217141d9830306560c940f8888716f616bc2d680170b9e068c0d383bb078616145ee84a10932220433e841d0522042c39c8137010e1d2c11f871f01b602b422380b31d56121c5b74bdd81ee16142c5831f06521a7434f80e10b0217141d9830306560c9421581f1110e006400985cb07de2f7496e8a6497bb174449e894512761bcc27a86b1096619ba5b8c49d07a1221e0d281a903460134023850f10f216442c28881094233e44b1895b055e45144a3488190a2219442e82af228a214a43cc9570942216243bc1ef05da37a2287cdb703d207cc6fc41f18b6616c42d585810032004c0d280170352068c439887110d621ec2c885851112220437991450d621a8c8788887055e0dec1a88b7b0d8e36dc41981f11dc103de0d181a706560eec1e1850f01ee304a260c04b10ed03de195850f01ee210c5b88879065221ac1928871063e21cc215869d0ba2004c0d281a30b9606b4260866f079e0fbc43b804b269a3732260c3290656143c435832510e206b411280f710862dc443c831f10e610ac34e869f0032005c18183bb07860ecc330812910fa2f740518cf5098229967e98b7a898321f41ac81ad052221ec242887301c2006400981a5002e06a40d181a7009636dc43b82af093243c42e28a65069a05543598149257633cc440888910d2156485b80b1098231fa67ac1a503462cf4677ccef03de33d25eec0e1034605fc433923b01122f725b8c32b065221ac192887101c2006400b81a307760f0c2118b710cc204a443e934b1b7221b405381ad02fe48ec5ee4db98346069c1204b719086068c0d383bb0786221c5b88c13848221b25b8c423002e068c11281ad011a18440538c0e8a1f03dc215869d0d3e06940d481a3034e0ca4192831f06560c0c1dd83c316e2304c46688cb11aa21242428db9047e231c1ac828d1e32234c046850f0cc223843088c1918620bb4628450f9196038400c812911ae05fc28781130ac2223457387f29e33038400985cb0932171420483cf07e6235c88385a30b42143c46d88a711c6156485b4db98652304c46a80f7064a232c18f88cd16e210ac34f80e10026068c0d385cb07760f0c1d98db911a612642e2840907e63c641208cf30b4623744638eab114e1bfc14783591ff623226dcc0170346069c1dd83c30846496a609cc1316e203dc215869f002e068c0d38325063e0eec1e183b3008e21444278db92342496e12080a6a343216442880e10026068c0d385cb07760f0c1d984990b8a10241f98f19048233cc2d1885f10963aac42386ff05260d644268ffb816a3fea6dcc84f01c206940d481a3034e08fc42581ad1b6e0abc429834d241a36e442b8de5893210ea6dcc84b034a068c78c885f0c1237940f78db898272dc407b8019064a0cac96e867c970323bc609896c967f07ac5b7467d88561a7434f81a906520c9418f830307760ecc33e8661167e233446588d71fa6044c5a04b3f83462dec59f8fd3170224e40898b4703d62cf259fcb7b01c20694427892126ae248c2428291167e143c087813511261d2c0bf871f234119f62e8866f099a06a40d1867d119a232c9928fd30bae2daa7e9c1a317020bb49a98b76970306940d18b6705962cfa33ec1a503462dec7e984090cfa16f45c48b7d16ce2cfc5c084f5059613944924fd381c2174400c8013002e173c0d481a70b960fcc35f92bd24b617125bdc1a903462dea5b8c0f708561a7400981a90346172c1948325063e0fbc1e984dd202e2dc449988d1269e4d54992867d03d62daa5b8cb71009a01244244b718b96004c1f781a926aa19f46e685d7172d19f60d193570cfa4d4c16588cd03d62d1a33ecb3d16da2ddc5b98b7105da139433e8fd2a6af068c48c88cb264a)))) (q (q (q (ReplayFast.packedGroup 6 0xb343a88a4f106a0e2c77b419d93de29f452e835b059900261d3819d081a00221d3c9e9011626e217ec2fd011e02344d589ad135e268c4d089a9095206b42068dd885fb1be41d282fd074e130c4fe8abb157e270c0ca835f0a0616343a944c38df2161c20689fb156a2acc4e0819506be140c3a943a786b206b416882cd1486103451d42fd981e175460642d193c610344f042cd822a05bc3a88755106a1e3c16883a7061a3bdc36e858d14790aee0558a1705761a1417e89b1059a130a4d8ca39142226f455844c3936227142618a5e938b27141d28a15081a286457189d314890e961d28c20938b2a9c5618a8d1572084451742cd942e0d3415682cd14be2ac45618abd158227144ff8ab90a0612a42c1819906be10345878752859b02ac50b82cd147228444dec9cf14e62b6c169c30d035a045404482d2859b26c46e284c3059a289c18689f6898726f44f98a85150629fc53d819909120454254840d161e130a166c2cd074a103450aca1515be29044e9c115061a4d0a1d2cc3d045a302a166c35915c228645718a4513a611fc08a830d035a02cc1d282cc8577076c15d91d306990aee51480ab0576288c5628ac7159a299c5658a91042226c4517c40d1841288e0558a511472288c5178a2713620abc1088c1c94a302ac50b8a5115a629cc54b82af042206b46df4a51860a26c44fb81bf182a301c54f82af035a29ba4fbca5113ee2a6c0d6811505a52a7e60b8c07081a06b453d4a29815628a45588ac3153e2a3455c89b1037e103460b465da6a61a842df865d0ba6192432283bd0be61b429a9c3c30c9142ce37c838121664b2272cc4a91cb138be2bd86d08db30e3436c4def9bde4d4a6e2d3971b8a38ba9cbc5d90baa370a9cac41d0a8e33e27cecf9d0a8e3e4215fc105057d4e4e2de85c309ed4e467c783d0a5f310b42e250958bf23ef48ab8ed909264252961c4cd2585033e97c81e1019e42729c7c431085a117488285e1244a17126f2cde507a54e362e6866ca71717243364b4f8bc22d3a9c4c493094203229c3c45508394e162d380c523bd19562a28654a1db041c25c4dcd80f237323b9d08d263243b205fc497017d0c4627284ac83ef17c428883110ee607da9c1c5c903be06e40ee81d3036d49f62f1803b24fa4be41e65381807649f29bfd09d073a056a9becbb10baa2eda7dbc2711f6e0e6c0f0537b807e433a9bcc00500060cd481053779e7a076a5c7c5d5171d275611c800525c20cbc4ea501180e640429bad09d03754dce6ce8d8b095636629b8cd8f26df17546c6477f8b861dfa9b6c7b30f7e20da6fcc3f30d7e37e29b5c297048142f603f90bca3e30d4415790d70f320ce209fc13f028647c401a85bb002206440b2508181b2420495d5369861204ca3abc28d0ad61d5a9b3c39121ed47261b291c88ea712243a953658b3212442e25281846a0f341ca839f0445440614c83c3076a17ec88051dd8b3e3fca893c521250137162eb8dc4a12b17e48c783cf0a8e107a807c3b1077a09da34fc64d0d3e135c807506182ca05741b491269f733ff42258fb9218502fe05f91dc9e33094c83041d58632425484b913d0771074e0e981d51e314d8e193820aa25b448c12e912ca6c303fc2ea8d98a6bf0f441e9849109b54d760ae90fd02c54d6e07180a489a3134480e535987e6462c503525b8b1a496a8b7c58d22dd1f9e3f3837f0b1e41943a2482d8b0e1be40ca835510591d5e0b880890ead4d5636f85f30c653f8e37d837f1fc5113e240844e9e3f02f48ac482d8d563c7a3c0c5a11059096677b878104b120068d880b5071220029a9c56b06c605ba9a6cf3d052e0ec413e507181f203fc8388d7899b74d2466d534b873e1bca7b6c02b03d20bb47b6532385da3f82987c38f21ed201e2cd85548ca345844038c1e857f0afc32852f186520f32764d06f00e23b22839c367079a0d1412247ab832a15ac83987aaa23b0a9c88e431186221a62962c6f524ee1bca3adc5b70eb63de295dc37f030d496e33a86d8942f496c50b8a0b0ab2283a50bc55b0ac2285a92dc5650ad2157c56c516b861204d2286c50d21a50cae19585291e090ea6317910d069609ea029c05302890e961d483a522d5493e24c85c4a3431274987447580e611d41b980a4a2df19ec36c444f8b16113a416c39525e11c7638e882c9b831bfc1c086170d4e164478f4c1f891e4c8a604cc0922de38941188c1e9813374c604822f1b8145be116822b186d43c607381909e6b124479a47e18fc214da32ac65509de12f285bc08322e942761b2839107993fee01f85e503ba42740dc81b71e330e5c92744c9899217124ddc5fd241a41b42a9834b13753ace96383cd0686196a6fcced9257a45da6e6c5f508663f5a6dcc0711d6536de26692c48a87150c5a84cf98a4a124c2e24cf5837e23fa260d34f0982210a679c5cf0b961bac31845438352150c5b14c7f85260a2c47b4c13921225d430c897a97bb02d46444b6f926e06fc484490b921621ca5a7c4f307e5299641f876522dd258e3148278900320040c3492d8026016c250806091af21ec0268956910f21bc023884c910338340f98dba90ef02cc644474b893a1ce625083d08cfb17142d9c49b0967127c1e8442b9092004c02d88d5002e229c06480b116510c7e17681379ade13946b940f781c2174400c85cf0352) (ReplayFast.packedGroup 6 0x131c45e84a905fe22ec457867b1b39159646288bb036217442e786a30d76159407b86d9115e0e1c8b7883910761d3c3a486d9115e230c28184bf0ba206a40d1866f06ca45b4172888b021604749b488688db306940d489ac8acb12fc286c5d10cd1131e00c88bb0a06231400980170d461ad445883810db2230433a925b107220ec3ed88130a1a22b4263915b10d1131e25f90c5021604744458565098d1b6646288bb036206940d486d90cf60bfc45746d98352198c4568019002e004c35a88b103621b6445782af1af51b660d481b1034a0bfa20bccf907a506c62e58f2701ee174434881b1072e4ba2162c553050106c62e581b11e4e03842e785d10d22069407b81a905f20e3c361859919f226e41628f490026172c79380e10b9e1744361859919f20fc420b8470858b172c16293548c3b028412142c5892a00220d8c5cb1e4e03dc2e886910b9e06c43d286c28363172c0098f271372198c2e886910ce600640d280170b9e069c35186b5137e0de41da83970c7603440d888b11176231445b88ad1156163430e82c5114e0a148598af515de094458542c581ee0a2e0d281a3040906c607b81a5034608149a081930b9e172c31d86630516254c4bd892f11c6245c14280b503624b243ae92ba8363068c0d88aec8517064c0d281a903461be436c883f106a1d944e0828b016a18744e18c85192232a448d88cf058e0794162879e851723fc46489bd05260a2c488857711c9270e05a92ba9383252c49088d512120a1496449bf8b963c9c07b85d125d21a424dec903259223224dcc5cb1e4e03dc2e886910b9e1aec3d2c38f25d1139e28283d90902139c3d246118c1218444c949b7982641d430e861b132926d622d85c48ad3159c2b488a293671ac435981648b6306940d18043040e0cac26085b110d526c691882808eaf25b44778757113126be37f86fd132126b61c782fa935713042234623979600ec60a42cd859a188c677489191421f0c44b88911136186c2f78e74935302bc66449a78d2237da29bc1990a0a14da4d2c39f0771267e2b785970b8926761a386ba93371a4435047ef8fde267c4cd80b51339152e2a581550b8a14a409349a38bae365a4d0cd871b26111463946978a961712228c5990a7a11442e241338d2e14547b98132924715142e24881880e0f4c291805c905b44e42168431226a44c477e42f585ee0bd41e647f3978a08bc64147df802247741f84121864604823d0c5fd22511e462ea8d56868b0d141e641f58bde07d2177c5bd0bea0bba375c0330dd51e3e1288feb005e3bb23aad1a10e724b4a3a9c54922ed1d46016801d0e291bae96b8eb11e31071617681c48dbb1b3421d4685a20a0f5232ecc310c4b1754617462383d207cc67d44c399be130c67545af8b7616fc8354537891a1e9a285d2fb0409130e2728ce2885711143ef43a786821aea1adc6b102c50bbe231913680130024177914101ee038435085c50dd61912177c2ef00110c3629283d285df172c2e882ef061a1a440d281a9236e192219dc1a503464d3c166430d81c2146c2e2859f03690bf6086810f124504b609685af08550a9e153820485df03dc169c6610e0a0f4a168d34919b906d62e785cb226e1912004c1b500110b365a39351167906d633081b507a50af608392fe8577142c28989d8836b06d49a9870484b30ca40dd8204836b176c322419d8cc20f520b7c1e903d62e3208ac25304ae318a084c0ab11022e1a055c1e903d62ec2004c0090cba3bec32240098cba192c331865d0ce6198434e86491f52174c1da8283077a0a8c14e82a91c5e06d43228703229a18543118eff24ee189405582bb0df200240848a4b14aa279c50e8a71071606541ad830d1e89042637c8a170ce605bc2c38109069a0ab408282bd0d0a04544fa8a0b134e2824506838b0332067208ac19506be096408a89b3146a022416642598df22a245568aab137e2aa41c5819d8a0612147a3411586be065437c830d035a0b3c3c8878d0eb21e847bc838b022a2a52084c109033905be50b8a0f155e28dc56c82d3139904260b78108833b2a845158ad114020b4c4e3416f8df20e0435586dd107220d477a879905fa277c0b789f8821328cc5048aa9159e0c341c0882c801302ac50b81b50ce60024084819d05de103416889c915462b54501825914590b4620685870df20e043558ef7107220d477a879905fa0b440b789fa85fb0d4c19d42ef874a023c04689a51346268435581ad1bc10676177819d07020e2c549419d8df21b7441c819d1dea28145528ad7139604540b842ef93a2284c55b8a3f15ba096604689d2833b20f438f883508fe09640b789e3136a0674512425988fe27f44e18a8b033b023c05980d882df06b49648ae9160d042637c8673021227bc5378a5d144229e40ca83810b22419c96441098ce6161c084868502de26dc5348a61143629240598387037e09620b7c58707021aac77b883910761f8c3ca8539081a295c50f8a4d14c60c340df82af05dd04262c386f902120e043558ef710721f8c29c8537081a29dc2548a74821329b44db8a5313ca29ac2818489268a022c08a87f2801302ac50b81b50ce60d34156810502120af434282fd001206742c3816f13d627b44f484a9081a30e20b7c6f9032a05bc5238a5714b629641c5847f0a063d1a0b7c35b02de)) (q (ReplayFast.packedGroup 6 0xc847e3866b1a821ac4809437f915e004c0d28017034e21448af8901073e44ec14c80c904ed079e2e585d102661a3409180130226005c0d481a3034e078c148805b00c20dfc0f38d491a7634e46a182ed128217b449f82a9210e189c314890101a2094462f41e78522010c2e585d10d1a06a40f581e71b4a35d417688731282142409a874d10321a621bfc0190026048c08980e1034a172c1bf93590b8a33642cd901286ff0694201932919b104ce08980e1034a06a40d3839b06fe0f0c18180f706360c6418e82ff0ce61b8436f85c504f2004c32381330522101c0304291834a11a422381e9052111a60d281a3088e34dc0f78d42826706940d181a7119204cc69c8d4704a634da099c86b1196237c2e881a902663e6c28f866c826735d4165813286ff044c1cd92e8845305bc5b481ef1b8507ce0d281a3045207bc0f98c7686ab094412a8e0c845306940d18c8103d232320d8c229034a06a40d88c86845306940d4825104aa37f20f8c1a9034e07c46da42278026005c1134181834a069c0c08278844f039c06341f19c3e324a0d8c253195106060778013034a005c0d3827b05324e2402f412383e2044c0c086e325d224ec36f88bb036225341bf81a50352068c0d381231abe34ec6a68d7904a6243413c816d05320a6c14e88f511b2216c4c0822d04520c1c0f586428247172c2e8818103e2044c37192e90d1a06c44a6893b055e249433189851176006400b81a70d46089c0918db4844f06c44a685cb0ba206040f881130dc64ba4346893b055e249433189850b9e1b0436c82b30dbe22ec00c81a5002e1a8c113812385d2056c0c981a903460dbc17283cd02460a0c4be85631fc5089e2968d4f1ab23ab42a98d531aa212c40388443201106060f881b1129a22ec0c981130032069400b81a90346069c35182ff12764ce4358898503020abc492835502b60dbc99f82e510fe05cc091830912fa4abc2b1824305da3f8c47a82271a6d0d560d38db505da35b20c0c1b106aa260c08993390d6225344c283570db206a445d81811add0ce610288d8830314b41bf86a30672154c3cd8d710eca3f0c0c043558d2607c40d881130032005c99c86b106aa1a4c7b4435582b60a4e2e881a903460dbc7b382e483e322ec0d8894d06fe044c2e880130346069c2e583b307860eec07b89830a7221fc263892506320c8449d868d11b20a4c0f8835506a6227c47a823f0136016c2344293834a069c1428293121a258c4c041f18dfa07c43d144c7858603dc0d881130ba2131a29cc0f70362044c2e88323098f4ce4262c6b10cd50eb697982f1823e19ba0d8c1b1034e068c6e241b19176044c35b897f0d6626142ae80130d46131449d838503621d9c1c285890aba1a8c0c2875f0ec21d3c3f187950d8e1b1429c83ad08160bc2262c6b30ba206940d482ff236e1a0c8e4866a83630e1435b897f0d660e5435184c505d216244c2855d065e06c43b3818526761d7c3c2874f0fc61ddc363853906c247320d8c9850df6064c2e881a5034e0b0c1ae866b0d8e03dc41388330eba3b840c38283049a02b41e6900f1219044e0d884c71076044c0d481a505fe24ec17684c583460694261c80d1a6d12a63cb879e824313946b041139076131c0909341036206940d482ff118a230426188b90cf6152c31c86b50cc224f449c8503095215643d387d9098a042c08990cb10e51e9e35187e08c7306a40d282ff118a230445c867b0a960b0c07b85d10b9e1a8c35c866f1286148426e814302aa21cc44a916d0c7243622a5c67b0df2231446080f72682064c07085d10032173c0d481a30d462464331866506ca1ae44a1893905ca1b642b1850302161f6c3d3847d0a951f6e28185630e9e1f6c36284c50bb23f1a45cc1a9034a0bfc46288c10ba200642e7894505da22e449786630cca1ae425c86d919b122e60d181a51a6e03dc00c82c30596336c7e786a08987131c0d881a9034a0bfc46288c1107617442e786bb0cc6130c4a28953055e24ba261c4c7036206a40d282ff118a23042e785d10d861b6435d866301ee006433d8661097224e435081a9034a0bfc48c80190a523f3c4398113098520ee263883b117213940d48ead1ae522e641d84c7036203842e88019002606940d481a70b960bfc45c83f107e6231446086d919f212f422e8d771ae2357c2058d72918b19d433c89449183266433d8940917306a46b7488b81ee1c1236cc0130b960fc429286d890d317646bb483b930e131c0d8883b034a06a417f893b0cee45044c1483b8362131c4c381a503520bfc49d8677130603dc350483996e203222b2c4a30c61131e0d892ae858f06940d482fe824306c40d281a903461a8c45d88c505fe22bc1c3867b22de20ec3a4856510720484434850906124da409a8d5b1a92042c0f482cb114e22b419081e586ca0b92090c1b1118a131c45c8565107222ec35181a9034a0bfc457838722de210433d86f9024222b40d481a505fe22bc18281a3034e2c146ad8d49058e3b846b6824d044e079445588a9114e0c9c9b34839917606a40d282ff115e19ec6bd4565917623140d881a9034a0bfc457867b098e22e42e885cf0aca1aea36cc0e10026172c8c5931d07e5159600c8017002622c40d481a505fe22bc6bd82af0cce22b2263c8c5117606c42e88019034a06a425f84b90aca) (ReplayFast.packedGroup 6 0x65445580b3108d04560d280170b9e069c6338c6118e20f64221811518d22414090c499083903b609985cb0026462c01081130dc61b7c34182b3034a005c2e781a306aa060411380ed00be124c24c84c3083a060c2738121026e065462f81eb18d9065605a80b1109904de6a8844518c104860d2885912122dbc0578c6081db008409981230b96004c8c581130dbe1a0c37182b306aa24b4865810b030203dc09085d1034a068c0d384a1093a125c07780ed026e0f3436782e10cde090c08f84c5032a0ea427392a70a760f6444e8b6f035a34da29dc5d10b9e172c4b083b7265a23b2273c1a50346353c69e81eb1b010ea646888dd11aa234c37f856909cd0d56195874b0026069400b85cf034e0ea49c48493093209ec20e84c3098e14ec1aa8047110e216430d885e86ab06945a88b5706aa2d6229dc1a512161fbc63044c7834a068c6ac80ab1a8d130e0d281a704f6229c42488dd11aa232430d80b118e10ea64d58f4906150ace0d280170b9e125424d84a3093e0c3420e82b30656044418584c116a22d5c5ac8b6106ab110c5b7430b825a21aa088c0f702210ace07b81a503460a9c09a42b183d632120c1c1a5002e173c45788ab037e060c25084930932211c45b841d10ed060e45f81a71b6a069445985ef06aa323209ac0130946127c02f4111834a068c1534021824204cc2de81130026069400b81a300424e241bf839f0986439422d86290192039c6d28291040e3e6a010c121022606940d181a700420e7c13d827721ca18bc14c829b1a92356c6398da503d6229c46a80b1109100860c181210b96004c099918b0b86048c00c81a5002e06a40d181a7022235b417f8d7b1a92361c6ad8c730a7201b448089031156244c1c2830b05660abc2c78507004223fc0c2815b0ec24bcc3a4813510dd04460c181330246044c2e881a70b961b8c36f868d25d20c6c1818319063a24b414888a710d6233c46588c9022236d408a8d6a822306940d181b104220ac43f382cb022234dc9048c5e8307048409981130ba2172c1ca84c703060ea448985390d1a4ba418d831d11be24b41484539834a069c6b693331ab50ea626381830266173c00b81130d6e461c1ca81210b96004c8c581a5034e09ec1d490e5134225da263c133002e044c1ca80130b7a4e241bf84c308b620e2261c5d1034a06a40d385cb0dee09e48db868c86ff004c00b80c7092e03420c1c121034a069c0c1827b21ca4aba0c1c1230306160c09985cf002e044c35b91870ba20e5435981210b96004c8c585bd08fa0dfc26384910932126c31a84c30dee157434692e906360c74496829110d63e6c84f44c78a0e1bf42c1896d116a4abc483855d03261b7c1c482810e7602d44b2437f8246141c37e81830266173c00b81130d6e461c2e883950242172c009918b0ab64abc36f868d05024ba418d831d125a0a4445388d50fca23220c1c1130d6e1acc090813308fa048c00c8017117a262c4c681930b1e1bf4283837f12d2159c2db87e90e46204c869892702ba06140c1829307120e1405683191d5624021bfc12302261adc45e858f131604cc2e78017230e0e5409085cb0026462c2488499093612744b9837f01920c3487289a086ff22f44b9895b13120dfc48744c591222232261c8c3132e25844bc8993122a0dfe2f58800826f163c2c588b682433ab433981a9034a0bfc2e580130266462c0918113002e068c0d38cd9063e22bc09b84e502420dfc49b84c30192038c604824311d1130e0d281a718ce0944058890110a20e7c234c29b04ed0dfe0d481a505fe004c00b913b092e2404063825118cd04de0d28cd903520bfc0098017034e35946bf813712660f6449b913b092e2404063825118d504de4578013002e4e24250849318d621440588936826704dc2348f310026172c23483f10032048c08980e10ba206942e286e10b3612f466c80e10226171437092af0032174408980e10b8a166c25e8a070026172c23483f10266048c0d4831f126e005c0708113140e004c2e286e90dca0c3406885cf0b364acc2e5846907e204cc0d48c9f05da0dfa234c137002604cc091811301c2069400b85cf0b96149c26293590b8a281c370859b0dd21b94959830d01a2111c4578937120202d41bf8c88888f06940d48cd9063e4aba1bfc0e10b8a281c1bf44039b3a0bb46b9437f926e22bc0098017034e1ba4372830d1202034405a811518e10c3600981a5002e069c13c827b0536032209bc133022603842e885cb026e0dfc37085c5224e0c321bfc0f71fa1079e00981a5034649a209bc123026606940d181e7026e081c46688a711be0e14283867906160dfc408869486ff163c8324137834a068c26185cb0ba204cc34681371b4a079c2eb8446826f010c0f385cb0ba204cc3468123022606a423484c5080604dc17688af10e62504466858f0a120c5c09a80571f2a0dfa201c0e10026172c2019358898b006480993290a7511a609981e7088e048c00c8013022617440d281a90346172c1f8806100ba0a94102832108d235bc2728d73098a404a234c013002e0bb44578873128224cc48c82cb0fda17ac49f92cb0c52189c48080d1126e02d48f244478086172c2e8868d024600640098113034a06a40d18d491a760bb44578873128223342c78509062e04d43a2875d06fe0a9402b820507e2))) (q (q (ReplayFast.packedGroup 6 0x223c44d88a3181202341b083a5088a14120a3c5cf002e10742b480a90346069c047858f0b9e005c20e85690d4643542e78017083a15a405486a30ac6212a047d335011e212a091c6a30042172c2e8808b0d1a1b7c2d980e907a2012e0f180f70b96004c8c585c308fa005c2488499093a017c0258c7f014608342a581230df615ac8b6882f10621d3c38f875902d602240b880dd0216051c260416b91ea14dc478404b8742068c0d3816d048622440438def06b6264c4bc89611286245430d804a81d3005c0b586b70b961744045868d0b661b7c01083a10026462c35180e90922126424e853a8247069c0d18243024625e2074c0190ba212f407b85cb0026462c23e80170346069c5c280a901d20b1442b896b12ce25b444c896923021bfc30393350b06302462084e10f550b1607b8017015203a42e791870b96004c8c585b1058a0a0405680c50ace223c451828d0c2202341b086c88acf4cd42b388f711f60a5430283630d91159e0d281a7051a18441af8c4f18463064364825312290b1607b8017015203a42e791870346069c16288d5111a231c46d840d266a0e92162c0f70026069400b81a3040a0a6426240e98942125c074416b8b961744045868d0b661b7c01083a10026462c07081a5002e173c0d386a30d8205ac250849309324e5405285690ac621240c182c48ac7069c0d182430ac6223c44d8c090c2202342b34563834e068c12193350ac6163e47d8979181218442b34563834e068c12181a50ac602b413d90d511e202cc4724569834e068c00b80a50486215c4b5896512da22648c08607266a30242b3c3a50886313a2b1c1a70346090c99a856906c6163c282c28d0c221b22162c1a70346090c42f884d10c6214c422884b04221814390416b8a0a172c009918b01161b7c2e885cf0d820b1405681a70346005c24b8491014a090c34685b308fa1a8c2b1902500860174865810b0ace05ac2d8c863108a4354425416b8ad2010c07b847d034a068c102828301b61cdc3a78ef502d627c436388a28b1f23dc44793350e0d159e3ab88568ac7125c248801300be16c42d545058b961744045868d01ee00842b180e9a2b2172c009918b0346069c07480e701c63cb412185048ac7008400b80130b96462c1d0808b0dbe14ee29d84c4850f037414a8287122114de476858b0a6d152e0d181a7111e1f0c604453b834a069c13c827b02da0a6480885048247068c0d3898511f6048c4b043b78ba2173c2e588ed076e225c86a89608a0b068c0d388d9118e235409188d089ff0e8400981a5002e069c1e18279098b032c8ac44c3811a18243fc43cb802606940d183ca889f235422788d088eb052c0a486c087970c9c1aac05d040d0cde47b860511f5022e01083a10b7a49b404584a306a9022e2d9808a841b068c0d3885b1096216442a812387b23022045c08b01ee0c0c1dd83c30b7a008493686150b96004c8c5847d0ba200640d181a702461ac425e8241041a216c42f88611096141c14782cf0bda212418d844710a10b3e5818698841b048c358802125de068c04583bb0786069c12080f70b7a008493686150d460cdc106831906460c84496844c841b1a8c30a81a307760f0c0d38241066e066407b89af06060b1c23a85070796083449f894f11ee24a433c835106f60a34931420d866e0c0c07b84750a0e06644d7847d052a130c33c8695102e206c4018641234a17ac16788e7041a246a167c29503320b3c475835106f63b82167c2cf0c12252424c8946898703dc4d78013034a068c49e88cd064e081c02e849309320b84975893488eb26bc4a0899112a223e4167892a879706a40d183cb127e253c47b8929055e19e40d68dd08797141c2f686990796458219bc19901ee26bc181847d0346260c4c0894d11ea0a541a98475124a0b3c49d831b063a2364496887f0bda06b40238b72859f0d4c14a819906f60abc8d590d710061e343cc91a5059e08b419b447581ee260c1818319064224ec46c837b0bda3bca091c08b01ee16f4010926d0c2a1744335831906460c844969159015a048c226c29111be23341d4c679255d0e0e148884886b721146f78862856724d44b589490566247a1aac5cf0b96125c0fa80bb0c690c1e00c801725de0d6a170c93712ea252c49082b38dfe089e1bd91f081170084045915880970a540df8307009507d60d285cf034e172c24b84690c69012e02581f4841b0dec8ce408b834a06a401083a105f616f49368615034603b410283cd022613fc05d808a832b1c7c3e5880301b2113421491a483030bac8cf4133835e156c3f5408b815a170c35085cb0026462c75681230116111c466408b8b86004c14884e7125a017c0a18499255e111c0ba8475126a1394428889501162fea091c98311b2260442d82910bda010c328411388b6004c00b85cf0b96032c251863481db116c009801704c603a40654055a2da15ac6fd40218266170c01080f70d42008407b85cb002604cc8c58123022606940d386e30dbe1a0c15980ed00aa06040c1c29904f10606248837f136104560d281a7030101560d281a7061a0dfc08a88b7121225d437f828900aa2164057818198c631841298c7080ab24dc48483830326068c06982a510f208341e68505008601541a7887b22d60c247bb4115861a0dfc0d185cb022a04dc152850a826f) (ReplayFast.packedGroup 6 0x2ac0d183bb0786069c12080f70766012c01080e10ba2172c0fb83190d1a3ab409081490b521bdc8ac85c51d7e140405d88cd088e236205dc5a90766172c2e880f70d1a1bdc4d7830318fe02ec4c1887f1276253447a82cf0d32065c1a9837b1e9d02ee009915901763c7c02d82908177172c2e8868d0026173c31a80bb00b61132167c9830bda26020fbc0f70156068c1dd83c3034e09042e880130cda163c2db80610b6214dc63f80f706060b3c28381f70d3226044ae89751106205c02684810f6e0fe2283c5070a222562167c5cb00260fcc4c1895f110a381c0268b9e83ef0b3c4ab892111e2235c0d681f6859f0c0c34c881710061edc1e183b3034a069c24191b1059e185413c8905121a21bc02683f88b6303dc181886b11aa231c46f88dd1f36120c14785150b620b3a2dbc04b0042038428f85c50b5204822d8c3c3076606940d386150c3609e4464458f8ba203dc336804b0042169c8c7458d8ba2173c2ce85a90d85141691d874710f902ae055831901ee17442e585051e4e022c3354505858e02aa183c68705fd02ae07b83c30766012c01085d1034a173c0d181a70b961a3405585a70b520d540c5827721f61632055c04b231e0ecc01081910a0a02ec055804b01ee172c2e8868d0786173c0d18669060e0d5431d858d8c8e142e4db8e9f0bae37c2282c0ab241a012c07085c503460eec1e181a70482005c051843b1e56068c1dd83c3034e090402580e1241a005c05190888157012c07b85d1015613fe8c786688157068c05580f7065a004c1d98021032202f402d801707760f0c0d382410146031421e8ead009603842e285cb0ba21a34183866706aa14ac6e483f503460eec1e181a7048203840d285cf0b960f548208649087618cc28584ff1b7a375c5bb8df11bda00ac1298f3689ff172c2e786330026069427f8e9b20e2163227fc4ff045a14122c6cc551cfe385401280690e19142e2858e9e8ad706940d48925123215a618f8cd88acf172c2e7863500260fc42e8868d06aa26dc18040ab86420c6c2e585d101ee1a3401080ab033b0d5495740ab8ba20c1c335404b8b66008402590ab0ace067405545678042012c0558499215619841e945638ba2173c87b829f0d760dd41e6454b8346069c1d8923282e3068c0d38c11184a08b4627408f82e2023c477435b8346069c1ad8be0824317442e7814b02921b0a055c04b0b96173c05591c50c6102ae02580210b96174434380ab08ea0d540d281a70e9604848e289b7073a09e41e1854b080a0512282c1a50346069c6f68e1318a238e473e81eb0a09152e010804b0b96174434380ab08ea0d543a58121238a26dc0c181a7073a069413c83c30026170c29dc05f1e09142e0d281a3034e39dc7078e331bd22ecc62581e90a0b08ac37544ff91fa23dc30c88e4824313fc8e2812089ff069470a81a31be2069c1ce827b02da060c0568e9f03d6212446e8f9b118e126426188d28243004c00b80cb024111d60d281a9073240e2090c5cb0026462c0d280170b9e069c66a8e3d1cfe3854128890d12120f64222890502423a321aac4751182260a180c1a9034639a46f88e7f1a620b2c95340ab8e96172c2e8804b0d0e16f401080130b9e068c0558301204a0174249863103060d540c883b3076a142a23ac8c5130e19dc49d4301873249ba0c1c1a5034e0e740c140ab8b96174402586870026462c23e80170b9e1a8c496847509261264318841d01560c04471884911ba236446a88d30b1a0a5433a86170dae39fc746883d088a0652180c04b125a11d424980ab0b96174434381a5034613fc4ca898110be220c33a804706022ddc0f58b8889ff012c4968475092602ac2e785cb0c620fd42e886870bda14ec18088890a0a13fc43d4301808e0c0229dc86510b621e433a84ff8c2e3a7a055c5cf0b9618c44cc899110c2221446f8977008e185c0554475925a012c23a84ff0a6f14dc4c885ef12bd14de2f685f112b913fe025892d08ea130427f450590fe222433a888489ff172c2e8804b0d0e0c060d28bb3264a06a418085cb0026462c5cf84e51d5a2ea223ac5cb0ba21a1c47188df109223644358f9b11a219d40248bb2874b06940d184c101560e942218b7d173e07ac5b643a5834a068c5d18b3f16fd02ae0d281a316ea02ac5c343558026069400b81a30196124c1aa4361a2b20082091c4371e95022e00c80170245012e3a5804b01161b7c01083a1074a12441b043a58dbe0e841e8849306c313fc974408f82e2023c44741238d621acc0b1404b8032005c02586b10d66048c0b1417186c202240b84361908a023444c435b99ee08ac1168bea866f068c0d38ae915e90abe42882af10a50b860d181a70c390b1642c819905c1048e2e585d101161a34025837701c21984091817f086e0f52106c8dd119a233c46586ff2355048e2e585d101161a3402580190cc2198c09485cb0ba2022c34680f70b863c1408f840507a5012e010804b01d317442e784748097172c2e8808b0d1a16cc36f8021002e068c0d386a301d2012c0918243014a038c8ac41238d46008404586df0b66172c2e8868d01d2012c8dc812282e3023c42b416b8c220cda0a3c1a50346306460781e91645048e351802101161b7c2d985cb0ba21a34074804b002e02a4009918b0b9e068c0d3841d024612842b48147108a)) (q (ReplayFast.packedGroup 6 0x168c07085190b8a0a8c7c783b50322113400980cb03060f0c15082b3a2c6100475484d109ed0a8600485a301c214642e2801709320a8c7c783b503220b4c05383c3077a006478282b305424b740bf42a18012146407085c5002e006415081628567002409e85d10b960acc34486b30cd50ace07085a30a3217141fd84fc854700242d180e10a32171424c849f1f1e004c00b85cf0346069c2e586a3054613f427c84010556032c1ce813f0c620acc3c0834102920294120808f05c205ac5ff42e1913237bc4b642b38012168c27c901d0aa206940d18207027a174400c80170b9e1b040b18661074e0f3408f86670659047e08f8140855700242d185d10b9e456487e867e854700242d180e10a3217147c785d10026005c2e78955027e032c8ac90fd0d860a862a8820d87f64e4a09fc1a5034e0e7413c413d8012168c0708013034a005c0d481a721fe0e648db82ff027a3e3c28c85c512aa128413c80ca827b00242d180e121fe3e7c2e2808b09ee02ae266901c8117004c2e5845907dd012e0d1850f16f50086021804d0092232c42782a51e5900260d28021009604841d081a90156022c17c80ad00120dcc1e6829f05420a0c07482e10aee05240a58013002e068c0d386a30486021c0b99189027e4b6c28083830566122406c871f05220832045c02100964564090404b8012012c070813d0b8a02ac2e880190352068c04582a30a4a147c09391890cd90a8e025813d231e022c02580e1027a17148a0852a8117012c070813d0b8a149c1b040098096038409e85c50026172c8a8804b01c204f42e280ab0ba206a40d180090a4e149428f844701160b943678668811717443364009834a06a4055802100120aac0c482f90096038409e85c50ba2172c045912707a5022e00482a300420aac05e804b01c204f42e2913f01150aae151813d0096006400b84730aa64d72045c021011602ac1c9835506c2111c00482a3002e06a40d180a31b920aac1728c031a9235ec9828cea8557038400c80170682058c79a83d081170d8402580e1027a1714295802101560e4c00482a31d5a004c00b86a30742022c8ac8f1f0dee028c02e80bb05563cb41c1843b076e023c58a80490a0d111e004804b01c204f42e2837d8032135c09343618096038409e85108013012c070813d0b8a3ccc010812106c2012c070813d0b8a002428f8525004204841d080ab074e0f34141814902960a8c75685d1034a06a42e586a3017a031417c868d0dee3afc3138475135e14041be850b10fd0df618b837d088e23d44a6890d06a60dec10884a886fb24ec4748931120224fc49e885112720d4c1be85830ab2123c800450b8b961744346844710e5141e0d281a910fe21cc2838cd88a0306642804009804204841d080ab074e0f3407482a30096038409e85c5002606940d48361017a0be402e82ab0a56198c00442ab874217440d281a30b96449c37b86270555002602580e1027a171400c852b025205fc8548009034a00841d080ab079a068c155c207055514060cb8842855702f406282aa8547012c070813d0b8a450415143a786ee03a2169c013002e0a8414b80ca8547069401082d3031206a405582f9241a3ab402580e1027a171428082a30a1604841d383cd202242ac36e856b1306227c4c3897111ea159c4b343a78ba2173c36783a68a17012c09e85d100420b4c0c480ab0b9606940d482f90d1a1bdc22683cd0d9e13fa151c5cb0ba2069401082d3031206a405582f90d1a04f415186f7089a0f341ba836d0cd50a8e2e585d1034a00841698189035202ac17c868d0b9e068c1aa82a30c6205b428542a38ba2173c2bb82a3133915ae2e585d10d1a14042b585cb00260fcc223456b928224dc4a2889511d224d42b3c6fd0b2211fc8414507863e300a23ac5cb0ba21a340d281a9034e260c4a0891312a223e466c8211063e35b2226c013002e173c2e5826320550c060d3825704aa36d2169c3610b96012c070813d0b8a0b4c8a08f2685fb141417e887085a70b4c01081210096038409e85c5015617442e78393032243f41d883b5073a1aec79983010cce012c070813d0b8a147c29085cf0b9618ec01081211e72191c2b3430181c217142e880190352068c09382e50602149433643018032049c2e785cb0c76004c1f983010753191c4db4393834a06a495a42d380420484756804b027a02ac2e881a50b9e06a433982d302b21aec95a80e10b8a0e4c33985cb00260fcc00c85cf06aa064433185211f9e0ed41ce856b0c76141432389b719d10e4e339852908ea0d52169c019002e4d7209ec0ab004217440d285cf0352172c2ce85a90b1a1ae41c982f90d224abc16983548157012c01080e10ba2172c07b80ab063a1a3409e8527089904f60558323063a03dc1e183b30096008407081a50b9e069c2e583a90a0e04f409c85c50b4e16a40c582770ace43ec323450781ee0c741e183b301c2141c288cf310b89141e2e585d10d1a06942e781a3034e169c2d4818b06aa09dc87d8647136e04246f843a98b96174407b80ab063a1a3419388cd11be0ea446c4481898221242d6886a889b17142d4819c87f3094446441f7911a37bc47040bb88ce4832055c3c3009619240558021017604842e880f7064219b41dd804b004203840d281a30b5245642e2869f0a3e05fc85482068177) (ReplayFast.packedGroup 6 0x2402143d32f01d2027c1e84121835204820fbca810b89048664f8121121107c646a80b5114d06c60d281a7165e094c59640e9801244cc07441818a6e3e6a09bcc7904a631da090c1b103e103a609083750346069c074829f048103a62a581f703024cbc01080090032004c00b828d021a017c07480a1220e0572074c1f702da04842bb8181051a4cbc010810d0026017c02d80e9136e005c043800901c2173c052841d054617142c081731e220ffc0868043052e0a1c39a875d026e24248af88b6826f004c00b80c7034a068c09b8c890562332214bc013002e031c0d2884d052e2162143c287090a123c4ba42a38026101402f429790a206fc09b8c88851b0024070820d9f1e167c7a485c483ef04842bb802101c2004c0d280170b9e069c2e5854b03e646d4074863283e7032423789b4830304841ba8577265e021c0d181a710924dac46e848f052a008445386a3119202bc06c8735106a1d740c086b111b616248ae4181a0ee42e4471413d834a069c64692651991048699780e1002e068c0d381690b8a04f424d91ed203104360d281a7002e004c064827b0346131c09081f3021a2cac0f58b2c827b03840b485c5265e021c01080090026069400b85cf034e172c351854b0302028409e8491019246d431a820d01ee0b842b189b700be131c0fb420d8922172c2e78635034a068c084829f079608120c0d32f02d2152c00480170346069c052837304820f0c106818105c20a4c7b4420d802e068c9978169034e02941b98241052e03842e280090b9e172c31a93550307115c27e413d8012146409e410983060422101c4eb0b89060e009805f002e031c09081831192237430d88d4830714dc08641818ba2173c85686b882d300242e885cf0b2e373a09ec00901c217442e78499220e373c2e24125826e22dc42c80af1211048609b8301121104360f98b348213004c02f81a50346043429b81091bcd04360098017018e229c42488c91f3626a2074c0210032005c4d9404b834a069c23440218012008428c85a30b863fca010c0210012168c070874b0b89008609e80090b4603842e88013002e172c10680210a3a171402580e9011613f434486df021a3d24065410d802604fc0c183c30a7503a602580090042147409e85a30ba2172c15591590d1213e2044c3b50409012e0048021041a147402590ab0cc6432c00c81210cc204aa025c5a30742012c024c68109f9008601080490112199c0744089841a0f4a025c5a301c2171404581908093008410680090ba20484024901d0cda0e842d1851b05c21a043b689da8093002400b85cf0042052c95f85a300924bd409083a102920ddc106813d01c21984025820902fd012e1bb801300ba14040d280170346172c3518173021a029c24d8491135e0fbc103832d079a0a0c162808909820b345bd83a50a6e1b7c025935717050436009805d0a0206940d181a70aee090414b89af05060a7c04484c1059a14dc0258b8319ea2462044c8cd1196089c467404981d2008600485a30ba2005c01080a500920224337800901c2145c21b85c48113012400b802101460294043820d027a00242d181a3034e15dc1ba824105060a7c044843725e9022600c8125002601740d281a305fa0b3443588cd11ba234442482bb0612122c8494049802e008405180a5041a006402486631efa0a8c99340498012168c07080492156143428b85c522b2068c0d3849105a647aa026c49509361072010c013041a017400c81a503460c5c02481250042210c4338871009a02241b084c1040e21aa026c0210346069c121886c80430064106831700920494004801300ba04f4010804d2156198417e81a50346069c12182070676231a026c0090a3603dc8d140498012146c07b85a30352068c159866305ca199485583b1203a1a04170876d09e900862d180e10a36171423e80f7002601742808049123a2464449884f00420c240448ae50301012607b801300ba0134024889701122152024c5a301c2146c2e28225011e124424d8359061e0064092847d0a020edc289810d009202241af83a71fa6226c45082eb05da1a0479088a4821b0d64422885f10b2043437f8447055e056442e855f0b0a1d6a026c359061e0064092801300ba06940d1828d076e0d84026804910922114101810d050605a21b0c1a306be2c5c1658b12851b0d6418781a51266225c42a810d051a05a6573844717be0bac0b443178026083402e813d06c2409418b44478352068c0d38be319e208ac68043b790e6214444a8919021a1fc21d3c1a50346069c6da8b6704562c621afc1a90346069c5b58b8b04562c6a18bc01300ba14040d181a711be2334468886b1092223437e8317009212340c08243118d06060d281a906be0a3404480dd1632060458d43618026083402e89aa86b70a2414a884c868323c447b861711f905c60d381a3048606945ea8c2502e23c5460d42a38cce049a150c1a3181e175c623420d8012168c07085190b8a06a40d182a3077a0f0c15082e509a20832159c0190cca198c07481268543005c00485a301c214642e2849905463e3c1da819105a6029c22680130196060c1e1801905420acc78282e1024242ac0478f070cc20d0417ec50505fa224a1a0c1a503460b341ad88c685c31a0437b42b381c2002428c85c500260aca150c0170012))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134074802101c2004c0d28017034e171406e8499093a017c064810d04f6232206ec013002e03749c483d081bb173c00b841d002606940d385cb04f6239448489071222182435f833a81b3038433e804b011603a4010800901c2004c00b85cf034616f42c085970b4205a487390530c8e239445580d11212245c14182a9071a213424281870ec61c7c06c80870dba03ac06e404b804200240708013034a005c2e781a70b96012c09e849b0b8a267c14382e1015e439c1c892e5053a07cc13b413d8096002407080130b9e172c187881d0b8a1264099c3ef202e13d2025c0210012038400980170b9e172c02581f302660c3c15583d08267005c01080130096034413a80e103e6113430a80090d46128c31485c50b02165c16283cd01ee04ca025c00901c206942e781a70b96012c2e28287061e02bc09bc391238d012e07485cf002e107430a8021034a06a40d181a70b9611f4259881d0c6218d43738eab009609dc17d80a70506037407588a911e2212c47b88ef11d2164c0ca83850ec6061a075c7f3045608b45e9408b801203842e785cb04960a3404580af0cfa18d2045c28d0116002407080eb0b8a168400b80210496004c06881830c8a26da075c0170042092c009828d01a2022c09b804d01d2069c2e585bd01d6126c24c849d07de017c08688c711aa23740d783170c3610bc5ea40eb802e173c20e80eb0e72029a075c1370496069415080dd04a604f42ea8c8e81bb068c0d38c79192e326c6138bc88117092c010800901c2173c2e5808b015e17141af80b58b9e172c31a84a3024902be2cf85a10c75022e18080e90012038400981a5002e173c0458251015e167c2cb90e71c060acc70884f309da4abc2058e08815f022c1288231060203a401080e1034a1714708822d115202bc05a849711e1022e1188301015a092c02680e90042038400b81a70116171406e84970922029c05782b102e103760d38db504620c040f881eb1c61022e0d38db504620c0412580e9004200242cf828703e206fc0f482971722022c45480b511e1022e09280ad034e0ac40b881ad03ee03ac8e4404d81d2008400484df01c2004c00b85cf034e172c045804d049603742de859f0b2e168406890e724f226dc0c18125054a03d402b83ef056638a471b8e27088a25d447886091d790ace11881a504a238447018dff045a111447840dd8012038400b85cf01ba154c8734231860206940d181a70565037607085c500120d7c06e41af845608c464d40dd81ba0084026824b01c217141bf80e90116002400b81af07ea0aac24c8125014e04dc15082bb0c3623c443c808d12c90a866678cbd184e05c2147c253199d06be0458021009a03842e2800901d203740d785cb00260fbc14486ff049603842e2837f034a068c0d383d1086e082424e8125066e04dc10383cb062e010c02e8205116e216460f8f11264e0e2438f893712420c141ac8708835f092c1bf88a911e202d430d8183826e176466740dd8042013407085c501d2022c00480dd030606bc88e83d0835f092c1bf80e1117e23dc9c88013034a068c0d385cb12ea02d409b831707de1004103418384960dfc00981a70b96443c24d8499093a25d447b83ef024a0c5c09b40dd81c21714004842d01c2005c2e7939108390136074800901c2006400b85cf0306037487190e70a8e17140d7804d122106be07085c5002e173c87388e5035e24249b28497120e21340538609011a0a820d7c0e10b8a004c00b85cf0b9610f420e849907de13da06ec021030622ac07488e50116002435181af0b7a16042cf85a11212245c1c69279122226dc14784830db620f438f880301ba4344304890681bb06940d18207008605a42de86dd010e0374426809d05c106be074818311ca022c01080e10026172c2e2837f035e128424e84a3092e241c488890907de182419dc33b074e39ec2248e6c874f112c2228e88874b37ac6ee84431ba50cee0d181a7062e320a0d7c37f11ca004c0d181a70b9606bc8878499121204941f78317190a31f42218c7a862f0c5c64a822d195d0c5e18b822d193a110c64b4317a3c2333a0d7c1a503460f4420282068307022c0d281a3034e0a6419d82788117008400480e10026069400b85cf0346172c04581830b3e171418b84950c660a6475582048307022c01085cf0b9644dc2e785cb0c6218ec0708013034a005c0d18317035d022e010800901c2004c0d28017034e168437386df0b8a060c14c82772712022c27e418381c200242d085c5034a173c0d185cb030618d424f84a307960a9a0c1c0e1001216842e286df03050d86268817e86bf3e3c7a4433b87660812196c01300ba409218bc45b0aca07ca0d7ceab054d064e25d92ce826704cc45a896f14ca42e2099c1930266061c3b187650f9620fc36d897b035e263a0c9c8b7117a156c0d7840d16121f22099c19307560e341c2897b1332263c4a2847f02660c7428a8888861f167c2d0863085c300840048019002e2a02162c16906d60a1a15dc1a5034e0c045e3825317910ace6e382511b750ac6118822b1c6d02be45480af10950abe0d18c5e826f06940d181a7026e3212155c51909421712143c0090ba2173c2cb92aa83ef23fc49080b5115903a6010800901c2006400b932f01d2026c1438519094207da151c2ed1ab10a5e4578937016a) (ReplayFast.packedGroup 6 0x19e446f816f0ad10a166d283f71b0d05be07085d1003215dc2b54113890202fc056801300c24c6400480e10ba2005c2e583830ade031c0c4818b02de1a34348910d02261a6c2e2416f890214040098061001206a40d3854322fe23344808933128a21cc5bd82850626123437c838b01b61cf41d7834f069a24c45bc833102de160a2b7c01300c24c6400485d10b9648fc877858c817f004c0309319001217440d281a70b9602fc24085b704f648fc2b7862b0b1b1a442a1858d16b916de0098061017e0fe22d8d13f0b890fe6240801300c206940d389ab16a62d441fc8b288b5f03dc2e885cb0b7616942d086a10b5b0efc34840bf8b96004c98c83f1001203840d285cf0352069c24b80bf01ea3e4c1da83bd236e0d342d085c508f218cc20b86f28b43006400b85990b4e05922c8c0090ba2173c2e584790e3618ca2c7c18116b905ae0b592b8892b004c0308495092e06042408b5c8b1b24cc46685ef127d14fe004853f0c4e191c1da8dca85a3189c37842cd834a06a40d182cd119e233416885828a8706942a145838b06069c6da8009034a0cd46ae4583834a06a46a643bf8b0a1e921c2c385077e45aa062c0c50032160c7ad4585801206a40d385848b130a64102458587660eec1a645838012031498d458191ba238c30b88d48a7f004c00b84950a7d105e07085d10b96449c20b868c85170ed41d9828a8aef174400c910a8adf06940d481a7236e48aa2b6d32b126d15ae97e85c48acf252c4bd86a712f115960d281a919b20bfc957831f1279158e07083d307aa146492741218b9e172c31d81208abf095475b455b88261f447a843e180620f822acd03107a111562698ed888a70e5437a433b88a60cea1b1c45506c515461e883d520c6147c204454b818e169c238453f8946032a29dc5c90b9a18d223dc47b229d145612091e3048512de083851509320f3c1fe8923096d14de2ba84c8864b172428986a107760c948a545138b924e2c28986688a2b15bc2ba84b688f7171c23d4371a19a1b441b881ba8a270dc4368436d86da0912285c1a722864b1225ac4cd0c9e12d2061c0bd018601721f4c0790756142c00d83e922ad143e14f8f4c8a1710cc03c85cf01c210747c791568a130eac57544c1820e1302283c64f248615ec80a450585763fca27ec3fb07a5080e279820289f33a5c74d863d1d2113de20285c489eb10c497c4451a22611448de44eb80fe4e1a26bc44b0f66430a268d15901b91306041854f2581117e1ff820887d7134489b41af88be42dc26081af08be17742fa856f0a924c4c88285c5226e0fac27584d1a6961bcc31a83b520890bbe2cd82ee8983117c7f841af88be4832028c02900a103ae0758bc9035e31e2045c251011512ce0fc81fb079912a60fc81fb24fe0b7c1e6448f8c9a1b3c33543b9853e4bc2135c1b7037208941619378838f0bb40e3425ba3a2147c2e2422184b609ac1dc909d0441122e03683c885c300fc170448585da0cd477344838106041c871447589ca4a5a234c0091df5047e291811e88b7232400d41878b26061a04fc09f204d09261ba824888af144c2848a30888f01ec068442f99360cd46534419893a03c2200c51909ed0f8e03682511d8a1c2a1dbd17f02b605942b988068757004400a84331db2455c1d58f8b1f060f8c8aa83fb08c211743de85c48757004489785c7083237e21c6c0151db2455c7de8389a3a2147c1b1c4650b890d86008830f002a0fbc5a791050a7e17121afc5f91e7d0d661178f9686af0ff427483f08677118c2e243378e66426a18bc02f18d10c3e1fe9224860b0c9c8b442d785ea451a10cc071043105168cd932105ae05141e942fb8cd619bc290905884db147c13642f385ea49f2170c56d22aa07ca16ec03f0bca0b1683c83ff057647741f742bba38a1afa159c3b526fd0ac61ab8dc085570c2417942a983323c82150c4d7256d0a6e0178ed082430a04090428d80f24252143c5df1f6d0a0e11b928084ff1184988420d8b7a4c3202ac36300a907d60368fb883e700fc98f41f19f42393a0f5c5af02e107a60368ffc836b0e1c8b7419580e20852057c5df015d060e18d930e82e315bc9b241698bc248d209ec0ff1da504de96382dc82671a342d0868881d3090c14f901880af128402b92708163004400a80d1019202c45b88fa681bb1a4434491ef2726168c06cc51b0b8902c6008801527123eb2057c011002a47cc1348aff0bee0774903930f0445022e0159222809b10a403585351d95008613d829b219209fa004c0092266013404584b30041012e4b288b50162215a010c04d051a012c0568021001203842e785cb0b8a0a1c05a80af024a0aa432340b5834a069c09b408b809a0a3400480e1093617142d081b4809b0a3402580ad0116013407480210012038400c81a5002e173c0d385cb0d4602d42e285970b420c3c873827b119223944558909122204944db891718fe120c85c883d100618fc304890725ca057205ac28d0b7a037440e800909f2172c14685bd01ba036424c80e9002e012c05685cf0c621b9c0fa80a7034a008405a81a7201e42c4070836081b30a342de80dd103a172c00480130265012e00480e1041a022c07480210012004c00b804b01b203742d08287027a03441c8830c827b06940d181a704f623944db8c85199e08b464e40dd8116)) (q (ReplayFast.packedGroup 6 0x1a34009808907e6043c00480e10352069c16783550b8a361c6b68db31af6147c19a8567128e0f644a6412987360eec17c40f1821e174433480f10252038428f92bd04da0b3c2e240f183d604a40a58173021e02242e88013002e05d403080f1019212040c981251d560726149866a8327068c59585d7166903c6044801301e23e9c223417583d604a40a5823102e605d408780890ba2004c0d181a7065a0a9485780f3088e064c95e8668832700242e881a90b96072434682d106aa166c9a54129803208c400b816503260e842d481910012064c00c8231002e05942d480e10b8a45fc2e885cb02521a3428c8ff2825307ac0ba80890012064c00c8231002e05942d483a10dea11341e6831909b604a20c9c0190462005c0b280e10ba2172c0c986870b4644cc2e24193803208c400b8165058e07ac0b98175011203840d281a905fe0b342e2819103260d5411f82d305a108fe0d181a7047e0b420c9c0890ba2006400985cb0a2e064a168c0090352068c0d38db31ada35ec6a48c03066a08ac47542cd834a06a417f8019002e05942d1819c858f07ac08780e100320ecc0c682930b8a1354094423183d605cc0ba80890012174400980170b9e06a40d385cb029205541a6931b076a0e541c780d10c761a2416841eb8012038479c837d0b8a061405e8557072a0e0a0c2c019002e4a92087c1eb0636043c0c280e10b8a00242e881a5035208c41dd82f922661c6a0c2c5a90b360ce2087c185058e043c2d18562821f043c0f582cc858f043c0f58185058e0b32087c185063607ac2e881a50352172c974810f060e0b1e2d192f4821f1744087418586360ddc0f580e1070a17140c292f506ee158c0c2c0890012174400c8013034a005c0d481a70b961a1c16383551e6636cc6b68d7b1ab60cd44a88875129a24c4458894b22b6162c17591d703090e1618d833903d60e0e2cb82ce86ff0b1c0ce4377801206a40d38e008673002400c80170352069c0ae816506ee0d3218dc00901c20ec436842d181e60494957811505a10b3e2e881a50352172c34382ff059d0bf600c80170b360e540b242d1922e244c33b8900859f172c2e8813303390b362e885cb05171a340ce41eb83d608c607080090da107de04481a5034e07dc11882cb090e341c1288cfc846300240d181a71bbe08c46ea8df31bc610ac6e342858112005c2e79290845b172c009808907de150c2b68b568453062c06441eb8cc2198c07b80e10032005c1bb836b0256056c0b1859d0b8a1494294869b05fa0e4c0f39025059906b62ce816fa2821712093d2130c65044e1da83bd069902f600481a9034e0d941a6408981c202f42e581a503520bfc2e880891f1e0efc2d08cf90d0e0e6c97484930b8a147c087c3190cd903160d181a7045236d205ec0e101123e3c2e885cb017a1a4434685a519f102f605e808901c23e3c00480190026069400b81a90346069c08781e3255e03142dd8527265214941aa86f30de245fc1da839502b60edc14881670e4a119c02d8cd909ce485418f84e511e635046b2822d1b31031607080890926281c7c780c4821f02240708f8f021e2334445819d0012169414586f2821f03840448f8f021e1694062c0c5255d043e05e808901c23e3c0048cf9255e0d5433c86f30516237a05ec08901c23e3c00485d1034a068c2e5893b017a261c2d2923f19f22434346871b05a20ecc1da8339034a06fc1678d54817b03840448f8f0ba2172c3698691017a03164458354817b03840448f8f018a236405e85d10b961b4c348810f12fe002400c80170346058c2ab8435124a0d9c1b588f5130a06b43528df4818b02f42e880e101123e3c2e586d30d2203144458355021f25fc2e885cb0da61a44004810f129a1aac6d9410f92fe161c2e885cb0da61a4449d8387001206940d38149263622ec6b68d5b030a24341299330818b002400c81a5002e068c0b184350b0a030e1de8204817b174407080891f1e172c36986911276124c00c81a50352166467c85c506aa149c28f887f12fa02f4093889f021e343c9a48cfe817b17442e586d30d2206a40d381550296253445d8d6d0b2a35ea044c3d10186031405e83270012038400c81a5002e06a40d181a70922044c2e281710b4e05741b480890699044e79880bc818b0f442d080bd01c2124428840c3817a3cc40618f05028216142d0935e818702f479880e10032004c00b805f092e17142cc85a70b4205742c28f41028502fe18e92e8817b06940d180bd017e3c3419680bc817f02fc05e80c326a502fe98c80f70b0a168405e80c306360ecc2e5801307e206940d1820707964d1c2c8935f017d030e24b83ca817f16141dd80e10032005c85480c3210902f605e8113017e4c640f580c501ee05bc974839706fd031698c80190ba202f425c8113077e168407080c483d74c6400c85d1017a12e408983bf0b4206940d480bf01c2062417c80f7018b125426440bd82260efc0d281a905fe02fc00980610b964c642e88019017a07ac7ad80c503120be407b86870a7e163a0f5c00903d60f4205ec5a10b96002407085d10032005c2408497017a17140b2855508ce44fc9144113817e02b400980610b964c6407085d10226125c05e829110d623344538457070a0a1434686910b5e105c5034285a632236446885cb00260fc40d281a9050a) (ReplayFast.packedGroup 6 0x18409d85c5050a02fc04480130b9602a41f9809d0ba200640d280170b9e03d402a815d0b361514348863b01ee33644b8890d17ba22ea07bc0bf0ba202a42e580e1017a018409d85c5002e03d400c805502ba166c34880890b9e18ec142801307e6027409081850136191c4db92af18e20bb414b405581c202f4030813b0b8a03d40c282850272042c05f80890026172c05483f3013a00242e88019034a05642d481c9097a10d4090834f01ee33640898111023e1a942ae80550d8e225441388350369047e04480130b9602a41f980190ba212f42b2411d85da364a088c0bf013a043c4a181111229044e05f809d128a245c088c2ed0a7103de054810f130a227c4c3897f0d4a015207ac061021e174406c40f18012006400b81a9034e0bf42cd8f58817f02a4030810f0ba200640d280170352172c18e80bf05fe0efc97486870732432c0ad80d9823a0bc205fc061073602fa05ec06101c202f429185c50a46047c7828585030902f62e8810f00c20cac33440a980320384030851d0b8a168c00b859702ca16140ae8369267e043c2e892ed0cdd027603080890012038400c8013002e027428e85c50b46165c99b8446813b018408780e10ba2027405485290b8a06141d690ca815301842e881a50352172c054868d0d0e0c7492640a98112004c00b80a9017a062406840bd81520e5c1cf819c815302741bf80090032005c8bf933d0de5028e04d8089072204fc186409d8b96174404e83bf0d1a06740448009002645fc8a2931b088d0276030808901c2004c29485c5017a062c2238391061a18a41df80610b9617444d34061834a068c07880f7013a0184102809b801206a40d3811280c303c4070809b0b6203c407b85bb0d42027407880f70112002407085d10026172c0e48061088e02f41c8931b061a18a406c85ac80c303c407b81c90026026c030809d0112028c05a8f93090204940c940a381e203dc0e482850026026c030809d0112002400b81a9034e33cc054834d077a0da41b380f501463e441e840a98026026c0308089076a03d4086830a813703c404d80a8817b02240048013002e173c2e5818b0192111c1c8931b061a166c86f40a981c214942e280f70112004c3508b4f0811026e07080f10a4a1714142809d01ee043c04485d10032004c00b85cf0352068c2e5805b0d422d3c0f281c9022202a41d883b5072a0e3c1c88f85024218ec34886470b2e26dc0ae92ad01360b940fb8ccf0bb20aba054c0090ba2005c0d481a7069a02f41de836906ce19bc7c283cf0151044607880f701c214942e286a1039202740448009002606942e781a70b96111c0728391263609e42cd9136813b03c407b80e10032005c04e8165022205bc2e281c90d4105be07b852503cd04460d281a3040e006400b809d02ca173c044842101e203dc087800901c2004c2e581110b8a06340c585a90b46072497483f302de1c147c984810a86251449e89310ada1aac5d0416f811206942e781a70b9618c413d8121136e4abc151893710e6250c4a28931119a24fc480819706260a241584111a28203c204ec0f101c206b407080f101b203dc04485d10032004c00b85cf0b96056c0b992e9013a05bc2cd86910c7618c4088829d0e0a01841e6818702f2083204ec0e101e2004c07b8173002e00640ad80890012173c18680d103d61714292852102ea155420e81e7204a0fe404e841883d705cc07080f101b203dc97485cb0ba216ec2cd899a82e7004c07080f101b202242e580f70ba205cc2238397073e1a440b785bb0d4105be070816f01e105ce07080f102e6166c0b74173876a004c07080f101b202242e583f3034a173c0d38173072e09ec0c3863081b3165c06c418781e2044407b85d10026172c3488705232a0184240822c82e70ed41d880170032056c07880f7021e022407085d1034a173c0d481a30b9618ec0c3812525ce03cc0b9809d05ca10740908647136e19bc29085c50a8a09640fb41878112172c2e7863b076a06a40c383a91951061e04485cb0b9e18ec1da8017030e107463890eb136d061e1d180890b96173c31d83b506f2043c00480190026069400b81a9034e07ac64e8cd7196232f419a8567088222c44a981870eca20fc77b867305fd07ae04485cb0b9e18ec1d441c983ca02240098b4f0ba2172c0e441e5803219520e4c18d03164ba4268417581c2174400c84bb0a8a036425c40f1821e17440d281a901e205d41cc82f9063219aa0bac0f102ea1674087918f0a1905d6078810f0ba205d4334918f0ba2172c0c685a9026602f41664175821e3da204dc1a3034e0dcc04d90ae81e3043c2e88019002e03c40ae81650b0a0722078c0f102534af48be40f181e2043c04485d1002606940d481a3034e172c1f9850d03ca04a434681eb06aa05d46c38ceb180635b46ad8d7b1a920cbc0128069006603ec165930683d7172c2e8868d0012006400b91450b36056c38d83b1224904a62e88019034a005c0d485cb077e0bfc0ad8687025244920f2c10f0b96174400c81a5002e06a40d181e5077e0bfc958815a83cb043c078850d002602242e583f301c2174400c80170352068c34681eb02b616148a282cf06aa17146c38ceb1af6352428f82cb03ca4a9a0f5c5d1021e03c428680090352068c0aa817902ea166c38d83b305ca19aa0bac5cb0ba2))) (q (q (ReplayFast.packedGroup 6 0x3ad436f85f300663b548e182e704963be47d7863a822b01c43e98f508227463457d400980121422088c0091f7d043e004835e821b00247aa410b8012402a084c00924ed040e004882881ef00247a940f5801240d2078c00902a503be0048f5e81db002494940eb801246a2074c009238103860048f5681bb00247b140db80121e7206cc00907c9031600481508187002475c401b8012006a05fc0090ba5001e221800680bb00e4162405580aa017205ec3f5252902a62f1868d02664e4c2008ff281471bb4344409d8bc60bd41e691e920a10166171820900b23d0a047c5e107fe00e4047409b8bc20044047c3f1057613cc7f9408d8f6204f47f78ff68113401c7f7816080bf0bb47f0871505861dbc0dc81e3038901766db84b5202a0d5c0b883f280ab13c427684e9099a141c27e85c48097002457540498a8e14f41e98047880e13da00cc4cd202a0f4c21183f52611005e8df805c8027148c28f805c8013005c0048013009201540258499093a017c24d8019008e16f404485cf0b96023c1da82990322244431a884d011a04943fc408f80aa012c00980490932127402e857100bd0026009804900aa012c24c849d00be126c023800901c2026c368808f05320a7c951408f81c2002400b809b0da2004c02480550096126424e805d00be0c9c24d8047011206942e781a3034e172c1e68241011e4a8a04dc013009201540258499093a017402f8327034a068c06140178026012402a804b0932127402e805f064e02240d2801703461624065404b81d2012a046c04712220d6c42680891212006402a85bd08fa00244db80f708a622ac09289030b264202025c055009202a404480f08033012402380550b7a02240048013034a005c2e781a90346069c2e580f50032126424e805d00be0c9c10283b501360a6448180cb0c6a064437a8125136e32a466b83351939006604e8049008e015404481a50b9e069c2e58019120e012c07780e70119023e863827a8097021c8c081a70346090c04480090026005c047870312da012c0648149029625244b486a90afd012e8c08047120e01542de80890346069c8ef804b01d50276211808900920154078842301d1023613d90c704ed0066043804900aa16f400480e10032005c0d181a7048605ac368870306d60ec404790f102b5012602a85b3204a01543a58055011a18542e180491e0a050419583030b0a0c8c18e810b052226bc02a847d11ba212446688cf1196066414a837b06a23c742eb8ef2809302242e785cb011a18c431a839f00aa16f40d281a70092477c8da809d052221ac09684990b55027600c85cb0112173c31a80550b7a477c00b81a70c620e7c0d48009034a403c1a6816501c217442408499083a027405e40498522015404680ed015a02242e785cb0c6218542e185bd08fa004c46e8849052a02fc32880db0e6a1f1c051849907de0604227804911b1028e05185aa817f212446e80550902126446984c3017e028e00b81a3034e1452046c0550b66068c0d28207008e01542e185bd0112002400c8013002e06a40d380d9011a131c22d884911aa237413d80a323b202b40648189119e238c09f816d07020f0c8db88c71e0a2334261835310d6234c1848499055212041518b9a811b068c0d28207008e01542de8089001200640098017011a116c8ec8580811b03640d181a5040e01542e185bd011200242e880130352172c08680c501ee04fc8ec83c3236e3c14046849907de12045ae81810d42405c06e408d8112069c0d280f704f604fc16980550b7a00248ec8341077a028c0708013002e173c0d185cb083a3d2c36886bf02d62e040a3808d04560e9442c40f78112004c00b84c5136d03663a58054808f01540448013002e092c023874b0195011e12580890b9e172c02380f50c6a036207ac055002606940d1849f094604d402e8327054d0366023824b00aa16f40448013034a068c07a8499093a017402f8327040a0ed40c880d881eb0224023805501d203c620284a481d31ce402a40478496015404480f101d2128402380d9824a0452023c05501d21264250824b015203c40d181a5040e170c2de8089034e06448ac83b3136e3c1426380d910923d2c463804701d503a612580e9015203c40d181a5040e01542e185bd01120f4424e84811e0a0cac1d98191021103c602a80890b9e172c07840e98496015404485cf0b9603a45b080f18b6618d2074c3010361011e04481a5034e02cc43d88d5008e2e1c1288b9081b3069c0d2827b0112006400980170346036402e8207098e120442488d508b602cc59c40d9834e069413d80890032004c00b81a301b2081c263884911aa116c059811481b3005c02a84990346069c074892c817f21b44258047118d02f604480090032069400b85cf0352069c2e586310c6a403c1cf834d236a05940ad8f4b22c902d63c980b51d0a111473a40b58896112473540a98b66015204ec1030aa9018619a930680ab027403080e100aa02a48ac80bd016a171205ec5bb247203c2054c0a90b96174405f806100aa432c14540b59e66018202ac0bd013a018404480e1034a173c0d385cb027204ec2e2805504f6403c05a85a9073a18c414e83cc816b069404e81a700aa403c13d80e1017a018409d85c5021e02242e885cf0b9603c431880b501b2061202ac0e1017a) (ReplayFast.packedGroup 6 0xc56232875286173b9485d4139889604e217ec44b07c10b4e225919685833b7418842af80464842120c54f020e4b0a0f3c02d07ee05820c5c0750872496208ecf510a6a03de25f8f0907a9039e8c78fca813701541aa4021867a0872009c0211ae2008407b81e701ce026c942805d00720ffc1e8801506ae0f4c0098101041e17742ba808f037a175408e80df062a062a08ec07108460474653409b81ce079c02e85c707fe0f441e98575004200e404d924a83cf039c01092850042039c2eb9240823b0d3c73140f780420ffc3b9928701cf017401c80dd0fba0d82010c039004203dc1ff877307a60f44047805d0aea171c2ee809b04820abc07f80e7002a04040098357023a0b0418a81e685830c5c17e40e78042023c0738e870baa3a2a073c02101ee00e41ff83d107a615d402e85c70136090415787dd1ac6006c03280ff0bba039c1858cbc855f01546c5424187fe00843b98d5083930cd418741c186e6057a07bc0211a7e00846ed40e784a603fc0e040e585a63262010c02100ba17741ff83d307a215d4211808f06ce06f401c80e501ce083c07b807101fe0724638830b1b5d072603880ff04a60d3c63981c185da41340e040e780ba17742e383ff07a60f442ba808f037a00e404d8d6b01ee01742ee83ff07a2108c0478c631ada0b0478181c881cb008402e85dd00aa023c1b381bd069a0d5407280e7041e01742ee83ff07a60f442ba808f037a00e407bc31500f603dc3ee835703cf09040c540e781ce4b541128db92606094c66140e7805e31aa072c05d0b8e0ffc1e983d10aea00e404d80551ac9026e040912906b500861b3802103ce083c0de83ff0072039c03d80f700360f441e9809b048215d41ab801301ca062a073c20f0346175c157402183ce0d9c1ff8039004201ec07b801b07a2039c1e94021837a0ffc01c805d07a63e0c2e38dc501020d5c009809f00424b8a009c01301d1062e03d84d3231e48dc0c583ed01a2436c13c83b1072244940af436787fe1dcc7c6436187fe0d7e1e98f83002f0ffc01c845f09a6005c24e80f307860a9481d8ef086b710ec1abc5c3093a03a2095c2e302550c2e017924906161c4a136d17b04d90d569b08d9686a701ec02a83f30192062c96743518baa392a16ac02f05aa408c7f0434f839200bc3df82da838b1e2c3b8925f03890d362018d52830b06145fe43498baa36921a0d28918950ce66b3832d8baa35a2195c06917f10a1601e8284863b2e5c2ea8b988637332c189c5d519a10c3e017830e860b0c1478243078626007c0118b2486070c1c18143198632007c0118b1a86332d0400e8be286272fb400e8b4a861f0944109430b85da0c2a186c19121fe0ec40ff430b800a0004981822525a90c2619a8212860f007c0118b1486072cec180c01d17b50bfe72f85d51cc90bf604f92d485f3193c266810725510bc61788b2700462d32178c01d003e2fba172c2ed25a90b862ea8c6c85b71dbc3bd925685a7175464d42d1994e175465242cf8372415c0dd42cd8baa398a163c5d51a4d0b166d285d51b550b0693392491ad504ae158812a85774c8c81181c482b348247378158856734342ea8d0a856306e482a81ba855f31b46d18d6720863682154c5d5194d015602a84cd202a0f4c1f384b6854f1e243bd83351c150a8e2e6912882ef16fc0bb408d81fe023214ec4cd0a0d0a5e2f08360852b0ecc159429382023dd2148c57b06e1016602c929c8517179417042898bc20c3a0bbc10702ee132a142c4590d7d039e2ba824109a603a4073843a84830044120405385b6014a13bc69d0cd909b603e925284c747142a54259989211a462542578baa3932124c07b0275090e91e84691b39090690791f8847f2d8c2348b608463361c2348d84845b03f468440bd83c602f2115c2630799081e2348da482f3175c0bc42059a2e175468c41f7a2ce05920f5c4231fda406a0f3c5dd00b907960198a871fd107262248f5c82eb1dc43c58174836b11a46c941b18f5e1ddc0f4418784ba48841e6417585da472c76d4025804a041c0ba8025830e00946a041a9803a41720c3c0250aa6483491889a3020e43a2012c28d004905be67285d519cd057627290f4828f1a3c8ab402583460574056920d02de051c0d48187004a03fc0d6cd770baa35d2012c033004a08ac03487150ef6175c78c920a835306a46e2414782ba4a6c0a3416f820a05ba0d3c0ff01fa33720b7c553241a01fc1a49299078905760ae80ff034e21a20aec187035200946e2815d0bae05ba0d3c0830aa648342fc81a68353154c1a5906d214e09244dd839f0d79069e08286590692069c2d286c2834f0b041a48fc902c90696036855e833b06740e34199828206620d1cfff1a8906763ea87b309ca42fa0ccc4f508a1065e2ea8d66832700cc771903e830f175c2ec8c46830b17545ff418188d230020bcc5d91b4105d62a692c2823f176c08f40218042087a0b9c5d5199d05c668285d51a0505be2ec8cc682db10cc275838c82d700ac598415d845648220a9c04707a105460a8815282b300bc1f14153a2ae10cc7de868f20b5051e2eb814682a301e48ab8ed91f7a46bc1c441478bb239ca0a0c45d027f151c77e413b806a006a09cc2570da904d62218edf097e0f6a099c4090a4a19a2096c03b0185049629a8fb28243110c1ee411f8ed2)) (q (ReplayFast.packedGroup 6 0x3972115ce1d0baa386a10bc06917e904ce038922e801b06b4099800d0671081e31b82750455003612e800d0117007c180400d801a022c0f6c069030902562ea8bfc811700ac38a82db0ede017c087864d241a022c0ac85d51012154c90685f9069e0cbc361862d1b45022e906843d01220944045835f188d02466d4846901763342006c02b06561c5402f82db001a2ffc2ea8258801b00ac38a82db0ef61dbc00687290e2e1fd43e08217045e0d3c85d809106660cc412685d50d46081c6c281ed012a364210bcda908d236aa099c339042e193c266901507a60a4424c8132842f097410b8303094a00ac0ac84b700ca01a425c84c1098730142238c008983042425d84bd97ae02345e744bb8bea3f5c2168431234e119c2a484f5231e450428982ee81e31dbc3c480f1180512e603485d5186912de38a805f054e0b6c6d981091b61129601584a5003a01a416444a5988230dc629808d066a31449418109189d085e015825d05d20cac229801f003a2fc45f38be5054e085c29a87bf1fcd0cae038832a88a71c54153843f8baa369a174c02b04ba114c164801f003a2faa164c715054e36b20f6c2e903da3b5204ac4290e4e025421f8ef30c261bec7ee916c849f0cd438b87151d6e20144128789049e094c30682c91db61abc35688410a663bda049d0f90125128e07c9317034d127e90b9316893b00ac12e83030e2a0a9c602449b81f24c5c1aa447f866a0bae23f930685931c543c483351e4a3adc93d930705d60ba412682c91dc1125e07f902c892b03ec38a8789066a475423fc9d7100904462608110886b03fc07e8b4080b706dc88b8f9900b5105621e8eba86bb03fc02f427f846a06dc14c821c84670e8c0b2815b0dde09fa111c07d22f6087e1118435043d085e29a8071066a03fc10b90211d821dec3bc87d51046119488886af0ac2140c305835d0e3a1b2a10cc53500e203fc19a82b720421e243c287bf0eee2084226841504321abc23f824d046512366b1848780da31a223ec47d090301b40348bc288fb2fcc6314475a2a606da136d07304d9119607f84ae838b03fc01981c508e9117e3b8871924ad116e017802b166d113e033844e82eb00cc0ba437b80e610dc9ad429f99a20234660417382e63322078c2ed1db63e8c15a4041808203c212ec1bd053e09ca093c5fd04ba049c96842898b7611941bd42218442087a0b5c02f02d50a160b4803d0bc20a2414285c488b3333419a8ca4878f01c401982db08861ecc3df83c688af01c40198d7d1af20b6c3df845681ef14d415387bf0faa03da22bc5351d5d114e03480711879114619a80ff061d0a3e109830f051d113e00e82d4889b14d47614447866a4a0a14fc059053d05ae019816a8883118c12e8636853f3bac94e841d053e4d8a21cc25d0bee02048968223086b08d4215c3430799108600e804c83870944017836b0ee21c640e18e6f1fd50e4e0dd81b9044a078c3c74381806a0e4a1abc07f06ad00e602e8038813703fc04d4353807a0d4a06ac01d01a9062e2e0818a852f16ec1c0416da6260a5a0a3c16d028d0e2e03d838a883f00d4902435581fe0d5220ec2e31e851066723827287e314141f8429d8bee193c075829c882f1c5c3e087d70239100e1768ecf1fd10df6037837c82eb05d41f244018b76118c1bd41878bf6061a160c2c123f90fae5dc85d517650bbe2fa9175083a0bbc21683ea87ff31b41fcc5d518dd0dfe2ce819086fb11141bf40db888a00c41be405380a6036a1bec4e506fa3b7a1f7c4e51b250fb67fa8c2c834f069c6b943e7806202221f2c7b50fae0692116c22d1c910f8e0f191da86ef019c1bb40d781ae1ea219bc0310896095419b81e88527177c2fa80be834b47f47f78310817300c407f806d0e161cbc87987ff0f6a112c12a81a505fa18842ca80b882a3171c0a84269805a2ca2029c4dd04124264029829281ef03dc7a841838bee09a494791f315fe060c11143e1899a3b621edcb350baa2cda06ac02900ce035402743d98baa39120a3c0151f7a10cc0a3841e84b7179400a85f92626489c22e87df04b61a121e5cc350baa30da1e2ccbf077f175466043bd9c4a175471143af8baa360a1adccbb0baa32e2192c0fb19bd006600c8e62853b0a7405f403b80763d8214ec64f099a43b4266829d06b60c921d6d0491c890ea671685d51c550e960ab841a84e705e40d1403b807609cc8d3846702ae4c0212bc2571c950e8668f85d51a410e6e7858e548727037c8fb4391805a2d921c7c5d51c710e364078d98871700ec307438985be19ba1c3c20d259d0da601481a486bf00a41b4427f8ae6155202ec3ff00ba400c989827e807300e41ff800906bd09fe2e3827e83d713340f59014870b0f4c24c918486b7146c2894049809210c4203835a870716fc2dd855486d3019c1b443818c961a6c27f419d806606721bfd00d06fb12fc8484125888604920cec0ff0bfa02140ce437ba2263bf42a484f48273499c3b5813886ef00c42258fb086e7020c918855320c10dc6016801f06c10dae3da87c1106d04d6272813486d300747e043678e621cbc3d787b9106d0d860388ec9105640fa1a7c069069e0074772435b80fe0d8c92e435789a613648c783630a8e49720f3c01d03cd0d3e034921a869b00b400e808989ca0222185c06900460c2a18bc7b52035) (ReplayFast.packedGroup 6 0x398c732846900fd00660268093003202ec17c8e70817700cc07d80bb004601ac02f81b5231a1ed41108e9724e63a52110c64f202a13341c2901a81770be462040198126013415f8e45057e30c403580331caa02ec00c4093857e022c049411f857e022a049c2bf01260be47204093857e09742518093004601ac15f800d00661c5c110864d023e35ca110c2bf03d601fc70c41eb8f821ed432781ea81270afc24f8c2c80fb01f4049404d809a3b5a05dd273099a02ec14e40938442024a026c04d26dd088611a9101036d024e03e85fb044208dc136404d812a00cc02680fb00d6008c02f81b5012617546d292731b45088611081ba861708dc111404d809a0afc824404d85d60be415f8351004600cc15f806b0baa394c07e804d011206d418542eb857e1892049c2bf01160afc82482bf05f2024c07e82eb0066175470d8e4b02662be403f80890617096472f42eb857e008c3124093857e022c17c82bf04ba38647208c2d1c9204cc1758033004610a465181a7001a0c2c387807b06c200d4125872b0125080696f92d1212e08049ba432b885a14dc08940ed8bfa42f48fd80ec864b30fc2ea8c4081e70abc0e340bb80aa0f4c1ea8f910932461421d92cd0cad018e04180bb246248342a9842d0862118c19d804702264d742918063002203cc440431789ae0b6a187cb97061e394a189cbb308d22ec2187c1151cc102f63b48eb500660f7405e91c285ff0afc03f42eb888a429215dc033005e32ba0c4c2bb03122d12121c1bb048606e2158c5c30285062615d8023163d031e0c480c6849314d47a887d1081d04560158114848746ec19482ce822b03f4038801f1fbe04520dfc023037d0906011801d169108c60dd850f03710866158836f0af1084679d855483db007c59041bf803e2c720c0c14b019905be1e6915324c1030e01380c302d501fe045807f17ea09740118cdc80ff022c32e825d011601fc0d38069075a00cc38a82db0736022417f8159821208ba03fc08b04ba04cc03f8c33185a0fb46148c2b0066463408ac1150f8212fc80f844c82af02246bd407f80fe022c13a825700660e6c6bb804d809a1754730407f811635ba024c10f0bf201fc8d78fd706ae012208fd317202a133407c83d3231a101c7ce831682270f541e9840709e9012602483d2821b38ec2ea8e3481a73e648fb408b8672003404580390025022e069808a81e3000c000845e81a709740ab818481231754672408b81e2022c00680d303da09740898033241a056438a805f05b6482c2ea809081a70974192815901a601a41e540d384ba0c949188431084648346c1810d17ee319c01380bb06c63614440825301a61cb2078c00d0656022c12e80f1023e00cc0c080f904920fc412e8c56823f097466f40f185f2003407d81590656022c1d78033231a1c3c38a805f05d61f5c3bb876f05b63e8c0788fe1037e3fe4125821102de05cc019805f08d20c4c08f416f81f61c3c395824902d2090c1b0843d262a034c7d58423081a0902086c71500be0b6c11840f598b6175462e408b821a022c006825d087e0864002800104ba0cd4941830f0426092c07a8157804605ba07ac08318022f0c23391a7006a055c07a410d8116003421f810d04ba0866676802318090436002825d066a0c3c0868c5700462f0a08bc023022d04360018005054e1f543df825d035604341248219243248747da8af115e614d422684b108ca109421384e109c63c8a10cc02317f22fec08bc2190a6a045c232443f84ba337c0118bf684833dc4232408b8482022a1f8c1c319c1090612e811381f603fc07c931719c5022e0ac83f1011601a408984c317ed044e0348083021212ec1208112811710fc0458033075d10fe1f88159021210fc1f88083021212ea1f8c32b07e110fe21f82f902b2114c0198cad0baa32ba229c47f0e2e33141f28cb4887f32cc6d9803308fd0fc61d782c980660b221d7c3af1b0106fe0f181bf20fa06da08fc0330e16047c6d2415782ae034216ac2ed00ce0b52006c00d06bd0e1e21a80fb16890d7e5ae834f8baa2d7a184c715054e2d92164c45305910aee00f801d17cd06d603580ca832738fc0448e50822712f45e640cb8886032c089418184ba1c543b782db057633a42348cea81e306040784169836a3642065c4230325022e38a82db054e36c2006c25d001a01540b4800d01960ce4045806d00e201a45fc929b05d32f442ea8bd2811700ac12e808b1efe1c5416d8217a05e36a2065c00d00aa09740658169834e097402a83008197003406581690455081e2ea8e1c823b388408e8e1682d300340658217001a032c12e831900561c5416d8169035e08ba0b4c02b001a032c12e83190e2a0b6c0ac816905d2015410342e980aa00f46bc85dd08da0e1c75f416980aa05a4103ccab1946105c65041698bc23dec325803d050a05a426c83f107aa17fc818829108da3afc334838922f21a0410340cb867200ac17481af069e0d7c25b815901962f641848bd48197019498981af007a1184076816d0196084c19a8c530baa3132065c24b04a6032c62a919105c90d7e015825d003e0c1c5f8830984a60c221a7c02b003a01a425b42e985d20d3c24e80710baa30ea1a7c02b069e0cd421f400d84ba003407c931704ea0c0607f80fb074109d612e81a684b311a4117ce630baa)))) (q (q (q (ReplayFast.packedGroup 6 0x44e421685fd0512088c8c784f505b2450433840c980b60064895825d2272464c2168063019201f4065c34b241a154c950815e80fb192c89c842d06ae01f416c82768193016c00c80c5a25608dc11a825d2272464c21681bd05220a5c27a80bb1d9a0f3405ec549031a0d0c0af4035810a00d41b1818f22f6034205dd139085a0a4414b912b046e08d441685fd010a013420482d907a60a0c1e68665227a1a2a031c05b0032042403180ab8c9a473a031c01922720a440314091a25608dc89c842d0bfa021476682830882463c0894063a25608dc89c842d087210041d982d92052463c1dc867080b70afc11582bf00c60034766825d0032024417f85f9103e012410c8083241a154c8d784790b4e16ec1b9815f02860044118834700b606cc9304063803202ac15f800d04ba086403140ab857e024417f822a8123006415f800d1d9a193c80a84cd09060cac14885410cd212d42778fd08033006412e8ce704ba024400cc01926e1024e6d383351acd006605d82bf0032004c04980ab00de01940de80bd047249548459037054a09fc79480c5007a31b205ec0711acd02ae049806f00e2019405d82bf0032004c0de832d047249548459037054a09fc79480c5007a0fe2049c0bb01260afc00c801301562d7401580fb003e1c543c481bd017a01dc92a908b058640dc8b8827e817b03ec38a80550672365c57b8da1049e0b6c6d38f7f1b4502ae05d809301f60afc00c8013069e007c01587150baa02ac8908f7f06720b6c6d440bb817a02ec00c82bf0026024c0648b5d003e00ac07d805f1b49032605d809301f60324015801f03de175487082ed1b55032600c82bf00260d3a05dc019057e004c04980bb017b01ac0c240bb823e0d7c00f864b102a03ec02a80ab1b2e368401580fb17fa10846d340ab805601542ea8d99082e36b2049c2bf035902361cb91e8809b192c0dd804d059d01fe7669153248a05ba00cc0191b1e00649b74047974617545d24019875e0064023807f22420ce2039ce33011a38aa023c0bb0126006403f91210156011c03981c3078e05ca039cecd037a01cc06f80350196092c05e843d01920e748a9926104f1011e2f9804701d603942ea81c31996023465f40e583860a7a05dc07f078e02ec2348216817701fc04980ab00e200cc07d80bb003e017c16240bb878e02ec2ea8bab011a2ee205dc313011a2ea2049c2bf012602ea05ec071017a1dd43dc8195243e1042049c2bf012603e407e93171ae5024e00c807f22420afc092801900fe448415f8093008e03941e3822e81cb01cc925813a819700d406f807304c63b1a049c01900fe448415f822b057e00cc1e380cb06c210f412c822f00e200cc06587110e860afc0de871703d61f0404981b70376448c0f19047058640dc7e890e105320a94808863702463d2c0b3817b0dca108c08d84fb028a17148c784130a560fd40b0831f1cb1024e085807100661c443a187150ef60afc38b81eb0f821a8c112823d032a2014125824d065e024c1d982d920520ee40f190472716438431b84bf09b2134c37281190b8a10dc1bd83d102ce0fd408d8161044e0c7c58640cb857e007c18e40938476066c8a9852d0dce3b0c31b84230ab101fe1d7801900fe024c06580fb01ca0ffc037918d06d5039684581e307fe4db43b787892386092c4ea40cb8032024c03f803301f6495416f80cb223e45ec970908b04720b9489485c703420a8c15f81bd206e0a94808817b0292048c8db80cd2262180434882c4812703a403f8019012603ec08b83a9021a0df4072411781f601c40e182c918ea01c407d81ab054e1f5408b83c481d30ce4038801901d201cc03f80fb0276011c1e382c91b620f1c03880fb03560a9c3ea8117247903a603f82f9067203a400f80fb00e20b22074c0e9171e2e32074c03301f601c40748308822b2eac2ea8ba881d303a45da85d5177503a603880fb03560a9c3ea811716b501fe15f807f0177390c15f83d880ff006405d92550342422c16f81e300fe032c15f82d126da1dbc83d822e81974b7c88f823924a101fe06580190176422c0d09255047200cc15f81bd206e0a94851842301d20c7400f82d100de423c1fb807e81d3006405d807724aa06f4845903704fe44a41528eef04ba08e406290a30846059c0a48299076a032c16185c703420a8c01982bf019a069c8db843d221a124423885bb0b3e1f1434883d3097e03a400f811b0e821cfc75a87cd07ba35cc0d283f71cbd03a65ce82491729032e00c80bb037a422c92a8077206e0a9413f8eef029a4c5a05dc2bf0032024c13a8019057e02ec04980e9022a00cc15f871701961ed43e0883705a2011c11740e9857e03a408ac0711abd03a601987170f821f5c15f831d01c2047418781150baa399a05dc019057e007c049831d017603a415f84571abd03a615f8e19078e395a05dc047057e0492023c03501be220403980bb01d210140738046824b357c15f81c318c9038615f839a817701d406f803508de08a2049cdb701c101fe7298e611cba03f4092404d8d3a46ea00cc019009a363a00cc04d1b0601fc00c80fd009a024c5ff8023036a36a404692731b55024e01980fd057e30c4011806b036a022473192731cc901fe026807f057e022c722407f857e022c019801901fa129c0268e1d186204cc1e380230112) (ReplayFast.packedGroup 6 0x15c0534009803200343d082bf001200ac70d801707c201cc0208e2280570064006804100560be40178009003200343d08ed9097e0ea409e83bc805f006400687a10012005c1c7402b80fa0026006801900820064006828d05f200ac019805d00120e4c12882c3006a1214749802f080500d60158033002e09746938ea301f60722004c0330056002415f825d08b20c046569283199100ae0268019001a0a3401582f9001200cc02e808b00fd00ae004816b057e005c17c8033003200343d0807904ba06f402e827b0866455c22a8fd7081217342de91c50942048c12186f11f163e1c11281b305b205540a5847507460b9c98183010baa334c217828e80130064006800900320034146800d0032016c0198019001a1e8402f825d05f20c0402e803500563b648ab845509b210241b1837b01c645dc0a580cd0496024c109405f8032003402f8009807a002202fc017003206f402e85e71dd2006402f805b0019017e17c8019001a097401983011db2455c22a84d908120d8c1bd80e322ee052c0668fa50496084c19a85d51b59017600c8dcd001900ce00b8019001a0afc12e8ed922ae0f8425f83f50066397c7298d0b01fa05740208e428067003400c804100660064006915707ea0f8415f8dcd00c60b32019c019001a10cc01983e908f500ce00680191db2136422a836322ee14b412e82bf07c2069c02d915707ea12fc00b840901c20dec257814f0baa1f3c0618e6523fe391200bc017011e006400687a104ba01740b8825d00320034084805d057e0be402f8d0b1a4a344468f8253006603fc1098335051a34a202fc2f900ba005c02f807f80320034146805b0baa09746908d2f08a2317202ec05d00fe006400687a11acd01fe00c800d051a017403f80fb00320424006801722ae016c1fa8085011a39e40e48cac811b0afc019928308b201b418b40859d420724664407f857e390c00c8109057e3974129800d1cb61e8400b81bd08663b648ab807f09b2016c2ac83f5076209ec65281f50da218343018a9c80bb017400c800d0f420cb202ec019001a0a3402e808500320424045c0fb0baa0aec14783351b59021602f807d803200343d082bf040d017e02e82f90032017c15f800d22ae0fd4031c3d904ba0afc0d3803300c603c487982a880c71ed41ee85d50896329a02fc2bf02b2006202ec019001a005c02dc4331db2136418a8152802f00640068041002d013600c800d008301e476c915707564c4c06c8753231d00d65cf8b8d1762111c5da40178032005c00681bd00f210cc8ab8455081247142508f8b0082029200bc019001a01e40de8017224606dc10582a50866029a00bc019001a0a340068019037a013416c91530c9605442198ed922ae115426c866508120d8c046837b01c606047c5400d8032003400b805d04ba016c006805500c6348407f8019006a17f494f8d2d05da06bc6958beb04820a6c62e929b00bd018e0068019002e003400c803500c60064006803500be017412e805b0032003401a85fd253e0b1c17685d501ea2fa45a3809b089d017602e800d803200d42fe8085001a016c15f825d02220e84159807d0baa344c0e28d2c80fb006412e83a11a220674693400d801a00d400c8201046e3b3496f83cd227a02142fe828304ba20b489c85790d161a6c03e403584ba016c15f808b0565003612e801902120afc00680910bfa192c7808085037a00d47eb912b235e464c0654091803206f405d405b803202f406480ab0032024400b809100b600ac01780190192017c59a85d508b5017e2fe914f0522034202dc1850046006406485fd010a02f4048805b01f64c4c00b8fd722564284211822501da02fc02f80c505da0a6c63740c597723e5c668405f803202f404881af00b603ec75282b900bd02fe02d80fb0192006489582250bfa02147eb84230122005c98990a101da02f401180bf0baa0314176829b18d903165d98f97199502fe0648019012217f40428fd7002e4c4c85080ed035e02f489582250846016c07d80bf038e0abc81940bf977a3e5c66a406382824c4c03140bd8032024402d82bf0c961784780808a8123016c00c81bd017a03242fe8111018a02fc011801922720a4407d809101a203942ea8e7d057639c4657806706b9039673b82d51959024600c85fd010a03ec04881750589024600c9139052206f404880fb0066034406f80e50baa32fc0798e9081cb3a5c14f81391d31037e74785d51d29031693585e70c9a44ac11b8235227210c42168085030e0b6481483290cda134c8c7833b027d02fe00c80c90bfa044404280bd00b603ec1e5832502ea0d02048d139052244ac11b8431085a021404885c905de118c19d918f0a16450433882d9024d02468959139085a484c0488237086217f404280bf04860b647e882830882463c28940bd837a0064064803504ba44e48959193085a04240658019018a032203ec0bd09e900d68958237046a44e4218842d00fa02ec1488ecd052e0f3401a84f48193047c02dc05d00b5018e0cc918f2081017615f825d0032005c989800d0bfa44e485080ed225608942118055034e018c1688f970639005e7c1900300ba005a031c2bf05d630c202dc2bf075a016c00c91390bfa044403182bf037a00cc06485e7021e0a4432e839b004603f406882d100ce055a068d12b046e)) (q (ReplayFast.packedGroup 6 0x4b4c01e815f00f64e147ed4067800e35a403880f901b604d4637802d00ce2d7a037c007032e010401d801109560d22035c0410076001c0128105002235c46bb8d5f1ae6102c6bd4067814e021201dc03b008301040129370808309cc070800700ce17546cc8d69008236b2033cd671b2e01046d3403b9f1a01ac13980071ff607e40fd877307f60154234806700760d1c03782f50d061b3c35e406f8bc6194c828827d073e1af434886cd040501ae1398469004a4dc40038339042e00442f1801520c603e403585d51b06339c5af844306e101ae07c8d8116ba3c6c221802d06c1019e7fd865327020a1425986cd00bf13641c4403b8ca6027401cc2df091d0056831841d0412149c1824007820e0e3401293710076041400880f9002a00e46bb80070bee060c6ab817501d636aa003c039002a001c6d680170bf60d2c1398d571faa4522003c03b007236a400880f9002a001c1be8dab18de09cc0048d57258e099c901938100420f3201cc0390baa368c2ea8011002a060c035403982021754033906d002e05e40d1803904ce355201cd1210076009407c803918da00c402f836b06061c5a02fc05f1aa9019e2ea803b01f2019c6d3837d18d9019e2ea806704ce01ae2ec81a300123552033c5d50076004400a85d9034600240108da7000e35546d292c724060bca01dc3af04e604140048f8d004a004c3b983fd00fa10747fd803b23ce0cf4259403b820a004c7fd803b00aa07ec2f280af0022019c2dc818b08ee4454186815f02fa15e2033c0550ee60fec1fe85c500ba057c0338237047215e2033c0150376087496c826500ed01762d385a3222901563b983fb07fa3cec04d403b83f64b1c008801504ce0084259925100f608e43aa4021846e008201cc06b00ce01bc5fc403385f2362a012c273006600942fa8147035e004407c80091aae360c5ff8293007607c46d0938318de01e45af4033804a17d40198011002a00e4139828705264e0c0fd84b31fa217d47eb91ad0bbe3f6416f829105de19c4231918e8073002c0048f6a804b0be401980f9007209cc0128dab1b52366402a8d8300e613945ff92010202008c1bb8c6f1faa02fc6b4808501610156139803301f24c4c2f2877305ba0eac7fd92d307ea2d7c5ff81e301aa01546374025807200942ea8273006603e46c093130bca1dcc16e83ab1ff64b4c1fa8b5d17fa078c06a8c6d00ab11841a94025a05e0404012803907ae01cc13980e101f20154056803100ba01240cb808508fa0c0c23f80b91b3d01767ea827280ab00e41eb807304e6004402e83c3077607ec89181b9048a01540ec826705c1017601c83d700e609cc024819700ba0252042d11b010901ce139815101490176043803904e60124080803301c2009407c806900ba0214181834900e6367c8fa847e810b004483f81fd01a501ce034808701f20c0c04285d516b90176139803301f2446c18185d51b4a365c0428b5c809344ac11b8eb2807300e40048f8c80730384019800b1a8a355c6d58d9904ba339c1658f6d03ca2d7c01c8d82804b009412d83af090609cc0128049006617e40a380f900e60174058cdab1b322ffc6d08b5f09ca01a40f3405d8906203c2fc8147006603e42ea8da517fa01a4024834d16b9012600a85f91fae004402c804900b901ce2fc8147002209cc0128073067100960128f8c80670be400b867300661a8c2fc80cd1e2e1e42019c01704e6004401980b10196355c0688d688197005c13980110196065c068d2c7225608dc16b40cba4ea352a058c017016100ce00b80330163178c7c64033806602c400b82731aae2ffc07180a48163005c1398f6b01c60254052c0150866455c2a880a50926053c8bb4033802e3e34139808720c6032c7e69381002200543258fd5079a445c16f81bb0066442497b914109b20d8c10680b109ea0e92065c27301c6418c0708069010e004407c80d1084610b414880d9052e0c1420e830308fe0236065808c81a3192c139810901c6418c0708069010e083c339801101f200541e883d50aa23d9425f85bd09264e4c181841b0a5a039433281bb044a4d340f082e720be36246cf80d123650396054868705ee1bd2071c011262605b49c7845d231e0f52070c105035903666d68c7506b22d9203cc1e300f1029e7b781fd014e0e02068c02d07224a345b140cd9aaa369c9468da4819700c40148b5680ab47240ea403d807a015410692cf07e503261f282f0818f39241168319032503161d8839903fd01ee03d826f018d030e6c683f716b10176139907f03fa3f5402e40bf8bfa0c2c89540a5886e1ce405240bd9e761a5a03ec07d1e0902ee29a855a8157058c1bf815a814f0c8c190841e813f4374382908c813704a40f94091999a32fc65c8041193101ae5e1806b18d1023e1e084cf02ee3792046c26918cd022e03a90ce810b00b4044407f8aa209ca03ec323064e06e203cc3f701a901de7ea84a908e901ce963912b00e641cc32d4073a16a07ec9c191ce804b00240124063a2920cfc1a2405f80be01dc20c81fd006e41fc94e805a80bf067c890841880bb027c8fb405ba3ee091c1588f8880af418c139404d86aa069a01ac0170069010603880ff01ed00d62ef8f8c806746ec0dd402f80da48b2015c07100da32da00cc4351729005e0bc80090345003603c843322ae) (ReplayFast.packedGroup 6 0x2040528c68816700d42f18bbc809f00c400f80cd0f5a02cc027407785f2009425f82731ede021c1128423079e10cc0378773004e0ebc03b8c6b010e31a41ed80b507ee31b205ac0b100a609cc15f80cb00e202ec9848c751fb231c203bc3af04e63dbc02982bf00ee00e404080c3014b02c401d80cb058207d46708169003e0102040c2731ede011a01cc0b100da014c13982bf0196111406d908f015e02ec1b08f1b07ee00e203bc0b105f20ebc0298273057e032c7b78033088a423c1b0811500b70be400f83f71a3d00961398f6f037208f41ea83d31f9610dc037803f03a210248a0802480a7014c139403d81620f741fa83d1084641bc72583f7172500e611f8b64802b412c8cc83d28003001c0008039007609cc000803f0052179400a8219007a012e17c827300e60174041815f0422165c2cc9114807b1dcc1fd83fd04e6017405e815e807309cc01f808a801709cc83f81fd006e01ac02d400184e60afc00081ac80130be425180090baa329472983e71cbd002617c8ca71caa0f9c7324001875e0b9c139849b1faa0024000806b011a00e4005803d04e63f5403b806b05ee020400f83b5014a012c10240a5816200ec00182e704e607340eb81b90f0e09ac1618255056a1e2c04b810f014e34ca04bc2f91a3a0f9468a40818162000c1398077076a0b9c04080a50f0e09ac12a809703ae2d6401d810f014e2efa052c1cd012f012c023408184e60b9c01ed36d007900e613980011faa002401c806b84e601ac01b81fd012d00e605882730002126c173808d001601b401c8fe0801709cc000807705ee126c173800b007b1e2415a8039858606e40e6808a80170be404687b30faa0202000c03b001209cc7ea849b075e0b9c00581b70372089416182b50f061e2440587d5014a000401c803d0026009c23e8fe0807b02c413985c70b92178c17480591d060cbc18d831109ca12fc3fd8078800309cc0dc82c305ce06dc0008003016a178c0eb805b007902d602b8302814b0be413981b71faa01fc01c8189006e016a03fc2f9078900e624580b080430be40588cbf005e3a3a005c1cd039e00e403f85bd04e60f441fa801b00ca07f40f1800909360ebc1818021021e3f640528717207e1ed405a85d500160e9c0908cba804302c417c827307a20fd40e6801b00ca07e40fe81e3019211fc0108c45198a03545d740c984e607f4052c03104d10086058827307aa12fc01082e708fe3f847e291b3058614b40dd8db305ea3f240e040398076073c0e68273093607f400d80c90376089403180a503f20914945842300ca008400480d11fb2193401c82fb07121a0c25f86bd011a14b418182f901621c5c06791b30f823b0c65b82551d01034601d82f904e606ec0fc82450762464c010821120d100f617c803c81930be413981cd003601940fc81fd0012126c1d782e705860b7c17a808d007b0ad47f0878b01920622004c00904e5006617c803d0031033e82780b0819b02c403683c91fc9032e17c804c812b025405840c5816206c417e40bf807e018a058c03b067101667ea8fd080130164004405d9ff607ec0fc803f0bca479c01080cf0b6900a601f85e500ba00a40c840afa00a20ac0fa4097a3ee025c83f4059883a3d9410480590a4e10dc204405380a60022055c3650b69029e0db81b91b9a0db204dc2710135029613985bd1f221542004c25d00121374052409185f20244652409b84e6177c25982610799025619b870103e9018603680608047008c0f68be88047008c00e8b4680cf097c13783cc808335c42468ce1092a365201dc01700133e3413992c71faa0024215924704e500868e4910280133e3405382731faa003c004803f00ce4b1c020803b0b8e1734055823704360f3401082f705f2026a03ecf9710560352010cf8d04e64b1c7ea80ab046e0f34053800f0076086c11c85cd0012019c010804100fa322c1cc809480fb06cc8dd82bd0d4216fc2dd838302fe01f2055c0a7001e09cc7c681b703960872047c189026a0bc2040cc6718d6069463940798cd20a441ea4067800e3e32010c0531f1a001c7c682730156023c020808100f23bac7ea929d026e002413283430042171c2e691bb00ce3e0435081cd0137134404d40ab85c609ca047c0a71f1a00dc020808e814f020400d4007800e3cba045c00701150296003812a813b001c055409b800e08ca04ac00703ed021e003812c8097001c0254085800e0eda03ec00726b901ee003829480f3001c9bd4073800e3c3a037c007020501ae0038fba80cf001c1504063800e03ba02ac0071ec1014600380dc8037001c00d4049800e0592020cf8d04e63f5402440218042087a01ec2ad070d00ee8a4827280430204010402987660312012d38d0ce2207c36840138366077c0e981dc8023314c66980d51775002e6278bb701aa333a004d2c70bf6018a003c2f90022001c004800a8023001c00481791a89001e0038025002200ec020801326e63592009c02526e201ac020803b000e009408280f900de2c0457e8d571ad236ac1398071240204047ec8fd51b52019c6c180130ee63fec5af83f503c607e400f8347007a31bc224918306d200a40288ec90a6214bc1998331009e04bc098848901ad00f63b983fb07fa00f403b838b08d6039c91b403d8ee60fec02a8ffb0bca040408280110432))) (q (q (ReplayFast.packedGroup 6 0x9c401a80050002192c37686910c6e4e4c8f79130801f09cc02982bf000606dc0dd82df0966032c00283af01b600d4000907f21220fac32f86650145002e05882f90002001c01a8273000606dc0dd82df096609c40f0800f00a60afc065800520fe44640469047075e0b0c03f844526da0d843c48085238a1dfc23987c50b32169c1e8804908460cbc847805b056e2e52003c2f9000a09cc00181b720fe014c00580070502006c0e580130032005400e8b33003e316200ec2f9000a13ec139800100b20ebc222936d0ffa037c05882f904aa187c3108a99159213e200ac2f9016201c40028273000641fc04684fb00a60afc06583af036e06ec16f84b306f23f5400a8001037a0074222836701b636bc12a8a99151e277405b84e1008a0aaa00ec00504e6000c83f808d00a60afc06583af02e602c4038813518e5004e0588007090e0be40588273000606dc00d81cb000a002c003828109f60ebc83f8053006631a41f7801d0042004c12a8a9880432e9c00f8d1a803b02c402982730016001c001907f000a0ebc0198c69057e023406580230325006e17c80b1000a002c139800320fe001c0468053057e032c1d7801b00a2019400e803307de031c1ad8021004702e410b4021837e008c5a181e717c9007617c800504e6000c83f808d00a60afc06583af0032023c183401981620014139800320fe023402982bf01960ebc1b08443088a31c2009c44b088631a2005c03b04e6178c3258f7b0bfe0be40028273000606dc0dd82df0966000483f86e30d221a249c991410cca1df2002c03f04e61dcc1fd805d1faa000400181bb05be17940ff80130cce001405f800b07a9004e01d80bf04e6000c0dd82df1faa0004828809b036e12cc1cf877307f6017400984d90cbe3c4c2ff86bd226a0a2a009c2730002000c7ea807303760b7c01f85e503fe01741ea8005010609cc3b983fb007e002e045843a800b0f5479d857d02bd000e1398fd50002000c1d79051000a019c1ba800b050a192c02f400b81620be400183af000241441398073000a030488a84df1faa019c1ba8065044a092c10a877b0faa014c15f80cb0bca00fc009809f0ce212fc256838c800b00ec1398003075e00940298029000a3dfc10c804a800b00ec0008003075e4144012934c8007014c13982bf0196014c1398fd5003a02b400580b105f20074018802100d2000c00c8035004a0894029800501662eb41838088803b000c0128001003a001c1ed4021800600940008021003a001c588401d807600741394021807600941398019000600d4112805300020014592801d806e07f488d8f3d03b10016058803104e600bc0f481f50eea1fdc16985e9004600dc0fe8094800702c400c85e3006a00940298273057e06f4021802d00060014065801d00ca01a403686230035007617c83d700a609cc15f870f0e2e1eec3da8009018e00f42218e57011239a2004c05304e60afc02a8008800b0be40298273057e013400380b1000a01a4139802d000611fc11280190bc60074044831b016200b403487170f6a1c3c3dd85e3006a00bc7cb88371d4e108c9188e8c803b02c417c8003044a00b400280690e2e1ed438787bb04e611fc00c8035004206a421e801d005e20dc74e920d1d01007617c83be800b02c417c8225005a000c00c8035004a014c24b8005188600bc01340058162000c01680190bc600d40128225000e0ba4036802f01123152001c2f9005a010c00c85e3006a00941128053000600140c4801d003e0c1c17880c5026a2f0402a8be4803300940298057060602c401c8019005600c40368025044a014c13982bf0002032c066802f08fe092c0ed81e300fa300481e8c04807300640158057004a08940298273057e000418c80cb17ea03341f1807c8033015c13982bf16aa015c029802b004a0c0c0588273057e015c0298019006201b4879847f0f6a1f0441b8b591dd22d92015c00700760be405882730002009402982bf009a015c1128fd5043200ac1d880ab0072006c0f08065049608543bd82e90ea20f6a01cc00f013900ae01d8e0526ed009e0038bce804b08941398fd50002021c8a9802503663fec01583f507a2455c86080a100de0264013807b03b5009e05882f900a609cc15f80cb004e0fd41e984bf07a2108c1d780350bc6030c038803918d631cc09a8c70807302c417c80af0072366a015c0b104e600940d98ffb075e089402781f5005600d410b402b816209cc01281b31ff60ebc112804f03ea01b401580871faa014c035808d057e032c8a9800103b6092c4d28271042a1dd438c8eb507ca0f7c6d784df22e501061608c72805702c4139802503663fec1d78fd50476021c112805300d601fc0fa82f9016200ec1398ffb011a014c15f80cb075e338c5ad8d9b003e00d481e80a726160102012c2731faa454c1128f6f004a12fc269807707a20fd403a801b0f8a00ac0588073075e0f441fa81f5009f021c1ff402b8162014c13982bf019601cc1d781b903c63dbc043802b1b9a33a46388b6100da013a015c0b105f2014c13982bf0036032c0dc81cb03a2009c03983af208e078c7b78087010a02040158cc31a46013c5d64081816209cc0dc81e31ede021c02982bf010201c4052408585f240f431b86ed072a0212052c0cb19d24df40278c70810309cc0438053057e) (ReplayFast.packedGroup 3 0x1c02a81b7001a014c1814007801600cc13982bf000e00d481e800b1b2a095c05880530002001c88c8273000641fc0058005075e06dc0dd8c69057e0b0c0658047208e004c046833500c24cec00f878b012d002e01d8273000600040038035207a446400283af20fe0afc005800f012200541fb8b28802b02c40078071006a09cc81e82bf000606dc00090470026016402981bb05be12cc065800520fe44640468271075e010425f83d500f2108c20a853a801f02c401a8273207a0afc00181b70002411c00980530196001483f9119011a0ebc22280db06c2003c00f837d1a69004e17c8273000606dc0dd82df0966)) (q (ReplayFast.packedGroup 2 0x2c41398003000e01540db800d00021204004400185f2002c00280010c9602a2005c007000a09cc001907f0376450433283d507a610b42044009816209cc001800700aa06dc006907f00a60afc065800503c602341d781bb0586002c004847f260e003c2ea801107ee2eea007c03b0125002e139800320fe) (ReplayFast.packedGroup 0 0xb8f8d04e6000c0db80070002043c0e880628003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28525 : (runProg 6 (evenMask 217) (s28525,get4 s28525 0) p28525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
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
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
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
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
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
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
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
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 10] [15] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6275 := (m.poolC false [10, 53] [63] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h11 h50 h66 h75 h77 h98 h116 h118 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u58 := (R u122 Z2946 122)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,Z5139,Z1029,Z1029⟩,⟨Z1851,(R (R Z6928 u11 11) u75 75),Z1851,Z1851⟩,⟨(R u50 Z2746 50),(R Z7607 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z4102,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1200,Z5495,Z1200,Z1200⟩,⟨(R u48 Z2035 48),(R Z7089 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3031,Z7799,Z3031,Z3031⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4374,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R Z1412 u75 75),(R (R (R Z6275 u11 11) u75 75) u118 118),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2242,Z7227,Z2242,Z2242⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z4678,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R u32 Z1576 32),Z6811,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2401,(R (R (R Z7364 u11 11) u75 75) u116 116),Z2401,Z2401⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3869,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1093,Z5322,Z1093,Z1093⟩,⟨(R Z1923 u97 97),Z6974,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7642,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z293,Z4174,Z293,Z293⟩,⟨(R u96 Z1241 96),Z5599,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),Z7120,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3103 u116 116),(R Z7839 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z501,Z4438,Z501,Z501⟩,⟨(R u96 Z1450 96),(R Z6725 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),(R Z7273 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3337⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4752,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1608 96),Z6855,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),(R (R (R (R Z7383 u11 11) u75 75) u116 116) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3615⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3886,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R Z1143 u118 118),Z5396,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1988,(R Z7017 u118 118),Z1988,Z1988⟩,⟨Z2865,Z7698,Z2865,Z2865⟩⟩,⟨⟨Z342,Z4242,Z342,Z342⟩,⟨Z1306,Z5642,Z1306,Z1306⟩,⟨Z2140,(R Z7153 u118 118),Z2140,Z2140⟩,Z3156⟩,⟨⟨(R Z613 u75 75),Z4502,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u77 Z1502 77),Z6753,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2332,(R (R Z7313 u11 11) u75 75),Z2332,Z2332⟩,Z3413⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4830,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1651 96),Z6884,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2478 112),Z7503,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3670⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4038,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1181,Z5443,Z1181,Z1181⟩,⟨Z2016,(R (R Z7055 u11 11) u75 75),Z2016,Z2016⟩,⟨(R u122 Z2984 122),(R Z7722 u116 116),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z382,Z4306,Z382,Z382⟩,⟨(R u122 Z1352 122),Z5831,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2191,(R (R Z7180 u11 11) u75 75),Z2191,Z2191⟩,Z3249⟩,⟨⟨(R u77 Z668 77),Z4582,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u32 Z1534 32),(R (R Z6775 u11 11) u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),(R (R Z7334 u11 11) u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3463⟩,⟨⟨Z988,Z5080,Z988,Z988⟩,⟨(R (R Z1791 u33 33) u51 51),Z6905,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2615 113),Z7545,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1039 u116 116),Z5157,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1869 u116 116),Z6950,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2750,Z7614,Z2750,Z2750⟩⟩,⟨⟨Z261,Z4118,Z261,Z261⟩,⟨(R u32 Z1210 32),Z5512,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),Z7098,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3047,(R Z7808 u118 118),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z452 65),Z4390,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1419 32),(R Z6381 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z7240,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3317⟩,⟨⟨(R u77 Z764 77),Z4694,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u32 Z1580 32),Z6816,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),(R (R Z7369 u11 11) u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1100,Z5351,Z1100,Z1100⟩,⟨Z1934,Z6983,Z1934,Z1934⟩,⟨Z2822,Z7663,Z2822,Z2822⟩⟩,⟨⟨(R Z298 u66 66),Z4194,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1247 96),Z5617,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2084,Z7124,Z2084,Z2084⟩,Z3115⟩,⟨⟨(R Z509 u66 66),Z4454,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1457 96),(R (R Z6732 u11 11) u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),(R Z7282 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4760,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1629 32),(R Z6863 u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2437 112),(R (R (R Z7388 u11 11) u75 75) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3619⟩⟩,⟨⟨⟨Z159,Z3986,Z159,Z159⟩,⟨(R Z1147 u118 118),Z5420,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1993,(R Z7023 u116 116),Z1993,Z1993⟩,⟨(R (R Z2892 u116 116) u118 118),Z7705,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z348,Z4258,Z348,Z348⟩,⟨Z1313,Z5684,Z1313,Z1313⟩,⟨(R u98 Z2164 98),(R Z7159 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3182⟩,⟨⟨(R u77 Z647 77),Z4518,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u77 Z1511 77),(R Z6759 u118 118),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u77 Z2336 77),(R (R Z7318 u11 11) u75 75),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3434⟩,⟨⟨Z967,Z4851,Z967,Z967⟩,⟨(R u96 Z1655 96),Z6889,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2512 113),Z7510,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4054,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1187,Z5456,Z1187,Z1187⟩,⟨Z2020,(R (R Z7060 u11 11) u75 75),Z2020,Z2020⟩,⟨(R u122 (R Z2993 u114 114) 122),Z7728,(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z389,Z4322,Z389,Z389⟩,⟨Z1362,Z6045,Z1362,Z1362⟩,⟨Z2217,(R (R Z7184 u11 11) u75 75),Z2217,Z2217⟩,Z3253⟩,⟨⟨(R Z692 u13 13),Z4602,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1548 96),Z6794,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z7338 u11 11) u75 75) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3500⟩,⟨⟨Z992,Z5094,Z992,Z992⟩,⟨Z1800,(R Z6911 u116 116),Z1800,Z1800⟩,⟨(R u50 Z2640 50),(R Z7555 u116 116),(R u50 Z2640 50),(R u50 Z2640 50)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,Z5164,Z1044,Z1044⟩,⟨(R (R Z1894 u33 33) u53 53),Z6955,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2754,(R Z7623 u118 118),Z2754,Z2754⟩⟩,⟨⟨Z268,Z4134,Z268,Z268⟩,⟨(R u32 Z1218 32),Z5531,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z7103,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3051,(R Z7821 u116 116),Z3051,Z3051⟩⟩,⟨⟨Z473,Z4406,Z473,Z473⟩,⟨(R u32 Z1426 32),Z6713,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R Z7259 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3323⟩,⟨⟨(R Z775 u75 75),Z4710,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1600 96),Z6825,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),(R (R Z7373 u11 11) u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,Z5376,Z1114,Z1114⟩,⟨(R u98 Z1955 98),(R Z6987 u118 118),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2834,(R Z7674 u116 116),Z2834,Z2834⟩⟩,⟨⟨Z309,Z4210,Z309,Z309⟩,⟨Z1260,Z5624,Z1260,Z1260⟩,⟨(R (R Z2109 u33 33) u57 57),Z7141,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3134⟩,⟨⟨Z580,Z4470,Z580,Z580⟩,⟨Z1471,Z6739,Z1471,Z1471⟩,⟨Z2306,Z7288,Z2306,Z2306⟩,Z3385⟩,⟨⟨(R u50 Z898 50),Z4767,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1643 96),(R Z6870 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2459 48),(R (R Z7394 u11 11) u75 75),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3647⟩⟩,⟨⟨⟨Z165,Z4002,Z165,Z165⟩,⟨Z1160,Z5430,Z1160,Z1160⟩,⟨Z2004,(R Z7029 u118 118),Z2004,Z2004⟩,⟨(R u122 (R u113 Z2928 113) 122),Z7710,(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨Z352,Z4274,Z352,Z352⟩,⟨(R Z1330 u58 58),Z5718,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u122 Z2172 122),(R Z7165 u118 118),(R u122 Z2172 122),(R u122 Z2172 122)⟩,(R Z3208 u118 118)⟩,⟨⟨(R u77 Z652 77),Z4542,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u32 Z1520 32),(R (R Z6766 u11 11) u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u77 Z2340 77),(R (R Z7324 u11 11) u75 75),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3451⟩,⟨⟨Z972,Z4878,Z972,Z972⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6895 u116 116),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2519 113),Z7520,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4070,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1192,Z5473,Z1192,Z1192⟩,⟨Z2024,(R (R Z7064 u11 11) u75 75),Z2024,Z2024⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z7777 u118 118),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z401,Z4338,Z401,Z401⟩,⟨(R Z1383 u11 11),(R (R Z6169 u11 11) u75 75),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2229,Z7204,Z2229,Z2229⟩,Z3258⟩,⟨⟨Z697,Z4626,Z697,Z697⟩,⟨(R u96 Z1558 96),Z6799,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),(R (R Z7345 u11 11) u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3506⟩,⟨⟨Z1001,Z5100,Z1001,Z1001⟩,⟨(R Z1815 u97 97),Z6916,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2648,Z7562,Z2648,Z2648⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1068 u17 17) u53 53),Z5186,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1911,(R Z6966 u118 118),Z1911,Z1911⟩,⟨Z2796,Z7636,Z2796,Z2796⟩⟩,⟨⟨Z283,Z4154,Z283,Z283⟩,⟨(R u96 Z1232 96),Z5560,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),(R Z7112 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3078 u58 58),(R Z7826 u118 118),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z481,Z4422,Z481,Z481⟩,⟨(R u96 Z1440 96),Z6718,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),(R Z7267 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3328⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4726,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1604 96),(R Z6834 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z7378 u11 11) u75 75) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,Z5389,Z1127,Z1127⟩,⟨(R u98 Z1968 98),Z7009,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2838,(R Z7680 u118 118),Z2838,Z2838⟩⟩,⟨⟨Z326,Z4226,Z326,Z326⟩,⟨(R (R Z1280 u17 17) u57 57),Z5631,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R Z2133 u97 97),(R Z7146 u116 116),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3152⟩,⟨⟨Z605,Z4486,Z605,Z605⟩,⟨(R Z1489 u13 13),Z6744,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R Z2319 u13 13),(R (R Z7308 u11 11) u75 75),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3394⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4805,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1647 96),(R Z6876 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R Z7496 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3663⟩⟩,⟨⟨⟨Z187,Z4018,Z187,Z187⟩,⟨Z1173,Z5436,Z1173,Z1173⟩,⟨Z2010,Z7046,Z2010,Z2010⟩,⟨(R u113 Z2937 113),Z7716,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z377,Z4290,Z377,Z377⟩,⟨(R u122 Z1348 122),Z5797,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u122 (R u98 Z2179 98) 122),(R (R Z7174 u11 11) u75 75),(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,Z3234⟩,⟨⟨(R u77 Z660 77),Z4566,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1530 32),(R (R Z6771 u11 11) u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),(R (R Z7328 u11 11) u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3456⟩,⟨⟨Z983,Z4945,Z983,Z983⟩,⟨Z1770,Z6900,Z1770,Z1770⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7539,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4086,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1196,Z5483,Z1196,Z1196⟩,⟨Z2028,Z7083,Z2028,Z2028⟩,⟨Z3009,(R Z7786 u116 116),Z3009,Z3009⟩⟩,⟨⟨Z406,Z4358,Z406,Z406⟩,⟨(R Z1407 u75 75),(R (R (R Z6270 u11 11) u75 75) u116 116),(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R Z2238 u75 75),Z7213,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u77 Z705 77),Z4642,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1572,Z6805,Z1572,Z1572⟩,⟨(R u112 Z2387 112),(R (R Z7349 u11 11) u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3522⟩,⟨⟨Z1016,Z5118,Z1016,Z1016⟩,⟨Z1843,(R (R Z6924 u11 11) u75 75),Z1843,Z1843⟩,⟨(R u113 Z2724 113),(R Z7582 u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1036,Z5140,Z1036,Z1036⟩,⟨Z1853,(R (R Z6930 u11 11) u75 75),Z1853,Z1853⟩,⟨(R u50 Z2747 50),Z7608,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z4106,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1201,Z5498,Z1201,Z1201⟩,⟨(R u48 Z2038 48),(R Z7090 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3032,(R (R Z7803 u116 116) u118 118),Z3032,Z3032⟩⟩,⟨⟨(R u65 Z441 65),Z4378,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R (R (R Z6276 u11 11) u75 75) u118 118),Z1413,Z1413⟩,⟨(R u48 Z2243 48),(R Z7232 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4682,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R u32 Z1577 32),(R Z6812 u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7365 u11 11) u75 75) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3870,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1094,Z5326,Z1094,Z1094⟩,⟨Z1924,(R Z6977 u118 118),Z1924,Z1924⟩,⟨Z2815,(R Z7654 u116 116),Z2815,Z2815⟩⟩,⟨⟨(R Z294 u66 66),Z4182,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1242 96),Z5600,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),Z7121,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3105,(R Z7842 u116 116),Z3105,Z3105⟩⟩,⟨⟨Z504,Z4442,Z504,Z504⟩,⟨(R u96 Z1451 96),(R Z6726 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),Z7274,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4755,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1624,(R Z6857 u116 116),Z1624,Z1624⟩,⟨(R u112 Z2434 112),(R (R (R Z7384 u11 11) u75 75) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3616⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,⟨(R Z1144 u118 118),Z5398,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1989,Z7018,Z1989,Z1989⟩,⟨Z2866,(R Z7699 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z344,Z4246,Z344,Z344⟩,⟨Z1307,Z5646,Z1307,Z1307⟩,⟨(R Z2158 u34 34),Z7154,(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3157⟩,⟨⟨(R Z614 u75 75),Z4506,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u77 Z1506 77),Z6756,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2333,(R (R (R Z7314 u11 11) u75 75) u116 116),Z2333,Z2333⟩,Z3417⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4833,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1652 96),(R (R Z6885 u11 11) u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),(R Z7506 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3675⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4042,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1184,Z5446,Z1184,Z1184⟩,⟨Z2017,(R (R Z7056 u11 11) u75 75),Z2017,Z2017⟩,⟨(R u122 Z2985 122),(R Z7723 u118 118),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z383,Z4310,Z383,Z383⟩,⟨(R u122 Z1353 122),Z5846,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2200,(R (R Z7181 u11 11) u75 75),Z2200,Z2200⟩,Z3250⟩,⟨⟨(R u77 Z669 77),Z4586,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u32 Z1535 32),(R (R Z6777 u11 11) u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R (R Z7335 u11 11) u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3464⟩,⟨⟨Z989,Z5083,Z989,Z989⟩,⟨Z1797,Z6906,Z1797,Z1797⟩,⟨(R u113 Z2616 113),Z7548,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3852,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1040 u116 116),Z5158,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1871,Z6951,Z1871,Z1871⟩,⟨(R u50 Z2751 50),(R (R Z7618 u116 116) u118 118),(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z262,Z4122,Z262,Z262⟩,⟨(R u32 Z1212 32),Z5516,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),Z7099,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3048,(R Z7810 u118 118),Z3048,Z3048⟩⟩,⟨⟨Z459,Z4394,Z459,Z459⟩,⟨(R u32 Z1420 32),Z6433,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),(R Z7242 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3319⟩,⟨⟨(R u77 Z765 77),Z4698,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1581 32),Z6818,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2406 48),(R (R Z7370 u11 11) u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,Z5364,Z1101,Z1101⟩,⟨(R Z1950 u34 34),Z6984,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2823,(R Z7667 u116 116),Z2823,Z2823⟩⟩,⟨⟨(R Z299 u66 66),Z4198,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1250,Z5618,Z1250,Z1250⟩,⟨(R (R Z2104 u33 33) u57 57),Z7127,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3121⟩,⟨⟨(R Z510 u66 66),Z4458,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1458 96),Z6734,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2292,(R Z7283 u118 118),Z2292,Z2292⟩,Z3375⟩,⟨⟨Z883,Z4761,Z883,Z883⟩,⟨(R u32 Z1631 32),(R Z6864 u118 118),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2456 48),(R (R (R Z7390 u11 11) u75 75) u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3620⟩⟩,⟨⟨⟨Z160,Z3990,Z160,Z160⟩,⟨Z1148,Z5422,Z1148,Z1148⟩,⟨Z1996,(R Z7025 u116 116),Z1996,Z1996⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z7706 u116 116),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z349,Z4262,Z349,Z349⟩,⟨Z1315,Z5686,Z1315,Z1315⟩,⟨Z2169,(R Z7161 u116 116),Z2169,Z2169⟩,(R Z3184 u58 58)⟩,⟨⟨(R u77 Z648 77),Z4522,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u77 Z1512 77),Z6760,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u77 Z2337 77),(R (R Z7320 u11 11) u75 75),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3436⟩,⟨⟨Z968,Z4854,Z968,Z968⟩,⟨(R u96 Z1656 96),Z6890,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2514 113),Z7511,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4058,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1188,Z5457,Z1188,Z1188⟩,⟨Z2021,(R (R Z7061 u11 11) u75 75),Z2021,Z2021⟩,⟨(R u122 (R Z2994 u114 114) 122),(R Z7770 u116 116),(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨Z391,Z4326,Z391,Z391⟩,⟨Z1371,(R Z6081 u118 118),Z1371,Z1371⟩,⟨Z2223,(R (R Z7186 u11 11) u75 75),Z2223,Z2223⟩,Z3254⟩,⟨⟨(R Z693 u13 13),Z4606,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1549 96),Z6795,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),(R (R Z7339 u11 11) u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3501⟩,⟨⟨Z993,Z5095,Z993,Z993⟩,⟨(R Z1812 u97 97),(R Z6912 u118 118),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2645,(R Z7557 u118 118),Z2645,Z2645⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5167,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6958,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R Z2758 u53 53),(R Z7625 u118 118),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z270,Z4138,Z270,Z270⟩,⟨(R u32 Z1219 32),Z5537,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),Z7107,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,(R Z7822 u116 116),Z3052,Z3052⟩⟩,⟨⟨Z475,Z4410,Z475,Z475⟩,⟨(R u32 Z1430 32),Z6714,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),(R Z7260 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3325⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4714,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1601 96),Z6831,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),(R (R Z7375 u11 11) u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1121,Z5382,Z1121,Z1121⟩,⟨(R u98 Z1957 98),Z6991,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2835,(R Z7676 u116 116),Z2835,Z2835⟩⟩,⟨⟨Z310,Z4214,Z310,Z310⟩,⟨Z1266,Z5625,Z1266,Z1266⟩,⟨Z2110,Z7143,Z2110,Z2110⟩,Z3135⟩,⟨⟨(R Z588 u11 11),Z4474,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1477,Z6741,Z1477,Z1477⟩,⟨Z2307,Z7289,Z2307,Z2307⟩,Z3388⟩,⟨⟨Z920,Z4790,Z920,Z920⟩,⟨(R u96 Z1644 96),(R Z6872 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2460 48),(R (R Z7397 u11 11) u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3649⟩⟩,⟨⟨⟨Z176,Z4006,Z176,Z176⟩,⟨Z1161,Z5432,Z1161,Z1161⟩,⟨Z2006,(R Z7030 u118 118),Z2006,Z2006⟩,⟨(R u113 Z2930 113),(R Z7712 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z353,Z4278,Z353,Z353⟩,⟨(R Z1333 u58 58),Z5724,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u122 (R u98 Z2176 98) 122),(R Z7166 u118 118),(R u122 (R u98 Z2176 98) 122),(R u122 (R u98 Z2176 98) 122)⟩,Z3211⟩,⟨⟨(R u77 Z653 77),Z4550,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u32 Z1521 32),(R (R Z6767 u11 11) u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u77 Z2341 77),(R (R Z7325 u11 11) u75 75),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3452⟩,⟨⟨Z979,Z4897,Z979,Z979⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z6896 u118 118),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R Z7534 u118 118),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4074,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,Z5480,Z1193,Z1193⟩,⟨Z2025,(R (R Z7066 u11 11) u75 75),Z2025,Z2025⟩,⟨Z2999,(R (R Z7782 u116 116) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z403,Z4342,Z403,Z403⟩,⟨(R Z1385 u11 11),(R (R Z6171 u11 11) u75 75),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2232,Z7208,Z2232,Z2232⟩,Z3260⟩,⟨⟨(R u77 Z702 77),Z4630,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1559 96),(R Z6800 u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2378 112),(R (R Z7346 u11 11) u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3515⟩,⟨⟨Z1005,Z5101,Z1005,Z1005⟩,⟨(R Z1817 u97 97),(R (R Z6920 u11 11) u75 75),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2718 113),Z7563,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3864,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1072,Z5316,Z1072,Z1072⟩,⟨(R Z1919 u97 97),Z6967,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2797,(R Z7637 u116 116),Z2797,Z2797⟩⟩,⟨⟨Z287,Z4158,Z287,Z287⟩,⟨(R u96 Z1235 96),Z5571,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),(R Z7113 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 Z3081 122),Z7828,(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨Z484,Z4426,Z484,Z484⟩,⟨(R u96 Z1444 96),Z6720,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),Z7268,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3331⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4734,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1605 96),Z6835,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),(R (R Z7379 u11 11) u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,Z5390,Z1133,Z1133⟩,⟨(R Z1974 u118 118),(R Z7010 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2839,(R Z7681 u118 118),Z2839,Z2839⟩⟩,⟨⟨Z334,Z4230,Z334,Z334⟩,⟨Z1302,Z5633,Z1302,Z1302⟩,⟨(R Z2134 u97 97),(R Z7147 u118 118),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3153⟩,⟨⟨Z606,Z4490,Z606,Z606⟩,⟨(R Z1490 u13 13),(R (R Z6748 u11 11) u75 75),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2327,(R (R Z7309 u11 11) u75 75),Z2327,Z2327⟩,Z3395⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4808,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1648 96),(R Z6877 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),Z7497,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3665⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4026,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1177,Z5437,Z1177,Z1177⟩,⟨Z2013,(R Z7047 u116 116),Z2013,Z2013⟩,⟨(R u113 Z2939 113),(R (R Z7718 u116 116) u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z378,Z4294,Z378,Z378⟩,⟨(R u122 Z1349 122),Z5801,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u98 Z2180 98),(R (R Z7175 u11 11) u75 75),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3235⟩,⟨⟨(R u77 Z665 77),Z4570,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u32 Z1531 32),(R (R Z6772 u11 11) u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R (R Z7330 u11 11) u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3458⟩,⟨⟨Z984,Z4962,Z984,Z984⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6901 u11 11) u75 75),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2612 113),(R Z7540 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4090,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1197,Z5487,Z1197,Z1197⟩,⟨Z2029,Z7086,Z2029,Z2029⟩,⟨Z3018,(R Z7787 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),Z4362,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,(R (R (R Z6272 u11 11) u75 75) u116 116),Z1408,Z1408⟩,⟨(R Z2239 u75 75),(R Z7221 u116 116),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u77 Z706 77),Z4646,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1573 32),Z6807,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2388 112),(R (R Z7351 u11 11) u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3524⟩,⟨⟨Z1017,Z5119,Z1017,Z1017⟩,⟨(R u98 Z1845 98),(R (R Z6925 u11 11) u75 75),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2725 113),(R Z7583 u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1037 u116 116),Z5143,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u98 Z1857 98),(R (R Z6931 u11 11) u75 75),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2748,(R Z7612 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z239 65),Z4110,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1206 32),Z5502,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),Z7091,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3035,(R Z7804 u116 116),Z3035,Z3035⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4382,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨(R u32 Z1414 32),(R (R Z6285 u11 11) u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),(R Z7233 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4686,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u32 Z1578 32),(R Z6813 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),(R (R Z7366 u11 11) u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3872,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5335,Z1095,Z1095⟩,⟨Z1928,Z6978,Z1928,Z1928⟩,⟨Z2816,(R Z7655 u118 118),Z2816,Z2816⟩⟩,⟨⟨(R Z295 u66 66),Z4186,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1244 96),Z5603,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2079,(R Z7122 u116 116),Z2079,Z2079⟩,⟨Z3108,(R Z7844 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z506 u66 66),Z4446,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1452 96),Z6727,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),(R Z7279 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4757,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1627 32),(R Z6858 u118 118),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z7386 u11 11) u75 75) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3617⟩⟩,⟨⟨⟨Z152,Z3978,Z152,Z152⟩,⟨(R Z1145 u118 118),Z5411,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1990,Z7021,Z1990,Z1990⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z7700 u118 118),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z346,Z4250,Z346,Z346⟩,⟨Z1309,Z5662,Z1309,Z1309⟩,⟨(R Z2159 u58 58),Z7157,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R Z3179 u58 58)⟩,⟨⟨(R Z616 u75 75),Z4510,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1507,Z6757,Z1507,Z1507⟩,⟨(R u77 Z2334 77),(R (R (R Z7315 u11 11) u75 75) u118 118),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3432⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4837,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z6887,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2487 112),(R Z7507 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3677⟩⟩,⟨⟨⟨Z194,Z4046,Z194,Z194⟩,⟨Z1185,Z5450,Z1185,Z1185⟩,⟨Z2018,(R (R Z7057 u11 11) u75 75),Z2018,Z2018⟩,⟨(R u122 Z2988 122),(R Z7725 u118 118),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z385,Z4314,Z385,Z385⟩,⟨Z1354,Z5955,Z1354,Z1354⟩,⟨Z2203,(R (R (R Z7182 u11 11) u75 75) u116 116),Z2203,Z2203⟩,Z3251⟩,⟨⟨(R u77 Z670 77),Z4590,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u96 Z1546 96),(R (R Z6778 u11 11) u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R (R Z7336 u11 11) u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3465⟩,⟨⟨Z990,Z5091,Z990,Z990⟩,⟨Z1798,Z6909,Z1798,Z1798⟩,⟨(R u113 Z2617 113),(R (R Z7552 u116 116) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3854,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1041 u116 116),Z5159,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1873,(R Z6953 u116 116),Z1873,Z1873⟩,⟨(R u50 Z2752 50),(R Z7619 u116 116),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z263,Z4126,Z263,Z263⟩,⟨(R u32 Z1215 32),Z5520,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),(R Z7101 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3049,Z7813,Z3049,Z3049⟩⟩,⟨⟨Z471,Z4398,Z471,Z471⟩,⟨(R u32 Z1424 32),Z6527,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),(R Z7243 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3320⟩,⟨⟨(R u77 Z766 77),Z4702,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u32 Z1582 32),(R Z6823 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z7371 u11 11) u75 75) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,Z5365,Z1102,Z1102⟩,⟨(R u98 Z1951 98),Z6985,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2830,(R Z7668 u118 118),Z2830,Z2830⟩⟩,⟨⟨Z300,Z4202,Z300,Z300⟩,⟨Z1254,Z5619,Z1254,Z1254⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z7139 u116 116),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z565,Z4462,Z565,Z565⟩,⟨Z1463,Z6735,Z1463,Z1463⟩,⟨Z2295,(R Z7285 u118 118),Z2295,Z2295⟩,Z3378⟩,⟨⟨Z894,Z4762,Z894,Z894⟩,⟨(R u32 Z1632 32),Z6865,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2457 48),(R (R (R Z7391 u11 11) u75 75) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3644⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,⟨Z1149,Z5423,Z1149,Z1149⟩,⟨Z2001,(R Z7026 u116 116),Z2001,Z2001⟩,⟨(R u122 (R u113 Z2924 113) 122),(R Z7707 u118 118),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z350,Z4266,Z350,Z350⟩,⟨Z1328,Z5701,Z1328,Z1328⟩,⟨(R u122 (R u98 Z2170 98) 122),(R Z7162 u116 116),(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,(R u122 Z3190 122)⟩,⟨⟨(R u77 Z650 77),Z4530,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1514,Z6762,Z1514,Z1514⟩,⟨Z2338,(R (R Z7321 u11 11) u75 75),Z2338,Z2338⟩,Z3437⟩,⟨⟨Z970,Z4871,Z970,Z970⟩,⟨(R u96 Z1658 96),Z6892,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2515 113),Z7513,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4062,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1189,Z5458,Z1189,Z1189⟩,⟨Z2022,(R (R (R Z7062 u11 11) u75 75) u116 116),Z2022,Z2022⟩,⟨(R u122 (R Z2996 u114 114) 122),(R Z7771 u118 118),(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨Z392,Z4330,Z392,Z392⟩,⟨Z1375,Z6115,Z1375,Z1375⟩,⟨Z2226,(R (R Z7187 u11 11) u75 75),Z2226,Z2226⟩,Z3255⟩,⟨⟨(R Z694 u13 13),Z4614,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1556 96),Z6797,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),(R (R Z7341 u11 11) u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3503⟩,⟨⟨Z997,Z5096,Z997,Z997⟩,⟨(R Z1813 u97 97),Z6913,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2646,(R Z7559 u118 118),Z2646,Z2646⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1065 u17 17) u53 53),Z5171,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6960,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2787,Z7628,Z2787,Z2787⟩⟩,⟨⟨Z272,Z4142,Z272,Z272⟩,⟨(R u32 Z1221 32),Z5552,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),Z7109,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3075 u58 58),(R Z7823 u118 118),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z478,Z4414,Z478,Z478⟩,⟨(R u32 Z1431 32),(R (R Z6715 u11 11) u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),Z7265,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3326⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4718,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1602 96),Z6832,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),(R (R Z7376 u11 11) u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,Z5383,Z1122,Z1122⟩,⟨Z1959,(R Z7003 u116 116),Z1959,Z1959⟩,⟨Z2836,(R Z7677 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z320,Z4218,Z320,Z320⟩,⟨(R (R Z1278 u17 17) u57 57),Z5626,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R Z2130 u97 97),Z7144,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3141⟩,⟨⟨(R Z590 u11 11),Z4478,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1484,(R Z6742 u116 116),Z1484,Z1484⟩,⟨Z2312,Z7292,Z2312,Z2312⟩,Z3392⟩,⟨⟨(R Z931 u114 114),Z4794,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u96 Z1645 96),(R Z6873 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2463 48),Z7489,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3651⟩⟩,⟨⟨⟨Z184,Z4010,Z184,Z184⟩,⟨Z1164,Z5434,Z1164,Z1164⟩,⟨Z2007,Z7032,Z2007,Z2007⟩,⟨(R u113 Z2933 113),(R Z7713 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z354,Z4282,Z354,Z354⟩,⟨(R u122 Z1342 122),Z5725,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u98 Z2177 98),Z7168,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3222⟩,⟨⟨(R u77 Z654 77),Z4554,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1522 32),(R (R Z6768 u11 11) u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2342,(R (R (R Z7326 u11 11) u75 75) u116 116),Z2342,Z2342⟩,Z3454⟩,⟨⟨Z980,Z4923,Z980,Z980⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6897,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2523 49) 50),Z7535,(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3704⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4078,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1194,Z5481,Z1194,Z1194⟩,⟨Z2026,(R (R Z7067 u11 11) u75 75),Z2026,Z2026⟩,⟨Z3005,(R Z7783 u116 116),Z3005,Z3005⟩⟩,⟨⟨Z404,Z4346,Z404,Z404⟩,⟨Z1395,(R (R Z6245 u11 11) u75 75),Z1395,Z1395⟩,⟨Z2236,(R Z7209 u116 116),Z2236,Z2236⟩,Z3261⟩,⟨⟨(R u77 Z703 77),Z4634,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1560 96),Z6802,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7347 u11 11) u75 75) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3519⟩,⟨⟨Z1014,Z5106,Z1014,Z1014⟩,⟨Z1818,(R (R Z6921 u11 11) u75 75),Z1818,Z1818⟩,⟨(R u113 Z2719 113),Z7566,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1089,Z5318,Z1089,Z1089⟩,⟨(R Z1920 u97 97),Z6971,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2807,(R Z7638 u118 118),Z2807,Z2807⟩⟩,⟨⟨Z288,Z4162,Z288,Z288⟩,⟨(R u96 Z1236 96),Z5582,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),Z7114,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z3082 122),Z7829,(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z497,Z4430,Z497,Z497⟩,⟨(R u96 Z1445 96),Z6723,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),Z7270,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3333⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4737,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1606 96),Z6838,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),(R (R Z7381 u11 11) u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1138,Z5391,Z1138,Z1138⟩,⟨Z1977,(R Z7011 u118 118),Z1977,Z1977⟩,⟨Z2841,Z7683,Z2841,Z2841⟩⟩,⟨⟨Z335,Z4234,Z335,Z335⟩,⟨Z1304,Z5637,Z1304,Z1304⟩,⟨(R Z2135 u97 97),Z7148,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3154⟩,⟨⟨Z611,Z4494,Z611,Z611⟩,⟨(R u77 Z1500 77),Z6750,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨Z2329,(R (R Z7311 u11 11) u75 75),Z2329,Z2329⟩,Z3397⟩,⟨⟨Z936,Z4812,Z936,Z936⟩,⟨(R u96 Z1649 96),Z6879,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),Z7499,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3666⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4030,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1178,Z5438,Z1178,Z1178⟩,⟨Z2014,(R Z7048 u118 118),Z2014,Z2014⟩,⟨(R u122 Z2973 122),(R Z7719 u116 116),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨Z379,Z4298,Z379,Z379⟩,⟨Z1350,Z5818,Z1350,Z1350⟩,⟨(R u122 (R u98 Z2182 98) 122),(R (R Z7177 u11 11) u75 75),(R u122 (R u98 Z2182 98) 122),(R u122 (R u98 Z2182 98) 122)⟩,Z3236⟩,⟨⟨(R u77 Z666 77),Z4574,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u32 Z1532 32),(R (R (R Z6773 u11 11) u75 75) u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R (R Z7331 u11 11) u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3460⟩,⟨⟨Z985,Z4971,Z985,Z985⟩,⟨(R (R Z1788 u33 33) u51 51),Z6903,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2613 113),(R Z7541 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4094,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1198,Z5489,Z1198,Z1198⟩,⟨Z2030,Z7087,Z2030,Z2030⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7789 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u1 Z415 1),Z4366,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1409 u75 75),(R (R (R Z6273 u11 11) u75 75) u118 118),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R Z2240 u75 75),Z7223,(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u77 Z707 77),Z4650,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u32 Z1574 32),Z6809,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2389 112),(R (R Z7352 u11 11) u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3525⟩,⟨⟨Z1018,Z5122,Z1018,Z1018⟩,⟨(R u98 Z1846 98),(R (R (R Z6926 u11 11) u75 75) u116 116),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2726 113),Z7584,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3831,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1038 u116 116),Z5146,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u98 Z1859 98),Z6946,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2749,(R Z7613 u118 118),Z2749,Z2749⟩⟩,⟨⟨Z247,Z4114,Z247,Z247⟩,⟨(R u32 Z1209 32),Z5504,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),Z7096,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3046,(R Z7806 u116 116),Z3046,Z3046⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4386,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u32 Z1418 32),Z6353,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),Z7234,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z749 u11 11),Z4690,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1579 32),Z6814,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2404 48),(R (R Z7368 u11 11) u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3559⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1096,Z5339,Z1096,Z1096⟩,⟨Z1933,Z6981,Z1933,Z1933⟩,⟨Z2821,Z7656,Z2821,Z2821⟩⟩,⟨⟨(R Z296 u66 66),Z4190,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1245 96),Z5607,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,(R Z7123 u118 118),Z2083,Z2083⟩,⟨Z3109,Z7851,Z3109,Z3109⟩⟩,⟨⟨(R Z507 u66 66),Z4450,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1456 96),Z6729,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),(R Z7281 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4759,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1628 32),Z6859,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2436 112),(R (R (R Z7387 u11 11) u75 75) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3618⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,⟨(R Z1146 u118 118),Z5418,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1992,(R (R Z7022 u116 116) u118 118),Z1992,Z1992⟩,⟨(R Z2890 u118 118),Z7701,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z347,Z4254,Z347,Z347⟩,⟨Z1312,Z5679,Z1312,Z1312⟩,⟨(R (R Z2162 u34 34) u58 58),(R (R Z7158 u116 116) u118 118),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,(R Z3181 u58 58)⟩,⟨⟨Z617,Z4514,Z617,Z617⟩,⟨(R u77 Z1508 77),(R Z6758 u116 116),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2335,(R (R Z7316 u11 11) u75 75),Z2335,Z2335⟩,Z3433⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4850,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z6888,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2511 113),Z7508,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4050,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,Z5453,Z1186,Z1186⟩,⟨Z2019,(R (R Z7059 u11 11) u75 75),Z2019,Z2019⟩,⟨(R u122 Z2991 122),(R Z7726 u118 118),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z386,Z4318,Z386,Z386⟩,⟨Z1360,Z6035,Z1360,Z1360⟩,⟨(R Z2214 u11 11),(R (R (R Z7183 u11 11) u75 75) u118 118),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3252⟩,⟨⟨Z671,Z4598,Z671,Z671⟩,⟨(R u96 Z1547 96),Z6793,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z7337 u11 11) u75 75) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3467⟩,⟨⟨Z991,Z5093,Z991,Z991⟩,⟨Z1799,Z6910,Z1799,Z1799⟩,⟨(R Z2626 u116 116),(R Z7553 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3856,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z5160,Z1042,Z1042⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6954 u118 118),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u50 Z2753 50),(R Z7621 u116 116),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z267,Z4130,Z267,Z267⟩,⟨(R u32 Z1216 32),Z5524,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),(R Z7102 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3050,(R Z7819 u116 116),Z3050,Z3050⟩⟩,⟨⟨Z472,Z4402,Z472,Z472⟩,⟨(R u32 Z1425 32),Z6603,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z7246,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3321⟩,⟨⟨Z770,Z4706,Z770,Z770⟩,⟨(R u96 Z1599 96),(R Z6824 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7372 u11 11) u75 75) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,Z5372,Z1105,Z1105⟩,⟨Z1954,(R Z6986 u116 116),Z1954,Z1954⟩,⟨Z2833,(R (R Z7673 u116 116) u118 118),Z2833,Z2833⟩⟩,⟨⟨Z308,Z4206,Z308,Z308⟩,⟨Z1255,Z5620,Z1255,Z1255⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z7140 u118 118),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z579,Z4466,Z579,Z579⟩,⟨Z1466,Z6736,Z1466,Z1466⟩,⟨Z2300,(R Z7286 u118 118),Z2300,Z2300⟩,Z3384⟩,⟨⟨Z895,Z4763,Z895,Z895⟩,⟨(R u32 Z1642 32),Z6868,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),(R (R Z7393 u11 11) u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3645⟩⟩,⟨⟨⟨Z164,Z3998,Z164,Z164⟩,⟨Z1159,Z5424,Z1159,Z1159⟩,⟨Z2002,(R Z7027 u118 118),Z2002,Z2002⟩,⟨(R u122 (R u113 Z2927 113) 122),Z7708,(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z351,Z4270,Z351,Z351⟩,⟨(R Z1329 u58 58),Z5717,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u98 Z2171 98),(R Z7163 u118 118),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u122 Z3191 122)⟩,⟨⟨(R u77 Z651 77),Z4538,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1519,(R (R Z6765 u11 11) u75 75),Z1519,Z1519⟩,⟨(R u77 Z2339 77),(R (R Z7323 u11 11) u75 75),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3439⟩,⟨⟨Z971,Z4875,Z971,Z971⟩,⟨(R u98 Z1749 98),Z6894,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2517 113),(R Z7516 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4066,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1191,Z5459,Z1191,Z1191⟩,⟨Z2023,(R (R (R Z7063 u11 11) u75 75) u118 118),Z2023,Z2023⟩,⟨(R u122 (R Z2997 u114 114) 122),(R Z7776 u116 116),(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨Z398,Z4334,Z398,Z398⟩,⟨Z1382,Z6153,Z1382,Z1382⟩,⟨Z2227,Z7202,Z2227,Z2227⟩,Z3256⟩,⟨⟨(R Z695 u13 13),Z4618,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1557 96),Z6798,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),(R (R Z7344 u11 11) u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3505⟩,⟨⟨Z999,Z5097,Z999,Z999⟩,⟨(R Z1814 u97 97),Z6915,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2647,(R Z7560 u118 118),Z2647,Z2647⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1067 u17 17) u53 53),Z5173,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1899,Z6963,Z1899,Z1899⟩,⟨Z2795,Z7635,Z2795,Z2795⟩⟩,⟨⟨Z276,Z4150,Z276,Z276⟩,⟨(R u96 Z1229 96),Z5558,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),Z7110,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3077,(R Z7825 u118 118),Z3077,Z3077⟩⟩,⟨⟨Z479,Z4418,Z479,Z479⟩,⟨(R u32 Z1432 32),Z6717,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),(R Z7266 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3327⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4722,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1603 96),(R Z6833 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7377 u11 11) u75 75) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1126,Z5385,Z1126,Z1126⟩,⟨(R u98 Z1963 98),(R Z7004 u118 118),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2837,(R Z7678 u118 118),Z2837,Z2837⟩⟩,⟨⟨Z323,Z4222,Z323,Z323⟩,⟨(R (R Z1279 u17 17) u57 57),Z5627,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R Z2131 u97 97),Z7145,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3147⟩,⟨⟨Z591,Z4482,Z591,Z591⟩,⟨Z1488,(R Z6743 u118 118),Z1488,Z1488⟩,⟨(R Z2318 u13 13),(R (R Z7307 u11 11) u75 75),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3393⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4802,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u96 Z1646 96),(R Z6874 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),Z7490,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3656⟩⟩,⟨⟨⟨Z186,Z4014,Z186,Z186⟩,⟨Z1167,Z5435,Z1167,Z1167⟩,⟨Z2009,(R (R Z7037 u11 11) u75 75),Z2009,Z2009⟩,⟨(R u113 Z2936 113),Z7714,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z359,Z4286,Z359,Z359⟩,⟨Z1347,Z5733,Z1347,Z1347⟩,⟨(R u122 Z2178 122),Z7169,(R u122 Z2178 122),(R u122 Z2178 122)⟩,Z3232⟩,⟨⟨(R u77 Z657 77),Z4558,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u32 Z1523 32),(R (R Z6770 u11 11) u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2348,(R (R (R Z7327 u11 11) u75 75) u118 118),Z2348,Z2348⟩,Z3455⟩,⟨⟨Z982,Z4929,Z982,Z982⟩,⟨Z1765,Z6899,Z1765,Z1765⟩,⟨(R u50 (R u49 Z2526 49) 50),Z7537,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4082,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1195,Z5482,Z1195,Z1195⟩,⟨Z2027,Z7082,Z2027,Z2027⟩,⟨Z3006,(R Z7785 u116 116),Z3006,Z3006⟩⟩,⟨⟨Z405,Z4354,Z405,Z405⟩,⟨Z1404,(R (R (R Z6269 u11 11) u75 75) u116 116),Z1404,Z1404⟩,⟨(R Z2237 u75 75),(R Z7210 u118 118),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3262⟩,⟨⟨(R u77 Z704 77),Z4638,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1561 96),Z6804,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z7348 u11 11) u75 75) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3521⟩,⟨⟨Z1015,Z5114,Z1015,Z1015⟩,⟨Z1828,(R (R Z6923 u11 11) u75 75),Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R Z7572 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,Z5319,Z1091,Z1091⟩,⟨(R Z1922 u97 97),Z6973,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7639,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z289,Z4166,Z289,Z289⟩,⟨(R u96 Z1238 96),Z5597,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),Z7119,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z3094 122),(R Z7838 u116 116),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z498,Z4434,Z498,Z498⟩,⟨(R u96 Z1446 96),Z6724,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),(R Z7272 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3335⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4743,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1607 96),(R Z6850 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),(R (R Z7382 u11 11) u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,Z5392,Z1142,Z1142⟩,⟨Z1978,(R Z7016 u116 116),Z1978,Z1978⟩,⟨Z2864,Z7697,Z2864,Z2864⟩⟩,⟨⟨Z336,Z4238,Z336,Z336⟩,⟨Z1305,Z5638,Z1305,Z1305⟩,⟨Z2136,(R Z7152 u116 116),Z2136,Z2136⟩,Z3155⟩,⟨⟨(R Z612 u75 75),Z4498,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1501,Z6751,Z1501,Z1501⟩,⟨(R u77 Z2330 77),(R (R Z7312 u11 11) u75 75),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3412⟩,⟨⟨Z941,Z4829,Z941,Z941⟩,⟨(R u96 Z1650 96),Z6880,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),Z7501,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3668⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4034,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1180,Z5442,Z1180,Z1180⟩,⟨Z2015,(R (R Z7054 u11 11) u75 75),Z2015,Z2015⟩,⟨(R u122 Z2982 122),(R Z7721 u116 116),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z380,Z4302,Z380,Z380⟩,⟨(R u122 Z1351 122),Z5822,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2189,(R (R Z7179 u11 11) u75 75),Z2189,Z2189⟩,Z3248⟩,⟨⟨(R u77 Z667 77),Z4578,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u32 Z1533 32),(R (R (R Z6774 u11 11) u75 75) u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),(R (R Z7332 u11 11) u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3462⟩,⟨⟨Z986,Z5079,Z986,Z986⟩,⟨(R (R Z1789 u33 33) u51 51),Z6904,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2614 113),Z7542,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4098,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1199,Z5493,Z1199,Z1199⟩,⟨(R u48 Z2032 48),Z7088,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7792,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u1 Z426 1),Z4370,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1410 u75 75),(R (R (R Z6274 u11 11) u75 75) u118 118),(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R Z2241 u75 75),Z7225,(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z723,Z4674,Z723,Z723⟩,⟨(R u32 Z1575 32),Z6810,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2390 112),(R (R Z7363 u11 11) u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3533⟩,⟨⟨Z1027,Z5126,Z1027,Z1027⟩,⟨(R u98 Z1848 98),(R (R (R Z6927 u11 11) u75 75) u118 118),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2731 u118 118),Z7601,(R Z2731 u118 118),(R Z2731 u118 118)⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28525 ok28525)
