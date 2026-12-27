import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s22522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043744270026546003992) (lf 57349) (lf 57349)) (node (lf 65424633258007) (lf 81372517662732) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626072694859) (lf 1062947378526830612) (lf 67626072694859) (lf 67626072694859)) (lf 3277077)) (node (node (lf 5570453523) (lf 7379472335485979164702) (lf 5570453523) (lf 5570453523)) (node (lf 16980091061) (lf 1125988427595989014) (lf 16980091061) (lf 16980091061)) (node (lf 9445732885817342951584) (lf 115460666966066) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293523)) (node (node (lf 10478164998020239958028) (lf 9371756733043346669614) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 114362699792520) (lf 16778535034) (lf 114362699792520) (lf 114362699792520)) (lf 16443662547) (lf 6420241635954756255760)) (node (node (lf 129754989985965) (lf 8043681238323460374586) (lf 129754989985965) (lf 129754989985965)) (node (lf 12544200349672429731860) (lf 1933324) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 9372081034554964132026) (lf 8043537104443686584344))) (node (node (node (lf 4765048839) (lf 7600815248872875294748) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651925158) (lf 135250735710220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241755165) (lf 747680004334469142) (lf 6241755165) (lf 6241755165)) (lf 3162407)) (node (node (lf 954862087519273109) (lf 7822320294045380313118) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819292335) (lf 97867339808810) (lf 12819292335) (lf 12819292335)) (node (lf 598057) (lf 115462009143366) (lf 598057) (lf 598057)) (lf 3211631)) (node (node (lf 270353) (lf 8043708253324154880046) (lf 270353) (lf 270353)) (node (lf 1695823) (lf 1157555960211685458) (lf 1695823) (lf 1695823)) (lf 1135043461982863572) (lf 7896044212248988041232)) (node (node (lf 3288719405) (lf 9150539933640156676168) (lf 3288719405) (lf 3288719405)) (node (lf 65427317907539) (lf 891795194289242126) (lf 65427317907539) (lf 65427317907539)) (lf 9445872513899808129212) (lf 8043564126041450856472))) (node (node (node (lf 109962438246537) (lf 7379517370382741323804) (lf 109962438246537) (lf 109962438246537)) (node (lf 12416524441) (lf 17248911374) (lf 12416524441) (lf 12416524441)) (node (lf 6376054863) (lf 16375791638) (lf 6376054863) (lf 6376054863)) (lf 3227955)) (node (node (lf 117659959230615) (lf 7600869298665473605672) (lf 117659959230615) (lf 117659959230615)) (node (lf 1548449) (lf 137449758998570) (lf 1548449) (lf 1548449)) (node (lf 1080994218401956012) (lf 137453047332946) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3277179)) (node (node (lf 1324087979945549830) (lf 7896107282434980642868) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 5436448841) (lf 1107960283042791432) (lf 5436448841) (lf 5436448841)) (lf 135805995245751) (lf 7379400274593406222360)) (node (node (lf 133603213615283) (lf 9150666037728258162766) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116164807) (lf 1071954575231434766) (lf 135804116164807) (lf 135804116164807)) (lf 2105473) (lf 7822239225953552613400))) (node (node (node (lf 9961593097067841052678) (lf 7896134290838605381660) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 4094124085) (lf 88520618754068) (lf 4094124085) (lf 4094124085)) (node (lf 1056861) (lf 135251071254566) (lf 1056861) (lf 1056861)) (lf 3227975)) (node (node (lf 7969822190145161560200) (lf 8855337967672552390696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 127008023060679) (lf 17248600134) (lf 127008023060679) (lf 127008023060679)) (lf 131407411798191) (lf 7600743184681767469072)) (node (node (lf 11879653513) (lf 9371927873127721943092) (lf 11879653513) (lf 11879653513)) (node (lf 1522266157846528083) (lf 8781541966586139164680) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1153058410315055288) (lf 7822131139562495524888)) (node (node (lf 16443154611) (lf 88519812939784) (lf 16443154611) (lf 16443154611)) (node (lf 8120901717) (lf 1108000964973576206) (lf 8120901717) (lf 8120901717)) (lf 3318163) (lf 9371846792941266337816)))) (node (node (node (node (lf 872488965) (lf 9298140881439586730008) (lf 872488965) (lf 872488965)) (node (lf 101717107957927) (lf 141298384551948) (lf 101717107957927) (lf 101717107957927)) (node (lf 16846135515) (lf 115458653700116) (lf 16846135515) (lf 16846135515)) (lf 3326231)) (node (node (lf 46731190542357) (lf 8043564129339985739806) (lf 46731190542357) (lf 46731190542357)) (node (lf 9298010295745849426076) (lf 11140382753) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16242262246) (lf 135251876560946) (lf 16242262246) (lf 16242262246)) (lf 3539285)) (node (node (lf 990895282853224596) (lf 7600896323561772761134) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 50033081294923) (lf 129755660951622) (lf 50033081294923) (lf 50033081294923)) (lf 16577880243) (lf 7379481334988652527632)) (node (node (lf 61026049810471) (lf 8855364999165921312826) (lf 61026049810471) (lf 61026049810471)) (node (lf 134705007206611) (lf 16778215436) (lf 134705007206611) (lf 134705007206611)) (lf 1711438235534573660) (lf 9371702677753190219800))) (node (node (node (lf 40133315338245) (lf 7379481341585722294300) (lf 40133315338245) (lf 40133315338245)) (node (lf 3825655861) (lf 141297310679054) (lf 3825655861) (lf 3825655861)) (node (lf 16980353243) (lf 7748380190965030502422) (lf 16980353243) (lf 16980353243)) (lf 3309863)) (node (node (lf 47830836387863) (lf 7600977379558972555294) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325167) (lf 1056810) (lf 17114325167) (lf 17114325167)) (node (lf 8120770601) (lf 135253218738246) (lf 8120770601) (lf 8120770601)) (lf 3309935)) (node (node (lf 1319057) (lf 9371873826633658515502) (lf 1319057) (lf 1319057)) (node (lf 43435743043599) (lf 17248977132) (lf 43435743043599) (lf 43435743043599)) (lf 1135043461982617780) (lf 9371864802941729341456)) (node (node (lf 16174686383) (lf 9372081006510169096264) (lf 16174686383) (lf 16174686383)) (node (lf 65426781003799) (lf 11140382734) (lf 65426781003799) (lf 65426781003799)) (lf 115457138711704186634747966) (lf 6715425574329711493144))) (node (node (node (lf 42332338626565) (lf 9371765730346996776988) (lf 42332338626565) (lf 42332338626565)) (node (lf 34638576115755) (lf 141303753916430) (lf 34638576115755) (lf 34638576115755)) (node (lf 8523603999) (lf 134156257509398) (lf 8523603999) (lf 8523603999)) (lf 3391797)) (node (node (lf 13745439023113) (lf 7379517376979811090472) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105529) (lf 11946434610) (lf 2105529) (lf 2105529)) (node (lf 69826572574799) (lf 16779149434) (lf 69826572574799) (lf 69826572574799)) (lf 3391869)) (node (node (lf 127005875314855) (lf 7822338320538517733428) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027448521) (lf 82472499068936) (lf 14027448521) (lf 14027448521)) (lf 9372063017957968363734) (lf 7895909108658213191704)) (node (node (lf 133053122248883) (lf 8043744303011894837332) (lf 133053122248883) (lf 133053122248883)) (node (lf 9076798002144061571270) (lf 606222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1056881) (lf 9371765728147973521432))) (node (node (node (lf 9346855575561) (lf 9371900838335818137628) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074925) (lf 1125988427461771284) (lf 4094074925) (lf 4094074925)) (node (lf 1827025) (lf 134152364376106) (lf 1827025) (lf 1827025)) (lf 3195211)) (node (node (lf 1532061) (lf 9371864816135868874792) (lf 1532061) (lf 1532061)) (node (lf 126457663258823) (lf 14094180434) (lf 126457663258823) (lf 126457663258823)) (lf 8855513644349823500462) (lf 6420169578360718196752)) (node (node (lf 1342104577880981547) (lf 7822320307239519846454) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 120410953392339) (lf 801722100888010764) (lf 120410953392339) (lf 120410953392339)) (lf 69827377979451) (lf 9150296712871999160344)) (node (node (lf 12685058197) (lf 747686057956655112) (lf 12685058197) (lf 12685058197)) (node (lf 14564384969) (lf 82473304375316) (lf 14564384969) (lf 14564384969)) (lf 3449251) (lf 9298077831044803428376)))) (node (node (node (node (lf 1543577607) (lf 6198817663272125448220) (lf 1543577607) (lf 1543577607)) (node (lf 105015642841255) (lf 270348) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869909) (lf 135249863294996) (lf 6241869909) (lf 6241869909)) (lf 3375389)) (node (node (lf 83417800140907063963435012) (lf 7379508364282998194206) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228309039) (lf 891803996489564198) (lf 4228309039) (lf 4228309039)) (node (lf 16577781959) (lf 945853783786209330) (lf 16577781959) (lf 16577781959)) (lf 3359067)) (node (node (lf 10551960982613844549654) (lf 7527172397661583638574) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1679437) (lf 115459526115402) (lf 1679437) (lf 1679437)) (lf 9224480056519836713138) (lf 8043564121643404345360)) (node (node (lf 131403519221927) (lf 9298113878533520130106) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269854716114) (lf 801722100888010766) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 139105067245805) (lf 6641611576436974796824))) (node (node (node (lf 40134926082057) (lf 6862999529118679597084) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639541) (lf 17247322126) (lf 8120639541) (lf 8120639541)) (node (lf 14832803997) (lf 10066673686) (lf 14832803997) (lf 14832803997)) (lf 3260715)) (node (node (lf 84022336846697872777953286) (lf 6641611585233067819048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96718788214909369626001440) (lf 17247584298) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 137454927315179) (lf 15972810826) (lf 137454927315179) (lf 137454927315179)) (lf 3277175)) (node (node (lf 1409192) (lf 9298239972726016966702) (lf 1409192) (lf 1409192)) (node (lf 131405666967751) (lf 141304023384186) (lf 131405666967751) (lf 131405666967751)) (lf 66528440148023) (lf 9298113855443775946768)) (node (node (lf 16174686377) (lf 9298122895628379537484) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215151126) (lf 115454224187406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204578889967) (lf 7822230218754297856024))) (node (node (node (lf 42334217674757) (lf 7822320292945868685340) (lf 42334217674757) (lf 42334217674757)) (node (lf 138001394393267) (lf 1157516373631746068) (lf 138001394393267) (lf 138001394393267)) (node (lf 14967070879) (lf 891803990382428198) (lf 14967070879) (lf 14967070879)) (lf 3350935)) (node (node (lf 84628054252200188107194376) (lf 9371765736944066543656) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9445588753034933305504) (lf 1157540564901183538) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1648386740367253550) (lf 16510779510) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3539325)) (node (node (lf 126455515512999) (lf 9371864822732938641460) (lf 126455515512999) (lf 126455515512999)) (node (lf 16174948557) (lf 97865662087176) (lf 16174948557) (lf 16174948557)) (lf 9372063017957162926262) (lf 6346391613663047041048)) (node (node (lf 33538661834773) (lf 9371927890719907987540) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061472918) (lf 1998862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105585) (lf 7896044216647034552344))) (node (node (node (lf 114361021759633) (lf 9372080982320913285148) (lf 114361021759633) (lf 114361021759633)) (node (lf 8389107757) (lf 1157522970835828758) (lf 8389107757) (lf 8389107757)) (node (lf 1810641) (lf 1933354) (lf 1810641) (lf 1810641)) (lf 3342667)) (node (node (lf 1794207) (lf 9372062974519473537064) (lf 1794207) (lf 1794207)) (node (lf 5973286983) (lf 15973228654) (lf 5973286983) (lf 5973286983)) (lf 1974385) (lf 6346391609265000529936)) (node (node (lf 163831125229611) (lf 9298077847537477845046) (lf 163831125229611) (lf 163831125229611)) (node (lf 119861130461395) (lf 10066509836) (lf 119861130461395) (lf 119861130461395)) (lf 1702428837122097210) (lf 6641584554839210524696)) (node (node (lf 1499191) (lf 17248092168) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 6567788569145960087572) (lf 16711885013) (lf 16711885013)) (lf 3383707) (lf 8043708241229526974488)))) (node (node (node (node (lf 2617368583) (lf 7600770212876601507868) (lf 2617368583) (lf 2617368583)) (node (lf 105015642742935) (lf 108862456250380) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820749) (lf 134150351306772) (lf 6241820749) (lf 6241820749)) (lf 3490077)) (node (node (lf 98966516727957) (lf 7896026205547059920926) (lf 98966516727957) (lf 98966516727957)) (node (lf 12819325111) (lf 1071947981584711718) (lf 12819325111) (lf 12819325111)) (node (lf 991345) (lf 134156257738802) (lf 991345) (lf 991345)) (lf 3408225)) (node (node (lf 1318945) (lf 8855337970971087274030) (lf 1318945) (lf 1318945)) (node (lf 14765654221) (lf 16375881802) (lf 14765654221) (lf 14765654221)) (lf 139104664576181) (lf 9371756716550672252944)) (node (node (lf 130853696299174) (lf 7896134315027861192776) (lf 130853696299174) (lf 130853696299174)) (node (lf 48934106587207) (lf 1107966880112607246) (lf 48934106587207) (lf 48934106587207)) (lf 139104664527069) (lf 7527055291976643887128))) (node (node (node (lf 110512261177481) (lf 7896017197248293535772) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622839) (lf 108862456250382) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 10066935830) (lf 1826911) (lf 1826911)) (lf 3440941)) (node (node (lf 118209782161559) (lf 8855220874082240544808) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564833) (lf 16375881770) (lf 1564833) (lf 1564833)) (node (lf 139104396091565) (lf 15839412306) (lf 139104396091565) (lf 139104396091565)) (lf 3449251)) (node (node (lf 30239724216359) (lf 7822239241346715402292) (lf 30239724216359) (lf 30239724216359)) (node (lf 130855844044998) (lf 675614712372772872) (lf 130855844044998) (lf 130855844044998)) (lf 1684415537855774774) (lf 6420169582758764707864)) (node (node (lf 1378131176279400466) (lf 9372081008709192351820) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 135804250415303) (lf 11945787406) (lf 135804250415303) (lf 135804250415303)) (lf 140204310388927) (lf 9371756720948718764056))) (node (node (node (lf 43432789811215) (lf 7822338307344378200092) (lf 43432789811215) (lf 43432789811215)) (node (lf 16845889723) (lf 10805739540) (lf 16845889723) (lf 16845889723)) (node (lf 17114587343) (lf 115459861659686) (lf 17114587343) (lf 17114587343)) (lf 3522881)) (node (node (lf 6789122479188201341064) (lf 8043618178033072422952) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1468220762355195910) (lf 141303620190258) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 140203907735759) (lf 1126008766681661510) (lf 140203907735759) (lf 140203907735759)) (lf 3441023)) (node (node (lf 2751782921) (lf 9371900851529957670964) (lf 2751782921) (lf 2751782921)) (node (lf 16174948497) (lf 15838806024) (lf 16174948497) (lf 16174948497)) (lf 136905775554777) (lf 6862900447727854010392)) (node (node (lf 101716973740181) (lf 9372026973210245202010) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401673) (lf 945864778902454286) (lf 5973401673) (lf 5973401673)) (lf 3227907) (lf 7896107267041817853976))) (node (node (node (lf 3422724115) (lf 6862945487022662680606) (lf 3422724115) (lf 3422724115)) (node (lf 12685107357) (lf 945844442500841494) (lf 12685107357) (lf 12685107357)) (node (lf 2105561) (lf 16778215466) (lf 2105561) (lf 2105561)) (lf 3539279)) (node (node (lf 1286173) (lf 7822320301741961707564) (lf 1286173) (lf 1286173)) (node (lf 114912455614601) (lf 2105588) (lf 114912455614601) (lf 114912455614601)) (lf 1153054011731607728) (lf 8043492064049366286352)) (node (node (lf 11068316686594672508940) (lf 9372026953419035902006) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1744981) (lf 129754317864972) (lf 1744981) (lf 1744981)) (lf 139105067163835) (lf 7527028270378879615000)) (node (node (lf 34638307680295) (lf 1107974028146950152) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711884953) (lf 945837291111530516) (lf 16711884953) (lf 16711884953)) (lf 3244301) (lf 7896161310237346398232))))) (node (node (node (node (node (lf 155653) (lf 9150548914451132366872) (lf 155653) (lf 155653)) (node (lf 65425170161687) (lf 141297176444940) (lf 65425170161687) (lf 65425170161687)) (node (lf 12765696389844770185298) (lf 8781451901190661357588) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3211543)) (node (node (lf 1220629) (lf 6715398556030482104350) (lf 1220629) (lf 1220629)) (node (lf 12684992669) (lf 91270269976614) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 15839150130) (lf 1925351) (lf 1925351)) (lf 3342675)) (node (node (lf 85837127663781805736230924) (lf 7379517380278345973806) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118760746303624) (lf 17249026170) (lf 118760746303624) (lf 118760746303624)) (lf 16443662515) (lf 7600833256674315042832)) (node (node (lf 1433647) (lf 9150485882748046737466) (lf 1433647) (lf 1433647)) (node (lf 1531274456747122708) (lf 15972810764) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 9298289549712696230074) (lf 8855193843688383250456))) (node (node (node (lf 1122313) (lf 9371702679952213475356) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925142) (lf 141303753916428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 6567788570245471715350) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 1237015) (lf 7896107270340352737310) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 141299189956650) (lf 12819292319) (lf 12819292319)) (node (lf 8121098313) (lf 15839313990) (lf 8121098313) (lf 8121098313)) (lf 3244399)) (node (node (lf 1319071) (lf 8855364992568851546158) (lf 1319071) (lf 1319071)) (node (lf 44535523139655) (lf 134154512769106) (lf 44535523139655) (lf 44535523139655)) (lf 1135043461982863540) (lf 7600959357463881646096)) (node (node (lf 11879702701) (lf 9298113886230101524552) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470487) (lf 945838390622994446) (lf 52232641470487) (lf 52232641470487)) (lf 9445872510601273245884) (lf 9150368770466037219352))) (node (node (node (lf 109962438312073) (lf 7527091322972686172188) (lf 109962438312073) (lf 109962438312073)) (node (lf 16711622825) (lf 130852689133582) (lf 16711622825) (lf 16711622825)) (node (lf 8523604055) (lf 135249997512726) (lf 8523604055) (lf 8523604055)) (lf 3277107)) (node (node (lf 963870386419859607) (lf 7822230227550390878248) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 2105533) (lf 141304022384682) (lf 2105533) (lf 2105533)) (node (lf 1135037413930401964) (lf 15973843054) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3309947)) (node (node (lf 1324087980348203014) (lf 8043681235024925491252) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 5436448785) (lf 6567707497755597504520) (lf 5436448785) (lf 5436448785)) (lf 140204310323415) (lf 7526974227183351070744)) (node (node (lf 133603213631667) (lf 9298239990318203011150) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 1107983372787269646) (lf 118211661586583) (lf 118211661586583)) (lf 1056895) (lf 7896026202248525037592))) (node (node (node (lf 9961593105863934074886) (lf 7896161312436369653788) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4094124077) (lf 945844442366623764) (lf 4094124077) (lf 4094124077)) (node (lf 106390194915959185433296928) (lf 137450094542886) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260743)) (node (node (lf 1302685) (lf 9150485872852442087464) (lf 1302685) (lf 1302685)) (node (lf 127008023109831) (lf 1318986) (lf 127008023109831) (lf 127008023109831)) (lf 140203773255855) (lf 7822104113566684741648)) (node (node (lf 12416524425) (lf 9372080995515052818484) (lf 12416524425) (lf 12416524425)) (node (lf 1522263958689046546) (lf 1108019657879502856) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 1153058410180837560) (lf 7895918115857467949080)) (node (node (lf 134702322573461) (lf 88519812956168) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385241) (lf 135256305745934) (lf 5973385241) (lf 5973385241)) (lf 3326211) (lf 7600977376260437671960)))) (node (node (node (node (lf 1409359877) (lf 9371927857734559154200) (lf 1409359877) (lf 1409359877)) (node (lf 135802102669491) (lf 10804871180) (lf 135802102669491) (lf 135802102669491)) (node (lf 14967070931) (lf 15838904340) (lf 14967070931) (lf 14967070931)) (lf 3408153)) (node (node (lf 46732801155093) (lf 8855220868584682405918) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 11141390374) (lf 1564735) (lf 1564735)) (node (lf 16577847527) (lf 137450899849266) (lf 16577847527) (lf 16577847527)) (lf 3359063)) (node (node (lf 1302559) (lf 7896044228741662457902) (lf 1302559) (lf 1302559)) (node (lf 181424653697099) (lf 1071965573770756166) (lf 181424653697099) (lf 181424653697099)) (lf 16846315731) (lf 7527055287578597376016)) (node (node (lf 34637770743823) (lf 9298086856935755857978) (lf 34637770743823) (lf 34637770743823)) (node (lf 121510330785941) (lf 16376496140) (lf 121510330785941) (lf 121510330785941)) (lf 14020102025499227422780) (lf 6420241640352802766872))) (node (node (node (lf 22541666164741) (lf 7527055294175667142684) (lf 22541666164741) (lf 22541666164741)) (node (lf 3825655833) (lf 91270269943822) (lf 3825655833) (lf 3825655833)) (node (lf 14832853149) (lf 8781397859094644441110) (lf 14832853149) (lf 14832853149)) (lf 3326247)) (node (node (lf 47832447000599) (lf 7896134291938117009438) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325151) (lf 2105386) (lf 17114325151) (lf 17114325151)) (node (lf 16040960235) (lf 137452242026566) (lf 16040960235) (lf 16040960235)) (lf 3342703)) (node (node (lf 12148121769) (lf 8855419035764380090414) (lf 12148121769) (lf 12148121769)) (node (lf 61028197556239) (lf 141304023318650) (lf 61028197556239) (lf 61028197556239)) (lf 2023543) (lf 7896134284241535614992)) (node (node (lf 11879686313) (lf 8043735291414593568844) (lf 11879686313) (lf 11879686313)) (node (lf 65427317907527) (lf 344078) (lf 65427317907527) (lf 65427317907527)) (lf 115457138711704186634616894) (lf 7379508360984463310872))) (node (node (node (lf 24740957921293) (lf 7379535384781250838556) (lf 24740957921293) (lf 24740957921293)) (node (lf 67623924949035) (lf 137449758998542) (lf 67623924949035) (lf 67623924949035)) (node (lf 14967070935) (lf 1108015260772515862) (lf 14967070935) (lf 14967070935)) (lf 3424565)) (node (node (lf 48929945329673) (lf 7822239234749645635624) (lf 48929945329673) (lf 48929945329673)) (node (lf 1450145) (lf 891810593559330866) (lf 1450145) (lf 1450145)) (node (lf 69826572574767) (lf 16376512622) (lf 69826572574767) (lf 69826572574767)) (lf 3416479)) (node (node (lf 127005875364007) (lf 7896125296833490157620) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174948559) (lf 91268592222216) (lf 16174948559) (lf 16174948559)) (lf 9372063017957968363702) (lf 9297861658262689251352)) (node (node (lf 133053390684339) (lf 9298122900026426048596) (lf 133053390684339) (lf 133053390684339)) (node (lf 8191327264458147414166) (lf 14093533198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105599) (lf 7379535382582227583000))) (node (node (node (lf 26939175854089) (lf 9298122869240100470812) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094074909) (lf 747686058896179222) (lf 4094074909) (lf 4094074909)) (node (lf 2105567) (lf 13288128554) (lf 2105567) (lf 2105567)) (lf 3244363)) (node (node (lf 1794205) (lf 7896134297435675148328) (lf 1794205) (lf 1794205)) (node (lf 126458200129735) (lf 14093918290) (lf 126458200129735) (lf 126458200129735)) (lf 9372026984762365821102) (lf 7600761199080276983824)) (node (node (lf 1342104577880981547) (lf 7896107283534492270646) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 133605092925651) (lf 9932275724) (lf 133605092925651) (lf 133605092925651)) (lf 68727731871803) (lf 9297870665461944008728)) (node (node (lf 16443220149) (lf 88519813185544) (lf 16443220149) (lf 16443220149)) (node (lf 16711885015) (lf 1062931985363812372) (lf 16711885015) (lf 16711885015)) (lf 3482023) (lf 9371864807339775852568)))) (node (node (node (node (lf 2617319431) (lf 6346391615862070296604) (lf 2617319431) (lf 2617319431)) (node (lf 100617327796375) (lf 1318924) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869901) (lf 137448886583316) (lf 6241869901) (lf 6241869901)) (lf 3391773)) (node (node (lf 99516339658901) (lf 7822230222052832739358) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341879) (lf 91270270238758) (lf 8523341879) (lf 8523341879)) (node (lf 16577781927) (lf 1071954575231631410) (lf 16577781927) (lf 16577781927)) (lf 3539291)) (node (node (lf 12819095703) (lf 7600959373956556062766) (lf 12819095703) (lf 12819095703)) (node (lf 44535388921869) (lf 141301337702474) (lf 44535388921869) (lf 44535388921869)) (lf 139104933028083) (lf 8855220860888101011472)) (node (node (lf 131404458746023) (lf 9371900854828492554298) (lf 131404458746023) (lf 131404458746023)) (node (lf 990910679573217428) (lf 9932275726) (lf 990910679573217428) (lf 990910679573217428)) (lf 139105067245757) (lf 6715398552731947221016))) (node (node (node (lf 79790579942186610048679940) (lf 7379508363183486566428) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12416639157) (lf 97867339808782) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 97866601611286) (lf 16980353229) (lf 16980353229)) (lf 3309867)) (node (node (lf 84023517438318590189256710) (lf 6715398561528040243240) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564861) (lf 115459526115370) (lf 1564861) (lf 1564861)) (node (lf 139104396091627) (lf 1998922) (lf 139104396091627) (lf 139104396091627)) (lf 3309943)) (node (node (lf 1474728) (lf 9372062977818008420398) (lf 1474728) (lf 1474728)) (node (lf 131406606491847) (lf 1157562559697469558) (lf 131406606491847) (lf 131406606491847)) (lf 69826975031351) (lf 9372026932528314974224)) (node (node (lf 16174686353) (lf 9298140910026889052236) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215052822) (lf 130849266024462) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 140204578889919) (lf 7896017195049270280216))) (node (node (node (lf 42334217805837) (lf 9150485866255372320796) (lf 42334217805837) (lf 42334217805837)) (node (lf 16845873339) (lf 88520618491924) (lf 16845873339) (lf 16845873339)) (node (lf 14967038159) (lf 97867675353126) (lf 14967038159) (lf 14967038159)) (lf 3375425)) (node (node (lf 84122774184073) (lf 7379535391378320605224) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630279) (lf 1071954578654478386) (lf 1630279) (lf 1630279)) (node (lf 1648379043718479918) (lf 16779214970) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3359103)) (node (node (lf 126456052383911) (lf 7822347327737772490804) (lf 126456052383911) (lf 126456052383911)) (node (lf 14027432081) (lf 108860778528776) (lf 14027432081) (lf 14027432081)) (lf 9372058511608756486326) (lf 6420178589958019465240)) (node (node (lf 11363464596172608782356) (lf 9372081013107238862932) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9076798001593970114710) (lf 16509747214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371) (lf 7527172385566955733016))) (node (node (node (lf 936845490254913672) (lf 6420223629252828135454) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8389107741) (lf 10805755926) (lf 8389107741) (lf 8389107741)) (node (lf 2105565) (lf 15972810794) (lf 2105565) (lf 2105565)) (lf 3391821)) (node (node (lf 14698373279) (lf 7527055302971760164908) (lf 14698373279) (lf 14698373279)) (node (lf 4899528713) (lf 17248927854) (lf 4899528713) (lf 4899528713)) (lf 132507192107217) (lf 7379409277394614468624)) (node (node (lf 1417261) (lf 7896134305132256542774) (lf 1417261) (lf 1417261)) (node (lf 133055269994707) (lf 11140382732) (lf 133055269994707) (lf 133055269994707)) (lf 1702429936633724986) (lf 6715371531134182948888)) (node (node (lf 31339772796967) (lf 891801246032773128) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368537) (lf 91269397528596) (lf 14564368537) (lf 14564368537)) (lf 3178761) (lf 9150512885654113337368)))) (node (node (node (node (lf 4764852231) (lf 7895918118056491204636) (lf 4764852231) (lf 4764852231)) (node (lf 135802505322663) (lf 10805133324) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369941) (lf 8781596016378737475604) (lf 8389369941) (lf 8389369941)) (lf 3522845)) (node (node (lf 116558702772373) (lf 7379535385880762466334) (lf 116558702772373) (lf 116558702772373)) (node (lf 12819325103) (lf 141303620091942) (lf 12819325103) (lf 12819325103)) (node (lf 925769) (lf 1108015262651564082) (lf 925769) (lf 925769)) (lf 3440993)) (node (node (lf 270367) (lf 9150485876150976970798) (lf 270367) (lf 270367)) (node (lf 15839396045) (lf 17248976970) (lf 15839396045) (lf 15839396045)) (lf 139104933028053) (lf 7379517363785671557136)) (node (node (lf 130854635831471) (lf 8855365006862502707272) (lf 130854635831471) (lf 130854635831471)) (node (lf 48934106587159) (lf 747680004065902606) (lf 48934106587159) (lf 48934106587159)) (lf 139104664527037) (lf 7600842268271616311320))) (node (node (node (lf 110512261243017) (lf 9297969746852769595420) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622761) (lf 10805133326) (lf 12416622761) (lf 12416622761)) (node (lf 6376087639) (lf 115458787917846) (lf 6376087639) (lf 6376087639)) (lf 3457325)) (node (node (lf 118209782210711) (lf 9150368779262130241576) (lf 118209782210711) (lf 118209782210711)) (node (lf 2105535) (lf 17248976938) (lf 2105535) (lf 2105535)) (node (lf 132507057627309) (lf 130855977467986) (lf 132507057627309) (lf 132507057627309)) (lf 3187075)) (node (node (lf 10846928735012546469894) (lf 7896026217641687826484) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 130856783577295) (lf 9126920200) (lf 130856783577295) (lf 130856783577295)) (lf 140204444672243) (lf 6641530511643681980440)) (node (node (lf 1378133375302656018) (lf 8855419053356566134862) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 119311441649815) (lf 891810587452260366) (lf 119311441649815) (lf 119311441649815)) (lf 9445881521099733975230) (lf 6863008534118911098904))) (node (node (node (lf 43433863553039) (lf 8043699236229295472668) (lf 43433863553039) (lf 43433863553039)) (node (lf 16845856947) (lf 9933168660) (lf 16845856947) (lf 16845856947)) (node (lf 14966972575) (lf 15839051814) (lf 14966972575) (lf 14966972575)) (lf 3547567)) (node (node (lf 7969714099905612644488) (lf 7600959370658021179432) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1468220762757849094) (lf 1107983375673507890) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 140203907735727) (lf 9224317901636362715206) (lf 140203907735727) (lf 140203907735727)) (lf 3506559)) (node (node (lf 11879653543) (lf 8043744285419708792884) (lf 11879653543) (lf 11879653543)) (node (lf 8855378520966094717072) (lf 16375676936) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 136905775554745) (lf 7379409281792660979736)) (node (node (lf 12685058227) (lf 9372081016405773746266) (lf 12685058227) (lf 12685058227)) (node (lf 8120901719) (lf 1107994367903711246) (lf 8120901719) (lf 8120901719)) (lf 3252619) (lf 8043681219631762702360))) (node (node (node (lf 5570207763) (lf 7379454321087469649950) (lf 5570207763) (lf 5570207763)) (node (lf 16980091067) (lf 1157540563022135318) (lf 16980091067) (lf 16980091067)) (node (lf 1777825) (lf 1108016358136594474) (lf 1777825) (lf 1777825)) (lf 3195219)) (node (node (lf 10478020867438799912972) (lf 9371864818334892130348) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 119310502125705) (lf 16510099574) (lf 119310502125705) (lf 119310502125705)) (lf 1153054011597390000) (lf 6715371526736136437776)) (node (node (lf 1351112876781576204) (lf 9372062982216054931510) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 48933972369429) (lf 13288128524) (lf 48933972369429) (lf 48933972369429)) (lf 9372081034555501134042) (lf 7600815246673852039192)) (node (node (lf 34638307680279) (lf 1125988426656464904) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794139) (lf 134150351044628) (lf 1794139) (lf 1794139)) (lf 3211535) (lf 8043735262827291246616))))) (node (node (node (node (node (lf 155655) (lf 9298122867041077215256) (lf 155655) (lf 155655)) (node (lf 65424633159703) (lf 88520752545804) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139091) (lf 108861583835156) (lf 138003542139091) (lf 138003542139091)) (lf 3227927)) (node (node (lf 15944596496389) (lf 7379481342685233922078) (lf 15944596496389) (lf 15944596496389)) (node (lf 16980091053) (lf 141298384584742) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 130853829984306) (lf 1990887) (lf 1990887)) (lf 3391829)) (node (node (lf 12684861589) (lf 7600878309163263246382) (lf 12684861589) (lf 12684861589)) (node (lf 972891882211819656) (lf 108862456283206) (lf 972891882211819656) (lf 972891882211819656)) (lf 16846348531) (lf 9371720687753653223440)) (node (node (lf 26941189349415) (lf 7822338323837052616762) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704738771155) (lf 1998860) (lf 134704738771155) (lf 134704738771155)) (lf 9372076526007534436538) (lf 9150341748868272947224))) (node (node (node (lf 13745036271621) (lf 7379472334386467536924) (lf 13745036271621) (lf 13745036271621)) (node (lf 9076653869361651826838) (lf 88520618311694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 91269531746326) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 30238247673875) (lf 8043681222930297585694) (lf 30238247673875) (lf 30238247673875)) (node (lf 17114325175) (lf 344097) (lf 17114325175) (lf 17114325175)) (node (lf 8121098281) (lf 130855172161606) (lf 8121098281) (lf 8121098281)) (lf 3260783)) (node (node (lf 1319069) (lf 9150512897748741242926) (lf 1319069) (lf 1319069)) (node (lf 52232104534087) (lf 1108000967859552338) (lf 52232104534087) (lf 52232104534087)) (lf 1117027414004367540) (lf 7822320286348798918672)) (node (node (lf 11879702697) (lf 9150548940839411433544) (lf 11879702697) (lf 11879702697)) (node (lf 65426781003847) (lf 134150485098510) (lf 65426781003847) (lf 65426781003847)) (lf 2089087) (lf 9297942723055982067736))) (node (node (node (lf 900812294652559497) (lf 7822239228152575868956) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622809) (lf 16375881742) (lf 16711622809) (lf 16711622809)) (node (lf 8523604047) (lf 137449020801046) (lf 8523604047) (lf 8523604047)) (lf 3309875)) (node (node (lf 117659959279767) (lf 7896017203845363302440) (lf 117659959279767) (lf 117659959279767)) (node (lf 1515697) (lf 11945787425) (lf 1515697) (lf 1515697)) (node (lf 1135039063399170220) (lf 1999084) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3342715)) (node (node (lf 100617059377319) (lf 9298059832039456702516) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436416017) (lf 81372987424776) (lf 5436416017) (lf 5436416017)) (lf 140204310192311) (lf 7600761203478323494936)) (node (node (lf 102266796671155) (lf 9372062995410194464846) (lf 102266796671155) (lf 102266796671155)) (node (lf 135804116164759) (lf 1125997771565187086) (lf 135804116164759) (lf 135804116164759)) (lf 1056893) (lf 8043600154838469885976))) (node (node (node (lf 9961593105864873598982) (lf 8043735265026314502172) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4094124061) (lf 141303083073556) (lf 4094124061) (lf 4094124061)) (node (lf 1827037) (lf 11945787434) (lf 1827037) (lf 1827037)) (lf 3293511)) (node (node (lf 12550660253) (lf 9298059825442386935848) (lf 12550660253) (lf 12550660253)) (node (lf 1035945575865450695) (lf 2105418) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 9372026984762366017742) (lf 7895891089861657165840)) (node (node (lf 828759099802173576) (lf 7379535399074901999670) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1522266157712302098) (lf 114700) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 2056315) (lf 8043492068447412797464)) (node (node (lf 12416622741) (lf 725160912994074632) (lf 12416622741) (lf 12416622741)) (node (lf 8120901657) (lf 6124994653782087483412) (lf 8120901657) (lf 8120901657)) (lf 3350935) (lf 7822338305145354944536)))) (node (node (node (node (lf 1409392645) (lf 9372062965723380514840) (lf 1409392645) (lf 1409392645)) (node (lf 101717107859607) (lf 97867339808780) (lf 101717107859607) (lf 101717107859607)) (node (lf 16846119123) (lf 130851816718356) (lf 16846119123) (lf 16846119123)) (lf 3424537)) (node (node (lf 29139004465157) (lf 9371729702649489375262) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228341815) (lf 11141128230) (lf 4228341815) (lf 4228341815)) (node (lf 16040911047) (lf 891810587720859698) (lf 16040911047) (lf 16040911047)) (lf 3424599)) (node (node (lf 34636696838159) (lf 8855274920576303972398) (lf 34636696838159) (lf 34636696838159)) (node (lf 181425459003467) (lf 1107994370789785670) (lf 181425459003467) (lf 181425459003467)) (lf 16846315699) (lf 7600842263873569800208)) (node (node (lf 61026049810447) (lf 9371873833230728282170) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704470319253) (lf 135256305745932) (lf 134704470319253) (lf 134704470319253)) (lf 14020102025499227422780) (lf 7379472332187444281368))) (node (node (node (lf 22541666230281) (lf 7600842270470639566876) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639543) (lf 141298384551950) (lf 8120639543) (lf 8120639543)) (node (lf 14832804045) (lf 9076545764274534137878) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 30238650327059) (lf 8043708244528061857822) (lf 30238650327059) (lf 30238650327059)) (node (lf 499769) (lf 108862456250410) (lf 499769) (lf 499769)) (node (lf 16846266603) (lf 14093533258) (lf 16846266603) (lf 16846266603)) (lf 3211639)) (node (node (lf 12081004712) (lf 9371927869829187059758) (lf 12081004712) (lf 12081004712)) (node (lf 61028197523471) (lf 141303620681838) (lf 61028197523471) (lf 61028197523471)) (lf 69827109511255) (lf 8043708236831480463376)) (node (node (lf 11879686289) (lf 9298113888429124780108) (lf 11879686289) (lf 11879686289)) (node (lf 65427317907479) (lf 108856349114382) (lf 65427317907479) (lf 65427317907479)) (lf 115457138711704186097745982) (lf 7527082313574408159256))) (node (node (node (lf 42333143965709) (lf 7822257242551085383708) (lf 42333143965709) (lf 42333143965709)) (node (lf 11585104751533025091634) (lf 725162013311025172) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967070927) (lf 801731996492840998) (lf 14967070927) (lf 14967070927)) (lf 3424567)) (node (node (lf 84628054252200188107210772) (lf 7896026211044618059816) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105521) (lf 97867340005426) (lf 2105521) (lf 2105521)) (node (lf 62129856700463) (lf 135255903092846) (lf 62129856700463) (lf 62129856700463)) (lf 3441021)) (node (node (lf 100067236446375) (lf 8043699249423435006004) (lf 100067236446375) (lf 100067236446375)) (node (lf 14027448465) (lf 7748380183268449107976) (lf 14027448465) (lf 14027448465)) (lf 9372063017957968232630) (lf 9371648634557661675544)) (node (node (lf 133053390700723) (lf 9371909876321398472788) (lf 133053390700723) (lf 133053390700723)) (node (lf 9076798002144061571222) (lf 1933326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105597) (lf 7600896311467144855576))) (node (node (node (lf 44531361898505) (lf 9372026939125384740892) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107765) (lf 88520752709654) (lf 8389107765) (lf 8389107765)) (node (lf 1826977) (lf 606250) (lf 1826977) (lf 1826977)) (lf 3260747)) (node (node (lf 14698373277) (lf 8855364989270316662824) (lf 14698373277) (lf 14698373277)) (node (lf 126458200178887) (lf 1933473) (lf 126458200178887) (lf 126458200178887)) (lf 9372026984762097385646) (lf 7822122127965194256400)) (node (node (lf 163830319906859) (lf 8043681236124437119030) (lf 163830319906859) (lf 163830319906859)) (node (lf 133605361377491) (lf 945837291111350284) (lf 133605361377491) (lf 133605361377491)) (lf 69827243499579) (lf 9371657641756916432920)) (node (node (lf 16443154581) (lf 801729253485199368) (lf 16443154581) (lf 16443154581)) (node (lf 14564384921) (lf 9076473705580984451092) (lf 14564384921) (lf 14564384921)) (lf 3514795) (lf 7822347312344609701912)))) (node (node (node (node (lf 4764803079) (lf 6715326497336932417564) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418983) (lf 1056780) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369947) (lf 7748524305053594992660) (lf 8389369947) (lf 8389369947)) (lf 3440925)) (node (node (lf 117108525703317) (lf 7896017198347805163550) (lf 117108525703317) (lf 117108525703317)) (node (lf 8523341871) (lf 945847192018108454) (lf 8523341871) (lf 8523341871)) (node (lf 15503777959) (lf 8781596032871411892274) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 14966579351) (lf 7822320302841473335342) (lf 14966579351) (lf 14966579351)) (node (lf 51132458688525) (lf 17248911434) (lf 51132458688525) (lf 51132458688525)) (lf 136905641320661) (lf 9371729694952907980816)) (node (node (lf 104465417232550) (lf 9372026955618059157562) (lf 104465417232550) (lf 104465417232550)) (node (lf 1098999269854716052) (lf 891794094777597966) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 139105067180253) (lf 6862972505321892069400))) (node (node (node (lf 79791760605864921497911300) (lf 7527082315773431414812) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416639145) (lf 1318926) (lf 12416639145) (lf 12416639145)) (node (lf 14832738461) (lf 9076599807470062682134) (lf 14832738461) (lf 14832738461)) (lf 3326251)) (node (node (lf 84023517546404981246148614) (lf 7379481348182792060968) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564857) (lf 141301337702442) (lf 1564857) (lf 1564857)) (node (lf 139104127639725) (lf 16509747274) (lf 139104127639725) (lf 139104127639725)) (lf 3342711)) (node (node (lf 1474732) (lf 7379517383576880857140) (lf 1474732) (lf 1474732)) (node (lf 1071978771065200838) (lf 801715503818178568) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 1684415537923153974) (lf 9372062961325334003728)) (node (node (lf 1466419) (lf 9372026965513663807564) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 135247849406478) (lf 119311441748167) (lf 119311441748167)) (lf 140204578824383) (lf 8043591147639215128600))) (node (node (node (lf 9887797121270329483268) (lf 9298059818845317169180) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819325107) (lf 141297176625172) (lf 12819325107) (lf 12819325107)) (node (lf 17114587351) (lf 108862791794726) (lf 17114587351) (lf 17114587351)) (lf 3408193)) (node (node (lf 119307280507029) (lf 7822257249148155150376) (lf 119307280507029) (lf 119307280507029)) (node (lf 47834058006599) (lf 1157555958064201778) (lf 47834058006599) (lf 47834058006599)) (node (lf 1648386740299874350) (lf 137455463252086) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3383707)) (node (node (lf 126456052433063) (lf 7896161325630509187124) (lf 126456052433063) (lf 126456052433063)) (node (lf 16174948553) (lf 9127411720) (lf 16174948553) (lf 16174948553)) (lf 2039929) (lf 6641539518842936737816)) (node (node (lf 1387141674337476628) (lf 9298140915524447191126) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1777753) (lf 16778215438) (lf 1777753) (lf 1777753)) (lf 3195139) (lf 7600959361861928157208))) (node (node (node (lf 936845490254913672) (lf 6641584558137745408030) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12685107381) (lf 891801246972297238) (lf 12685107381) (lf 12685107381)) (node (lf 1810593) (lf 1998890) (lf 1810593) (lf 1810593)) (lf 3457357)) (node (node (lf 1794235) (lf 7600842279266732589100) (lf 1794235) (lf 1794235)) (node (lf 5436416009) (lf 1998881) (lf 5436416009) (lf 5436416009)) (lf 132507192107185) (lf 7526983229984559317008)) (node (node (lf 26941055131661) (lf 9371900852629469298742) (lf 26941055131661) (lf 26941055131661)) (node (lf 133055538430163) (lf 344076) (lf 133055538430163) (lf 133055538430163)) (lf 139105067229403) (lf 6862945483724127797272)) (node (node (lf 31339772796951) (lf 88519813447688) (lf 31339772796951) (lf 31339772796951)) (node (lf 16711885001) (lf 801722100888190996) (lf 16711885001) (lf 16711885001)) (lf 3211529) (lf 9298086838244058185752)))) (node (node (node (node (lf 2617434119) (lf 6420223628153316507676) (lf 2617434119) (lf 2617434119)) (node (lf 135801968320663) (lf 115459526115340) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 1098993767732101140) (lf 6241820701) (lf 6241820701)) (lf 3359007)) (node (node (lf 116560313385109) (lf 7896044219945569435678) (lf 116560313385109) (lf 116560313385109)) (node (lf 12819325087) (lf 1107976778603741222) (lf 12819325087) (lf 12819325087)) (node (lf 925737) (lf 9076870038840868192306) (lf 925737) (lf 925737)) (lf 3490145)) (node (node (lf 270365) (lf 9371846805035894243374) (lf 270365) (lf 270365)) (node (lf 129757137731789) (lf 135250735710282) (lf 129757137731789) (lf 129757137731789)) (lf 139104933028021) (lf 7600878292670588829712)) (node (node (lf 1071961176731410598) (lf 9150512912042392404040) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 65426915254343) (lf 801723200399654926) (lf 65426915254343) (lf 65426915254343)) (lf 9445872513900345131196) (lf 7822203197156533583896))) (node (node (node (lf 92369178460297) (lf 9371756723147742019612) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416622745) (lf 115459526115342) (lf 12416622745) (lf 12416622745)) (node (lf 8523604059) (lf 15838920726) (lf 8523604059) (lf 8523604059)) (lf 3506477)) (node (node (lf 100066162573463) (lf 9371729708147047514152) (lf 100066162573463) (lf 100066162573463)) (node (lf 1548473) (lf 135250735710250) (lf 1548473) (lf 1548473)) (node (lf 1135039063399416012) (lf 16376283218) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3219847)) (node (node (lf 1324087980348211239) (lf 9371765743541136310324) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 130856783569094) (lf 891787497707782152) (lf 130856783569094) (lf 130856783569094)) (lf 136905775538359) (lf 6715317487938654404632)) (node (node (lf 1378133375436873746) (lf 9298140911126400680014) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 135804250415255) (lf 97861501337614) (lf 135804250415255) (lf 135804250415255)) (lf 9445881521099197104318) (lf 7379517368183718068248))) (node (node (node (lf 43433863536647) (lf 9298077833243826683932) (lf 43433863536647) (lf 43433863536647)) (node (lf 1126004373065261234) (lf 17248190484) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17114587295) (lf 130853024677926) (lf 17114587295) (lf 17114587295)) (lf 3162439)) (node (node (lf 7969822190145161576596) (lf 7822320299542938452008) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 118211393167559) (lf 13288128545) (lf 118211393167559) (lf 118211393167559)) (node (lf 132507191861423) (lf 1099009164250562630) (lf 132507191861423) (lf 132507191861423)) (lf 3539327)) (node (node (lf 12416524455) (lf 9298122882434240004148) (lf 12416524455) (lf 12416524455)) (node (lf 1728595) (lf 135249057988616) (lf 1728595) (lf 1728595)) (lf 1153058410315284664) (lf 7526983234382605828120)) (node (node (lf 103915996995733) (lf 9372081028500401651824) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973401625) (lf 1126008766681628686) (lf 5973401625) (lf 5973401625)) (lf 3260675) (lf 9150485864056349065240))) (node (node (node (lf 3422740499) (lf 7895963155152276619294) (lf 3422740499) (lf 3422740499)) (node (lf 12685058221) (lf 1071945232067444758) (lf 12685058221) (lf 12685058221)) (node (lf 2105553) (lf 108863597101106) (lf 2105553) (lf 2105553)) (lf 3227987)) (node (node (lf 10478164982626875768844) (lf 8855364991469339918380) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 118761216090310) (lf 17248993398) (lf 118761216090310) (lf 118761216090310)) (lf 16577896691) (lf 7895963147455695224848)) (node (node (lf 15906250925) (lf 7822320309438543102010) (lf 15906250925) (lf 15906250925)) (node (lf 51132995624981) (lf 606220) (lf 51132995624981) (lf 51132995624981)) (lf 9372081034555501134010) (lf 7822176175558769311768)) (node (node (lf 30239992635415) (lf 10804641804) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 97866467393556) (lf 51133398278219) (lf 51133398278219)) (lf 3244303) (lf 9298113859841822457880))))) (node (node (node (node (node (lf 141838207991812) (lf 9371909843336049639448) (lf 141838207991812) (lf 141838207991812)) (node (lf 93696104730989123407855638) (lf 91270269943820) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853203) (lf 9932718100) (lf 14832853203) (lf 14832853203)) (lf 3277079)) (node (node (lf 29139004497941) (lf 7600842271570151194654) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091037) (lf 801732003941990438) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 16376021042) (lf 1990891) (lf 1990891)) (lf 3424597)) (node (node (lf 14832345237) (lf 9371765740242601426990) (lf 14832345237) (lf 14832345237)) (node (lf 118761216090248) (lf 945864784204152902) (lf 118761216090248) (lf 118761216090248)) (lf 16577880275) (lf 6715398548333900709904)) (node (node (lf 25841409253391) (lf 8043708259921224646714) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311307530389) (lf 16509747212) (lf 119311307530389) (lf 119311307530389)) (lf 2072701) (lf 9297915701458217795608))) (node (node (node (lf 22541129293829) (lf 9371720694350722990108) (lf 22541129293829) (lf 22541129293829)) (node (lf 1515577) (lf 88520752545806) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 7305658333195195957270) (lf 14832853197) (lf 14832853197)) (lf 3260711)) (node (node (lf 30238650343447) (lf 9150485867354883948574) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 1318954) (lf 12819226783) (lf 12819226783)) (node (lf 7583899689) (lf 16376184902) (lf 7583899689) (lf 7583899689)) (lf 3285391)) (node (node (lf 1319065) (lf 9298086850338686091310) (lf 1319065) (lf 1319065)) (node (lf 61028197556295) (lf 141303218012270) (lf 61028197556295) (lf 61028197556295)) (lf 1135041812513849524) (lf 7600977371862391160848)) (node (node (lf 11879702673) (lf 9372062992111659581512) (lf 11879702673) (lf 11879702673)) (node (lf 47834326425623) (lf 1107967979624251406) (lf 47834326425623) (lf 47834326425623)) (lf 69827243729007) (lf 9371729699350954491928))) (node (node (node (lf 15944059559941) (lf 9297978754052024352796) (lf 15944059559941) (lf 15944059559941)) (node (lf 1531963) (lf 135250735710222) (lf 1531963) (lf 1531963)) (node (lf 6375989279) (lf 7748524306153106620438) (lf 6375989279) (lf 6375989279)) (lf 3326259)) (node (node (lf 1253401) (lf 8043591156435308150824) (lf 1253401) (lf 1253401)) (node (lf 1515681) (lf 11946696754) (lf 1515681) (lf 1515681)) (node (lf 1957999) (lf 16510713974) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 127005338443943) (lf 9371846808334429126708) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027448525) (lf 1098959682065825800) (lf 14027448525) (lf 14027448525)) (lf 135805189939383) (lf 7822122132363240767512)) (node (node (lf 1089973376620331187) (lf 9372081009808703979598) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 135804116066455) (lf 13288128526) (lf 135804116066455) (lf 135804116066455)) (lf 1056889) (lf 9150404799263056248856))) (node (node (node (lf 1187857) (lf 9298113862040845713436) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 1107974028952256532) (lf 8389107771) (lf 8389107771)) (node (lf 1827033) (lf 945853783786012714) (lf 1827033) (lf 1827033)) (lf 3342663)) (node (node (lf 14698143901) (lf 9371846801737359360040) (lf 14698143901) (lf 14698143901)) (node (lf 117661570236615) (lf 14093533217) (lf 117661570236615) (lf 117661570236615)) (lf 9372026984762366017710) (lf 5829873768000938803216)) (node (node (lf 32438747504683) (lf 7822257256844736544822) (lf 32438747504683) (lf 32438747504683)) (node (lf 1522266157846519826) (lf 747678904554258444) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 69827377979483) (lf 8855148807692109463576)) (node (node (lf 16443187381) (lf 725162012505718792) (lf 16443187381) (lf 16443187381)) (node (lf 14564384981) (lf 675621310784782356) (lf 14564384981) (lf 14564384981)) (lf 3416479) (lf 8043699234030272217112)))) (node (node (node (node (lf 1006706695) (lf 9372080980121890029592) (lf 1006706695) (lf 1006706695)) (node (lf 135802102669479) (lf 141299189956620) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021967399051474) (lf 16375775252) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3522841)) (node (node (lf 46732801187861) (lf 6715425577628246376478) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341883) (lf 17248337958) (lf 8523341883) (lf 8523341883)) (node (lf 16040911015) (lf 8781541989675883348018) (lf 16040911015) (lf 16040911015)) (lf 3539287)) (node (node (lf 52228882882575) (lf 9371783754641110941742) (lf 52228882882575) (lf 52228882882575)) (node (lf 181425459019851) (lf 1126008769299300422) (lf 181425459019851) (lf 181425459019851)) (lf 16309182643) (lf 7895990169053459496976)) (node (node (lf 61026049777679) (lf 7896161328929044070458) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771093) (lf 675621309442588686) (lf 134704738771093) (lf 134704738771093)) (lf 1711438235534327868) (lf 7600833261072361553944))) (node (node (node (lf 40133852274697) (lf 6715425576528734748700) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825639449) (lf 10804871182) (lf 3825639449) (lf 3825639449)) (node (lf 16980353237) (lf 9224119716864478986262) (lf 16980353237) (lf 16980353237)) (lf 3244331)) (node (node (lf 47832447049751) (lf 9371873817837565493278) (lf 47832447049751) (lf 47832447049751)) (node (lf 499745) (lf 10805133354) (lf 499745) (lf 499745)) (node (lf 16846282987) (lf 1933386) (lf 16846282987) (lf 16846282987)) (lf 3252619)) (node (node (lf 12081004712) (lf 9150666020136072118318) (lf 12081004712) (lf 12081004712)) (node (lf 100949364644900102929465358) (lf 1108016361022341230) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69827109511223) (lf 9371873810140984098832)) (node (node (lf 16174686381) (lf 9371900864724097204300) (lf 16174686381) (lf 16174686381)) (node (lf 65426780905495) (lf 4966400014) (lf 65426780905495) (lf 65426780905495)) (lf 115457138711701987074490430) (lf 7600869289869380583448))) (node (node (node (lf 42334217707533) (lf 9371783744745506291740) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685107379) (lf 747686058761961492) (lf 12685107379) (lf 12685107379)) (node (lf 17114587355) (lf 11140415526) (lf 17114587355) (lf 17114587355)) (lf 3359035)) (node (node (lf 84628054252200188107210760) (lf 8043600163634562908200) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105505) (lf 141299190153266) (lf 2105505) (lf 2105505)) (node (lf 69826438094895) (lf 137454926381166) (lf 69826438094895) (lf 69826438094895)) (lf 3506557)) (node (node (lf 1035927981531660455) (lf 9298077846437966217268) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027432137) (lf 9127149576) (lf 14027432137) (lf 14027432137)) (lf 9150697582724241866934) (lf 6198817661073102192664)) (node (node (lf 1482805) (lf 9298140914424935563348) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 15972810766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105593) (lf 7822257240352062128152))) (node (node (node (lf 44531361882121) (lf 9372062967922403770396) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094009373) (lf 801729254424723478) (lf 4094009373) (lf 4094009373)) (node (lf 1810649) (lf 14093533226) (lf 1810649) (lf 1810649)) (lf 3293515)) (node (node (lf 1532063) (lf 9150512894450206359592) (lf 1532063) (lf 1532063)) (node (lf 1646665) (lf 2105580) (lf 1646665) (lf 1646665)) (lf 9372022478413690945710) (lf 9371648630159615164432)) (node (node (lf 163831125213227) (lf 9150485880549023481910) (lf 163831125213227) (lf 163831125213227)) (node (lf 1089990970954121427) (lf 134150350864396) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1702429936701104186) (lf 6420223625954293252120)) (node (node (lf 9002857885867424759956) (lf 10805641224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368585) (lf 9224047658170929299476) (lf 14564368585) (lf 14564368585)) (lf 3547567) (lf 7896134288639582126104)))) (node (node (node (node (lf 1543626759) (lf 7526983236581629083676) (lf 1543626759) (lf 1543626759)) (node (lf 135801968418967) (lf 2105356) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241869853) (lf 945837291111792660) (lf 6241869853) (lf 6241869853)) (lf 3473693)) (node (node (lf 117110136348821) (lf 7600878300367170224158) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341855) (lf 1157540564095877158) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720617126) (lf 1071986465632534578) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375457)) (node (node (lf 999903581619609750) (lf 7896107279136445759534) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1495245659191222284) (lf 130852689133642) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 136905641320629) (lf 7379508356586416799760)) (node (node (lf 1071961176731410598) (lf 9371864833728054919240) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761367) (lf 945837291111350286) (lf 1761367) (lf 1761367)) (lf 139105067180221) (lf 7379481339386699038744))) (node (node (node (lf 79791760605869319544422404) (lf 7822230220953321111580) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416639129) (lf 2105358) (lf 12416639129) (lf 12416639129)) (node (lf 16980353181) (lf 108861718052886) (lf 16980353181) (lf 16980353181)) (lf 3391789)) (node (node (lf 84023517546408279781031942) (lf 7600842277067709333544) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564849) (lf 130852689133610) (lf 1564849) (lf 1564849)) (node (lf 139104396091597) (lf 16778215498) (lf 139104396091597) (lf 139104396091597)) (lf 3408249)) (node (node (lf 1368103) (lf 7527091336166825705524) (lf 1368103) (lf 1368103)) (node (lf 122059751022790) (lf 9126903816) (lf 122059751022790) (lf 122059751022790)) (lf 1684412239320891446) (lf 6198808653873847435288)) (node (node (lf 32439284441139) (lf 9372062994310682837068) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748119) (lf 137447141097486) (lf 119311441748119) (lf 119311441748119)) (lf 140204578693311) (lf 9297969744653746339864))) (node (node (node (lf 25840603766799) (lf 9371846795140289593372) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001528610995) (lf 801729254290505748) (lf 138001528610995) (lf 138001528610995)) (node (lf 14967038111) (lf 11140677670) (lf 14967038111) (lf 14967038111)) (lf 3506497)) (node (node (lf 101715094446217) (lf 7896044225443127574568) (lf 101715094446217) (lf 101715094446217)) (node (lf 1468216364308684806) (lf 134152365285426) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 140203907735783) (lf 134153706750022) (lf 140203907735783) (lf 140203907735783)) (lf 3408255)) (node (node (lf 1384489) (lf 9298113875234985246772) (lf 1384489) (lf 1384489)) (node (lf 14027399313) (lf 115457848393736) (lf 14027399313) (lf 14027399313)) (lf 13872528070710259286072) (lf 6715326495137909162008)) (node (node (lf 12416622771) (lf 9372081014206750490710) (lf 12416622771) (lf 12416622771)) (node (lf 5973401685) (lf 108856617779214) (lf 5973401685) (lf 5973401685)) (lf 3219847) (lf 7822320290746845429784))) (node (node (node (lf 1543675923) (lf 6715371534432717832222) (lf 1543675923) (lf 1543675923)) (node (lf 12685107373) (lf 88520752971798) (lf 12685107373) (lf 12685107373)) (node (lf 1777873) (lf 16509747242) (lf 1777873) (lf 1777873)) (lf 3490125)) (node (node (lf 119859250970780) (lf 7379535393577343860780) (lf 119859250970780) (lf 119859250970780)) (node (lf 5973286921) (lf 1999009) (lf 5973286921) (lf 5973286921)) (lf 1153054011731837136) (lf 7895918111459421437968)) (node (node (lf 33538124898317) (lf 9150548930943806783542) (lf 33538124898317) (lf 33538124898317)) (node (lf 133055538446547) (lf 11945787404) (lf 133055538446547) (lf 133055538446547)) (lf 139105067229371) (lf 7379454317788934766616)) (node (node (lf 65424767508503) (lf 945844441561317384) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564270233) (lf 9932455956) (lf 14564270233) (lf 14564270233)) (lf 3326217) (lf 9371873814539030609944)))) (node (node (node (node (lf 4764917767) (lf 7379454319987958022172) (lf 4764917767) (lf 4764917767)) (node (lf 7010591510958326464662) (lf 17248911372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369933) (lf 9224317874148572020756) (lf 8389369933) (lf 8389369933)) (lf 3522847)) (node (node (lf 116560313417877) (lf 7600959365160463040542) (lf 116560313417877) (lf 116560313417877)) (node (lf 17114325179) (lf 1125991177113255974) (lf 17114325179) (lf 17114325179)) (node (lf 991305) (lf 13288161350) (lf 991305) (lf 991305)) (lf 3514795)) (node (node (lf 270361) (lf 9371864819434403758126) (lf 270361) (lf 270361)) (node (lf 15839494349) (lf 141303753916490) (lf 15839494349) (lf 15839494349)) (lf 136905641074869) (lf 7896026197850478526480)) (node (node (lf 130854635823270) (lf 9371873840927309676616) (lf 130854635823270) (lf 130854635823270)) (node (lf 52232641470535) (lf 10066509838) (lf 52232641470535) (lf 52232641470535)) (lf 9445872513900345000124) (lf 7895990173451506008088))) (node (node (node (lf 109961364504713) (lf 6863008536317934354460) (lf 109961364504713) (lf 109961364504713)) (node (lf 16711622837) (lf 15839010830) (lf 16711622837) (lf 16711622837)) (node (lf 6376087583) (lf 130851950936086) (lf 6376087583) (lf 6376087583)) (lf 3195187)) (node (node (lf 117658348617879) (lf 7379508369780556333096) (lf 117658348617879) (lf 117658348617879)) (node (lf 1548465) (lf 141303753916458) (lf 1548465) (lf 1548465)) (node (lf 1135039063399415980) (lf 135254024044626) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3244411)) (node (node (lf 1324083581899038726) (lf 7822320306140008218676) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 7583965263) (lf 945830694041534472) (lf 7583965263) (lf 7583965263)) (lf 140204310421687) (lf 6862891440528599253016)) (node (node (lf 102816619602099) (lf 9371927887421373104206) (lf 102816619602099) (lf 102816619602099)) (node (lf 122609976631495) (lf 945853783786012686) (lf 122609976631495) (lf 122609976631495)) (lf 9445881518900173848766) (lf 7600878297068635340824))) (node (node (node (lf 43433863667727) (lf 9371864809538799108124) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548349) (lf 891801246838079508) (lf 1548349) (lf 1548349)) (node (lf 778321) (lf 16375922726) (lf 778321) (lf 778321)) (lf 3211591)) (node (node (lf 7969822190145161576584) (lf 7896107275837910876200) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 127007486189767) (lf 13288874054) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203773485263) (lf 1108019662845558866) (lf 140203773485263) (lf 140203773485263)) (lf 6715299469142098378768)) (node (node (lf 11342766217) (lf 9371909858729212428340) (lf 11342766217) (lf 11342766217)) (node (lf 50033618231379) (lf 137448081276936) (lf 50033618231379) (lf 50033618231379)) (lf 9445854497302812229816) (lf 7600770210677578252312)) (node (node (lf 12148170901) (lf 9372081032898448162936) (lf 12148170901) (lf 12148170901)) (node (lf 5973385289) (lf 15838298126) (lf 5973385289) (lf 5973385289)) (lf 3293443) (lf 9298059816646293913624))) (node (node (node (lf 5570224147) (lf 9150341752166807830558) (lf 5570224147) (lf 5570224147)) (node (lf 12685058205) (lf 1107974029086474262) (lf 12685058205) (lf 12685058205)) (node (lf 1712289) (lf 11945984050) (lf 1712289) (lf 1712289)) (lf 3277139)) (node (node (lf 10478164998020239958036) (lf 7379508373079091216430) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 972891882211819656) (lf 16778215457) (lf 972891882211819656) (lf 972891882211819656)) (lf 16846332147) (lf 9371702673355143708688)) (node (node (lf 15906349229) (lf 7896107285733515526202) (lf 15906349229) (lf 15906349229)) (node (lf 1531274456747122770) (lf 14093533196) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 9372081034555501002938) (lf 7895963151853741735960)) (node (node (lf 65424633258023) (lf 88520618311692) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232909905995) (lf 801722102498869268) (lf 52232909905995) (lf 52232909905995)) (lf 3293455) (lf 9371900836136794882072))))))
set_option maxRecDepth 524288 in
private def p22522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116c22b846b08d2119c06d8029004a008c05885c3101a074c3f040b18146048c08b846b1166117422d845708a210e406d810b00520094013806b0242002c0048023118602c46be88c70306069431b814503e20772058c8cf00460024005806b004a028c06d88b30246045c2358d6508ba116c22b846908ce10e40858121000600040bc81f10162180c2eb863f0f1e069439c878b04de03ec30b85eb0c7605ea3c7c2d103d2073c00580090006076c0dc8b6882f3359409088d1034a35dc39c878b110209bc07d86110c26185c2f885e70bd61b4c32a863b0f1e05e2468c2d104be07a40ed885316d2195e0908d770e72220407d829303ea195a467c0230012002c03580250052028c06d88b31186048c08b846b08ba116c22b845108d2119c21c810b004e048446781f103a635f40c181a50c6e05140eec13b05a207745b348cf918e158c18285610a2e232e2488552918f1f643a087db0fc21f2c3de8533082e0a3c2b680fd0b5623166c086109187048c08b845d08b6115c235846908ce10e4090827505a206ac0d28d7d1aee1ce40e9878b04de03ec30886130c2e17c42f385eb0da6195431d81790f1e22040df8223043e097424985050a911e3e1498d7b1a760ac40c6822d0f451e2e3c5805b0f1d20362e185c71019230612581bc9167002400580db01c9214e0ca814705da0c1228dc51b0b3d20a62e180e68c6f051410f41d3860a34fc2b040e78f7a1eac2ab87ca81cb02645b540db8246028c014802700d601b4090800b0012008c0738227056a0b1411e8241046e091408b846708a2115c22d845d01b618dc0e980e5012a20a44298557119e233441288ca90a7235c46c882511a920a646388c3104a23120e9c0270c6e01ac005800903a620860ca819b091e054a31bc5c30b8e23c21d6c3db04050e066838602852b03f40fdc4630c261b2c34c41d382420e041d6826b01f6184c30a85e70bd2195432582b103a607ec468829511650eb6410805b10390e06458805b1181039e09180a301b235441ea846707e60fdc1fc83ed022e0a2c14e82a3054e0aac31b80e7012620a442983810b86171c4d3438191a610441c08941075a25aa469c943075a25b2429c9a1127e25a42e383ac9053260c2e3897d12fe2604412c411070118de145863711a6238c464881f04ca171c11686b78cae03ea31bc09f05161adc414884110ae214c42585c3045a04ac412826302ce0ac40bc86550d9618da35bc6b701f6185430b85e90bd61a1c31d812b11ee10741c148f791f225f448a816702f11ade132826f025623da1c0c43b0701155e14683ac8407171c0ea86490bce195435b82b10406155a1c0c3d706be118c1c086858d321b2c342469d8bda1a742314d8785361d6414582a105521d5c3b6869f8b860eb231ec4190c7919de14181348c7b05ec18b863d0d3e19da6c2c2290a660ac469d8d838ca6360636a86d29aff09b411886389afb1e5c02d87d49af714bc2998802875b098411481b705620eb40e94d798d9619226bbc7a700b61fda440c79300b61efa3a2c79100b61eba39cc73900b61d1231cc1d505620eb632486cb0ca909a62e383830d0a179c34c86b708c60eb42ab418b835606944408d5904d20754324864b0bce17a432a86390562062c0bc4d7587ea15826b9c4ad0985095e12b82110a1a07326b8c4ad098135a61358d689adf049c6a8847905a135b635c864a9ad714142444d69836e0a34230c46103a5359e24a84889acb09f40d582d09ac7049c06c4a51895a12223cac7cd00b61e5243cc87904821d6232bc619056217b432b4a4f949e29441684d618f0e037c4724aa395462a841684d5f8b6a139a542ca83150a0b426aec1e51ab705740994d558132355404f4d59910a037c3a94d578d4e18c26aac3f31aa1354e0ef809894ab294c52a82d099f70c2c67d816e81bf049c1fb80de9aa3049c06f45fb8bf61af43344d4f8cd619f26a6cce50cd1345668a83669a9712342444d4980ca18942d7c6af0bf90e8e2e184430b5d0e6e1d1839b08c5351e24584889a8b197c2eb86690615350e2d8848b0aa5350625784889a7f12441764d3d8b8611142d74d3b8b8616ba69cc67d0d7f1abc35f4d378a121222345c6d50d1534d667d830c9a6718b40b64d319a5a05b2697c6351a5b34043164d2b83da04d2230c6490c96179c2f486550c2a0ac423081028277000c000813b016234a631386078d4e181a4e3c5d10b9a172c4e384cb138528c60c4818f1461199634a86649a4f0c3c67d81708c6b061c0b845e58bca18d2692c6330bc3001c2efc5e10bbd33d667a82d69a4717943154d218c560b6c68fc5e50ccd347635e85fa8c47188c0a14d1b8786031268cc3671a2f0b6c68ac65f0d7a19ea335c6af0cd5344e0ff81bc92f312644bc46818d2a1a02688c6a70cfd343e01081409a1b0d9c0de8d0b8d021a543224d098032063c0a14d078d7a18fa311c6230bae18fc0de4d058d4e190a681c0070cd61abc2ec4d0199ca04fa67fc5cf0b9a07842914cfd8cde0c3a67dc6330cdf1a543374cf9864e33de18782db19eb33b43344cf38b9e172c1e0854899e317442e5892b125a13241874cef8c6605c2676c6bd0cbd18be357862e99d70f0c1bb4ce98286339e3168ce58d7a188a671c32705b53386193830e952f00840a14a7b810201f454b821d14f5) (ReplayFast.packedGroup 6 0x1d6403282790bfa0b442ed85cd0c0a1dac059826d075919d60d2814502c9099611885c7024a155c3ac827905a2172c2e685d10eda1dac3b382930a5e09b426482651a7918de09285cf0cee0b4230bc0a30bd704842a883f307d20fd41f787630ed21d842e3858b904a03ac3b243f386920c1a1cdc5ab0b160bfe36986d50d8d062e130856d073503f61a482dd05fd03b609280a3024203646a880df012602541ea846f08ee0fe41f680ed00ae04340c581a50c2e05e41f980fd045208c44b74179854205140bc863681fb0fcc2f580fd0b8e2694057896e8c2f09e414d8d6e8bd72594057897e87e724d405789408317048448a891711fe246c118826908320c6448840ed814635441f683f9024a036404a809301be228c4508891114e041411885c7031620946b788a5051603b444d80fd84c218e2072c0b100520094013806b0242002c00480e5044e03f42f5877710f6207c11e8245021a22fc1f988e28bd7089c11d824104861eac3ad87410bd61f7207ec0e5058a0ad411380b1004a009c03581210016002407e86170e9e1cdc02b810d00b21dbc3bd864f0d6e09ac3b882331041193e1a482c9058a170c2e487890f06138c27c4617858a0ad4113823d046e091441081210c2e015c08688b1103a0fcc45d4617902221d443f887710e609ac2e382910d6d03f6005800901fa2daa301c2c5056a05740ca45eb821a0fce13585c70d6d0a5602d80590ea503f6072824104760262072c0b1014600a4012802700da048400580090046039407e877710f6207c6a8810f07aa0fcc1fc88dd11c610742e3829481fb039405880a3004a009c03681210016002401180df0e9e01643bd80fd16d5114614d82d0849b13fc24440fd8692028c06f87370136175c3bc842101fa185c2f58675062d03ee0d1818081cb02c4014802500d604840058009049a03943ad874100ae043408780590f2e1f543018a03140227fc07d82b308a103ee0d280fb0c9e0b443c68277032a051407346038e82026432782b305760aa414d82a10c05193e07d81f481cb002c00480e516d5077632f82d881cb193c15d82b9049a02c401480250046026c1f781dd053603dc21280e5069204ee226848081cb093404d80b10c9e008c0048025005203940ee829b01ee1094150818307de009c0f681df16ee0e4409d836916e6051c176830283bb0fbc15d82b9014615441a481dd01ee1134212848083bb0fbc15b829903b915462a8851a8c9f193c005865780122daa327c0e5049a02c401480250012008c32b864e8d23112c2404657834a195a327c09b01461544327851a8caf07a431d464f86920fbc183463b9426285c168461188d611b416845d7885a0c62137c44d069209ba27dc5d109f5154602d80591ab10396126800b001203922a6c2a905360a842eb451b8ebe015c3cd44618caa0ac2228c2a905360a8430185d6827707f409d80590f7d09be0b28193067507de05787be81f7069413780fb0c22184c2f885e70da619540ca819b028a131c27187bd0fc2170c69d81f705610f6e3ab80570f25093605880a300520024011812701b23544233847707e60fdc1fc83ed07b60934228809f01b60a840bd82e703be2ddc5c38b7d16f608041d7832912e5093601180a31aa20fb41fb847708ce02c4014824d034a114406d424d824e03646a883f304990f6e05183db1aa20fb41fb847708ce114619b833b0873123417543db814635441fb83f3024e036406d81a5055209366b781e9013d036e06d805b00b2221206dc89f00ae244a058c029004a009c035806d0016002401180db0162038c126439b8b5609966c182b0849b028c09182b5022e117422b845108ca10e416482bd0242093439b87890f021dfc2e18417104a03f43be86110c2617c42f386910d32118c1cd83db08061e142b285670a361e1a126c0a302460ad408b845d08b6115c2348467044e048411d823504862034126826501de175a132c2c5056a214a126c1211aee1ce43a2888104d60a4c32b846083eb04ac3c640b181c602c20e9c17b170d041e0838b6a816302c415582a705460a7415d828b01b6048c0148025004e01ac090800b0012074c3bb87370f121dd43b9876f0b86099402d80fb0ef61844309845b069217c42f3864f0caa0ac411681f50f0a09341fa856d0ad212043c084290f0d074e05882ab054e0a8c14e82bb056e0acc14580db005200940358121001600240e986030a9a0aac15382a3053a0aec14585508c071d043f087cb0f7a170c13280fb0c22184c2f885e70c9e1954158822d03ea1f7412685650ada15a43ed87df0a3a10a42cf454d8a9a0fbc005800901362daa2a8c121110235f46bb87950e72170c13280fb0cae184c2f38655056208b42a883f50ac607b40f08b688aa31fcc02d87a283a702c415582a705460a7415b80db005200940358121001600240e985510baf20a43f04551801600242a683ef01422daa2a6c02303bb0d2418282df02aa05920e9c12111021e5439c8745045235a2058c0e3016105ee2a684850aa105e61128509039502c60518123022e117422b845108d6119421c80db004a009c03681210016002445980b10e6e1e243c0877f0b86105c41280fd0efa184430985f10bce1a4434c846307360f6c20187850aca15b42b3851f0eea1e1c13a859e8163028c091811708ba)) (q (ReplayFast.packedGroup 6 0x7de36586c883eb17bc30741d38b96173c4bd85d112f1062e5988abb04962b620bdc4ed090613aa0bcc50d04b607320a3c50319fd04ee125812d81023432087c5d10b9a12ac25e410d86ce041e003867f0d4e1772081c48d05d903f623e8479060d03b601a862101cf1aec2f940e58c56347c16c40b187860bb2049c40106c901b61488229056101ae0fd8102805300a4012802700d601b4090800b004602c40728093044e0b2406c80e70e9e1ddc02b810d021e01643b7877b0c9e0d2407e877d01da0f5423783e907ea1dfc3c2826908320c643bc40fd86920b24092843107de120409d845908a61e043c4877f015e1dcc11c82330f0a1dc4296818b01d21dd2073c603046a036414a83db0a36039c02b80af0f2e1e7c1f480fc81cf036411a83db048608ec09087550ed2171c2ab80e910f103661208095847a04ca049c0e50162028c0148025004e01ac03681210016008c07380930e9e1ddc02b810d021e01643b7877b012a03642e085cd0b9e35843c281f704e21df206cc0d9020e1df407683e90efe20940758780820f09fc1a4812508620fbc24084530efe02bc3b982a105a2068c098409581461dc404a85c10b9a173c6b08d7f0f0902563b887770692049405180d9012a1df407683d508ce0fa41fa877f0f0a02bc118877304d20a8420d8787050e0b4419b833b05be13840c88489044a142410f40ed8efa0d2409d80fd0f0220943bf40958eee0fbc04a40d98692170c2e487890f06138c0d484f8812b1ddc1a4812508621204229877f015e1dcc150867701d9024e09280a3024203646a880df012602541ea847907f20fb443d88bf11ba238c46f8057046202bc45a82691192106c15088e5050e03b616881a30259039e07281250162028c014802500d601b4090800b0012008c07681470eb6015c086810f00b21e5c3ea81a501ce09fc0bc82d1020e0aa414d82a107aa1f843e587bd015e1f641f383eb0fae1f74297826f01d61f6a0bcc5c10b9a173c3ef87dd14ba025c13887d6820f09fc0d2812505a20aa414d82a10fc21f2c3de80af0fb2114c08387dd0a5e097c3eb83e104de1f6c0bd813a820f1f2c09281790fae041c240817b868e1f4c0fa82630c7905e613f80970a3e07bc2af85090399039e0d281250f56153407382d10b8217342e787df1afe1f72073c279050e1f7c2e2817901cd051e0118009001601b40358025005202c407280ed024a028c090820304fe074c086810f028e0f5423c83e907ea0fbc0bd81a505a20aa414d82a1088a08b43e188070fa235ec13780eb100108b615482a1101a03ac1cd417b80ae04843cf87a30f3a171c41280eb0f41051e02c810f021a048411681470b8217342e781f702f603f43f987f50fda09c61f0827082f719d42e785cb02f611443e188071af6288a228c5cf0b9602bc3e4869f0f8d11163e080af0ff107de04b8a5c828f069413f812505a20aa414d82a1028e20340fb80fd0fee1f343df87f30a5e097c3f683e104de1fc4215844b09020d3c3f1841907e7118c34c85e70ce60c5a0fbc27f024a069416882a905360a840a3880d03ee0d2409d825f07361f0c40188070fa21fe440083e11af609ba1cdc0af0f8220943e241478ac6147c0a385610a3a03f429587f50fee1f343f685c5073508b60878057014604842a880fd0f3e097c3ce83d7045a17042e687a504e3106c132c4630d0a0e0a116c34902761e8441285c50b8e1e943d1851d0ac5074e13f8125024217ac0d286750eae08b423c83e907ea0b443b18769055214c40e9422d845a0fcc3af422d8cea1d5c13285c10b9617342e785d10eda1dac3b48767088a0a4c116852f099234ec36985f10ca60ac4138812b0ea1099633a8757034a09fc09282d105160aa414d876d0eb21114132858b0ed214bc12f876107c21144137876508561a42137c5c3082215b4231826f0b55162e2e185630a3e158428e87610a561dac1cdc2670ad2106c1cd426584fe04940d282d105521db42e186750eae1d8c299814702f609942c5876088a311142e1834f06aa1d743b3841909920eb62318d3b04df360434b4265812e30420a3c1a50ac6145c2b08165028e154a12fc27f024a10c404b81088277049409d420380460024005806d00d6009401480b101ca03b40908265021a043c02c85db075a0f5423c83e907ea0fbc30281f70cea0694092826f0f86200c11485c70aae080c3e8825f08a109be0d28125015e1f1c3e085c70c6e2094168826f0f8907de3f7867503ed0eb60d28617075a0d242fe80fd0cea049431c87c31006171c2ab87d104f20a6c16885cb02f6201c2978a228c7302bc3e386370c72172c3e4817b0d3f14b45114639824a0b44154829b0f921eec296818b0f8a04ee215813a8c6f08c42e3825f0c710eb60d281250cea1efc114869f0c6e1fcc2e385570f9a09e416885cd075a1fd234fc2a905361fdc34f87cc8c2f1ebc07e86058f6602bc33a87a88bfb0d240d285cf0ac618dc07e8561060a13f415482a11195176e02b80a3024215443c8834907e60f5423783e907ea0fbc3cf87a30f3a08c4134841906321e621d6c26d0c71062e11885c7031509960118009001601b40358025005202c407280ed02421d5430b8183034a361c33a875704ca18dc3b4426581ca0494058802500d6048400580030002171c118855704ca) (q (ReplayFast.packedGroup 6 0x16fe2e585be8ac3173c2b0455d8b9e15722dec5cb0b7916ee2e585ba8b4317342d0459f8b9a167a2cec5cd0b3919660de864302dd0ac6158865b0cb11c2e0de81710c87355c321433d874a100419e80050e0b0c3c6a78366867b0e942008cf68673063c0c68c50833f0cf423483388333066415b819e8dff140424440e58042039237cc08106c51bd628584888bfb006c67b45dd8bba001a2f7c0bd0a8202fa2b5c5ef0ad617f2377c0e90ba2173437745fd8b9a172c2fe46ef931215a44e146d580d2018a369cced0c7d1a566a481428bff1a542ff46c9875e0b6a360c89900b21c7a315c8af00ae1cba310cb1f166618ac55f45d98bb2001a253c5d10c42129c25484a51335129e2e885cf1382129c4ce46bb82b20502358c6a70d61193e35386c08c931c5402c888c8947173c25146218ba2173c31044a38c92193c45d84a311691ade16d86ad99da18b2351c3290c1d1a8616d84d30d26198234fc5d10b9617ca349c6af0d451a46681830e8d0b169c2b946498ba2173c324467f89360b5a33bc1430bbf001c2ef86288c1f008430746758b4e1abc35184d48cbf271449284cb138119561d3801f0c79194e2b98d3906cd193e25284a71235192e06487768c9324bc45c84a9123118f616d8639800e197c35e85d483bb1af40ee4269957e0b3415d82c905862a141348aa28c6f24342b489308c5717342e58929124e15a42b38d268c4323b447784a311b5187e2d384d48c3b0ebc10089728c3317442e789251246128c48946178cd21354309c6bd0d41183e69081428c0714cc2b9456d872e0b6a2b5c56d0ad6176a2fec5ef137e15a44de45ef8b9a172c4c3898d0ace262a080c101090617442e6860f097e2c52167c5cb0bb624b42b5890e82cf13243898059111504063098aab090617442e685cb059a0aec30b85ef033617f4080860f097e1864593818d0c0624a449385671241040630982cd059e11f403885fd057617bc0cd86171556120c2e885cd01d603d430784bf0202186430e8b270c06059c0c6890882cf059c2b489268c3b174447e88f509962c9a30cc4830ba2173425f86130bde0cac593461788fa11ac2f7833a8c2b07c40a146138c1e120c2e885cd097e2902307c4830ba2173423e8473059a0b0c0c083190979183669a816e899b133c26680e88c171c2c393805f0de9181630286f900be1c42302c05900b62222301c4830ba2173425f8b2a8bfb121424185cd0b9615f407a857a8bdf120c23e846b0bde123419b45f39226267c265899a8be3036c39145ef8ba2172c16682bb02f613942478194835b06b403845ed89a60c2c33786a8889f113c2df430399ce05aa06bc0d701390c061808477060513ae1ab807082130494084422d84e616320d0c4ab09dd01b613685c5034201b411685ea8807044420184eb0c3d17ae2e2841b0b1d0c76280838d06e9040623e8473059a0b0c0c0831d0201039607281408bd312442f445db8bb62be22f4c50719e5176e2e585cd0b9e277c074847d08f2128c4d480fd05f9162e1e180be87370e6c1bc852089c3108c13984e0852b13f4244422d83ee19520a3c50119d5043e2f7861e820317442e68075098a040207ec5d10b9e17342e5847d08e60b3c16682c3057601c407e81090a3601d4080822d098a04ac25e810f028e120c243819b02a20a540e9854b0b16176c0268a09141e07fc51145db81d2173c2e5886f094a208a2c5c0e90b9e172c39a84a50dfd04062e582cd0586287c0c081010dde014c3824101809a013c41340e9858611cc16785cb0ba20404436810901fa172c2e8810110da17344ee80e901d6265459489d90ad62cc42568580820311f42398101063201d2080c11d0b9a172c2e889dd084609cc2ed810108fa0b3c166804d0b15176e30c85ed0d9e176a07fc11d01fd179e2f48687070503fe068822701fd176e2e685cb0ba2277413984230b82163a2e4c11d01fd03f628d80fc8b1701c4399455f823a075432585e90c2a03fa2abc6b90c1907ee0fd81008aa32aac579854d83122a3a297c9f105e62b8228dc47d08e60c62276c4630c1a1ae434d44eb8bde1a4a270c58f0d9e17b430c80fe88a31b5430e44458a7218fc1f0c6bd0d590f6e0af8132873702042e785cd0b9613f42a4854b0a460e5c0f881cf06c6342c0dc42918b9e172c14842df8b9e172c248854a852b173c2e582c90576087c11084fd09220a461e3854884f300840a0808104e3189c68281b884df034c0604263880204ea07ec0fd15dd08c60f6813281fb07b4116407584c6173c2e589b70b9a26e42e889b508f211cc16782c90586128c252899711d201d4394812104de04ac4a8826d01fa042442f823101c21fac0438a64846308c4011803b0fd60f9404380d103aa35e430540fd8b9e172c4db82310b9a26e413685d1136a129447484a3132e020c0ea86490bce182c07e802300761fac1f280d084df172c2e789b70ba226d42518997094a23a403a872904c611cc16782c311f6287c594804b10be34ac084407588fa0b3c166803900e909a611081ff03a5098e13185cd0ba213142e585cf136e26d409584a511d1098e2e885cb0b9e26dc4da847d08f208b4087813304c6057c2518307132d098e5968abb0b960b3415d81971536062448f422d8ba2173c2e68523090e12f2113c6130d96182a101c26d0b1d) (ReplayFast.packedGroup 6 0x1d626684cb0ddd00e609d84a7094621cc0c580750bd20aec080847d08d60cec0588117007206fc0aa81d300e603f45168a49040a28a2039c47d059a01c201cc46b0576045c080847d059a0b240e4822502a20ba407480fd007201ca07ec5cb01fa192449440fd8b96133431540e988fa11e4239846b10a501d62b2818b027609a40df847308d6103c25188730202172c23e847908e611ac19d82ed01d20f3410a854d125a24a418c80fd00ea0c2458d40e98a5e176c07485cb0b82084c05c80bb0a9a1e9c446892d120224a408f83e5088e1054101833f052307dc34b4269827603a425388730202172c0aa81c90a9a222413484a51179062e09d84a7039a04ec0c584a7039604040a882698ba2173423e8473063204ac262418b83160b2415d8225094621cc080847d08d609a419d80b084d31594239846b081e1534167418b827621cc2b284a308e611ac2f48215081e1544167413b8aca128c439813b031622141cd826883170aec16182c9059a04ec5518ab10aca129c25181010b9e17342e585e905be152455a81f1072e1004040812d06ce1a0c32381b9039e062a09dc29102762bf232fccfd0c6504ee2b284a308e611ac2f4840f02750e6e080847d08f211ac0a8815f060e0cec17442918b4e2be407e84a28317148c0c5413b894e128c2f481010b9e173409d8acf16260e6c58d413b8592129c25182df05760a4410f81370202172c2e78549072e07c42f488730ba2173409d8b2115a2092c53d870b0cb206f426681730c8a13143378311061504ee200813b15aa29c403f83670cfa19ac18784cd19e114be29785d10b9e172c32f48898a5e173c23e846b067615344924499893214d2253caf9094e128c44480fc91171e5433e488989fe13f458185a715f9153616682c905860aec518854d1509221656185a7157d146e28d84bc910310042fc45f78bee199a43fc6ad02d921e60df81348e23057c0a8469f8e22174426585670dde03d44dd46198b9a249c2e589290ad2159c48480f5124114be26685d10b9e172c49784c91265128e57084a715ca0c9c251424d895a0932251c47908fa0bf4439846b066a129c34f852f094618640af8550894f21cc57944a389461334253469f8ba2172c34f84cd1232132448e48778496196243ac015104d21ce08085d10b9612ac273486f84721582436c28303010b961f783e705c9214e51a8a37090120a6285840d06e9209e31c82d69047155429b472783061c9a410c30708d20f3240fc327061520763ca866090230014674480d8466088a401c2a104451fde098813302e6073c3c947db81021f6a3facd2502dd1e4600887908fe710343c546f5895e1bd23f8c20100fa06f23aec1730eb91b4e369816e8fdb09f40d182d08fc7123417447e1895e064c6af47dd9a4a05b209ec1ff02791f6e0ff81b88fab0f2405f474f8a1a076c3a74643826604c40e781730372190c0b647d380f230223e8c07916d91f360e781328f971ac431347c583c204ca3dfc0d301391eee17982d68f5f0e943b647a586960ba23d1c1e103911e860f381328f3f0ea43cf45818b0219c23cfc2010ead1e762f286aa8b8f0c9c2e347999a0a17723abc0770ead1e5e2c1857d054a113a081c32102051e56317816e8f2705bc32181ba887f0fec188830c880710fc201479180ee1cba3c7c3fb072e1e2a3c6cc59030e2f2a3c5c50b06ed17e62fc83668f13004400585dc8f0f0c9c6a28ce28f0b0c3c6a783648f0701fc6194781801e2e7a39ac62f0e691dfe2ff86328efb041c1b1477b840a00740a145818bca05b22bfc581090e15fa3bcc18d02d91dd61fd830e8ee3061c00c81428edf33a40b6476d80420b62254c537095205023b5c24703e207323b4c18702d91b2636485ac8ecf0bcc16c476580f6300a3aec1570261164e39c85928eb7060c319816c8eb30f6c0af81eb02a2054c15082d08eaf032400580110ea702d430385dc8ea3178432281b88e9f09440e5473984a61ce22c9c4ff095e16142c185b50b260b423a2c1e71ab51ce612c82d08e6f0fe404e443783d204d2143c437050e042239ac24702dd1cce247819102b60542397c00b0bc11ca600f82d88e4f07c40aa4723872e0c8417645f99a9e0c3202ac00f00d200242ec85f900a91c5610981788db7055c0c181508da705cc09a46cb895e123412646c98d3a1b6a35ec1e10d73143412d81ca8d5f05bc0dd86a782e6073c09a469b8da60b6234cc00b03bb07742ea465b8036196a1c0c1b9070202d232dc32905b519461498d848807046c201406b823a01aa0b3c4cf02cd171e00f86c889c30474270422d8b8a08b2101c5c7040516ae2e185aa8b5b170c2d645a98b8616a2068c11f01a1033608f80cc819f047c067458f8b8a163a2c4c5c50b1116362e2858c8c37196c30d45e38ca2178a323c6510c8d182632886088bef19442fb468d8d721a32343c6b90d0d193635c864c8ce71b2c33946018d4e18022fcc6af0bf117d635e85f488c71a6c23146978d32118a2e9c69708c5001e2e980068bc7178c00345d58baa001a088c11b0221113e2e5844e8e27173c6ba41ad825206b2275c12909d517ae13685ea852304041484711899a271a039c12900e501c60948070822f048c08b44f98ba213e227bc5d109ed038609380e081bb049c06e45a38b9a168a2b1c5cf0ac5)))) (q (q (ReplayFast.packedGroup 6 0x345c3f74729874e1ca24c5c3a505b526266b180dd07ee0102308c3e707250f2e168861108f60f2a4c3c3971221260e17783210b2526061e182ea92ff0f9c1ca497b874e007c68c48d3803e234a4bccd0b06c525ce0c9815492df0a64168496d85f200fa4b4c33b0b812596238887d0b8118ae106862b02a524ce14d815488cb11942338394912b11c423b8394911f16c42bd47559276223c05487a8815f02bc44a80a70f6508de11b80dc815f02bc0558754925f0dcc4978376894b0cc427984a49263049c0928098925f10941ca492d80fa01e45c7492b866e113422989168fdf01fc3f7492984260722492c21503911e9e3d3854e9247031c01b43b7876e0dca490c3fb122d247e1e382ea923b0e5c48a4919820e0d92275c15f09d519462e1865091370a6444d44cd803a13322a8c01f0aa102560af80949173143c45c44a5891a12923f6c5d10fd91e2603b878887a708d41e94473895e11ca253c22f094d13862e284e091eb147447a48ef848623ba48bc50f06ed24562828d428a5f14142974913804204fa3f0c48f0fc108b6211822c8a3f0fc428f4911892a0bb2455c2ab1155243e24a82ea87eb0fd42624479848a11e2486c50f0399242628781ca8da70fec1cb8376838f140c0f081c7048e1b4a480c28511ff10bc2d0460f865a063c30748fd875e0b6247dc493043a055247cc509042e072247bc5030a4923d6140823f0b3e11bc2b148f183460652477c3f10ac523b613d85770b3d118608f822f08c105160d282a1028a0652276c4ed019d23ae2828a5091d3108c2c748e589fa2372471c493091122b6091812501ed1cb60948123115a1cb402b892091bf005c34848dd891601d246dc50707820dda46cc2cb05720654247819a91af12cc24448d58b4e14e2469c07d0bc12346195818d00e5118e231868d8d1a0ec231bc5b10a9618dc6a148cf84660892465c24f03951f3645f87cc8897112c1e548c9831a134a28fc23f0a3e158a463c0810219230e01085e28bd30cac0c785e8917f0bac1a482ec917b14142568584917712b427f85910b0522e62cf827b03b6072a455c45d0b75045e14c8135022e04ca101c2c702460ae409380bd040602fa096c3a902591d7e09181270ebe02ac45548b5874a0e9c53f48b38246049c10e80bc91630e9c0fe812c915f199416b48a785de00fa2c5c123024e162a429c47b08da11fc23a8852914b054c451c47b08da124c24a83d090f701e43a847bd8f3206f2022c129024e055c016804513c11dde091812710f6029c3bb471b8252049c46487bd005a1c6a450c23702a508ee11d823302a5227e243827d0502130a44dc2d1049e088a215c42b02111bde01e804306ae06b2372c6f7014e1b9244cca93040a29da448c01b111b0ca431e43d3846604ca1e7c3d308ce0f3a444c47f08f60bf2442c3ef07ce0baa43ec46508e20cea3d2c17f02fa0b42274c2a508aa15142df44a585da13a40bd84af09490d561aa87a509f1170624a859305da0fa418341a9835217041aa859290e7124c6b5481b81ce00d240ac21902a91fbe1d383628fdb123c0af81010e221ccc09981930072025604a84eb807a13ac09d47cd860e0baa3c2c7850f9a0cac1968c8c8f9b324c1948c8e885310a42d047a7854a16f23c2cbc117760c9c5de4763854a16ea3acc4010f091ce621881088e5704d411d813082c7058c098470f82c604ca37ec06900690d561aa84f88ddf057c352c13104fa04ca34fc3c701810c7e200836686370c7c238831a8c93152c2a9863787d6158a315c2410179188e24a81548c43032401b461988021c122a6c54d01691826195830e8bf71ac4352445790de14f42444427884e0c6208bc23504ed02ee15180bb08ae045a2f4c30f0bf6019213bc1ab04ee0b4216ec2dd066d176e4f385d18252049c2e841d38246049c0e945d182be00f223ec125024e354a134c49108f900c6094872b02461bdc02f870f0b9a029c36080c900fe028c00782c7024a0ae40938225028a052c13482ed005600c42ee85e31a22199c1b1837905b2026c52f45cf824a049c04d45cd8252048c09387ef0dca01643b145cb8a1e0dca2e0c34b09ba06a427c4593892a0ba22c0c483098612fc2b5c35109f1154605b82db0a9b1824333452f891616c42a4451b8a1a072a0e3c1e1038d13360fe807d0bbe0502265c3eb0ac113161218562894f021c1ee80cc894b115415285450b75128e1fc824501c112061f483f7018111f61e382ec88f30fe42b144738a0a351a01cc0390fd911ae01c8758888f00e42c943e580721ce21cdc03909010b4601c82d0867f006c16b416b8eba05aa16fc15702650b3e40d80a70e910b3640a80a90e790b260f78134858707f400e862285770ebc10280e484d321f447580590df9080e1e3822083f7092c38541d3842602f20c5c04d03f504ee0af8042807300e4577410182be04c207ec17302d903a60ab87cc80eb12ac24440738b020c2a01cc039059a0aec03984ab033501ce2e885cd0a3500e601c84a7020212242568b02807321cc579803910e611f4235833b00e6133434f4073894600e423e887308d60cec03a80730b4e15942e885cd08e603a426489310ace24ac20780f30bd2059c52440e988fa21cc235833b0c3101d62d3856508e611ac03a80e9099215ac31085e9081d03a62e885cd0c6d) (q (ReplayFast.packedGroup 6 0x18b46728d0915151d7e236847f098e0cec0b385bd0a1211f41348a81112e05cc0948127039204ac01e875f02da18cc2f089bd14b21e444f745bd88da11fc263833b02ce09a424882c7058211d415c821f120e16f412e88b70aa622b41e0840e920f059c24882c10596141444cca510301059e23f84c70596226427c8166916f11b4160847505720974456840f06da0bb244cc89708da11fc263833b05960ae40cb81730246049c2c580bd040607c42df80bf072e146c12388990c0a096c45b8d0915262a542008a9e916f1894313862f0d6205a455e88d515812266236847504b6103a28dc46d08ea22b428d840e8b7f07c444b81730252049c095803d0ebe05b4316863319ca19bc0df8d09115a2a4c1fd860882cf0ae423684c70b7e225c23f833b0596065c0b982c70252048c0928127044a059c3cd870d105a221c48280a714ee34c40268a04912f0b1c16082cb0572225a3afc46d08fe131c19d82cb0572065c16382c1155e27ac542832b031e1d7a0b3c2c70572089409481230656059c58e8899120d225e0c6818f15091d7e09481270f361c3401688b68e5b048c3af88968c0b04a409186050e5934e6193832b1471197e32f816c9a6b29843108a769503006400b8a6a94d30cb416d488f8a0a223a511c1ed1261036e094812301b527ee0c389128e1329a44fd879115011bce03e8a228be31bcc2f88a4c8de717c403d8a788be301fc03b8a6281b7036c2f8870900be1bca2f8c129024617c2698ca7d14da234451340739a62290c5158189064e01ca698c32911a201cc0c38a989a4b00043b74d1f8a12072268bc243035605923d1c5030f4534560ae81d70265343622983cc829312140a481c891ef06940aa82a705a110be0f088f6880b16742d18405085e323a685c56109960fc41b941a582a606940aa4797895a1e5a214c27b0b3a10a41c485a0847b08f45c74d0789f2239427d43e787ce10bc1cd480d8502167a219c1bf10190c6e17f858c84a30d1c18c831b086612fa0d3c2510a3505ee0d3817a96db120c25e435386a60c621acc35916d9340e0b0813094ff006467f8a7e96cf140c0f08b6699ff00642f0486d835621b267bc49514912cce1e287f2812f06fc48b8c8f012e02ee05d80f687130e24599496f801a17523d7c15905e60aea254c23312dd04fe0c4813e84170f846728ced00420e940ff84a90f5d076610581d9039133ce0c9881499e3034c37b4ce9810200244d34c93843a054a138c1350262073c0ab82709253140c0e547559252084c2428152815f02bc3aa4c8f8a1e0dd2646c1e1025d233e48688cf121131463348c038c26187a5c7c50f03912db60d9807096cf045c0e54b338a020dd2598c1b90c7e33b447e4b2d8776038405e488f895e223a43ac2f310e91cde39b852487f30a8c110424587f209142b04b2b889a0e6a594cc73031e313a593c5af0da90b7e0e782df09991946221865093b3002c4ec46218016188204ac2c501290ee624883b8923f124448f4b1b80d21c7a05ac0b5163606e2161c18705852c8627f84ad1acd0a160d5828503012c7e2c8857a9637073c063809c944700745114b158b2235ca589c1ff0ee12c0e00c8ba095fb164425f4af983ce1c3a55fc4ff157d2bce102877092f30e944bc83630cf61a0c672864715ca1f6a577c021031205aa572c1cf036e04cc0ab8d0e92f30e944bc8d1282d70c0c0e781bb0c7e1904672862f02d604fa181c133026a055c0b98303027d15be2e185c50add25ee200832712f52b860fb858e918b231469d45879a0a193c0dd85870ae1238e27e88e2825b08040964ad98b2212f22c0c4850b2222ec2be8581089f0adc2274ad582e61fd24c6c98d0ae52ad6291870f15692b4615585be8b37166c2944acf8bbe3422561cce51a112afe2c88526957707fc6844ab587e21582558c011019202d235dc0130d752aae1fd88ba954707b469584b50a4d2a6e0c681708f7b092c3de4a8f899e15ca345c4010496349a1d9c68b076528a600c824b145129fe31481408dbb07c406146c98b861b220fac1f50db929ee07487da94931744524410f821e1b72538c1ed1a5604cc0b981571a6129960c4816d0eba04fa52ec50d1a81240629289010a452926377871102be04040a9813303460a8411d82d0869f0d3c2e04a41847600e251bc29f0b7d18860088620946307ac09a4a2d8a4e148411f84ca8b0f161c516482390461492516c1cf0a4d19de00e81fd0ced11ae0808711034611aa4d3c019134d28a66928634944707f43a84a1f831e019250bcd1d00c9283e0f8862294130f0417649a78bc2269a501c0170fbb06343ee43b98772280617d82ea93e30a840ca49e183fa34224efc0170bc527761cb820111a9276600f82f30192056401b49c782b204fa11cc2390ac517f619485fc938b092c0b849c3803e18e439449c199ea0c2a2b6c3210ad926fe2d88584933f267c2a949bd96e200345f449bb9702003460549b79712003460949b5835e13ea368c1f50da10106177804084e309c40a04551802a007c5a44385875e08042a8404180ce01021b7c38506dd269e3198768934b006c0108ba89343055411a8150933f169426a499d9a2e0d8a4cdc20f02a9265e1d38d150e510b661d282d8932b055c01e4445840211124c6c6470d891fbe00f87ee9313262401e47ef874e) (ReplayFast.packedGroup 6 0xae051847b08da04a4091847f05a60cdc1e8802b005a0ca458e8201075e1b02016c47b014611b416983d10252049c396861d13f2288403486e1014e1c72015c47b014611b416983d10252049c4f18a4704020ebc3e1871f0eae00b451288cd025624c2012c17302ce011c015802515262a0c5488a8714d601f40178a9d04020ebc32c8247115a0fec2fe8a2a805f00ac012816702e60214022402b808e0b1c09182c105960ae409380bd017e08841e285ef0a8e009e44c85be804b059c0b9846d08fe0ae40128a7714da29d401088f1066e289c0c38329005d009602382c70572087c013808502ce011c0468173058e04a41658127004a04cc0ab8165007e0bbc0154085808e0b0416584730b7e141c46e8180805700ac0fe820515b500ae00e81410c52199401582bb05ae0ca4523402b955a1d7c51c4025805605cc0948127039e04ac01e802508f611fc1828127159627b452b82f302b2192a015c17308f604a423f81271262073c095803d004a0c1456589ed05e605643bb871a804f011c16382b9043e023400e816702e6009c0428931039e04ac012402795962a84236847f05960ae419a819715a6062469c802f146500960fe8127025200f4379802513d61d7c4f140258252049c01386fb004a1dca013c129024e00ac01386de811b011c0b38acd03fa02a40958931011a2982054cb0508f604a423f8127007a27d418282f30e3502360fe8b0502460494093813302ae03942668397059a023405740478152059c0938129037e00f409581c10a36091c0238a75155a2a4400e8303030e28e2023c1670152049c09481bf007a04ac0e0803f05de055c23e8085008e29e454a82bb164a122c167c5090e0d011e0df8127025200f4054847d02ce04ac0e085f105960b1c15c82c10796146c123803f05de05cc19c8021008e29b41818187144d011e0ab81290246049409382bb074e270c07281f10dca0b3c0e480470a12288219cca8314d6207439441c188f611b40918127017e23e41e441bf815211f40b38173058e0b0416582b9037e2a4c5418a91152a293c4f4807b002a002c2f185e10ce218cc0b78247115a0fec1878329145506fe054847d02ce05cc0df8aad160e297c4f9807b0016269c51c41bf82ce02a423e817308f611b416381230572049c04281bf02d20704242848b079202fc11286dd039a091c0b7862d19da1db445a8ae8838302a4099846d08ea297420785bd115a070403a41bf858e0b2c0b2416985e627ba072c2c702520b2c093815702ca229c07240a990a6059c0b98123024e02a405e80bf03e20e5c55381690ebe2a442fe865b07f6198439a88ac82d31d7c54940a982ce11b415c81bf08fa0214245850f08f60f4446780f506ed02160b3817302d2048c0938085017e183c1cb8a9315062a64548865b112e21fa042c46d08fe0cd416582b9032e05a440c8a810f5e02140178187031a2a62017c1290246049c0b6879b0e1a221c3168ced067e0b6c177802f015200fc4f3408585960ae40cb8125024e2c2c19c8a5f14ea20b43cd8077010a280a40cc819160a34e4585481986520cb458b47af85960ae40cb846d08fe0cd40918125024e2abc55b8aad14da294c194889700ee20b43cd8887010a02a431e460f8246049c05e80bf03e20e5c3af8ab70c1e2ab23afc7690c0b339c3b841699472290c5178a3b145634e40c481690c0a34ca0dfc50f08fa11ec23a81bf039207340f080f5072a0dd20dfc50f0e0e11f423d81bf06ee03d40e581e1125d05a65218a2f02d22892383c2c1059601d40c041bf872e07c40b381730ebe01143838157026606fc45683fb15c617f451a470782ce05cc571870714690116236847f066a2a4c541804515311d7e236847f066a2ab4582804516151c1e00c81410c521894332862f0cb61da455646dd94da27ac3d78abc8c0b0084091812719da339416d8a97072e1b72039c123024a20b402b8818808b01cc16582b9032e04a40928d39008a28ac4fe8189105a0134386404585960ae40cb8129024a049c44b816d105a1e6c386862d009a33b46728a071432244c02282ef067d01ce0398a3911a22c2a2aac48d14b9070e2368475091a297403a840f038622b20b3c55502ce2bc424685bd00ea140c57b45bd85820b2c0c0455582ce05cc23682c70252048c23f82b90aaa23c42de8ab715322b4c19d818702da18b46728b13165e09a410f8a7d03fa24143838059110516f616082cb091a16f40c084ab0dfe2bda2dec5bf0d962bda2aac167148616f42aa45bf88da0b0423a82b904ba103c45645bd891a05cc16082cb0b1628bc5158a33144e060403e81fd095621dc244850b149515560b38a4302e6080c5178a2b146628f4513808103fa21dc2aa426384c6155652586cb1489059e0b981670aaa080c5178a2b1466289c0c4807d03fa349433b416982d2289a2aac17302ce11f4263846d024611fc093833b145e28ac512818902d205b4513862d0c66162c13480bf017a0f843408a3d148e0e5c0f8807b06c614dc1bc8555085e29120b4c18902da18b467286330252049c00e8791027e26544f141678b7a059c35c85bf02f1059e0b3849108da11fc263833b14120ae423684c70b7a11f423f833b02ce09a444b82cb032e05cc23a840f0be222b430282470ebe07c445b8169155e2acc2008ac0916f))) (q (ReplayFast.packedGroup 6 0xc6444480730052013c2fe89f2808f2b1c01fc03f00be162c56f403f88fe11ec02f858b05fa01cc023803f0246049409380bf072e0da404d89ef14b2005403c8698807f017c2c5846d025211fc0938337111200fc06d88d902cd036e091805f024e06d416380bd057202fc1e2822101b60dac45682c104ba0b2c07281511a82066a072c12300be04a4093858b017a222401f846d08fe0cdc0a2816681b70b0415c88ad06ea142c12e40a98252048c09380bd017e00f40f8839701c901ce0948127007d017e02f82d300e606d42df805f0246049c05e80bf0a8a22cc169846d08fe11cc19b80a905a62222054c129024e00fc023847f059613e416381650572067406d8a2b1486278c2f9815911c21324473407388f611b409181270fa9017e02f8af7036a11ec2368123024e16fc05e80bf0792151c58484ad0529017e57b81b5040616fc5908aec80b3158429140558f3206ea029c3c1125d013e0948123008a01a430540458252048c022804f00aa014c378805f0e0101560948123024a1ba402f86e6809f048c092804f00b201344094045808a013403940458252049438180530dd500a616382c105960ae431d40278a1203d2012c027005211cc01380250052124c02285070e0d011601380250052124c16785be805727d40228b04804f00942e8802708da11fc19a847b08fe0c1416582b90336011c0544027804a00a401383c1122200ac07a8054804f00a401580f5004a124c16082cb004d03d628385050b7d01560128029092611b423f8707067500ae01280290926142410a815302562492014c0250ba205cc23d846d058211fc23a82cb005611f40e9802901ea0f342f8891106420cec0b488ad048e06040e180310956188c28188ed09ba12f4188819719f628bc4f580551415065e51d89f500aa286a0b4c46d08ea155420740f58056143c0128029092a1744236847f0e0e25a2042c32b031a187a014c0250056074c23e80850be200a42ed8a2714ee293453a8a79002a0ca400588b50c7900a6015847d004a074c04285f108f611b41e8847f066e174409280f5003e05a401489f513c627dc4f283290b9a2184044899c805305a400f847d032e29845128a63065200a20cbc16901921e4431985cd0eae28bc0f881c7148905a61d383af164903d64f98a39161a297c58380c907521732042c02b08fa11ec23a802503a611b41e885cb122e0e540f080f51251011e0b48ade8063123c03a4029806200a431e402b804a174416382b90056021402385db0446289c311804514e9011e01280850ba20b0416581bf008e28ec4fa8045032e2c120dfc0250ba20b041658a2f13d60114556858b0b7e06045908ab8808f049c09180bf072e009405e81f1008e17440b9847b08da0b0423f82cb037e16fc1e48181164217041908b230102196412388ad07f61c120dfc025010a11b423f858b066e2b7c2e8858b02cf11ec23f830502d202a606d8852810b05cc0918127030602140b3862d015202f40df858b02da2ab2054c02b14ee02a453641bf91b216fc16082cb030209340b3863f008e07c40a28133039e06e40408b2282cf0214165802b004a0b0468e8167160a29dc0cbc58b0b7e06045908b1882cf02140c18047005600942e881730246049c0548aad145e29b44f5858b017e003c559839714160204034800900aa018c18488c68153021416582b90336060c023802b02e6048c093816d015228e4513858b017a02fc51e81f1072e098a054c63311b20b2c15c819b008e00ac01282c70246049c0548223028a02fc0b38133058e0b040f7870709fe14042df4167872e18cc3408125024e288c04d83790df22c8c1b587068153048c09380bd02a6176c095800f1262293403c872e810b060c015802502e602142ed8a2714ee29b4007832902da18b467687ba810b048c09380bf072e060c01285d102e6021431680a902ce05b45574167803605cc194865b0cc216bc031816d13d601a450540a982da28ba042c5d119da02144f1808d802a1d9a042c65b15c5011e01581730246049c5508acd14de28cc05f8397010a060c0b6862d19da011c32d8aca808f009416082cb008d0216519802b14de00942e889ed05820b2c0228acb008f162c2df818116422b5a022c47b08da11fc16982f3066e0c1406d402b804a174423d846d058e11fc15c80a3044600ac56689ed14662b6c0228623066e0f44565830505e60ca41d78998808b17444f68aa102e6060c46c816d02a618cc09587911262295a015c0a3004a17440b9847b08da0b2c15c802b011a08040228a3b14721254311804702a6060c0cd83cd02560212046c0250ba205cc4fc8b0d157a12543118153030605b4095863312621e445334045814600942e8817308f611b416582b90402011445183cd114a0554095818303360216498839700fa028c0428a530eae27aa042c65902da091c1258633115a1c241b68d40808b080400b80250ba200ac03e8173025201140238aad13e61964123824b115a2c3c2068b0714320ea458d4047840201f42e8817308f60b1c16582b9024e1254311891102a6060c0cd84e3064204ac4988561008e021452980c913d5021632c816d048e18cc456866f0ee9011e3e387c30a5a1f22022c0a30ba22c144fa8495121e054c1778157025624c45308d35005f002c016c5f50ba9) (q (ReplayFast.packedGroup 6 0xafc2ce43e591ea12cc2ac8d0707ca144e0d7812e896718742b0855d08de144c24484b309f613dc15f84af0c2d1876162823f0486186e27d84b9025d09761a0808b04b9185e2cf85a10a2601d2307c4ff095a2c7a305c07f12f518165c781c5121918060f68d2b0462345c29245f38f4621bc21745f1803e23f20e2c1a502aa08ec0e24487890e1492069c2eb1a1a0ba205ec0d3017917be6ae821303be0522131c33304c5179e216811886c70e941b1439188620e422edc1c90396091c0f8804e858f121416340eb83da0e3418e80eb013d17460ef85cf8396045c0e445cd87f617f22dfc0030b7b092c3c945ab8926266a2c5c58b0cae2d122c5c00d00162cda2aac22502b603d22a3c2b7042205922a2c223056607ba296c6170c11146e24883c109c70ddc253c37305da22fc2268425110a0462029c50700a509d623b846f0631033611580ab0199087e08f821e82eb09d40ba418b8686062a113c08704d6129c11385c8816b01f43038d050169132635381ba832b0acc15f819487bf122c1ef433f86520cfa1dbc387076d12a63bc832d0d5a0cfa150c18902d9052e0a582a088ff12540a9447d83fe1aea23dc08100fa30ea23ac18702b234ba201c5ff00c50a5e14b840288db227c09a446b82e61d7a06ac2eb038602fc06a830688c712043e64357902a086415380bc85fb034c021803d06ae0bf2223c3bb140111165f68417871a20a21f3c07f0ca90f960d88d0709890f7e2d884af09cd0f7615982bf0335068e07d81a30566066a1e5c44d06750e6e19588de872b07fc3a8436d8532049a012c0250f450dae12180f486cf14041c6837286c309cc474422d823a108c148822c83670f7c132417b836605ea19cc61b0b910cd6655824b18d50cbe197833510b2104442d433588261064432432f883a108420b89aa814f029c11580ce86130d7c21d8462860b17ac045841b05a3179c36640d1845e0342167c56302ca06ac69542cd82aa0a9c11d8153017a03141f681df02be03820e2c275053603d20a4c135026607140a48933024d0b2e24a82c782a2054c099813105430a840ce42c1888a1fc20b8c57302e216940c181a085771004040824b0eb20d9433e862f0d7e2a3c0b842b996a209de1798c7c8493022407f410f849211241258111021e16aa131c331023109761af8aeb1049034604580d0844319e419741bb810206ea10fc3dd0d2d085e11780fe812f10340bc80970d71080e283821d078a0314078837683a7125448888bf089a046205bc01d00fa07f40a18d29016d071e1958c51061d070e06980be8383141425789be837f34844894025804a2d9a0cec0251481065e01283e682eb00942544169804a23da0b3c02508d50516012889a825300943d24117804a045a093c02504ed00e60128038824b00942234123804a0f9208cc025073503d601282d081b70ca400d8639067d02a60128491084a0e4c1e088bf16560bb204dc4ad10e500ce2488548805b00b4019409187821fca039c24b00b5012e194830a805719bc40f40278f1218040484025804a11fc23a8318804b00940138af7162a2bb2014c6150399009e5538a13146a2b8c0158073160200a400b804b004e143c57d8ae900fe10041d4810c809700a400b802b00e6012c576847d14b201dc02d8187031a2a2c0188af080e7003423e8a5880b71784677404b8056091c456804b1212243401281f10a1e00a423d82cb142628d4571847d03c229644978077001a0e5c4ef87570ce227bc03985d113e1015e2558d4a809722b42368475081d011659385d880572bdc2df82c1057209740128a1300962b1c0128aa7160228d4125802900fa22b41fd846d023211fc00b85e10bb218cc32286c30cd605bc0b888c10fe206ec2b9817502ee060c0c6865100e600ac0228b1d07820cda025c00d1a562962014c02914e5011e00d85e0807f14142a74035805a00d2014c03f0052074c5634029804a00a445681290246049c02580bd007a21e4023404b804a00a44568123024e012c43c80bc809700fc236812908fe0b2c15c8aa1159a2a1c10189ed141a0cdc5658a33032a0ca40c380690e19011e01f82c705962a1c101816501522b2a022c1290246242c44e80570e4100ae0948123024a0114305802b11e6012c415402b80ae016c4544029808e074c1fd847b08da048c23a82cb0572049c0128029081e05e435c81f1042e02fc0ca83c9072e00ac04d837901b603d2039c3fb00e5036e1bc847b058e0b0423a82cb0572051451780db14aa078c1c8414587f6059c0a2836082cf28f406d847d14c5051623f82cb0cf619f4672866b0ee20c3451f83110aaa12b427c84c081eb0b2c15c8195152a28ac50383610cfa19ac039409b9516173c16582b9032a026c51a80db87f6006406d8ab3141601ec072c00d0219036e1fd87710c5219bc340830d061e0c840228a1d00f60d9a04dc3fb058e0b0416582b9144a29544ff87710c5219bc039c30d061e0c84022402b96222abc5498a3b0ee218a4340836706c201ec1bc85cf14c100a6091804703a6162c0148b0515262abc16582b9024e065451d809b072e02f40f887710c5219943b682ef00e600ac51d409b8246049c05f405f83e2091c486402985960ae402381d3032a00940148a34809f181431a4029824611fc2c5892b07f611d409380bf072e) (ReplayFast.packedGroup 6 0x21344c98985131e26444be826b0b86110c2c7834103ee087a047c0c30a4e090c093828b053a0a7c27e856108de132c26380ab019a02bc067841d044e023c3ff87d70ff216743f240c3848614541f888dd0ac102be4ab8949112624fc4ac841f08920d041f140ab84860db4093829f0a561584265846f07e2033c20e80ab015e023c4aa89590a6624e2057c7ff0ff214cc3e040ab908a218c2998868811f08bc13580870abd022605381b109f612ec27c8243040e0de42938abf090a13f428082450ac2132c23784670156033c044837908de033c093829f06da023c14e841d01420594011818b045602bc3dc85330f5102be0478379083a0284057408f8a3a0d1429980d08113046c0448379083a023c135838306721a22057c08f023a144c259880514b609941d08c08811304741bc841d01121eb43db87ab0f6617141b083410d9a1b3c34e868707420dfa044c379014202240d984e112c622ac3b180c3015d06ce044811d0b8610844a7894512ba110c0d9411b86f2107428e811b0ec60d142e1844303ea20d441d88330e7620c41a0826715c2087a0fac5c303ea047c045821710ba06cc42a4217811608bc2f5826d0d9a35b40ea41f58b860de420e87430e821d2c39f83410bd615a457f8290823714740688533068a03fe455840f01ed034639e8847060a20ba055c243036213ec1248243014e081c0d884fb06f2149c27e856108ce11bc1228501157e02ac1b681b109f60de420780d1054604a2068c0f7019f027414181088157090c0538207036213ec1bc852709fa1584233846f099609142808485157e02ac2dd88ab053e0acc20780f7013a0422055c46708de06c427d84bb09f2103c263816500460a3406780d10156097411481f4815703fc055843d0bd60bfc69d40ff83ea046c07f895e83eb201c07fc35f197d034614680cf01fe0344405830512c1034605585eb0d8e1b346c085571a76034410b40ff851a09744ed40a7836213ec25d84f90956131c121820708f215742b188ef0a56122c69b846f08ce0fac46e85050a0e14ec29e840f02ca008c053828301ea0a2c07f81f5051b104420d8419136507d606781f504ba02ac2f586c70d9a36042ab85a91a7603442b3821788862002055c0ab0f661ed41af8ae7042d02ae08f828d08be0d0469d8941126a250c36c835f01561a32146c5c308460eb421e895a84bb097469d86d90aae0a3408f80d107c60d044a2428d900a12cc404835f15ce108a12ec43d088627520fac1f513b6203c114c9631352275c08f825c83eb17140fa87b912c2257c4a3893d023e0d04055830883eb17ac366855701a2201c405835f1979033e06789510fd6046c4dc40cf819e253c4d887e912e207d406840cf819e25343f3811b81a21b442f540cf887a159c69d86d70db207dc2ab858d0bd60ab44a587ad126e02ac06740ff850603d414584c701fe26ac4d789ad1292105421e85671a7609b418d40ff850603d41458023098e03fc08d81ad09ed046e08d89cb139227343fc85c5087a047c1d6411b823627444e987ff12ea256421d85c5023e08a405584ec8237110c2118d3b023e0abc36b87fb0ffa07dc2b3858c81ff104c20f89ce819b046c08f8760814f06c427d84f9097611bc233840f02ca008c263832f01fe0334093829d05162bd4053822790b2218c434859d10a1029e1a2851d0886108c69d86d90aae089c1a088430e86029c40b42278e82034441940cd8142089c57a83450a3a03341d18835068220ca113c2270e8e2164431886910a2047c2ce40ff836213ec07f8249851604a2113c227051a0a3c4ba422793260a4c4b340ff836213ec2378467081e13e40d680fe842f1eb43d5859d0f71062e0618089031602be0578be8831709ac10b40ff89760cbc0d881650046131c07f84bb0362059401184c7031505960b289730251062e115818b04d6023c1a185c9088623120c5c18b044e10843d6418b823a0924211896112c61c6421d85c504e6062a1a1c51304d6023c10b880e84930d041a1422b8ab2257449d87b304e608ac12445598a2609ac04782171009147641c886b060a1d221a2c74d107a0c1443840ff883a147407f885910c621a427b842281ff10741a289cb12aa1fe413980fe868b147430b826b068a03fe117808701fd0d163ff86e30fae0d14211451d824204743764343928e1c5c1a184228a27023c270442388860f8a210c08909c1089e4a787e9136221744b880ab044d107621084230836107442e44238842216421189ac8843106420f842110cd13de1a083430e4912ce3f483410fbd0f960d784b909f50f8e2e183ac840f081c1f240d187c603420d9c341083206ca103c207096613dc28984b3040e13dc30d4207896613dc0d8820709f513de11f851d0ab912ce24584f9036206bc09843e589660f942828559057e0b1427b856308de235c2d144f787ca12cc2c8847309ed15661f284b308e613e21f2c4b311ea0f9427e8559040f12e409a40cd840e187442f87431086022c066420790ae210442582070e81187620c834107461d34424884f011606dc5fe43a38b86110c1d6828f052620fa103c22907460a4c05581b70db2193410346178f62252441b893912b224fc08f8421052616762e1844306820eb20fac1f5074503361d181f501990e8e14983a287cb0f9446b855989f6))))) (q (q (q (ReplayFast.packedGroup 6 0x9222d4c3a5074e310a28ec51d0e5114be282852e8b470f0c3f9459d895a2c5457e831109e217b221fc8bb087e2c52297c491091114b645d81a50c1d13be27888c883eb12b427f859103e90ee6195830a86e70c9c29642fd863a0bf41b340538782236c029837308ee0f2c172420f895e16c4245820f07bd02a646d83c1077202a41b9444d8786070a19bccfd0685081e48a852f03e22a5c0c183df09de0d2c1038337089a223a2c6c1f11a1103b60ac80ec8b13002443a45818032002403482f302b200d21c2c07d070915b640d865c8ad330c44f08c728acf091c0e04029831200a402d43438c5218cc1a14521891614821b1c37906c5157e0098019167515660098b3c8637006418d436f876a0dba2abc18f038d15561fd8cea8a9b0e3408f418b863a062c1b3454783120a0a0c5c3970315151600884c68a7f142c22f453d88021a42263c691098e043229dc4c7063d14ce12585328a730e5c1fd80c28a671ef4393805a8a5b18f43c786908a4f0c9c671878f061d14866728ced0b6212bc0108d0f122607c40c189150ada13ba27bc4f70cb501ce0c480728a3b17dc3104107820e024a014c247005114560e781ba8a2702041d2820b0cf60c7a229c4530d211206193833c866302c41e1833105d609bc2408306828f0f0c0a344fb8cea189227bc3fb072e245a05ac379016913b606081571245139668a81291919138628482150389131e1908986898b00242f144bd83fe1d442f081cf0c5204cc0ab808684f7077c13d428f840201f4147403982be040401c814c89771d3c07a44a780322b3a0a3c501094e051a259c07715611196287845f8786129c675427b971e045c48441cb83c2140c3d182ad04c2084c139827b03950f8e28383e288bb079438744558232098c17c87e285ff004c17f44538e460432227c34b009911261a385e686d30da4308437187860dc2221c2f316f510f61948d268877092c02a4439810201e460e443380f228a2211c34518ad108622981188777114c1dd833687330e64211439188b20e421fac48f07e9107e0c6805a883b006c4c542398a9208e42a9441b84f623fa20ac50f03a50fa61f783e90b9510461758439090a0f2c675418184fa060211ec37706e214042324237846e08f406e440f858631b2202c24b01990fd6280807487770eec08c43eb81021c120e9c49506e6074c1bb43e38926236c1e081d306e50f561d385fc876f348c2f283428767302c0058b58875b2e4c0058b3a874701ec03f8be887432dcc0ac8b36872314fc3b142c3849601f4161438b840a1dec3e58538870731945dc818718a50dfe0c3821e86d7056c0ae80f483c7078c49441ab83560daa1b6c131026605cc0e785be86c30e9432d435f98a6087c5a8434598c6100462c409d802e178204cc09d013222141c842818a1a07342c1857f095e13a20d3c4050502069a1a1c6350ed61dc219cc01b065a1adc54d432f83fe092c02742fd872e17320cac3b705f903ee0ca80fa838b07140e4431b830e34042ea43098656063469343058b2e12fa17fc159027d0b763bf8062848309044504223856e088a167ca0f11810b360f8899e844f07f411342af98ae31644408c6283ef0abc0fb8ba8855f2ca40c3818d18b90ab6291852707e221ba0e2c1c503990a8659680c48533114c16e4293843a03120e9c425110a074a148c1cb022e347a147c01f16610a361c78736850701f433b40ab80ee02aa139c2350aa909ae119854484cf0cac296424384860b3a132c07f132d098615a854684bb00642f44249810206e2122c299086508fe2478cf2845f1174568422d810225e2115c4ad0b0106a60d480a68453061c19489131a9a0c2a076c01501da244a113c20118c1087e00989c6842f114c22a84e4841f0d2c27741f7979e06245d541bf804206fa0c5c3fb19f1049e1d985d2823f2afc08f818b09fe1644290823f04fa049a0fac2a9053615f20d9c32910e9069622a8a3680730a6c01c418b89fe16442908abf047e062c2b084ad04ea12f20c5c591095a2afc08f827d09fe148411f818b01ea16cc12c857c831705f408f41658b8a0d0420f869703ee16220a0c5b30ac1049e256859109fe06bc09180f50afa16d42d984f908ee158208fc59109fe148455f823f02622c542568591097e0d4427f81b103d613e407a85b5023b048c2be411b889e13e207fc40707160dc2068c21b041e03d2067c98d0fe1033654d818d180618b2061c50706ed02260108088815f061c3b480191a59009e00580c900ee009a055c3af00220324179854d11f9029e24a81508143084c0d282cd01e9023e00a80090bc1022609f8ce70541021e0ff814080e3141c46e406b874a3462026c135036213e427d824300d601341ea84c511ca1582035c2430e2623941fa404d836213ec25d84f90486081c05380890186149c55f84fd0a021584265846f08ce0914067808f01421074026895712921ec449f8955106e1714139858f023e0d04367869d088611044ac84d912a501360d884fb097603fc02687ff0ffa1f5c3a387f90fca1f3c2e1856908860d04116404d836213ec25d841d09f2131c0558261015e26b44d189d310ce272c1a085c30886021c035804d00e21cc2057c2610b1e1b1c6c080af139a218c2b48087182502be0578869051e15a422185ac815f021c27040ab883a) (q (ReplayFast.packedGroup 6 0x182426a8413052d028e2d18c3e80cf18a40fb814280bf027410280330052017c256850b14a2028c0e28c850a160064195818f015a34241fd86290c4a1e2c1ba81a50bfe19bc34983bf05c60b840cb80630772134c033831109e20d6a051c13703ee0a0a02fc0330052142c04e805f0146098c11e833100f2168c22240a380520a440514331993a30d4172c55504b908f6666823d18950a4602f826380660274131807d1935098e00c85e10c5233344f08c8880bf00cc014809d00be098c2d18291186601e420b8bea852300642f0862918662aec61f4263806600a404e826300fa01dc20b8c0084c7081400c84bd0389017e02f80290147168c624405f813a0814019805f00fa326202fc0190bc2129c3148395192d00ce0ec8029814600cc0148053804a014a014c0a3004a0274051827b0066099c0148c43188a30fc02f8c308053143c1318ccd182200a463b42638a1e0a4403b826318190a4610280190bc2129c1a18c7284cf143c1e185cb125e22541f7841105cd00ce0518267091a00941e085cb0a1e34dc13d8291112a0b9428f84590065099e051848d0a1e01d413382cd8f46078415684291211099e051809d04ce1234232827b0a1e01d462080771815099e28780190bc20d0c63a4209831e0cac00c85e1094e1aa416640a38662028c10484910a0e0f0404e839b031e236c1fd860904ce19a42d28ce50b1a154a1cdc4910a0e117c61f420986620274104839b016302c4642439b8662082404e839b016309741fd80b1090a33aa12ec18f0032182412e86690216339430a8d1a87373334667832f18e508f600c85d90b5e129c1cd81f10216346a058c3c3117e08f40584209814630cc19880a3013a30fc621820918890cc6051848d0662141c22f8c33091a0cc4283845f0782028c04e84b506ce31145f48433186112d624683310a0e028c22f8c40866312340518331096a051c61944b5990e0cc624680a3013a0064198850100ea051c25a85e10c52310c5898c30896b051c03c84df013f07b41c683f7013d0cc6051809d096a01e425d813706623044609832f17ed0cc61e1848d066203541fcc3d307f1137e5f38bef065e2fb225dcc4518860cbc61844b5813a00642f0862919a200641cac39501d2021a243c9a7082b1d7418d40a38a36028a1fbc13310da04d2051c0a3013a0b7c64340a3813a0b7c0518019026e3224632838315e629c431483710bc10b7e16f86f2873700641958a1e83b3123437a40538782236c248840b03b2143c0294029803a00a2131cc1300be2fda014c07700510826195818f09f62aea056c60904ba19a40568ac2838b129c642409d813a143c131849507c610540e283b504220824437839b0dfe07842f981671212148c0e5857909ca106a1cdc263013a143c24a81c503e210541cb846504f629246208c0f0eae2d6a17dc733097508e6256850f081a1fcc12d817909d216120ecc5cb0a1e07641b383870ac61e9c11c42e58a1e172c172892e84c70274112c02518bd071e1e98224813b071c24a82fb04c6071c04e8371092a0f8c643831d8a021bfc1c6874506390dc65fe807718650c760f68d0b090d098e0e3849504c60bee4c083c3149202fe3e683f7110a02fc078837084c702740e3807900fa0f8c24a8be9188230f428086ff06ce0e3451684b51a55071e629809d04c6168c0e34263813a098c24883c10a0e117c2e180830735098e18e8c5281ff03fc17682eb05f6098a18ec09d00fa01e418e848d0bd612761e1839b98be0d9c5f9431d863a051c62f431d813a071e03e8c24813b071c26f809d092a142c5288bcc813b14cc24a850b14a214fc2fd8a49187a005c00380e7013a1aa46618c7116b20cac1cd88c907f6126c24e831d0c42302a2fdc4950a1629446624533892a1bd226fc1c707c614ca22cc45909be0cea299c1c70bf614cc5dc4617864205c2299cbd117aa12545248147167612545d58b9f002214ca2fdc5fb001e071c24a8617028e29245ad461b88ce0cea30bc017092a29242e645fb838e178435485fb190e32246458c8307ea32140428c648bf717642d785e10d66071c24a85fb1492185c63c8b5f19920fd46678b890656063436a4617892a051c280853318ee30c463883f503a6277463945fb99a612542998c74838f2ea428d81c70bf6005c2d18c248bf7071c2f1867118be1b2c62d8c5d0c120fec29687f2838f314c2fd801718be1404612845f19d612341fd8c6118c631740fb81c68c2333c409845fb8bc21aa462f85fb091a184462745fb828e30942fb8c4e8503191431985fa834f1fcc35e840d04b6069c140405f80be06341cb8921038d17ae6118c2f173630b4615832b080a17aa308cc6318c2021462e45fb84961aba2fbcc63044e1ef2208c3c30821142600c869481ab22fc06a41499a2a0522148c509052102a628380a88a37141c28d436f8a020dba270c49309c10da621283688bdb12b457e429986920a622e4c4931925076628481d88b8717242e145eb984201f4626405f865617ac02f80cc8bd723542fd8084847b0f2c19d8467022a08f422687cc8bd3092c2f3c32b019917363c08b488b9301f403c8be48713101c1c445c5810a1e743bc45c3984601dc5f84103872e040a2dfcc75049a31c22d6c42d072515ee03d8bfe8053177c01441a58af606942c1424983e2) (ReplayFast.packedGroup 6 0xcac2ce81730252197c12c8aaa80bb33dc630800118b2020462781d718be074c1a28c63049604b461282391752114c1848c5b18ba01d402e837903b2073c28b85190376071410bc64102e61e520ecc4ab088e1c3c09a856102e604a429488770226166425c81f1018a085c22a405d81021d64049805d0cfa18bc4e241d7989e000462c808108ba317c69581d302e6318c43b81f1044e309462d80bd022604a20e9c24d18b502a63198645015227120e4c617061d071e20084c6838b12ac25f84c309e60c4418c830d085a19b42948d050a2900ee48f85c9043a00ec34f40e9803229fc0748750834b07f400e81c4832f33dc629418f800232020bdc6471a4629ec04341678d96331208cc24b138a204438540bb80fa007405d40ff8a161fcc2068829095a25fc2ca81a4817703fc3b740978dfe2f4202bc5a70581014e00c8330807b09fc0f74001800200f2021c7f3081a14b2000c0010086014c248850708be30e2029c0bb000232d2021c043091a000404b80568087000402180bb00ae014c65a40578002010c0b38056808702ec0008043092232d2021c0010a16010a05dc0010176123404b800100ae046463f8cb7065e31b20b3cc7f081e32da08cc1d90177015c05d800118da143c00081188177000402b80bb18fe32c465b81ff031e2aec2d386250c4e1a4c358849909a102ee02b80010176142c63681198bb6078465940bb80ae000463f80bb0b4630e205dccb118da0b942a340a983060b3a02bc0570002315c00083e31969025e2878075195d024668a82fa80af015c0008c57012e00041fa8cae80af000402b809118ae000429584950c0a08446598d150dfe059c25881cb09c9024600080910786315c24a8a49015102460488096815312540cb8910812f000465940918002315c000849519ee02441cb8c390a560c7463f820116aa1d5c6034091892a24443e688bf07960dba02bc0570002315a02bc50b00021254021ca51195d00f60008bc88053080446040018002143c0148091091a119402b827b0b1602a467b84e3076a0efc11b8455080e323c218809704aa093c2dd81c70392075c07a8161007a010c14c817a81230004012850f04f6024448b85cb125e102c44a83e906760b9a048c0290002015c029827b0b1633dc01282670a1e0ed41df8237012204642038c8f0862025c12a824f038e07240eb80f502c21bdc098409781760732048c0010052009402b827b04ce0ed411b858b08e20be44b688b906a60d641a682e916da331202bc0010e9e025c414840d0fe6096c0bc87390175000602b80910001065e45f861b0f99050e0a1800b001a2cd20a1cb4300122da2000c001032e00a405bcbfd001a2dda000c029032e07ec02b850b000226f41e1853f19d6074c24683fb047209745c1800d1819000602b81d90052065c1718cf7052e08e41138057000600040fb840d0fe6050c1cb8627016e3414085826e852f2e1c0068c1084df0e2c68985a5048e15fc14380f684730a5c5f94197832e08e402b82e304de33dc0148417059a309461882e518850b360148c75044e0b3462f4331830e05aa172c1ff05990b8e014858b00ae00a420b82e1970a00245ad42cd8006000407f875e80af146c02b42639692002c5f440bf969e02c60058bf680af00a402b80b1017e09bc0fd41c58cb203fe0b98270817f0714058c02900ae02fc13183c3059a2ddc058800d091a03fc5fe42cd84c6000c000826f136e0b0c0c3824b02d50b0e5fb800d16e909be67b83c3089a0fe4137426399ee098c14bc00d16e5098e67b849c817f015c1e18263092a02fc48742638052098c051814700ce0cbc148cb4f00122dd2131c029047b2d2c0048b7280af015c11cc02903f608160758bd083f72d940068b92838b00a404ecb6500122cea02bc0571866071402b809d097630920e2c0570052069e5b880091691015e02b802916ee00345fe819781d6321a033cb5100122dda02bc06700ae00a44db80eb000600040fe827102e61d7c63a4057858631dc161813718ea1404638805718e615a40fb832b09f5051e5af8009171102b6280838d0c01028e5ae8009170d019e03380a319ee318a051c02918c62d7c24a800b18260c74669406780ce028c67b8c60814700a41008003013a2dcc0068bf3189e092c32c81731a56317a04ec15f012a1254388880302a5019e03380290b162d2c24a831d16b5019e014800900162dac5b98495063a2e12019c1ff04e100a6014803300ce141c248845f173d019e033827b013a0094133409d805200cc0128ba480cf019c2d180ac80cf00a405180ad17a60f0c1b3802900ce027409b8bd517722e4c0ff807903ee07ec5d540ad805200cc5cf40a380522f42033c02900ce015c2808bd080cf12340198029198a051c5cf40338066019c051823900ce069c01940a383b2019e01480a30066027413d801d17a21e8c0f880670bc201dc5c94067803a04dc03340a38a3600cc051848d0a1e01d466240a3891a143c03a82cc80bf18a43198a648067027416f8bb9005300a4048805f006600a411c805f034e00a202fc05f1912017c04e80330052142c0518ccd05ca310a051c1fd00fa0a0c253818718f5017e04e80330052142c02f80a318660b9464240a380be027401980290aca0d7405181ff0656063c55d85090c52189433786930772))) (q (ReplayFast.packedGroup 6 0x45c04441ab80122d4a08ec50502f612b40448d2b046207b42c8817d02fe148c2ad81ab0b660472044c089194d082e00984c4817b141405e408982f604dc0448117041e073c6688cbd0fb6082c31f420f8266055c0108cd1010e18a431386650d6232f40ff8021074a0b640f2c49f0a6d045e27f823103da164408f8523071e2ad412140bd891618da044c20f02f602240f281ed0a0a12b405e8157026205f409485b302b212845ad8cbd024616141fd82650c22310205ec1e503da073c2828cbd022e02f4665411783da008409f86290c4a19943498bd1044e0cb433f40bd891616c429086490c7e0922044c20f0a0a00840bd84ad026e04cc09a815702e605fc0448591023e148c1c78243035616cc307857d07f6091c08b829d060602f40c4844b122a30fc4588cba811302242398cca841f05ec10781ed18e9083e6378505095a04dc099813502fe31d42c8811f0a460e3c12181ab0b66183c2be83fb048e045c14e88b1017a30c20bdcca3198a07b427f8c71041e331c65c802102f5083e0108d2b14e2060c0c48cc307be083c4da41af97562dd42c08b4e81f704cc098818101f606bc1ef422d81020d920bdc1ff045a0e940bd83790d6a208a1e5c13703ee29c21e2c069030e017c195840286370c6c0408cde86372d8c5f18159063600245c643c3882a33a21e0c5e51a4629921dbc2f3076d0efe0ff8d1315ca06e21ddc50d0ba10ee6010801d16050ede034856d067d0e5600c8394876b1004670439b88020c321cac0210ab10be612582f886ab04d4099817302ae02ba0e5c15f0395034e00080d285f3007c1aa419780120be201dc03b032d0e2e2568ad885cf007c173437386e60c3a103c5b1091612bc19482d3061e17f4334839719ca081a1bac5071a8d099e194850f04cd0dce3348d1d00c50dbe1b98bce86b7006c534435989e613742e042cd859a31121aac3af0d361fc207cc01b01f10d0e1fd834286a7320403d8bfc869b1d9464a43458af63242021c3f5008509fe194801b04fd0d0e45d8b15048e2b5207cc3290a79009e07c802685bb006c196818d05ba1de2115c3a70391019600d80810baa34742f186ab0cce0cb40c6841f04560f9c26a810f00c90cde00a8b3886630cb402240a981520c76200866f0d0214ec18742f9801e0be2184c87d07750bee256832b031a16740b9877911a218b4188861309de2b62021c09b00850be6034803485db01e40408c1485d301f40408c4685cf005c0088b3c85cb123c37a42e38f2e0532167c56b09850b3661c8c3f0902310a046c3a501190b0609484c08363026c07f41a9892a06a40d88354853322142244241843a0902022c00f00890a561f88548852718f429c869084ff224436986908483124c14980c1048205a2137c59108f103fe02180fe84cf0edc19b866709ed033619680cc84bb0e5c19c425b80360cb431e424f843a13b42e440578496015a0f1c24703c508de1e280c2808b0024022422b865a1072113c32d1191082631a8ce713f5072600a82f303b9065e248891f078e0874231418f9676049e00b85cc823313340934103890a161a036c06d0ae102d600785e0809f02d40278103031e04dc5bb8bb9070600646438a7117fa01ec00684868207013c63240b5832e013e02780b518da040c040811909222f240eb8cb4827b00642ef8b128233040c040804f016a31b45e48caf023232d44758cb70496014a08cc08103ad040e0278001195902d60278cf718ad01d604082010752005c2ee80b50ef9017624888ea809f01740278075026e040c040813d04961004104805317a22f3408c8bd304d2239419081f70d150466125813703fe344c08c86450c8207dc337862f0d7e12340e44209810206940ecc24b00a62e7a0d2c24b034904f609e89b702d7121c5ea413d97aa00640c38a7119a5040e0008cc116fe040c6048079001a04b65148bca820704dc0008bcb0f1a006405dca71197901d6027805d00ea04b40408103027a09a41908c7916ea2fdc5d58401001a02ea09ecb7517ee30c400682de820731e40818baa825b01d40408c791756040c248812d072e0bb4190875906f231c463a84fd15460a52096c61918e20cac63988e518e9040e00c8401010231dc0bd85570d0619c4639831f02060c3a05dc0190d21013e096805d009e020409e849108e614144758cc3031202ec61e891f078e09a417c8bcd0676082422d80d5137502ee0fe80ba827b013c040813d02d62f4c027808102d604dc0ff8bd109fe09343658591023e07dc55a870b0c86091c095822a82d700640c3816b048e075c668824d0d9622ec1158ccd07f605cc195865e83af006458982e50bbd04f666381ff198a1b2c66181890c86055c09e8629179a0b9467f404f8002013c65f849111d632e2027c00119722f2c0ff8b130ebe013c3148173048e19bc21f8cbc825b017403a812d03a712444758c70825b31dc0ff8b7501022eac074800d17ee31c463a84ff0b2207b455a811e80eb0004637405d99ee017403a8c4f000231641a28c63025a317462d88e518bd0716264816e825b092c248808105760de462f84fd0b0e19b4318830f138a0c8426782ed072e194a03ac4910a0a12242568c5a80bb000467b805d090a123462e8c4f18be01d41a28c6304960c245d44075989e317462d811f0b222ad40f38ba903ee) (q (ReplayFast.packedGroup 6 0x7404580130baa34740098b8517a232cc6538069030e0ca403140878186001c0438c69003a01e45fd4087810e030c00e80888197001c64340c38186001c63a40c3803a162c00380130bc218a41bf8bd08163178431985e30d8a092c20086170a79001e00e80070002030c36580b10106032c1a680ad068a004c1e282fb16f1032e00e80010026020403c81771836305c1e28b96816302c400380c30d96004c00e813717fa2ddc6328c8512de0624672835e8163001c06180cb0026007405885e10c52074c07340cb80261b2c00e858b0bc2017c25e8ccd00ba330a061c00701860074000808306a600740008013010201e460f824b08ea2e5a061c0070186319400380c3003a2ff45bb801312de33941bf8bb88187030c06540ed86560112065c01d01622fdc0008c6f05a6032a073c47d18ed032e5548c7916ea2a940098c6d080214f42f185e1118e110434186710c52024c186837b06fa0c4c0ac847d0231030e00e858b023a00040968cc080df161411780f6800f001c03780c31906007404540c380de001c6418c711946004c00e8b811816023c4b7862902b211f417f8cc70a42330a037c00700de320c00e8079181501be0038c83000e31c400e858b00de3322056cbbf00f62e42003c007010f2ddc00e8143026e0e0c5dc806918fa09dc0764007803a001c043808b83a201f403c8081180a2fa4604840d0fe608dc5c98c07072e02b4608408781162dec00e8b750b16004c09b85e10c520e84687813f010e07240f88b83123a2e1a045c08b003a162c25680130416178434182df097a017c06580c306ea2ccc61f40cb80261784314837f17a5030e08f83790b2213fc0d280e70186032c65d40e7823e0de465f80cb868608b2061c48b111e16c42128369052a0e4a003c01d000e030c03c8b6a81872dd400e858b171228a45b24007803a001c0e8808b835e31aa003c01d000e022603c8c13180a056412582091725001e004800700261784314847d05fe01bc667807119a901be0098055849600de0618054800f002400985e10c52001c07385e30d8a041c04481590b0216240e4847d13b20bfc1798035006e04840658bd5088201bc0c282210bc61b14341824b030a0154347808b01260ec2083c0130bc218a42f186c503820714083833519562b7410f86bb0802015403687f483a301e45fb41858bc2191412588c100b615bc0c240898012230c3628683002600746048c0718260c7c29e82d50111061602a81f903e606140e882b0820f007417685e1038207140838caa838b0a0466c41c18502336a0d2c2750b5905de04087d081871a9c3fa40ad83fe083a044c5d50bea1784322824b118215bc02a805b0fea07e40f98185027205dc0ea80371af21182041c08317ea01ec6334083810201e45fc401d810609ec00e8083000203ac653401d803a31fc0418bb905fa321a00ec0ad003a0814041401d81120084061818714e20694308801d00fa31020d2c08902ae08241258cd28187020c63682fd18e902ee0758c74815b020c0008395026e02b405d8c64815b020c09b80ad17a202240418137015a31d40008395034a030c66841a5865e334a061ccc5010600040388ccb00be19943378ca719960d6c1cb80c307f61824659417b80122d6200ec17b003a07f40d2827108d62f520bdc1d9188904762af8081023a02745ea85dd0bb2092c682862f03890476040805304962e240a383c316bd02be0748baa8107070401281c10106047469581730462055c0578bca823b31bc041c17b038208c40ab8249023a34ac0b980af01062ee4132c401049602040b787930c1a18cc31886810c9e08b418f857108320f5c13682d10b1d05ee0e0823102ae04746958173015e02245ea404d895613f424585b90342139c1a583e5009a148a08ecc65010209240e08265080204dc638817b009e31ac2898c7709fa04744728c72823b182c1938c310eb20de408e417b96ea020409b8b4f02f6082c27e868304861802132c08918f1092663681c10462055c6958173015e2f22121c379045907060e08c7503be0d545e841c18112334c6438cbd18ea092c040805317a1035e010805f064e22ba015c0210056017a044c08904f6035a08ac3fb046d035e06b81c081df000465340d7822a03bc12181370112142c23980d7190d090e0448473026e142c06b87f3072e32cc66881ff17a2083e0c386a281af0e341b381ed0a4a180406b84ca822b04540e0c0890002328c2a68ca6822b03bc044850b000204dc3f9840d082e0e5c08a84ad14a2125c66585430b0a091c19c8bd0822b022420b8cc481e3008402f86650cde149a077c08918e2153463a40d598da0c9c63940bb870602ea044c0d5011204dc077805d022e0eec64340ef8776320a06ac089026e0eec6328c7d070602241dd8021017729c4643408981aa31bc06a81b50112013c5ab8013026e1e3405d40d5811203540da804f010203bc132817b05be083a077c1b5009e0174239813703ee157c1218291050630c206ac089036a013c040813701aa03bc08b817b0636075c5e840ef836a013c0408167049103562488269123e0f1c1a480d501e2045407781c106750a7608980c484cb0a4405181d7013909262af817b04870f2c662420f9886075c5cf417b852231dc5d581ff01d104760f687bf0c01022609b817b023a) (ReplayFast.packedGroup 6 0x2cea0c3c01d002505665e880b901ce0562018c0eb075a061c0038ba90a0200040188b3b178e00542ea8ced000202e417982d70f0a2f5402a8baa81570804055418781d6061c03c8b92830f02e40038ba901ce2ee20c2c92d0309039e28087a303c2232c10a821101ce072c2724185972201dc5ce417784261e8a0bac201070105ae68a815f07b604040ef80dc81ff0bcc28e40b9800e2ea407f80b902d600045e3416b803e2e7a05cc16b02022924249848307b60b940af850b012a1bdc41487f3081a097c05c803900dd05ae00080ff178e058e00a8b3a82c30b9c19b8ba081ff00045e3815901fe026c5ef815901fe124c5248203013633140128163177103fe0b5816101fe2f320b5cbcd0a9a2f420b2c23117a1058e0b08b3b173e058c0058bcf03162e4a0b1c16100fa0dba0b0c2e502b3001c5d44143826604d40bf836a81c30de408f8c5e81b30364070413f847e04e408e86a4827b04e4018817f08d904e6399823f01ea0834247823f06d6054a09bcbb9067e31fa082c59702fe07a40828288825b02042c441259a2a05743a285ab1aba053c135813281bb262437b80dd0359024612b809082430f4c10c8128823b0dac0948436823304a4080411582be1842087c1750071041e61c8b49064e21d2072c90102690146003848f023a269408e848f18ae0394191832500a103962478c5718b6122c630811d020e0454035833d07f604846314051891e122c0878115020e046408e8c61074a316c62b805101ca26741948ba880a32fcc08b8d2b18c605cc2008b7304ca043402881e318a5039662d8a89151a0de41bd837d023e1a5c63182af0ce6100407283168243043c245848f023e1644307811709ae06945b6411d891a123c62a4119891e313a083c1150102123c629811500f6123c0838bf2822b123c62c410783be041a088c01b0bc5043e24780d6820f12142e740d7800e317a00bc01b002e309a028c003063e2204028888a8113038425183bd0a9d014e1258cc8803b183c14f88ba80272be4029400780260074003808917f9022e12c80c2804332144728c88800f0224010804f000d00ae19486670ce2196c369830e8043022c010801d00be0224015408b8042022463e4053825228c406140218026022463f80130112014c64280890042319406b83c117721aac24d822680a7041c044808b11ca32245bb8ac9158a007405b800718ca2be4087848706aa0ca40c3807706e207ac061828b02260454189831500a60e5c1d5839d018a174c0f8845102221422029c1870652196c10781bf0cc218bc0294115865200844e084a10451043e0448bb8820f004c0448c828027022400940fd821e285a039c08100e5022e044808a81f703d427a82c081e32d540058c0681df16cc32440e783c224a43d18503055a106c2d0846f0be5037623b80dc811303a401280e7003a303c00e808900f6121c5e840e7997a039c01280ee81cf039c074c02518e9039e0128cb304ce2f4206dc1db1195032e2218b36818703d40948d02815f310403b8c0e8117004c6434089970a0034607407380f22e5a02fcb7b001a3012019cc09001a2dfa009c007009e004c00e82c30057004c6388013003a00ac6358bf718da2eac0108079065203a414981ff18ed00ae00e8013010631d4552813718d631bc6368bab015e230c07c80db11220ca40f881ff0ce231e41ec8397073e0c2c63b8591122a05940cc819f03ee249a009c007009e032c00e8013011600cc0398b830056030c5bf402b970628545088b7d0042017c337866500560c9c06b8ce306820c3c178839f07fa0fca039c073004200740068c0d01122bbc1e08c09048e1a0c4dd8c0f1176047c1fd824280e7008424385e100be2f3a019c01d0026022c25780e701f600cc5bf8375052e075c5b240338026007404580cb01f603c40038013003a022c06580fb095e04dc07e81cf006605cc0958793048e2d943af81d703e201cc5c3403396fa008400e8163026200cc0f78161170e041c5b240f181e204d40bf8b8081f7121c5b240e7802612bc065801d0116039c00680fb18120dd414b81d7172503ee00e80cb0026022c07d8013095e032c00e808b000e04dc07e81cf022a05cc0958793048e2e4c3af81d703e201cc14b4115803a301c0108163026200cc0f78161052e2e4c083c12507f6081a07ec01d06aa07ea07dc01d01e204d40bf89ba81e31a940ab82bd004200740e7827d03d609e401981f1017a0a5a073c0210bba17642f085d5090e00dc682862f0c522b941df875100a614845e940cb803a004c045801d180a2dec0068487178d030e0788b7c8113007460680f1180d01ce09885050b62122c07d857d0a9609bc37b405382ae04e407e81308027004c00e805300f201f46028c1317d2301c1258b93030e0cbc21e81151821014e00e8053004202244db80728113008400e824b01120152029c33500a62f1a009c01d0026000c4db824b0113014c0fd4013803a004c043c0810fa5004e009802100e701540b54013995628a45e34007800e2d440038b4f000e00742c5801d168a01e42438b3a800f032c0438001000e007421c8c75002600742c58cc500ba2f4409e8cd08027004c00e858b00e600040098cbd196602242294073891a332c0398cd28113000465e8cb30802334a043c0cb010e001c00e858b18ea)))) (q (q (ReplayFast.packedGroup 6 0xc643f0846900ca0184170804a80cb142c414840d033101861e480ab08f5012e00d85d90cd6012c659405d81ae067c05882c90036035c080858b033e12b42cb8179097e15fc1a8856b0632136c21a8289039e04f40f880870ea101260168b73009201740308bf3189e01e462f811f1176061c1238b4b002a1fd40b985ed162a0d442eb406196e6012402e840d01c20fec01680d718b2021c4d2891880bb00345f9404996e6315c0168ba900360ca4032810b00ba0fec20680f3061e04143348d1d00c201a403a8691047a012462c845d018617e408983a7184901d603e808118522d34089845d01850176016832900360174085802d047a117403a81050186044c1558c25117a0e14630406598ae2ea40458065047a117403a88bb18bd0196016801b00bb017462c80810bc6199c1b08c4f18c2019401b856718b9022e62b802d17520ca41fd840d011608f462c83eb072e0e9c0e18c24811700b419483fb061e19ac206801b0bb2020462c407584a6022a02ec41718bd00b625681410a5e0504016805d028200b403a811718bd01d60a0848d000201d408f8191034a05f41c5816509f101d60a0802d18bd01761268c5e805b00b467b84ad037e0d1c02e82bf02fe165c12984bf0ad61364213857e80bb017467b81bf068e125413a830701a61f3409c8308805b000424a8a5100ba33dc59080a7023a0acc163803102ae03ec0958099018e0004170807516ba32fc0168b8680eb000403a402d801e01a4040802c80eb2e1465e8cb318ea2d6c040807501da310409c8cca81f700c400082b319ee2c846b881350352073c09c819308f6188c0f8812705c21d42053c49514a212b405381af098635c42cb82870aee15d407b81a902d203ea053c0a700022c8402e8cf7197a33446078b5b0f3e3102053c17f19ee1254090847f02ba029a0a0c14118a9066612f806e82c709642bf82a50552055208dcd5d023a12b427f811f0b2207b41c7811a828312b40cc8ca709fe047c2c8801d023a35740f6838f04b2046e29181410af9007625684ff0b22047c021817d034a0e2c3a28129024600742be84090b6616d40b1811a81a3124c068815302ba0dac077c5050926086c07741a182f2160a0cfc2e5036106660cc8ca10086329a0cec2b7095a130c25f81790ad616d42bf419986ba329c0c8c11f162a34ac0d241899aba048a0c2c00f00121bf20b4c2b3054605a20bcc4c3097e0d4421340d78e9e1ae40bc823301ae095c0c0c12906d604c206bc6bd01ad0596238816388ee0e4a0b0c27302c9053e6198c85190231fc3058c8a826732840dd8c7c821f0cac0c6837281db06340764087810e0d4a084c09502be0f6c0808a490fda068c0c084930446053201cc15f058e345410987550072073204bc7cd1042034a039c4cb0e26243a018c097021201cc5e881590061025e04b8baa81ff259424a85c10676119c21087cc812f2f445908bd517a203fc012809681ff00045e88025179602045dc4097821e2f445908073012e2ee45e781ad1792092c01d80ff17a5043e0008bca821302c45e340ff863a1004361868481630b4c04b8189179602c4039809717aa2f3c59d8bc905e60c9c67a83b4816301cc0b140ad804a2f42039cbd1012e057c67b8a4907b6040437780130f8a1e841188493039e05cc0be810f01ba0664090814d03060a9c0568073016203fc5e28bc1177e2f0c2408bbc81ff03fc5d98bb717622ed42408bae81ff1e4c1258bd481632eec5d685bd17b902b61c4810901ee0fec5e78bc717920c9c32f8baa8157086414e40a782d20a8204ec15d095a0dac0948304812f2f4404e8157012e029c2478a4909560fd405681cf03d6078409c88e3016202ac5f08b41173203fc5d340ab82662cfc5cb8bbf01562e8a099cb3b173e0bcc14780ff172102c60b0818517b22cf45ca8bbb17422f6c06483a902e902b60538bc707ea123c5248097013a055c59d8b93179603fc5cf823f028501ce03980ac813b027424780b1029e0644352813301ea079c5e840b1813a02c20b2c6a507a603d2058c6a502620f4c0be80f4813b123c0c98150812f04740b2848f0956025c0538d5d027e123c524809d032605840cf819d04c20a940d0832103822f645dd8bdd17ae2eb417480b0838302745dc847b104e0bcc59d419d832604f62478154823b3574094811d0261029e39984ab1ace00040cf848f149206740538623134212942e083330722139c0e0813d04ea0a6422b87cd0a820f3410981390a2207ac2cd41c194921704000817f025204ac09083e501a2084422785110a52221418380d2827b067424784ab033e188c6b38a49094a170419984c30382243c2a084ab0986359c000813d026a0f3444f851908de167a0e0c19d0c4612942558d67033e123c524830708de04d428c880c835b00040d68bca833b123c52484ab033a07041ac84c0838306fc26e8250837f0d3c2c941af82ba08ec097419d8326123c0ce8142835b02745ea8b3b17922e7c2008544833f02e45e5819f16422f420cfc091177206b45e3848f149202040cf8bd2835b12ac439419f9676005417982d917a2198c08f8d1106c506265e3809b0311066627f85910026057c1ed8095056e07d408782e283132f2c5e98bcf17a22f2408f8379074a0c9c3f78b9f0e2a2ee404083eb133a0fec00a801d0026) (q (ReplayFast.packedGroup 6 0x26da015c029003a001c04d8c63005601ac62f402b800e313c0fb8c5f1752271428085e5005500a601480e1190a0fd46434029800e314c014801b006100a663f8c65003a322c0148a490202124c0b98c890b8a0342014cc65003a2d440338c8b064e000464382b910ea03ac16b83710cc2080c3498c89010a034200fc3ed01b1005e0da807d002e007c0148109016100a6066809f0b15007e03e8017003e124c524807116b601f400b801f0926292403880091709007e03e8057002e00fc0148049003e2e14038c0eb0b15007e03881cf026a05cc00b8009007e01f402b80490402000c5a78877003e2d6a038c03f00ae08041d78003051e06e431f83e103c901261ed81cf00f20124147402980fa005c051815f18ee0db400e8cd4803f007c07589b6803f03342a6858a802f01f402b8017007e007c00180290a0e124c4758071019e015406a829318d900a600b807d00ae000c01f801f0baa33b446986b3003a00a41fa8cd1075e08040f285f08053000c01f8057003e175467680290a02332c65985c719a100a602b803f11a6191400f8003019e037c05580d3005231ca06fcc6d005232d2067ccb70156333a00bccaf007e015c0018017003e17546768cc30156171c2838cc6802f005c66240578002015c5bd40cd82be040457c823101b9015e02b8001014f0074651405780ae0004635405780fa015c0018001149206ac071405780ae0004655405780fa124c2478485007e000c000824b014e08043f888770c8a05cc02b810116c233743c880eb1819015e1258056814f0004654405780ae169c1cb80a7019d01f603e809d800200b203ec00718be315c01f801f0006140400b807d003e315c62e818b047101f60558c5c80f3007c1d7809c807f00fc61c406580360634088832d0baa107c35580fd09a900fe01f8c41186201e4001801700fa29240af83db0906124c3fb824704960194622407d802e30fc08385510316098a03cc001186d000e001807d00f22fa403e800301d63102001c00301d6001c62f800301d6080c6ae80cd19a233146598bd1003a04fc66985e91995033605d8002800b092c66b8cdd0bce3342001c0790002301403c80cd00d6306403c8b93019a01ac0038c5f00f203340358005000604e43f686a502ae2d1c1db8b6e819b01e45fb800700f22fcc1018079019a007460540cd80f2303406f824b182203345c940df80f2304a045ca4902be1214045406b802e140403580df02720b9415e81eb0406342c07240df80d6035e0038c5a80d70fd404d80eb000e00940008c5318aa2fcc11c807900d60e5c4488ba880d7026c003850106ee0fec0008c55134a2ea41948690802f0094075801707ea123c52483b300d6005c2478a4901be154400085d519da035c15c813681af035c0358017091e292406f83f505ca154402a8cc8802f001c62980d7002e03ac00380df184a08e40038c5b11ca00742fb40178002005a035c00700d600041fa8ca281c729240008c37066a2d4c008803681c3001c62940df81d6037c03e837081bf2fa403c8c3281af001c62783f518e1005e00b83b91751034e0008ca901563332068c1591771031e10881cc813312540008098818708440a440bd841a086407a409981fe11dc04b405d80ba0262058c17b171502ae19386910da618f2053c3fb06ed00e601c816a813b01f40ba40898112358a03bc07f0455017602e8d50805f01dc0174019856a03ba00bc019002d026e0038c56811700040ca407582be1fda037c00118f901ae0008c5480c30004651405d81be0fb4487404b8256054c0a5815080930bbc063813a8087011c140403f800e3092017c011005e188201ec0eb198900ce00d800f16a500b60038c54803b00740038049003a035c629401d805a010c0c8801d02fa062408d402d800e317c04d800718be00fc06b8c87005a31d42568bd1003600cc6ae811d027e08640898ccb196603140c68327072e1a843c382db09e20c4433084c10c5e05cc3bc4033800e035c643802d18be2f4400d8cd1033e10e401e804b07f632cc194869100d600ca025c00718be035c02e8c87005a00fc03084ad00de0af40bf85970096130a037c0f7022604e41b582c700dd00f60038c5f01ae017401f8061095a0a1c03a8583090a058c07181430c5600f203ac287095a10ac0bf817880c3048c12c8253041a057409c819b029900fe0308c4101ae321c03e8007005a317c02e8c75007e07c404d808b00ea091c0a28245037a08d410b812e8117310466883af07f632cc2fe8bd080eb310400380d7190e00b462f805d00c200fc04d8cd1075e01f403a848514922f4465982e1112101d604d84ad0b0a160c152859702c1018600380d7190e00b41698c5f00ba12b4030850501a205fc2cb82530341018625683cf0a1610340cf88291aba04741c3812307a216dc2c2403f800e00b46208c5f00c2031c23c807519a2124c01f4075803e01f40038c5f075e08040ba8753039e0f6c17040619882001c62f805d00c201d202ec17d00b901d6003802d18be12b403a80bd092603bc0688153013a04a42cb82ce80eb001c62f8cd10aba0ebc100897700ea13ac1704075875e007c03e849f03b9018600387f318be0ad4162815d029a054c028819a80bb056c098404b820209d418882d3095a0174018811d026a03bc0ce8595096e) (ReplayFast.packedGroup 6 0x294620403d8002010c0438ccb00ae007c1d38b70803b00040218029005600c400981350e560064016801d03b60f7404388fb1996015c00f83a5170d007e12d800b181d007605081ee8027008c0be817f002602f4025815502860a9c1ab801f018900660008023005600b40148051007a05fc09c801d0082004e1d180430046162c0b9802d002a1784319816d03060494094801309c200fc2d481dc8027008c2c58013188200646438c0f0f3e3342020c0010b1600940438040803b00f40bf8139004600ac0168029023a064c6598025046207b4026801d008e004c0408782808f010c011802d00ce00240a380a3034e032c17c403d826a00f40f68cb280830074009403d8002014401e8017042225ca01fc2f3005900f60988157006200ac01682f30002021c0cb8b7c80670004003800f005600b40198a4902be04040288173196200c402080428067003c5aa402b99ee2d5467b8495005200cc040807b18fe00ac6034033806600946594033808631fc5be8009003a32dc01e8bc88053000465640218002009465e400f801e001a00bcd150286076c0c04013808600042a8801300aa32045a880771865004e0008cc116be01dc622400f801e016c0ef800f015a00e42c5801d004a138468a81db0302084400b8485014202bc009802d0c46064c04c40138002224400985a91981004e00080f91979003e00e8031002604740a181cf001e025408c400f80860004043858b001e00b401981110cce021407c8020801f00042c58087007e322c5af8c131712003c43d81f1005100fe0008043007e003c5ab80a916a100fe0218001038e008621d8c808027000400e82b50042021c009804319ee057c080802d01ba011c01f80b680430004021801d0026292467b815f07b604043f68115092600b411881cf02e6053c65e847b059a16f40248cd48027000402182b30062007400982cb02ae008402f8c8116a22ddc0338401001e01a4263810f00fe321411f8c3280bf0004021824b006a2d5c5bf800f0012015423d803b027232fc2f38cba806b010c04080a880430004021828b1982322c5af814715fe2e24040800f00d200d426382f5093e00a405a80ed05ee0ff41ff86c903e2086c359853519a9004e0008043006200b41948033003a004c02f8c8116a22ddc200833d00d2321c087802080bf0004021802d0566092c02f847b010208640898139018a097465d405f80860004019802d00aa017c5ab800916fd017e194840107aa0cf430c81a701460e5c1204013800233046458b5f025a2e22003c0d70002010c0038c5916e6018c02f806118a6013c040802d18be004c145806b17e634ac0b9816f0cb218cc318866f0d02193c00e800118ae2a2462c8c6308460e6c1da831f00ba15cc18a8313073101ae0008043000e2dcc62c8081001a269401b405f800e017a031c00700c6017e123806b01c2017c62f406b8086092c00e8c6280c700040218007169608f462c806118a6020401b800f17510186003822480bf0784494405d863e10043014043800231bc0038c4f008601740af8c7504620b0a02ec2910087010c0168007189e01745a7801505e601dc6188c75004a319404085d503ba17d41cb83a5049e31da02ec001008600b40038c4f1492124c63b83a500a231cc0af8c75004a08c4041825b1755010e6368bab00ba001c6278cf705222d3c24a800f038e010a02ec08101d2319202dc0c3028500b65bd802d00c231f2016cc9f00be00b404081b518d6016c03a80a70669016e651801d194e000463e8081194631ac19a8cab0802016c0498759057619f41908ca50c5e1afc028817080b731f419a8b53001231ac031805d00b5018e6558c7d16a60024635806300ba1ef2031c18306f232ac63e833518d607c4031816f0c62040c0aa406398fa0cd45a9800900c601742ee406399562b74682864f00da000463e8335026501860128ca680bf0004650405d801e2f1a022c069001e243c48882ef0642061436d8062808716fc63c403d801e0152002c005031d00ae0008d15004a17bc0ef805c805311fc0ab8623030601144c18196800b00442e6400387ee3552000c04300d6000c00080608007000c2808042800700a401e80b9000a00ac021802500be000c038815f020205cc020c2dd008212a2001c003000209fc657405f8002320a01ec001007a010c01580e7005200140008c8300062f3400d805f16b2040403a8173049626dc3ee405f805200045e680050056039c64180031702015e0c6833080870004662402b8002035a014c0011985001663880018002001c0028c5e8003009400040058002143c002801784aa031a002c0010a1e036c68a818080030004014809c800300040148c6b000a00a40374005800200740148003000a057c19a87f6800b00c40158001003a00a40018017040600cc3fb815d006e017c0388147027e0012015c0290002007419a4029805600c4014802b00ae01f400e8079008502165af82f3067d010e0018043196e06cc5af4079802e080c03e8003003a162c0388d5d027e01e4665407d802e000c00e815f011600fc0234079831a0cb45ad8045171210145c34057805600a400b8003006231b402b8a4901161214161827e80af2d3c636832910ea02ec05f40438006010a023c15f020205cc0908031029a011c3ad403f86da))) (q (ReplayFast.packedGroup 4 0x40028087001a17240af8b58801b2f346578cc70652006c1d2863d001a2e02007c0070012003c008c0051905003e00780070012004461e80090f3e331a008c001000a021c0218493001630f400880c90f1200dc3038247002e054c0ab802f05de006408684b301660fec0db810b004e03da00cc397074e0bac0164017801600442ea8d1d0bea032424981f10ea60e5c1d38b81005a01145e64013805a013c5ac400f800e0024002810916b1001601c8b59181600840078039001601ec2708caf015a0014009802d038e000424a84e11a2a01cc04b8099110a02442178cd2802716a4446400f82ee3312004c007001e00cc015802d00520064009811d0566005c1cb83a5074e007461c8043023a0acc018802b005a00a42f7824119122e1c040800900c900766668241187d005e003800f0066004c00c8cb10086001c0078031005600b41ad86610c5e1de40b98d2b1965004e00c8cb10002004c0128087006200ac016801500460cb417980f1104d004e0008019006200ac01680290026124c6658017010e007c1d28cb4802f010c0c68493090a008c180802d1a2a005c10881cd007e1574123829b1236240c66885310671004e00080190056008c1808031005a00a4009872b003a358c01e84e1002e084401f8ccb0b520f3c4b587d9003e) (q (ReplayFast.packedGroup 3 0x33140f680028017057c1188cc4800b04540218005001602046578b59198a331c6958173001a05bc32c862d0c6618c40f88ced0d02193c046805d005a332436581a30c45003666281ed1a5608c46ae8005001a13fc146828500b100360298042800b331402188fb030600ec01685c902be002c0408d2b02e605b43198b59011e2e02000c0010012001465c400b800232e2002c009181600040038009000a021c657800f001a008c0058011005a33140098cc70926172410e84fd02ba0224060839711222f32009c0150bc6199c04640118002010c002808700220034657803519922e045e680ed02ce330a006c0050026) (ReplayFast.packedGroup 0 0x380090002000c64180251989000e002800b1aba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22522 : (runProg 6 (evenMask 217) (s22522,get4 s22522 0) p22522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h50 h52 h66 h67 h69 h77 h82 h98 h116
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u77 (R u69 (R u65 Z225 65) 69) 77)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u85 := (R u77 (R u69 (R u65 Z237 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u34 := (R u52 (R u50 (R u49 Z2525 49) 50) 52)
  have good : Claims4 f s22522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5042,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1376,(R Z6035 u70 70),Z1376,Z1376⟩,⟨Z2312,(R Z7243 u54 54),Z2312,Z2312⟩,Z3417⟩,⟨⟨(R u1 Z426 1),Z5212,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1558 96),Z6290,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2487 112),(R (R Z7690 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3704⟩,⟨⟨(R Z695 u13 13),Z5520,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z6566 u34 34) u98 98),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,(R u113 Z2927 113),Z4799⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5712,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R Z2158 u34 34),(R (R (R (R Z6996 u34 34) u54 54) u70 70) u98 98),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3155,Z4947⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5080,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1408,(R Z6094 u70 70),Z1408,Z1408⟩,⟨(R u48 Z2363 48),(R Z7320 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3498⟩,⟨⟨(R Z511 u66 66),Z5270,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1603 96),(R Z6450 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u52 (R u50 Z2644 50) 52),(R (R Z7734 u34 34) u98 98),(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩,Z3820⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5561,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1977,Z6640,Z1977,Z1977⟩,(R Z2993 u114 114),Z4853⟩,⟨⟨(R u32 Z1203 32),Z5771,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2201,(R Z7059 u71 71),Z2201,Z2201⟩,Z3208,Z4974⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5128,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1456 96),(R (R Z6152 u54 54) u71 71),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7359 u34 34) u58 58) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3557⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5344,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1650 96),(R Z6490 u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2783 u114 114),(R (R Z7753 u34 34) u98 98),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3870⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5611,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u48 Z2041 48),(R Z6746 u71 71),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3041,Z4911⟩,⟨⟨Z1287,Z5832,Z1287,Z1287⟩,⟨Z2229,(R Z7124 u71 71),Z2229,Z2229⟩,Z3264,Z4995⟩⟩,⟨⟨⟨(R Z322 u5 5),Z5166,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u32 Z1520 32),(R Z6202 u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2463 48),(R (R Z7595 u34 34) u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3645⟩,⟨⟨Z617,Z5378,Z617,Z617⟩,⟨Z1799,(R (R Z6536 u34 34) u98 98),Z1799,Z1799⟩,Z2829,Z4743⟩,⟨⟨(R u82 Z1027 82),Z5646,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6852,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,(R Z3103 u116 116),Z4930⟩,⟨⟨(R u82 Z1342 82),(R Z5954 u70 70),(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R u48 Z2254 48),(R Z7156 u71 71),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3326,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5049,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1388,(R Z6052 u70 70),Z1388,Z1388⟩,⟨(R u77 Z2331 77),(R (R Z7250 u34 34) u98 98),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3430⟩,⟨⟨Z472,Z5230,Z472,Z472⟩,⟨Z1570,(R (R Z6409 u34 34) u98 98),Z1570,Z1570⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R Z7695 u34 34) u98 98),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3715⟩,⟨⟨(R Z723 u70 70),Z5534,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1873,(R Z6582 u54 54),Z1873,Z1873⟩,(R u113 Z2934 113),Z4816⟩,⟨⟨Z1161,Z5728,Z1161,Z1161⟩,⟨Z2168,(R (R (R Z7000 u34 34) u70 70) u98 98),Z2168,Z2168⟩,(R (R Z3179 u54 54) u58 58),Z4951⟩⟩,⟨⟨⟨Z154,Z5105,Z154,Z154⟩,⟨(R u32 Z1414 32),(R Z6108 u71 71),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2377 112),Z7325,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3505⟩,⟨⟨Z519,Z5277,Z519,Z519⟩,⟨(R u96 Z1607 96),(R (R (R Z6455 u34 34) u85 85) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u52 Z2648 52),(R (R Z7739 u34 34) u98 98),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3824⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5565,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1990,(R (R Z6680 u54 54) u58 58),Z1990,Z1990⟩,(R Z2998 u114 114),Z4875⟩,⟨⟨(R u96 Z1236 96),Z5788,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2205,(R (R (R Z7097 u34 34) u71 71) u98 98),Z2205,Z2205⟩,Z3233,Z4979⟩⟩,⟨⟨⟨Z260,Z5137,Z260,Z260⟩,⟨Z1477,(R Z6164 u71 71),Z1477,Z1477⟩,⟨(R u48 Z2411 48),(R (R Z7389 u54 54) u58 58),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3564⟩,⟨⟨Z567,Z5353,Z567,Z567⟩,⟨(R u96 Z1654 96),(R (R Z6495 u34 34) u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2795,(R (R (R Z7762 u34 34) u54 54) u98 98),Z2795,Z2795⟩,Z3874⟩,⟨⟨Z971,Z5618,Z971,Z971⟩,⟨(R u112 Z2061 112),(R (R Z6769 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3046,Z4915⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5838,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2236,(R (R (R (R Z7129 u34 34) u71 71) u98 98) u101 101),Z2236,Z2236⟩,(R u48 (R u32 Z3284 32) 48),Z5001⟩⟩,⟨⟨⟨Z354,Z5177,Z354,Z354⟩,⟨(R u32 Z1530 32),Z6230,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2474 112),(R (R Z7640 u58 58) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3663⟩,⟨⟨(R u77 (R u69 Z652 69) 77),Z5389,(R u77 (R u69 Z652 69) 77),(R u77 (R u69 Z652 69) 77)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z6542 u34 34) u98 98),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2836,Z4754⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5665,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2110,(R Z6906 u70 70),Z2110,Z2110⟩,Z3109,Z4934⟩,⟨⟨(R u82 Z1350 82),Z5978,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u112 Z2273 112),(R (R Z7178 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3333,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5057,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1397,(R (R (R Z6061 u34 34) u70 70) u98 98),Z1397,Z1397⟩,⟨(R u48 Z2349 48),(R (R Z7255 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3451⟩,⟨⟨Z480,Z5237,Z480,Z480⟩,⟨(R u32 Z1577 32),Z6414,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2615 113),(R Z7705 u101 101),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3733⟩,⟨⟨(R Z747 u13 13),Z5542,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1924,(R Z6602 u101 101),Z1924,Z1924⟩,Z2942,Z4821⟩,⟨⟨Z1181,Z5736,Z1181,Z1181⟩,⟨(R Z2183 u98 98),(R Z7042 u71 71),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3189,Z4966⟩⟩,⟨⟨⟨Z161,Z5116,Z161,Z161⟩,⟨(R u32 Z1426 32),(R (R Z6124 u71 71) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7333 u34 34) u85 85) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3522⟩,⟨⟨Z533,Z5327,Z533,Z533⟩,⟨(R u32 Z1642 32),(R (R Z6464 u85 85) u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2731 u85 85) u101 101),(R (R (R Z7744 u34 34) u98 98) u101 101),(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,Z3855⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5582,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z2009,(R Z6708 u58 58),Z2009,Z2009⟩,Z3009,Z4887⟩,⟨⟨(R u96 Z1245 96),Z5805,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2212,(R (R Z7111 u71 71) u85 85),Z2212,Z2212⟩,Z3248,Z4984⟩⟩,⟨⟨⟨Z266,Z5150,Z266,Z266⟩,⟨Z1499,Z6184,Z1499,Z1499⟩,⟨(R u112 Z2431 112),(R Z7569 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3613⟩,⟨⟨Z591,Z5362,Z591,Z591⟩,⟨(R u96 Z1658 96),Z6508,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R (R Z7766 u34 34) u58 58) u98 98),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3879⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5624,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u112 Z2070 112),(R (R Z6829 u34 34) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3050,Z4922⟩,⟨⟨Z1313,Z5846,Z1313,Z1313⟩,⟨Z2240,(R (R (R (R Z7134 u34 34) u58 58) u71 71) u98 98),Z2240,Z2240⟩,(R u112 (R u96 Z3310 96) 112),Z5006⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5192,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1534 32),Z6252,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2478 112),(R (R (R (R Z7647 u34 34) u54 54) u85 85) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3670⟩,⟨⟨(R u77 (R u69 Z659 69) 77),Z5416,(R u77 (R u69 Z659 69) 77),(R u77 (R u69 Z659 69) 77)⟩,⟨(R u52 Z1826 52),(R (R Z6554 u34 34) u98 98),(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z2840,Z4769⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5678,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z6922 u34 34) u70 70) u98 98),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R (R Z3130 u53 53) u57 57),Z4939⟩,⟨⟨Z1360,(R (R Z5992 u34 34) u98 98),Z1360,Z1360⟩,⟨(R u112 Z2280 112),Z7216,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3341,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5065,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1403,(R Z6066 u70 70),Z1403,Z1403⟩,⟨(R u48 Z2359 48),(R (R Z7269 u58 58) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3456⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5252,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1599 96),Z6434,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u52 (R u50 Z2639 50) 52),(R (R Z7724 u54 54) u58 58),(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩,Z3759⟩,⟨⟨Z777,Z5547,Z777,Z777⟩,⟨(R (R (R Z1972 u70 70) u98 98) u101 101),(R (R Z6618 u58 58) u101 101),(R (R (R Z1972 u70 70) u98 98) u101 101),(R (R (R Z1972 u70 70) u98 98) u101 101)⟩,Z2979,Z4837⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z5762,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2191,(R Z7051 u71 71),Z2191,Z2191⟩,Z3201,Z4970⟩⟩,⟨⟨⟨Z186,Z5121,Z186,Z186⟩,⟨(R u96 Z1446 96),(R Z6134 u71 71),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2401,(R (R (R Z7354 u34 34) u98 98) u101 101),Z2401,Z2401⟩,Z3530⟩,⟨⟨Z548,Z5336,Z548,Z548⟩,⟨(R u96 Z1646 96),(R (R Z6482 u58 58) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2775,(R (R (R Z7749 u34 34) u54 54) u98 98),Z2775,Z2775⟩,Z3861⟩,⟨⟨Z941,Z5591,Z941,Z941⟩,⟨(R (R Z2026 u71 71) u101 101),(R Z6732 u71 71),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,(R (R Z3025 u51 51) u57 57),Z4907⟩,⟨⟨(R (R Z1278 u17 17) u57 57),Z5816,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2223,(R (R (R Z7118 u34 34) u71 71) u98 98),Z2223,Z2223⟩,Z3255,Z4990⟩⟩,⟨⟨⟨Z309,Z5158,Z309,Z309⟩,⟨(R u77 Z1508 77),(R (R Z6194 u34 34) u98 98),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2435 112),(R (R Z7590 u34 34) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3619⟩,⟨⟨Z612,Z5368,Z612,Z612⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6524 u58 58),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2821,(R Z7775 u101 101),Z2821,Z2821⟩,Z3883⟩,⟨⟨(R u52 Z999 52),Z5637,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u112 Z2076 112),(R (R (R Z6843 u34 34) u54 54) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3081,Z4926⟩,⟨⟨Z1336,Z5865,Z1336,Z1336⟩,⟨(R u48 Z2247 48),(R Z7138 u71 71),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3321,Z5015⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5197,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1548 96),Z6266,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z7651 u34 34) u85 85) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3688⟩,⟨⟨Z671,Z5466,Z671,Z671⟩,⟨Z1851,(R (R (R Z6560 u34 34) u58 58) u98 98),Z1851,Z1851⟩,(R Z2891 u116 116),Z4779⟩,⟨⟨(R Z1116 u18 18),Z5704,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z2136,(R (R Z6987 u54 54) u70 70),Z2136,Z2136⟩,Z3140,Z4943⟩,⟨⟨Z1371,Z6022,Z1371,Z1371⟩,⟨(R u112 Z2287 112),(R Z7231 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3375,Z5036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5044,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1379,(R Z6036 u70 70),Z1379,Z1379⟩,⟨(R Z2318 u13 13),Z7244,(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3424⟩,⟨⟨Z459,Z5223,Z459,Z459⟩,⟨(R u96 Z1559 96),(R Z6402 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u113 Z2511 113),(R (R (R Z7692 u34 34) u54 54) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3706⟩,⟨⟨Z697,Z5522,Z697,Z697⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z6568 u34 34) u98 98),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R u113 Z2928 113),Z4805⟩,⟨⟨Z1148,Z5714,Z1148,Z1148⟩,⟨(R (R Z2162 u34 34) u58 58),(R (R (R Z6997 u34 34) u70 70) u98 98),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,Z3156,Z4948⟩⟩,⟨⟨⟨Z141,Z5087,Z141,Z141⟩,⟨Z1409,(R Z6096 u70 70),Z1409,Z1409⟩,⟨(R u48 Z2364 48),Z7321,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3500⟩,⟨⟨Z512,Z5271,Z512,Z512⟩,⟨(R u96 Z1604 96),(R Z6452 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u52 Z2645 52),(R (R (R Z7736 u34 34) u54 54) u98 98),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3821⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5562,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1978,(R Z6642 u58 58),Z1978,Z1978⟩,(R Z2994 u114 114),Z4860⟩,⟨⟨(R u96 Z1229 96),Z5772,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2202,(R Z7061 u71 71),Z2202,Z2202⟩,Z3210,Z4976⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5129,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1457 96),(R Z6154 u71 71),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2407 48),(R (R Z7360 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3559⟩,⟨⟨(R Z563 u67 67),Z5345,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1651 96),(R Z6492 u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2785 u114 114),(R (R (R Z7759 u34 34) u54 54) u98 98),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3871⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5612,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u48 Z2045 48),Z6753,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3042,Z4912⟩,⟨⟨Z1293,Z5833,Z1293,Z1293⟩,⟨Z2230,(R Z7126 u71 71),Z2230,Z2230⟩,(R u48 (R u32 Z3274 32) 48),Z4996⟩⟩,⟨⟨⟨(R Z323 u5 5),Z5172,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1521 32),Z6206,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2471 48),(R (R Z7596 u34 34) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3647⟩,⟨⟨(R u77 (R u69 Z646 69) 77),Z5379,(R u77 (R u69 Z646 69) 77),(R u77 (R u69 Z646 69) 77)⟩,⟨Z1808,(R (R (R Z6538 u34 34) u98 98) u101 101),Z1808,Z1808⟩,Z2833,Z4744⟩,⟨⟨(R u82 Z1029 82),Z5652,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6881 u58 58),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R Z3104 u116 116),Z4931⟩,⟨⟨Z1343,(R Z5958 u71 71),Z1343,Z1343⟩,⟨(R u48 Z2255 48),(R (R Z7170 u58 58) u71 71),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3327,Z5021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5050,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1390,(R (R Z6054 u70 70) u85 85),Z1390,Z1390⟩,⟨(R u77 Z2334 77),(R (R (R Z7252 u34 34) u54 54) u98 98),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3433⟩,⟨⟨Z475,Z5231,Z475,Z475⟩,⟨Z1572,(R (R Z6410 u34 34) u98 98),Z1572,Z1572⟩,⟨(R u113 Z2612 113),(R (R Z7696 u34 34) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3716⟩,⟨⟨Z724,Z5536,Z724,Z724⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6586,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u113 Z2936 113),Z4817⟩,⟨⟨Z1162,Z5730,Z1162,Z1162⟩,⟨Z2169,(R (R (R Z7028 u54 54) u58 58) u70 70),Z2169,Z2169⟩,(R Z3181 u58 58),Z4952⟩⟩,⟨⟨⟨Z155,Z5106,Z155,Z155⟩,⟨(R u32 Z1419 32),(R Z6118 u71 71),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2378 112),Z7328,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3506⟩,⟨⟨Z522,Z5286,Z522,Z522⟩,⟨(R u96 Z1608 96),(R (R (R Z6456 u34 34) u85 85) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2708 113),(R (R Z7740 u34 34) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3825⟩,⟨⟨(R u82 Z920 82),Z5577,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1993,(R Z6688 u54 54),Z1993,Z1993⟩,Z2999,Z4877⟩,⟨⟨(R u96 Z1238 96),Z5797,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2206,(R (R (R (R Z7108 u34 34) u71 71) u85 85) u98 98),Z2206,Z2206⟩,Z3234,Z4981⟩⟩,⟨⟨⟨Z261,Z5138,Z261,Z261⟩,⟨Z1484,(R Z6166 u71 71),Z1484,Z1484⟩,⟨(R u112 Z2428 112),(R Z7390 u54 54),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3566⟩,⟨⟨Z580,Z5356,Z580,Z580⟩,⟨(R u96 Z1655 96),Z6498,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2796,(R (R (R Z7763 u34 34) u58 58) u98 98),Z2796,Z2796⟩,Z3875⟩,⟨⟨Z980,Z5619,Z980,Z980⟩,⟨(R u112 Z2064 112),(R (R Z6808 u34 34) u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3047,Z4919⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5841,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2237,(R (R (R Z7130 u34 34) u71 71) u98 98),Z2237,Z2237⟩,(R u112 (R u96 Z3300 96) 112),Z5002⟩⟩,⟨⟨⟨Z359,Z5181,Z359,Z359⟩,⟨(R u32 Z1531 32),Z6242,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2475 112),(R (R (R Z7643 u34 34) u85 85) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3665⟩,⟨⟨(R u77 (R u69 Z653 69) 77),Z5391,(R u77 (R u69 Z653 69) 77),(R u77 (R u69 Z653 69) 77)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z6543 u34 34) u98 98),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2837,Z4760⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5666,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2112,(R (R (R Z6907 u34 34) u70 70) u98 98),Z2112,Z2112⟩,Z3115,Z4935⟩,⟨⟨(R u82 Z1351 82),(R Z5982 u85 85),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u112 Z2274 112),(R Z7183 u54 54),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3335,Z5028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5058,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1400,(R (R (R Z6062 u34 34) u70 70) u98 98),Z1400,Z1400⟩,⟨(R u48 Z2350 48),(R (R Z7256 u34 34) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3452⟩,⟨⟨Z497,Z5240,Z497,Z497⟩,⟨(R u32 Z1579 32),(R Z6418 u101 101),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2616 113),(R Z7708 u101 101),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3741⟩,⟨⟨(R u77 Z762 77),Z5543,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1928,(R Z6604 u101 101),Z1928,Z1928⟩,Z2973,Z4822⟩,⟨⟨Z1192,Z5737,Z1192,Z1192⟩,⟨(R Z2184 u98 98),(R (R (R Z7043 u34 34) u71 71) u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3191,Z4967⟩⟩,⟨⟨⟨Z162,Z5117,Z162,Z162⟩,⟨(R u96 Z1440 96),(R Z6126 u71 71),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2388 112),(R (R Z7343 u34 34) u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3524⟩,⟨⟨Z534,Z5328,Z534,Z534⟩,⟨(R u96 Z1643 96),(R Z6466 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2762,(R (R (R (R Z7745 u34 34) u58 58) u98 98) u101 101),Z2762,Z2762⟩,Z3856⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5585,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z2020,Z6712,Z2020,Z2020⟩,Z3018,Z4900⟩,⟨⟨(R u96 Z1247 96),Z5809,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2214,(R (R Z7114 u71 71) u85 85),Z2214,Z2214⟩,Z3250,Z4985⟩⟩,⟨⟨⟨Z267,Z5154,Z267,Z267⟩,⟨(R u77 Z1502 77),(R Z6186 u85 85),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2432 112),(R (R Z7578 u34 34) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3614⟩,⟨⟨Z593,Z5363,Z593,Z593⟩,⟨Z1765,Z6518,Z1765,Z1765⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z7767 u34 34) u58 58) u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3880⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5625,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u112 Z2071 112),(R (R Z6839 u34 34) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3051,Z4923⟩,⟨⟨(R Z1328 u18 18),Z5852,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2241,(R (R (R Z7135 u34 34) u71 71) u98 98),Z2241,Z2241⟩,Z3317,Z5012⟩⟩,⟨⟨⟨(R Z404 u71 71),Z5194,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u32 Z1535 32),(R (R Z6254 u34 34) u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2479 112),(R (R (R Z7648 u34 34) u85 85) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3672⟩,⟨⟨(R u77 Z660 77),Z5422,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u52 Z1828 52),(R (R Z6556 u34 34) u98 98),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2869,Z4774⟩,⟨⟨Z1095,Z5681,Z1095,Z1095⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R (R Z6961 u34 34) u70 70) u98 98),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R (R Z3131 u53 53) u57 57),Z4940⟩,⟨⟨Z1362,Z5994,Z1362,Z1362⟩,⟨(R u112 Z2281 112),(R (R Z7217 u34 34) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3351,Z5033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5067,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1404,(R (R Z6070 u70 70) u101 101),Z1404,Z1404⟩,⟨(R u48 Z2360 48),Z7274,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3458⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5258,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1600 96),(R Z6440 u58 58),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u52 (R u50 Z2640 50) 52),(R Z7725 u54 54),(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩,Z3760⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5548,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u101 101),(R (R Z6620 u58 58) u101 101),(R (R (R Z1973 u70 70) u98 98) u101 101),(R (R (R Z1973 u70 70) u98 98) u101 101)⟩,Z2984,Z4839⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5764,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2193,(R Z7055 u71 71),Z2193,Z2193⟩,Z3202,Z4971⟩⟩,⟨⟨⟨Z187,Z5125,Z187,Z187⟩,⟨(R u96 Z1450 96),(R (R Z6138 u71 71) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2402 48),(R (R Z7355 u34 34) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3531⟩,⟨⟨Z557,Z5337,Z557,Z557⟩,⟨(R u96 Z1647 96),(R (R Z6484 u58 58) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2776,(R (R Z7750 u34 34) u98 98),Z2776,Z2776⟩,Z3866⟩,⟨⟨(R Z957 u17 17),Z5592,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z2027 u71 71) u101 101),(R (R (R Z6738 u34 34) u71 71) u98 98),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,Z3026,Z4908⟩,⟨⟨(R (R Z1279 u17 17) u57 57),Z5828,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2224,(R Z7119 u71 71),Z2224,Z2224⟩,Z3260,Z4991⟩⟩,⟨⟨⟨Z310,Z5160,Z310,Z310⟩,⟨(R u77 Z1511 77),(R (R Z6195 u34 34) u98 98),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u112 Z2436 112),(R (R (R Z7592 u34 34) u54 54) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3620⟩,⟨⟨Z613,Z5374,Z613,Z613⟩,⟨(R (R Z1791 u33 33) u51 51),Z6526,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z2822,Z7781,Z2822,Z2822⟩,Z3885⟩,⟨⟨(R u82 Z1016 82),Z5638,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2079,(R (R (R Z6845 u34 34) u58 58) u98 98),Z2079,Z2079⟩,Z3082,Z4927⟩,⟨⟨(R u82 Z1338 82),Z5868,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R u48 Z2248 48),(R Z7143 u71 71),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3322,Z5016⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5198,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1549 96),Z6268,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2483 112),(R Z7683 u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3699⟩,⟨⟨(R Z692 u13 13),Z5480,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1853,(R (R Z6562 u34 34) u98 98),Z1853,Z1853⟩,(R Z2892 u116 116),Z4787⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5706,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z2140,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2140,Z2140⟩,Z3152,Z4944⟩,⟨⟨Z1372,Z6026,Z1372,Z1372⟩,⟨Z2295,(R (R Z7235 u58 58) u85 85),Z2295,Z2295⟩,Z3384,Z5037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5045,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1380,(R Z6038 u70 70),Z1380,Z1380⟩,⟨Z2327,(R (R Z7248 u34 34) u98 98),Z2327,Z2327⟩,Z3425⟩,⟨⟨Z470,Z5225,Z470,Z470⟩,⟨(R u96 Z1560 96),(R Z6404 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2512 113),(R (R Z7693 u34 34) u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3708⟩,⟨⟨(R u77 Z703 77),Z5524,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R Z1869 u116 116),(R Z6570 u101 101),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u113 Z2930 113),Z4812⟩,⟨⟨Z1149,Z5718,Z1149,Z1149⟩,⟨Z2165,(R (R (R (R Z6998 u34 34) u58 58) u70 70) u98 98),Z2165,Z2165⟩,Z3157,Z4949⟩⟩,⟨⟨⟨Z152,Z5092,Z152,Z152⟩,⟨Z1411,(R Z6102 u71 71),Z1411,Z1411⟩,⟨(R u112 Z2375 112),(R (R Z7322 u34 34) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3501⟩,⟨⟨Z515,Z5272,Z515,Z515⟩,⟨(R u96 Z1605 96),(R (R (R Z6453 u34 34) u85 85) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u52 Z2646 52),(R (R Z7737 u34 34) u98 98),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3822⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5563,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1988,Z6646,Z1988,Z1988⟩,(R Z2996 u114 114),Z4861⟩,⟨⟨(R u96 Z1232 96),Z5776,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2203,(R (R Z7065 u58 58) u71 71),Z2203,Z2203⟩,Z3211,Z4977⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5131,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1458 96),(R (R Z6158 u58 58) u71 71),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2409 48),(R (R Z7361 u34 34) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3560⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5346,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1652 96),(R (R Z6493 u34 34) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2786 u114 114),(R (R (R (R Z7760 u34 34) u54 54) u58 58) u98 98),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3872⟩,⟨⟨Z967,Z5615,Z967,Z967⟩,⟨(R u48 Z2048 48),(R (R Z6754 u34 34) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3044,Z4913⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5836,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2231,(R Z7127 u71 71),Z2231,Z2231⟩,(R u48 (R u32 Z3280 32) 48),Z4997⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5173,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1522 32),(R Z6216 u54 54),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2472 112),(R (R (R Z7633 u34 34) u85 85) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3649⟩,⟨⟨(R u77 Z647 77),Z5380,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R Z1812 u97 97),(R (R (R Z6540 u34 34) u98 98) u101 101),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2834,Z4745⟩,⟨⟨(R Z1040 u116 116),Z5653,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R (R (R Z6891 u34 34) u70 70) u71 71) u98 98),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3105,Z4932⟩,⟨⟨(R u82 Z1347 82),Z5962,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u48 Z2261 48),Z7175,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3328,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5055,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1394,(R Z6058 u70 70),Z1394,Z1394⟩,⟨(R u77 Z2340 77),(R (R Z7253 u34 34) u98 98),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3434⟩,⟨⟨Z476,Z5234,Z476,Z476⟩,⟨(R u32 Z1573 32),(R (R Z6411 u34 34) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2613 113),(R Z7697 u101 101),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3719⟩,⟨⟨Z741,Z5538,Z741,Z741⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6594,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u113 Z2937 113),Z4818⟩,⟨⟨Z1164,Z5731,Z1164,Z1164⟩,⟨Z2172,(R (R Z7034 u58 58) u70 70),Z2172,Z2172⟩,(R Z3182 u54 54),Z4956⟩⟩,⟨⟨⟨Z158,Z5107,Z158,Z158⟩,⟨(R u32 Z1420 32),(R Z6120 u71 71),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2385 112),Z7330,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3519⟩,⟨⟨Z524,Z5287,Z524,Z524⟩,⟨(R u32 Z1632 32),(R Z6458 u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2712 113),(R (R (R Z7741 u34 34) u98 98) u101 101),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3852⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5580,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1996,(R Z6692 u58 58),Z1996,Z1996⟩,Z3005,Z4878⟩,⟨⟨(R u96 Z1241 96),Z5800,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2208,(R (R Z7109 u71 71) u85 85),Z2208,Z2208⟩,Z3235,Z4982⟩⟩,⟨⟨⟨Z262,Z5141,Z262,Z262⟩,⟨(R Z1489 u13 13),Z6170,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2429 112),(R Z7567 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3575⟩,⟨⟨Z588,Z5357,Z588,Z588⟩,⟨(R u96 Z1656 96),(R Z6502 u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2797,(R (R Z7764 u34 34) u98 98),Z2797,Z2797⟩,Z3876⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5620,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u112 Z2065 112),Z6811,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3048,Z4920⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5842,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2238,(R (R (R (R Z7132 u34 34) u54 54) u71 71) u98 98),Z2238,Z2238⟩,(R u112 (R u96 Z3306 96) 112),Z5004⟩⟩,⟨⟨⟨Z360,Z5189,Z360,Z360⟩,⟨(R u32 Z1532 32),(R Z6246 u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2476 112),(R (R (R (R Z7644 u34 34) u85 85) u98 98) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3666⟩,⟨⟨(R u77 Z654 77),Z5393,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R (R Z6550 u34 34) u54 54) u98 98),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2838,Z4761⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5667,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2121,(R Z6910 u70 70),Z2121,Z2121⟩,Z3121,Z4936⟩,⟨⟨(R u82 Z1353 82),Z5986,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u112 Z2275 112),Z7186,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3337,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5061,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1401,(R (R (R Z6063 u34 34) u70 70) u98 98),Z1401,Z1401⟩,⟨(R u48 Z2351 48),Z7258,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3454⟩,⟨⟨Z498,Z5241,Z498,Z498⟩,⟨(R u32 Z1581 32),Z6422,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2617 113),Z7714,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩,⟨⟨(R u77 Z763 77),Z5544,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1933,(R (R Z6612 u54 54) u101 101),Z1933,Z1933⟩,Z2975,Z4825⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z5749,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R Z2188 u98 98),(R Z7044 u71 71),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3192,Z4968⟩⟩,⟨⟨⟨Z164,Z5118,Z164,Z164⟩,⟨(R u96 Z1444 96),(R (R (R Z6130 u34 34) u71 71) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2389 112),Z7351,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3525⟩,⟨⟨Z536,Z5330,Z536,Z536⟩,⟨(R u96 Z1644 96),(R Z6468 u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2769,(R (R (R Z7746 u34 34) u98 98) u101 101),Z2769,Z2769⟩,Z3857⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5588,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z2024 u101 101),(R Z6720 u70 70),(R Z2024 u101 101),(R Z2024 u101 101)⟩,(R (R Z3021 u51 51) u57 57),Z4902⟩,⟨⟨Z1254,Z5813,Z1254,Z1254⟩,⟨Z2217,(R (R Z7116 u71 71) u85 85),Z2217,Z2217⟩,Z3252,Z4986⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5155,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u77 Z1504 77),(R Z6188 u85 85),(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2433 112),(R (R Z7588 u34 34) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3615⟩,⟨⟨Z595,Z5366,Z595,Z595⟩,⟨Z1770,Z6520,Z1770,Z1770⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7768 u34 34) u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3881⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5632,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u112 Z2073 112),(R (R (R Z6840 u34 34) u98 98) u101 101),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3052,Z4924⟩,⟨⟨(R (R Z1333 u18 18) u58 58),Z5855,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2242,(R (R (R Z7136 u34 34) u71 71) u98 98),Z2242,Z2242⟩,Z3319,Z5013⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5195,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1546 96),Z6258,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2480 112),(R (R (R (R Z7649 u34 34) u58 58) u85 85) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3675⟩,⟨⟨(R u77 (R u69 Z664 69) 77),Z5423,(R u77 (R u69 Z664 69) 77),(R u77 (R u69 Z664 69) 77)⟩,⟨(R u52 Z1837 52),(R (R (R Z6557 u34 34) u58 58) u98 98),(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2870,Z4775⟩,⟨⟨Z1098,Z5692,Z1098,Z1098⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R (R (R Z6972 u34 34) u70 70) u85 85) u98 98),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3137,Z4941⟩,⟨⟨Z1363,(R Z5998 u101 101),Z1363,Z1363⟩,⟨(R u112 Z2285 112),(R Z7227 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3352,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5074,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1406,(R Z6074 u70 70),Z1406,Z1406⟩,⟨(R u48 Z2361 48),(R Z7275 u58 58),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3460⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5262,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1601 96),Z6442,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u52 (R u50 Z2641 50) 52),Z7728,(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩,Z3762⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5550,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z6622 u101 101),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,Z2985,Z4841⟩,⟨⟨(R Z1199 u71 71),Z5765,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2197,(R Z7057 u71 71),Z2197,Z2197⟩,Z3206,Z4972⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5126,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1451 96),(R Z6142 u71 71),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z7357 u34 34) u54 54) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3533⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5339,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1648 96),(R Z6486 u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2781 u114 114),(R (R (R Z7751 u34 34) u58 58) u98 98),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3868⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5597,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z2029 u71 71) u101 101),(R Z6739 u71 71),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,Z3029,Z4909⟩,⟨⟨(R (R Z1280 u17 17) u57 57),Z5830,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2225,(R (R Z7120 u71 71) u101 101),Z2225,Z2225⟩,Z3261,Z4992⟩⟩,⟨⟨⟨Z319,Z5163,Z319,Z319⟩,⟨(R Z1514 u85 85),(R (R Z6196 u34 34) u98 98),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2437 112),(R (R Z7593 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3642⟩,⟨⟨Z614,Z5375,Z614,Z614⟩,⟨Z1796,(R (R Z6533 u34 34) u98 98),Z1796,Z1796⟩,⟨Z2823,(R Z7791 u58 58),Z2823,Z2823⟩,Z3886⟩,⟨⟨(R u82 Z1017 82),Z5641,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z2083,(R (R Z6846 u34 34) u98 98),Z2083,Z2083⟩,(R Z3100 u116 116),Z4928⟩,⟨⟨Z1339,Z5871,Z1339,Z1339⟩,⟨(R u48 Z2249 48),(R Z7144 u71 71),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3323,Z5018⟩⟩,⟨⟨⟨(R u1 Z420 1),Z5202,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1556 96),Z6278,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2484 112),(R (R Z7688 u34 34) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3701⟩,⟨⟨(R Z693 u13 13),Z5484,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z6564 u34 34) u98 98),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,(R u113 Z2921 113),Z4793⟩,⟨⟨(R u82 Z1134 82),Z5710,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2143,(R (R (R (R Z6993 u34 34) u70 70) u98 98) u101 101),Z2143,Z2143⟩,Z3153,Z4945⟩,⟨⟨Z1374,(R (R Z6030 u70 70) u71 71),Z1374,Z1374⟩,⟨Z2300,(R (R Z7238 u34 34) u98 98),Z2300,Z2300⟩,Z3385,Z5040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z5046,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z1383,(R Z6050 u70 70),Z1383,Z1383⟩,⟨(R u77 Z2328 77),(R (R (R Z7249 u34 34) u98 98) u101 101),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3427⟩,⟨⟨Z471,Z5227,Z471,Z471⟩,⟨(R u96 Z1561 96),Z6406,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2515 113),(R (R (R Z7694 u34 34) u58 58) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩,⟨⟨(R u77 Z704 77),Z5531,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R (R Z1870 u98 98) u116 116),Z6574,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R u113 Z2933 113),Z4814⟩,⟨⟨Z1160,Z5727,Z1160,Z1160⟩,⟨Z2166,(R (R (R Z6999 u34 34) u70 70) u98 98),Z2166,Z2166⟩,Z3158,Z4950⟩⟩,⟨⟨⟨Z153,Z5101,Z153,Z153⟩,⟨Z1413,(R Z6106 u71 71),Z1413,Z1413⟩,⟨(R u112 Z2376 112),Z7323,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3503⟩,⟨⟨Z518,Z5274,Z518,Z518⟩,⟨(R u96 Z1606 96),(R (R (R Z6454 u34 34) u85 85) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u52 Z2647 52),(R (R (R Z7738 u34 34) u58 58) u98 98),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3823⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5564,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1989,(R Z6676 u54 54),Z1989,Z1989⟩,(R Z2997 u114 114),Z4868⟩,⟨⟨(R u96 Z1235 96),Z5787,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2204,(R Z7066 u71 71),Z2204,Z2204⟩,Z3222,Z4978⟩⟩,⟨⟨⟨Z258,Z5136,Z258,Z258⟩,⟨Z1466,(R Z6162 u71 71),Z1466,Z1466⟩,⟨(R u48 Z2410 48),Z7363,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3561⟩,⟨⟨Z565,Z5347,Z565,Z565⟩,⟨(R u96 Z1653 96),(R (R Z6494 u34 34) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2787,(R (R (R Z7761 u34 34) u54 54) u98 98),Z2787,Z2787⟩,Z3873⟩,⟨⟨Z969,Z5616,Z969,Z969⟩,⟨(R u112 Z2058 112),(R Z6761 u58 58),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3045,Z4914⟩,⟨⟨(R Z1302 u81 81),Z5837,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2235,(R (R (R Z7128 u34 34) u71 71) u98 98),Z2235,Z2235⟩,(R u48 (R u32 Z3283 32) 48),Z4999⟩⟩,⟨⟨⟨Z353,Z5176,Z353,Z353⟩,⟨(R u32 Z1523 32),Z6226,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2473 112),(R Z7636 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3651⟩,⟨⟨(R u77 Z648 77),Z5381,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6541 u34 34) u98 98),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2835,Z4751⟩,⟨⟨Z1044,Z5656,Z1044,Z1044⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z6904 u70 70),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3108,Z4933⟩,⟨⟨(R u82 Z1348 82),Z5966,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u112 Z2269 112),(R Z7176 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3331,Z5024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5056,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1395,(R Z6060 u70 70),Z1395,Z1395⟩,⟨(R Z2342 u101 101),(R (R (R Z7254 u34 34) u58 58) u98 98),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3439⟩,⟨⟨Z478,Z5235,Z478,Z478⟩,⟨(R u32 Z1576 32),(R (R Z6412 u34 34) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2614 113),Z7701,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3724⟩,⟨⟨Z742,Z5541,Z742,Z742⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6598,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u113 Z2939 113),Z4820⟩,⟨⟨Z1167,Z5732,Z1167,Z1167⟩,⟨Z2178,(R Z7037 u71 71),Z2178,Z2178⟩,(R (R Z3184 u54 54) u58 58),Z4958⟩⟩,⟨⟨⟨Z159,Z5115,Z159,Z159⟩,⟨(R u32 Z1425 32),(R (R Z6122 u71 71) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2386 112),Z7331,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3521⟩,⟨⟨Z531,Z5291,Z531,Z531⟩,⟨(R u32 Z1634 32),(R (R Z6462 u85 85) u101 101),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2718 113),(R (R (R (R Z7743 u34 34) u54 54) u98 98) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3854⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5581,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z2001,Z6694,Z2001,Z2001⟩,Z3006,Z4882⟩,⟨⟨(R u96 Z1242 96),Z5801,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2209,(R (R (R Z7110 u71 71) u85 85) u101 101),Z2209,Z2209⟩,Z3236,Z4983⟩⟩,⟨⟨⟨Z263,Z5147,Z263,Z263⟩,⟨(R u77 Z1498 77),Z6182,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2430 112),(R (R (R Z7568 u34 34) u85 85) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3589⟩,⟨⟨Z590,Z5358,Z590,Z590⟩,⟨(R u96 Z1657 96),(R Z6504 u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2807,(R (R Z7765 u34 34) u98 98),Z2807,Z2807⟩,Z3878⟩,⟨⟨(R Z984 u81 81),Z5623,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u112 Z2067 112),(R (R (R Z6819 u34 34) u85 85) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3049,Z4921⟩,⟨⟨Z1307,Z5845,Z1307,Z1307⟩,⟨Z2239,(R (R (R Z7133 u34 34) u71 71) u98 98),Z2239,Z2239⟩,(R u112 (R u96 Z3309 96) 112),Z5005⟩⟩,⟨⟨⟨Z366,Z5191,Z366,Z366⟩,⟨(R u32 Z1533 32),Z6250,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2477 112),(R (R (R Z7645 u34 34) u85 85) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3668⟩,⟨⟨(R u77 (R u69 Z658 69) 77),Z5394,(R u77 (R u69 Z658 69) 77),(R u77 (R u69 Z658 69) 77)⟩,⟨Z1818,(R (R (R Z6552 u34 34) u54 54) u98 98),Z1818,Z1818⟩,Z2839,Z4767⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5669,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z2130 u97 97),(R (R Z6914 u58 58) u70 70),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R (R Z3127 u53 53) u57 57),Z4938⟩,⟨⟨Z1356,(R (R Z5990 u34 34) u98 98),Z1356,Z1356⟩,⟨(R u112 Z2279 112),Z7187,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3339,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5064,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1402,(R (R (R Z6064 u34 34) u70 70) u98 98),Z1402,Z1402⟩,⟨(R u48 Z2352 48),(R Z7265 u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3455⟩,⟨⟨Z504,Z5250,Z504,Z504⟩,⟨(R u32 Z1582 32),Z6424,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2626 u116 116),(R Z7723 u54 54),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3758⟩,⟨⟨(R Z775 u71 71),Z5545,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z6614 u101 101),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,Z2976,Z4828⟩,⟨⟨(R Z1196 u85 85),Z5760,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2189,(R Z7046 u71 71),Z2189,Z2189⟩,Z3193,Z4969⟩⟩,⟨⟨⟨Z165,Z5120,Z165,Z165⟩,⟨(R u96 Z1445 96),(R (R (R Z6132 u34 34) u71 71) u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2390 112),(R (R Z7353 u34 34) u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3528⟩,⟨⟨Z538,Z5332,Z538,Z538⟩,⟨(R u96 Z1645 96),(R Z6478 u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2774,(R (R (R Z7747 u34 34) u98 98) u101 101),Z2774,Z2774⟩,Z3859⟩,⟨⟨Z936,Z5589,Z936,Z936⟩,⟨(R (R Z2025 u71 71) u101 101),(R (R (R Z6721 u34 34) u70 70) u98 98),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,(R (R Z3023 u51 51) u57 57),Z4905⟩,⟨⟨Z1255,Z5815,Z1255,Z1255⟩,⟨Z2219,(R (R Z7117 u71 71) u85 85),Z2219,Z2219⟩,Z3253,Z4989⟩⟩,⟨⟨⟨Z308,Z5156,Z308,Z308⟩,⟨Z1505,Z6190,Z1505,Z1505⟩,⟨(R u112 Z2434 112),(R (R (R Z7589 u34 34) u98 98) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3618⟩,⟨⟨Z605,Z5367,Z605,Z605⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6522 u58 58),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2818,(R (R Z7773 u58 58) u101 101),Z2818,Z2818⟩,Z3882⟩,⟨⟨Z989,Z5636,Z989,Z989⟩,⟨(R u112 Z2074 112),(R (R Z6841 u34 34) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3075 u58 58),Z4925⟩,⟨⟨(R u82 Z1335 82),Z5862,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R u48 Z2243 48),(R (R Z7137 u71 71) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3320,Z5014⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5196,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1547 96),(R Z6262 u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7650 u34 34) u85 85) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3677⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5454,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u52 Z1838 52),(R (R (R Z6558 u34 34) u58 58) u98 98),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R Z2887 u116 116),Z4778⟩,⟨⟨Z1103,Z5695,Z1103,Z1103⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R (R Z6982 u34 34) u70 70) u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3138,Z4942⟩,⟨⟨Z1370,Z6002,Z1370,Z1370⟩,⟨(R u112 Z2286 112),(R (R (R Z7228 u34 34) u85 85) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3359,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z5078,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1407,(R (R Z6084 u54 54) u70 70),Z1407,Z1407⟩,⟨(R u48 Z2362 48),Z7277,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3467⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5269,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1602 96),Z6446,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u52 (R u50 Z2642 50) 52),(R (R (R Z7733 u34 34) u98 98) u101 101),(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩,Z3763⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5558,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u101 101),(R Z6624 u101 101),(R (R (R Z1975 u70 70) u98 98) u101 101),(R (R (R Z1975 u70 70) u98 98) u101 101)⟩,Z2988,Z4843⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z5767,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2200,(R (R (R Z7058 u34 34) u71 71) u98 98),Z2200,Z2200⟩,Z3207,Z4973⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5127,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1452 96),(R (R Z6150 u54 54) u71 71),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2405 48),(R (R Z7358 u34 34) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3555⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5342,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1649 96),(R Z6488 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2782 u114 114),(R (R Z7752 u34 34) u98 98),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3869⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5610,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u48 Z2038 48),(R Z6741 u71 71),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3038,Z4910⟩,⟨⟨Z1281,Z5831,Z1281,Z1281⟩,⟨Z2226,(R Z7121 u71 71),Z2226,Z2226⟩,Z3262,Z4994⟩⟩,⟨⟨⟨Z320,Z5164,Z320,Z320⟩,⟨Z1519,Z6198,Z1519,Z1519⟩,⟨(R u48 Z2458 48),(R (R (R Z7594 u34 34) u58 58) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3644⟩,⟨⟨Z616,Z5376,Z616,Z616⟩,⟨Z1797,(R (R Z6534 u34 34) u98 98),Z1797,Z1797⟩,⟨Z2827,(R Z7830 u58 58),Z2827,Z2827⟩,Z4739⟩,⟨⟨(R u82 Z1018 82),Z5642,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2084,(R (R Z6847 u34 34) u98 98),Z2084,Z2084⟩,Z3101,Z4929⟩,⟨⟨(R u82 Z1341 82),Z5872,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨(R u48 Z2253 48),(R (R (R Z7147 u54 54) u71 71) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3325,Z5019⟩⟩,⟨⟨⟨(R u1 Z421 1),Z5205,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1557 96),Z6286,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z7689 u34 34) u98 98) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3703⟩,⟨⟨(R Z694 u13 13),Z5511,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R Z1866 u98 98),(R (R Z6565 u34 34) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u113 Z2924 113),Z4798⟩,⟨⟨(R u82 Z1139 82),Z5711,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R (R Z2157 u34 34) u58 58),(R (R (R Z6994 u34 34) u70 70) u98 98),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,Z3154,Z4946⟩,⟨⟨Z1375,(R Z6034 u70 70),Z1375,Z1375⟩,⟨Z2306,(R Z7240 u101 101),Z2306,Z2306⟩,Z3388,Z5041⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22522 ok22522)
