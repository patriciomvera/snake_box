import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s20259 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 8043735266125826129950) (lf 2113540) (lf 2113540)) (node (lf 16443220149) (lf 130849265893396) (lf 16443220149) (lf 16443220149)) (node (lf 14832738461) (lf 1126008766681727046) (lf 14832738461) (lf 14832738461)) (lf 3178773)) (node (node (lf 114908697043081) (lf 141298384551956) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091053) (lf 91264968343574) (lf 16980091053) (lf 16980091053)) (lf 16711999657) (lf 3375437)) (node (node (lf 270353) (lf 630578719186059272) (lf 270353) (lf 270353)) (node (lf 181425459003467) (lf 135247849734170) (lf 181425459003467) (lf 181425459003467)) (lf 68727597867093) (lf 3473791)) (node (node (lf 103915460059301) (lf 9224119711366920847372) (lf 103915460059301) (lf 103915460059301)) (node (lf 16376365269) (lf 909818391442309158) (lf 16376365269) (lf 16376365269)) (lf 68727732019293) (lf 9371657643955939688476))) (node (node (node (lf 40133852274697) (lf 8043681238323460374586) (lf 40133852274697) (lf 40133852274697)) (node (lf 1107989974287311014) (lf 1125991174495322132) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967038159) (lf 1099009158747635794) (lf 14967038159) (lf 14967038159)) (lf 3375389)) (node (node (lf 47832447000599) (lf 93469293232154) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 909835981346619414) (lf 12819292335) (lf 12819292335)) (lf 8389533805) (lf 3359067)) (node (node (lf 1324087980348211239) (lf 1071931485487054856) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 120960239378634) (lf 7453250307880231714852) (lf 120960239378634) (lf 120960239378634)) (lf 1135041812513849524) (lf 8043555114444149587984)) (node (node (lf 34637770711055) (lf 9224443970540092112908) (lf 34637770711055) (lf 34637770711055)) (node (lf 1108007568621101254) (lf 7453376411968333201450) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 115457138711704186634616894) (lf 7527109337371195686940))) (node (node (node (lf 9887797112474236461060) (lf 747686057956655112) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16711622837) (lf 111056177938452) (lf 16711622837) (lf 16711622837)) (lf 1827025) (lf 3244331)) (node (node (lf 50029859676187) (lf 909820594022334506) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564833) (lf 1126035154961088534) (lf 1564833) (lf 1564833)) (lf 13503584177088541343790) (lf 3408241)) (node (node (lf 10920724719606218129416) (lf 1107960283043233800) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 122609439662223) (lf 9076689887159191650340) (lf 122609439662223) (lf 122609439662223)) (lf 9372063017957968363702) (lf 6862900447727854010392)) (node (node (lf 8781505959783715651726) (lf 9224110705267177717774) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16711884953) (lf 909835981346619460) (lf 16711884953) (lf 16711884953)) (lf 2105585) (lf 9298140883638609985564))) (node (node (node (lf 95668115996815) (lf 88520082161676) (lf 95668115996815) (lf 95668115996815)) (node (lf 1126004373065261226) (lf 7247970326) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 892965) (lf 3473729)) (node (node (lf 17044242358287) (lf 1107994370789785670) (lf 17044242358287) (lf 17044242358287)) (node (lf 179225630408775) (lf 93465736462362) (lf 179225630408775) (lf 179225630408775)) (lf 9372026984762365821102) (lf 3187075)) (node (node (lf 163831125213227) (lf 765688905285664780) (lf 163831125213227) (lf 163831125213227)) (node (lf 185823237144659) (lf 9224471005331995918372) (lf 185823237144659) (lf 185823237144659)) (lf 69827243499579) (lf 8043735262827291246616)) (node (node (lf 11879653521) (lf 1098956382189486094) (lf 11879653521) (lf 11879653521)) (node (lf 137453853434058) (lf 135247849734212) (lf 137453853434058) (lf 137453853434058)) (lf 3514795) (lf 8043591150937750011934)))) (node (node (node (node (lf 4630585349) (lf 9298140884738121613342) (lf 4630585349) (lf 4630585349)) (node (lf 31339772698647) (lf 765702099425329172) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523604059) (lf 1126008766681940038) (lf 8523604059) (lf 8523604059)) (lf 3277079)) (node (node (lf 15944596496389) (lf 17247535124) (lf 15944596496389) (lf 15944596496389)) (node (lf 4228341791) (lf 909820588183601174) (lf 4228341791) (lf 4228341791)) (lf 16174882985) (lf 3359055)) (node (node (lf 1319057) (lf 639585918440816648) (lf 1319057) (lf 1319057)) (node (lf 119860593524939) (lf 1108016358136594458) (lf 119860593524939) (lf 119860593524939)) (lf 68727329169461) (lf 5829873768000938803216)) (node (node (lf 103915460010125) (lf 909804095509397516) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426781003847) (lf 1107976775717765158) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792889672658288700) (lf 8043555121041219354652))) (node (node (node (lf 92369178460297) (lf 8855419042361449857082) (lf 92369178460297) (lf 92369178460297)) (node (lf 8120639543) (lf 93463991631892) (lf 8120639543) (lf 8120639543)) (node (lf 14966972575) (lf 1108016358136594540) (lf 14966972575) (lf 14966972575)) (lf 3359007)) (node (node (lf 1252047979033067543) (lf 17247649818) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325167) (lf 111056177938454) (lf 17114325167) (lf 17114325167)) (lf 68727060930605) (lf 3440993)) (node (node (lf 100617059377319) (lf 747672309497905160) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523139655) (lf 909817289648930852) (lf 44535523139655) (lf 44535523139655)) (lf 1684415537855774774) (lf 5829873772398985314328)) (node (node (lf 97318524477583) (lf 765690004797292558) (lf 97318524477583) (lf 97318524477583)) (node (lf 5973401625) (lf 8781559999676346351658) (lf 5973401625) (lf 5973401625)) (lf 140204578889919) (lf 8043618171436002656284))) (node (node (node (lf 112160656195725) (lf 1125988426656464904) (lf 112160656195725) (lf 112160656195725)) (node (lf 1531963) (lf 7248429076) (lf 1531963) (lf 1531963)) (lf 1810641) (lf 3391789)) (node (node (lf 1270064574955225115) (lf 111061479538756) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1548449) (lf 90165456699418) (lf 1548449) (lf 1548449)) (lf 132507192090799) (lf 3539313)) (node (node (lf 11879653543) (lf 74774039117832) (lf 11879653543) (lf 11879653543)) (node (lf 5436465229) (lf 8781559996377811468324) (lf 5436465229) (lf 5436465229)) (lf 66528440393817) (lf 8043492068447412797464)) (node (node (lf 3288719377) (lf 891790796243107854) (lf 3288719377) (lf 3288719377)) (node (lf 52232909905947) (lf 1098987168514752580) (lf 52232909905947) (lf 52232909905947)) (lf 3219847) (lf 6641584558137745408030))) (node (node (node (lf 113261375897743) (lf 88520215707662) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107771) (lf 90164517175318) (lf 8389107771) (lf 8389107771)) (lf 1603345246266621988) (lf 3342661)) (node (node (lf 52228882915343) (lf 10805411922) (lf 52228882915343) (lf 52228882915343)) (node (lf 126457663258823) (lf 7248314394) (lf 126457663258823) (lf 126457663258823)) (lf 13577380161132323012656) (lf 3277179)) (node (node (lf 102266259734699) (lf 76971317035020) (lf 102266259734699) (lf 102266259734699)) (node (lf 48933972369429) (lf 909818389160558630) (lf 48933972369429) (lf 48933972369429)) (lf 1702429936633724986) (lf 6641539521041959993372)) (node (node (lf 1532085) (lf 4563582996) (lf 1532085) (lf 1532085)) (node (lf 8389369947) (lf 135247849947204) (lf 8389369947) (lf 8389369947)) (lf 3211529) (lf 7527109338470707314718)))) (node (node (node (node (lf 2483200005) (lf 8043618180232095678508) (lf 2483200005) (lf 2483200005)) (node (lf 11437512784544570728470) (lf 90167201529876) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 6376054815) (lf 1098989367538106442) (lf 6376054815) (lf 6376054815)) (lf 3424537)) (node (node (lf 29139004465157) (lf 93469293232150) (lf 29139004465157) (lf 29139004465157)) (node (lf 8523341879) (lf 108856349327382) (lf 8523341879) (lf 8523341879)) (lf 131956832010408) (lf 3277139)) (node (node (lf 3020201989) (lf 74771354255368) (lf 3020201989) (lf 3020201989)) (node (lf 1679437) (lf 747687703600218148) (lf 1679437) (lf 1679437)) (lf 139104664576181) (lf 8043483056850111528976)) (node (node (lf 846773498580123788) (lf 1098955282677530636) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 103367511432038939215151174) (lf 891806189405896746) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153060609606975676) (lf 7600842270470639566876))) (node (node (node (lf 900812294652559497) (lf 8855419057754612645974) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639529) (lf 111055641018388) (lf 8120639529) (lf 8120639529)) (lf 778321) (lf 3227943)) (node (node (lf 84628054252200188107210772) (lf 90170758889508) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516145) (lf 1126010965704917014) (lf 516145) (lf 516145)) (lf 68726792233005) (lf 3539297)) (node (node (lf 126456052383911) (lf 765686708946944008) (lf 126456052383911) (lf 126456052383911)) (node (lf 43435743043599) (lf 1098968476817063972) (lf 43435743043599) (lf 43435743043599)) (lf 140204444672183) (lf 7600761203478323494936)) (node (node (lf 131404458746027) (lf 738668406630465550) (lf 131404458746027) (lf 131404458746027)) (node (lf 5973286937) (lf 1071950177185185834) (lf 5973286937) (lf 5973286937)) (lf 2105473) (lf 9371783744745506291740))) (node (node (node (lf 1171471) (lf 88520081489932) (lf 1171471) (lf 1171471)) (node (lf 11585104751533025091626) (lf 130849266565140) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1712289) (lf 3391797)) (node (node (lf 15944730714125) (lf 130852689133636) (lf 15944730714125) (lf 15944730714125)) (node (lf 5167980613) (lf 1107975676205760538) (lf 5167980613) (lf 5167980613)) (lf 132507191861423) (lf 3309943)) (node (node (lf 11879653541) (lf 1098953083654602760) (lf 11879653541) (lf 11879653541)) (node (lf 7583965201) (lf 1071946878650302500) (lf 7583965201) (lf 7583965201)) (lf 13872528070710125068344) (lf 9371657641756916432920)) (node (node (lf 7583703057) (lf 1071934784022282254) (lf 7583703057) (lf 7583703057)) (node (lf 50033349713947) (lf 111057922768964) (lf 50033349713947) (lf 50033349713947)) (lf 3285391) (lf 8043537107742221467678))) (node (node (node (lf 44531361898505) (lf 88520216379406) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107757) (lf 90167201529878) (lf 8389107757) (lf 8389107757)) (lf 1892519) (lf 3260743)) (node (node (lf 104464343359630) (lf 137449758998636) (lf 104464343359630) (lf 104464343359630)) (node (lf 40136939708425) (lf 909835981346619418) (lf 40136939708425) (lf 40136939708425)) (lf 16577896691) (lf 3416479)) (node (node (lf 1417261) (lf 1107962482066096140) (lf 1417261) (lf 1417261)) (node (lf 64327135158293) (lf 1098969576328691750) (lf 64327135158293) (lf 64327135158293)) (lf 9372081034555501134010) (lf 7526983236581629083676)) (node (node (lf 1990843) (lf 130849265860628) (lf 1990843) (lf 1990843)) (node (lf 8389369933) (lf 1126030756914511940) (lf 8389369933) (lf 8389369933)) (lf 3162383) (lf 8043618172535514284062)))) (node (node (node (node (lf 13745036271621) (lf 9371783754641110941742) (lf 13745036271621) (lf 13745036271621)) (node (lf 12819292327) (lf 765703198936973332) (lf 12819292327) (lf 12819292327)) (node (lf 14967070935) (lf 1126010965705195594) (lf 14967070935) (lf 14967070935)) (lf 3195163)) (node (node (lf 10182981059645284720644) (lf 10805411862) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819325111) (lf 130849266237462) (lf 12819325111) (lf 12819325111)) (lf 16040943787) (lf 3424597)) (node (node (lf 12080971941) (lf 74771354271752) (lf 12080971941) (lf 12080971941)) (node (lf 59928551661581) (lf 9076545771971115532324) (lf 59928551661581) (lf 59928551661581)) (lf 139104664330421) (lf 7895918111459421437968)) (node (node (lf 34637770743847) (lf 9224281840953506480140) (lf 34637770743847) (lf 34637770743847)) (node (lf 135804653068487) (lf 1071950177185071146) (lf 135804653068487) (lf 135804653068487)) (lf 2089087) (lf 6863008536317934354460))) (node (node (node (lf 42333143965709) (lf 137449759055994) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 134148203773972) (lf 12416639129) (lf 12416639129)) (lf 729121) (lf 3424553)) (node (node (lf 118757994471560) (lf 91270270304294) (lf 118757994471560) (lf 118757994471560)) (node (lf 96718788214909369626001440) (lf 130849266565142) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 69826572574767) (lf 3285391)) (node (node (lf 26940786663433) (lf 74772294172680) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465414) (lf 891802891676336164) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140204310323383) (lf 6346391613663047041048)) (node (node (lf 131404458745999) (lf 738668408778031118) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711885015) (lf 1098971775352274986) (lf 16711885015) (lf 16711885015)) (lf 1056881) (lf 8043735265026314502172))) (node (node (node (lf 43433863667727) (lf 891801246301208588) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819325099) (lf 1099009158747635732) (lf 12819325099) (lf 12819325099)) (lf 1990891) (lf 3350935)) (node (node (lf 51129237069837) (lf 141303619682372) (lf 51129237069837) (lf 51129237069837)) (node (lf 5704818693) (lf 91264968343578) (lf 5704818693) (lf 5704818693)) (lf 140203773255855) (lf 3449251)) (node (node (lf 6789194545579406164104) (lf 639588120148426764) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432081) (lf 1098968476817391652) (lf 14027432081) (lf 14027432081)) (lf 2056315) (lf 7600896311467144855576)) (node (node (lf 16174686383) (lf 909805195557945358) (lf 16174686383) (lf 16174686383)) (node (lf 122060556427466) (lf 1126010965704917060) (lf 122060556427466) (lf 122060556427466)) (lf 3350935) (lf 6862972508620426952734))) (node (node (node (lf 82209907429036952849072136) (lf 10804740116) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058221) (lf 1125990074983677974) (lf 12685058221) (lf 12685058221)) (lf 16577781959) (lf 3244363)) (node (node (lf 1318945) (lf 1126035157578367094) (lf 1318945) (lf 1318945)) (node (lf 14027399305) (lf 111056177938458) (lf 14027399305) (lf 14027399305)) (lf 2023667) (lf 3539325)) (node (node (lf 59926403915789) (lf 76971317084172) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726246480931749908) (lf 891803992932794406) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9372076526007534436538) (lf 8043492070646436053020)) (node (node (lf 93091568025198314593222676) (lf 93461307146260) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832853149) (lf 909835981883523142) (lf 14832853149) (lf 14832853149)) (lf 3440913) (lf 9371783745845017919518))))) (node (node (node (node (node (lf 872488965) (lf 8043744273325080887326) (lf 872488965) (lf 872488965)) (node (lf 16443154597) (lf 134148203429908) (lf 16443154597) (lf 16443154597)) (node (lf 16980353181) (lf 1071965570348187718) (lf 16980353181) (lf 16980353181)) (lf 3277077)) (node (node (lf 7674638256168252850316) (lf 93469293232148) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564735) (lf 91266713174038) (lf 1564735) (lf 1564735)) (lf 15503794345) (lf 3391821)) (node (node (lf 1319071) (lf 630578720125583368) (lf 1319071) (lf 1319071)) (node (lf 181425459019851) (lf 130849266565146) (lf 181425459019851) (lf 181425459019851)) (lf 68727597867061) (lf 3506559)) (node (node (lf 95119232770189) (lf 765688907030675468) (lf 95119232770189) (lf 95119232770189)) (node (lf 134155184308437) (lf 9224281855247157641254) (lf 134155184308437) (lf 134155184308437)) (lf 68727732019261) (lf 6862945485923151052828))) (node (node (node (lf 9740205143287027277828) (lf 8043708259921224646714) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1515577) (lf 93463052107796) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 1108019656671526994) (lf 17114587351) (lf 17114587351)) (lf 3391773)) (node (node (lf 47832447049751) (lf 10805084186) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 108857154650134) (lf 12819292319) (lf 12819292319)) (lf 7584194637) (lf 3318163)) (node (node (lf 161631296618535) (lf 738665110243147784) (lf 161631296618535) (lf 161631296618535)) (node (lf 990906280989769868) (lf 765702103854563364) (lf 990906280989769868) (lf 990906280989769868)) (lf 2023543) (lf 7527055287578597376016)) (node (node (lf 61026049777679) (lf 9224470992137856385036) (lf 61026049777679) (lf 61026049777679)) (node (lf 135254830145734) (lf 891806190211219498) (lf 135254830145734) (lf 135254830145734)) (lf 115457138711704186097745982) (lf 7600896313666168111132))) (node (node (node (lf 9887797121270329483268) (lf 88519813398536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416524441) (lf 111057922768916) (lf 12416524441) (lf 12416524441)) (lf 2105567) (lf 3260715)) (node (node (lf 50031738724379) (lf 93469293772842) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105535) (lf 90164517175322) (lf 2105535) (lf 2105535)) (lf 1648386740299874350) (lf 3457393)) (node (node (lf 97318121824421) (lf 1125974681821151240) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405532684431) (lf 9224263839749136498724) (lf 131405532684431) (lf 131405532684431)) (lf 9150697582724241866934) (lf 7379409281792660979736)) (node (node (lf 8781505959783715618958) (lf 747675608032788494) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794139) (lf 108857154650180) (lf 1794139) (lf 1794139)) (lf 3162371) (lf 9371927859933582409756))) (node (node (node (lf 113260302041231) (lf 1071945231396356108) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094124085) (lf 130849265893398) (lf 4094124085) (lf 4094124085)) (lf 958533) (lf 3506497)) (node (node (lf 34636696870935) (lf 1126008769299300422) (lf 34636696870935) (lf 34636696870935)) (node (lf 179226167279687) (lf 108856349327386) (lf 179226167279687) (lf 179226167279687)) (lf 9372026984762097385646) (lf 3195259)) (node (node (lf 163831125229611) (lf 76970377510924) (lf 163831125229611) (lf 163831125229611)) (node (lf 185823505580115) (lf 9224480012531250675748) (lf 185823505580115) (lf 185823505580115)) (lf 1702429936701104218) (lf 6198817663272125448220)) (node (node (lf 16174686377) (lf 9076897040647423164430) (lf 16174686377) (lf 16174686377)) (node (lf 1810525) (lf 137447141425220) (lf 1810525) (lf 1810525)) (lf 3547567) (lf 6863008537417445982238)))) (node (node (node (node (lf 1409392645) (lf 9371927861033094037534) (lf 1409392645) (lf 1409392645)) (node (lf 65424767508503) (lf 90164517175316) (lf 65424767508503) (lf 65424767508503)) (node (lf 6376087583) (lf 9224471024023693590598) (lf 6376087583) (lf 6376087583)) (lf 3293463)) (node (node (lf 29139004497941) (lf 108862456250388) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341883) (lf 93463991631894) (lf 8523341883) (lf 8523341883)) (lf 16711753897) (lf 3162451)) (node (node (lf 1351717) (lf 74768535683080) (lf 1351717) (lf 1351717)) (node (lf 128656686547147) (lf 747687702660694052) (lf 128656686547147) (lf 128656686547147)) (lf 7852433461) (lf 6420169578360718196752)) (node (node (lf 6936768500368374268044) (lf 76971317428236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 47834326425623) (lf 1125991174495682598) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792889672121417788) (lf 6715398554930970476572))) (node (node (node (lf 109961364504713) (lf 9150566947541339553850) (lf 109961364504713) (lf 109961364504713)) (node (lf 3825639449) (lf 93465736462356) (lf 3825639449) (lf 3825639449)) (node (lf 17114587295) (lf 1108019656671527020) (lf 17114587295) (lf 17114587295)) (lf 3490079)) (node (node (lf 1252047979033116695) (lf 10805411866) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325151) (lf 111057922768918) (lf 17114325151) (lf 17114325151)) (lf 62129722466349) (lf 3473761)) (node (node (lf 127005875364007) (lf 747672310437429256) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028331806735) (lf 90165456961572) (lf 61028331806735) (lf 61028331806735)) (lf 140204444672243) (lf 6420169582758764707864)) (node (node (lf 96218744414351) (lf 78069889138702) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120901717) (lf 9076707904856236048426) (lf 8120901717) (lf 8120901717)) (lf 9445881521099733975230) (lf 8855274910680699322396))) (node (node (node (lf 112161729937549) (lf 725157614727577612) (lf 112161729937549) (lf 112161729937549)) (node (lf 67624059232283) (lf 130849266352148) (lf 67624059232283) (lf 67624059232283)) (lf 1810593) (lf 3440941)) (node (node (lf 1270064576834273307) (lf 10805198916) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1515681) (lf 90167201529882) (lf 1515681) (lf 1515681)) (lf 140203907735783) (lf 3211639)) (node (node (lf 12416524455) (lf 1071931485487513608) (lf 12416524455) (lf 12416524455)) (node (lf 5436465225) (lf 9076707901557701165092) (lf 5436465225) (lf 5436465225)) (lf 66528440393785) (lf 8855148807692109463576)) (node (node (lf 3288703017) (lf 909805195021025294) (lf 3288703017) (lf 3288703017)) (node (lf 52232909840411) (lf 1107994367903711300) (lf 52232909840411) (lf 52232909840411)) (lf 3227907) (lf 6715371534432717832222))) (node (node (node (lf 1187857) (lf 88520216051726) (lf 1187857) (lf 1187857)) (node (lf 4094074909) (lf 891802890870751254) (lf 4094074909) (lf 4094074909)) (lf 1958119) (lf 3162439)) (node (node (lf 52231030431771) (lf 135250735710290) (lf 52231030431771) (lf 52231030431771)) (node (lf 126458200129735) (lf 130849266237466) (lf 126458200129735) (lf 126458200129735)) (lf 13577380161132188794928) (lf 3309947)) (node (node (lf 128654538801323) (lf 76973061865484) (lf 128654538801323) (lf 128654538801323)) (node (lf 51132995624981) (lf 91264968589350) (lf 51132995624981) (lf 51132995624981)) (lf 140204713140459) (lf 6715326497336932417564)) (node (node (lf 1990837) (lf 108856348950548) (lf 1990837) (lf 1990837)) (node (lf 6241869853) (lf 137447141638212) (lf 6241869853) (lf 6241869853)) (lf 3293449) (lf 7600896314765679738910)))) (node (node (node (node (lf 4630683653) (lf 9298140892434703007788) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407757334) (lf 1071946878649925652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8523604047) (lf 1126010965704982602) (lf 8523604047) (lf 8523604047)) (lf 3473689)) (node (node (lf 46731190509573) (lf 10805084182) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228243487) (lf 111055641018390) (lf 4228243487) (lf 4228243487)) (lf 136354878521512) (lf 3293523)) (node (node (lf 99517413531813) (lf 74772293779464) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551710789) (lf 747687705345048612) (lf 59928551710789) (lf 59928551710789)) (lf 139104933028053) (lf 6346391609265000529936)) (node (node (lf 846771849111306380) (lf 1107962482066489356) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 103367511432038939215151126) (lf 909820588183814186) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445872513900345000124) (lf 8043564128240474112028))) (node (node (node (lf 1155085) (lf 9371927891819419615318) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 5503483924) (lf 8120639513) (lf 8120639513)) (lf 761945) (lf 3260711)) (node (node (lf 84628054252200188107210760) (lf 141298250907684) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499769) (lf 130849266352150) (lf 499769) (lf 499769)) (lf 13429788193594314162220) (lf 3424613)) (node (node (lf 126456052433063) (lf 765686710691774472) (lf 126456052433063) (lf 126456052433063)) (node (lf 61028197556239) (lf 1107975676206022692) (lf 61028197556239) (lf 61028197556239)) (lf 136905775308983) (lf 7895909108658213191704)) (node (node (lf 131403384971407) (lf 78069889187854) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120901657) (lf 1107978974741020714) (lf 8120901657) (lf 8120901657)) (lf 1056895) (lf 8043681221830785957916))) (node (node (node (lf 25840603766799) (lf 747686058225090572) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107371) (lf 134148204101652) (lf 12685107371) (lf 12685107371)) (lf 9445732885817342951584) (lf 3424565)) (node (node (lf 33537051025429) (lf 141303216980036) (lf 33537051025429) (lf 33537051025429)) (node (lf 5704851525) (lf 1125990074983677978) (lf 5704851525) (lf 5704851525)) (lf 140203773485231) (lf 3375481)) (node (node (lf 101716168319113) (lf 1125974681821478920) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448521) (lf 1107975676206137380) (lf 14027448521) (lf 14027448521)) (lf 16712130805) (lf 6862972505321892069400)) (node (node (lf 11879702701) (lf 1098956382189158414) (lf 11879702701) (lf 11879702701)) (node (lf 67626072694811) (lf 1071967769371164740) (lf 67626072694811) (lf 67626072694811)) (lf 3293443) (lf 6862963501421172195358))) (node (node (node (lf 44533509398537) (lf 1098966829294845966) (lf 44533509398537) (lf 44533509398537)) (node (lf 8389107741) (lf 1071946878649925654) (lf 8389107741) (lf 8389107741)) (lf 16577847527) (lf 3293511)) (node (node (lf 122056529404046) (lf 1126030759531855982) (lf 122056529404046) (lf 122056529404046)) (node (lf 14027399367) (lf 108857154650138) (lf 14027399367) (lf 14027399367)) (lf 16846332147) (lf 3441021)) (node (node (lf 24741897609229) (lf 76970377527308) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 1107976775717650470) (lf 64327135043605) (lf 64327135043605)) (lf 9372081034555501002938) (lf 7600770212876601507868)) (node (node (lf 133053390700724) (lf 135247849242644) (lf 133053390700724) (lf 133053390700724)) (node (lf 8389369885) (lf 1108019656671526980) (lf 8389369885) (lf 8389369885)) (lf 3211535) (lf 8855274911780210950174)))) (node (node (node (node (lf 22541129293829) (lf 8043618184630142189620) (lf 22541129293829) (lf 22541129293829)) (node (lf 16577454263) (lf 91264028819476) (lf 16577454263) (lf 16577454263)) (node (lf 14967070927) (lf 130849266565202) (lf 14967070927) (lf 14967070927)) (lf 3244315)) (node (node (lf 10182981059645553156100) (lf 134151224066070) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12819325103) (lf 134148203773974) (lf 12819325103) (lf 12819325103)) (lf 16846250187) (lf 3359063)) (node (node (lf 12081004709) (lf 74774038626312) (lf 12081004709) (lf 12081004709)) (node (lf 100344237589254090412032012) (lf 9224119724561060380708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1135043461982863572) (lf 8043492064049366286352)) (node (node (lf 25841409253391) (lf 1125976880844521484) (lf 25841409253391) (lf 25841409253391)) (node (lf 122060287959238) (lf 1098971775351947306) (lf 122060287959238) (lf 122060287959238)) (lf 69827243729007) (lf 7527091322972686172188))) (node (node (node (lf 42334217707533) (lf 725156514947497992) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 135247849619476) (lf 16711622839) (lf 16711622839)) (lf 106390194915959185433296928) (lf 3457321)) (node (node (lf 118759605141657) (lf 91270270517286) (lf 118759605141657) (lf 118759605141657)) (node (lf 1564861) (lf 134148204101654) (lf 1564861) (lf 1564861)) (lf 69826438094895) (lf 3309935)) (node (node (lf 31338833174537) (lf 74774039003144) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 891802893421166628) (lf 131405532717255) (lf 131405532717255)) (lf 140204310192311) (lf 6420178589958019465240)) (node (node (lf 7010555477762724118670) (lf 738668409717555214) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16711885013) (lf 1107978974741233706) (lf 16711885013) (lf 16711885013)) (lf 2105599) (lf 8043744272225569259548))) (node (node (node (lf 1215997190170869775) (lf 909815644810723340) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16845889723) (lf 1126034055449444372) (lf 16845889723) (lf 16845889723)) (lf 16242262246) (lf 3375425)) (node (node (lf 85837127663781805736230924) (lf 137449758998596) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953868503918762827780) (lf 91266713174042) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 9372026984762366017742) (lf 3473785)) (node (node (lf 1400875) (lf 76967290503180) (lf 1400875) (lf 1400875)) (node (lf 16174948553) (lf 1107975676206350372) (lf 16174948553) (lf 16174948553)) (lf 69827377979483) (lf 8043618169236979400728)) (node (node (lf 11879686313) (lf 78072574001166) (lf 11879686313) (lf 11879686313)) (node (lf 137453853442267) (lf 7248429124) (lf 137453853442267) (lf 137453853442267)) (lf 3416479) (lf 7379481342685233922078))) (node (node (node (lf 82209907429036952849055752) (lf 90170758299668) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058205) (lf 91264028819478) (lf 12685058205) (lf 12685058205)) (lf 16577781927) (lf 3260747)) (node (node (lf 270367) (lf 630578715964833800) (lf 270367) (lf 270367)) (node (lf 1663051) (lf 111057922768922) (lf 1663051) (lf 1663051)) (lf 2056435) (lf 3359103)) (node (node (lf 90671650296583557193433100) (lf 738667309266403340) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 102762974726248130400518164) (lf 8781541983078813581350) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2072701) (lf 8855148809891132719132)) (node (node (lf 12416622757) (lf 4563615764) (lf 12416622757) (lf 12416622757)) (node (lf 16980353237) (lf 909835983628353606) (lf 16980353237) (lf 16980353237)) (lf 3457297) (lf 8043681222930297585694))))) (node (node (node (node (node (lf 1409359877) (lf 8855419026968287068190) (lf 1409359877) (lf 1409359877)) (node (lf 1098981675520925860) (lf 137447140966420) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6376087639) (lf 1098987168515063878) (lf 6376087639) (lf 6376087639)) (lf 3326229)) (node (node (lf 7674638256168252850312) (lf 141298653020180) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341815) (lf 1107976775717404694) (lf 4228341815) (lf 4228341815)) (lf 16712081609) (lf 3457357)) (node (node (lf 1319069) (lf 9076428662987640897544) (lf 1319069) (lf 1319069)) (node (lf 120410416455883) (lf 134148204101658) (lf 120410416455883) (lf 120410416455883)) (lf 66528305913909) (lf 3539327)) (node (node (lf 103915460059277) (lf 9076563773175485513740) (lf 103915460059277) (lf 103915460059277)) (node (lf 1761367) (lf 91266713534502) (lf 1761367) (lf 1761367)) (lf 68727329366109) (lf 8043537106642709839900))) (node (node (node (lf 9740205152083657170948) (lf 8043735281518988918842) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3825655861) (lf 891806189405683732) (lf 3825655861) (lf 3825655861)) (node (lf 14967038111) (lf 1126035154961088594) (lf 14967038111) (lf 14967038111)) (lf 3440925)) (node (node (lf 1252030385236410391) (lf 111061479538714) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 17114325175) (lf 108858899480598) (lf 17114325175) (lf 17114325175)) (lf 7584194605) (lf 3375457)) (node (node (lf 161631833489447) (lf 738665112927502344) (lf 161631833489447) (lf 161631833489447)) (node (lf 120960239378572) (lf 9002776810074652622884) (lf 120960239378572) (lf 120960239378572)) (lf 69826975031351) (lf 8043618164838932889616)) (node (node (lf 97318524510351) (lf 9224479999337111142412) (lf 97318524510351) (lf 97318524510351)) (node (lf 5973401685) (lf 891806191956049962) (lf 5973401685) (lf 5973401685)) (lf 115457138711701987074490430) (lf 7822257242551085383708))) (node (node (node (lf 9887797121271134789636) (lf 891801246032773128) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16711622825) (lf 1071967769371164692) (lf 16711622825) (lf 16711622825)) (lf 1826977) (lf 3309867)) (node (node (lf 50031738740763) (lf 108856349327393) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 891802890870751258) (lf 1548473) (lf 1548473)) (lf 140203907735787) (lf 3482023)) (node (node (lf 101716168335525) (lf 909801897023062024) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125297862) (lf 909817290185850916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372058511608756486326) (lf 7526983234382605828120)) (node (node (lf 8781505959233624260750) (lf 747675610717143054) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 108858899480644) (lf 51133398278219) (lf 51133398278219)) (lf 3187075) (lf 6346436652957855711262))) (node (node (node (lf 113261375783055) (lf 1125988426924900364) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094124077) (lf 137447140966422) (lf 4094124077) (lf 4094124077)) (lf 958501) (lf 3522881)) (node (node (lf 52228882915351) (lf 111061479604298) (lf 52228882915351) (lf 52228882915351)) (node (lf 179226167328839) (lf 111055641018394) (lf 179226167328839) (lf 179226167328839)) (lf 9372022478413690945710) (lf 3219847)) (node (node (lf 102816082665643) (lf 891789696731086860) (lf 102816082665643) (lf 102816082665643)) (node (lf 185823505596499) (lf 765703200681836582) (lf 185823505596499) (lf 185823505596499)) (lf 1702429936701104186) (lf 6346391615862070296604)) (node (node (lf 16174686353) (lf 90162369576980) (lf 16174686353) (lf 16174686353)) (node (lf 6241869909) (lf 130849266565188) (lf 6241869909) (lf 6241869909)) (lf 3383707) (lf 8043600158137004769310)))) (node (node (node (node (lf 2483134469) (lf 8043618178033072422952) (lf 2483134469) (lf 2483134469)) (node (lf 34638307581975) (lf 909817289648668692) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376054863) (lf 111057922834506) (lf 6376054863) (lf 6376054863)) (lf 3326231)) (node (node (lf 46731190542357) (lf 111061479538708) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309039) (lf 93465736462358) (lf 4228309039) (lf 4228309039)) (lf 136355549855944) (lf 3195219)) (node (node (lf 3020234789) (lf 738665108095533064) (lf 3020234789) (lf 3020234789)) (node (lf 128657491853515) (lf 7305658340891777351716) (lf 128657491853515) (lf 128657491853515)) (lf 136905641320629) (lf 6862891436130552741904)) (node (node (lf 846773498580123812) (lf 76973062258700) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 65426781003799) (lf 1098969576329019430) (lf 65426781003799) (lf 65426781003799)) (lf 114852675792886373586534460) (lf 6862972507520915324956))) (node (node (node (lf 109962438246537) (lf 9298140900131284402234) (lf 109962438246537) (lf 109962438246537)) (node (lf 8120639541) (lf 1098971775351734292) (lf 8120639541) (lf 8120639541)) (node (lf 778333) (lf 1126034055449444460) (lf 778333) (lf 778333)) (lf 3162407)) (node (node (lf 13745439023113) (lf 90170758561828) (lf 13745439023113) (lf 13745439023113)) (node (lf 9371806279240076607646) (lf 1071967769371164694) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8389500973) (lf 3490145)) (node (node (lf 100067236446375) (lf 747672312182259720) (lf 100067236446375) (lf 100067236446375)) (node (lf 52232104534087) (lf 90167201792036) (lf 52232104534087) (lf 52232104534087)) (lf 136905775538391) (lf 6862891440528599253016)) (node (node (lf 131403384971431) (lf 1071934784021889038) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973385241) (lf 9224281857446180896810) (lf 5973385241) (lf 5973385241)) (lf 9445881521099197104318) (lf 9150422815860589019164))) (node (node (node (lf 112161730035853) (lf 88520081440780) (lf 112161730035853) (lf 112161730035853)) (node (lf 67624193450011) (lf 135247849734164) (lf 67624193450011) (lf 67624193450011)) (lf 1777873) (lf 3457325)) (node (node (lf 1270064576834289691) (lf 10805411908) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1450145) (lf 1071946878649925658) (lf 1450145) (lf 1450145)) (lf 140203907735759) (lf 3252619)) (node (node (lf 11342766217) (lf 1125974681821265928) (lf 11342766217) (lf 11342766217)) (node (lf 5436465169) (lf 9224281854147646013476) (lf 5436465169) (lf 5436465169)) (lf 113643749955258445950812216) (lf 9150296712871999160344)) (node (node (lf 3288702993) (lf 78070829056014) (lf 3288702993) (lf 3288702993)) (node (lf 67626341195803) (lf 1126008766681628740) (lf 67626341195803) (lf 67626341195803)) (lf 3252619) (lf 6862945487022662680606))) (node (node (node (lf 9346855575561) (lf 909815644944941070) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107765) (lf 909817289648668694) (lf 8389107765) (lf 8389107765)) (lf 2023655) (lf 3211591)) (node (node (lf 86441664369572614550798350) (lf 134151224066156) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 126458200178887) (lf 134148203773978) (lf 126458200178887) (lf 126458200178887)) (lf 16175194289) (lf 3342715)) (node (node (lf 128655344107691) (lf 1071933684510261260) (lf 128655344107691) (lf 128655344107691)) (node (lf 64327135158341) (lf 91266713419814) (lf 64327135158341) (lf 64327135158341)) (lf 140204578857147) (lf 6862900449926877265948)) (node (node (lf 1532087) (lf 111055640641556) (lf 1532087) (lf 1532087)) (node (lf 6241820749) (lf 1099009158747635780) (lf 6241820749) (lf 6241820749)) (lf 3178765) (lf 7822257243650597011486)))) (node (node (node (node (lf 4630814725) (lf 8043618181331607306286) (lf 4630814725) (lf 4630814725)) (node (lf 12416639143) (lf 1098968476816801812) (lf 12416639143) (lf 12416639143)) (node (lf 6375989279) (lf 1098989367538319434) (lf 6375989279) (lf 6375989279)) (lf 3490073)) (node (node (lf 10182836931263069331460) (lf 108862456250390) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8523341871) (lf 5503483926) (lf 8523341871) (lf 8523341871)) (lf 16846282987) (lf 3342675)) (node (node (lf 98967590600869) (lf 74774038609928) (lf 98967590600869) (lf 98967590600869)) (node (lf 42336231399437) (lf 8781397866791225835556) (lf 42336231399437) (lf 42336231399437)) (lf 139104933028021) (lf 6862900443329807499280)) (node (node (lf 846773498580074636) (lf 1125976880844406796) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 103367511432038939215052822) (lf 93463991844906) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1153060609606779068) (lf 6862999529118679597084))) (node (node (node (lf 15944059559941) (lf 88520216551438) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416639157) (lf 7248314388) (lf 12416639157) (lf 12416639157)) (lf 1056861) (lf 3309863)) (node (node (lf 84628054252200188107194376) (lf 91270270189606) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1056829) (lf 135247849734166) (lf 1056829) (lf 1056829)) (lf 1957999) (lf 3178861)) (node (node (lf 1384489) (lf 891787497708224520) (lf 1384489) (lf 1384489)) (node (lf 61028197523471) (lf 1125990074983940132) (lf 61028197523471) (lf 61028197523471)) (lf 140204310421719) (lf 8043483061248158040088)) (node (node (lf 105015105872015) (lf 78072573542414) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564384981) (lf 1125993373518938154) (lf 14564384981) (lf 14564384981)) (lf 1056893) (lf 7896125283639350624284))) (node (node (node (lf 43432789811215) (lf 765700456734605324) (lf 43432789811215) (lf 43432789811215)) (node (lf 16845873339) (lf 135247849947156) (lf 16845873339) (lf 16845873339)) (lf 1925351) (lf 3359031)) (node (node (lf 51129237069845) (lf 134148203773985) (lf 51129237069845) (lf 51129237069845)) (node (lf 4899512325) (lf 91264028819482) (lf 4899512325) (lf 4899512325)) (lf 140203773452495) (lf 3408249)) (node (node (lf 12416524453) (lf 9224470989938833129480) (lf 12416524453) (lf 12416524453)) (node (lf 16174948559) (lf 1125990074984054820) (lf 16174948559) (lf 16174948559)) (lf 16712114393) (lf 8043564126041450856472)) (node (node (lf 11879702697) (lf 1107963581578117134) (lf 11879702697) (lf 11879702697)) (node (lf 67626072629275) (lf 1098989367538040900) (lf 67626072629275) (lf 67626072629275)) (lf 3318163) (lf 7527046288075924013086))) (node (node (node (lf 82209907356971112272592904) (lf 1107974028549603342) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685107381) (lf 1098968476816801814) (lf 12685107381) (lf 12685107381)) (lf 16040911047) (lf 3342663)) (node (node (lf 122058542678175) (lf 1126034055449444385) (lf 122058542678175) (lf 122058542678175)) (node (lf 14564270279) (lf 108858899480602) (lf 14564270279) (lf 14564270279)) (lf 2007283) (lf 3473789)) (node (node (lf 59926403964965) (lf 738667307118837772) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762089264516544363790356) (lf 1125991174495567910) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9372081034554964132026) (lf 7822131141761518780444)) (node (node (lf 1482805) (lf 90162369609748) (lf 1482805) (lf 1482805)) (node (lf 14832853197) (lf 1126034055449444420) (lf 14832853197) (lf 14832853197)) (lf 3244303) (lf 9150422816960100646942)))) (node (node (node (node (lf 40133315338245) (lf 8043618185729653817398) (lf 40133315338245) (lf 40133315338245)) (node (lf 16577388711) (lf 91264968343572) (lf 16577388711) (lf 16577388711)) (node (lf 17114587355) (lf 134148204101714) (lf 17114587355) (lf 17114587355)) (lf 3277083)) (node (node (lf 30238650343447) (lf 135250735710230) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325087) (lf 135247849619478) (lf 12819325087) (lf 12819325087)) (lf 16846250155) (lf 3424599)) (node (node (lf 1368103) (lf 74771354304520) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 765702101170208804) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1135043461982863540) (lf 6420241635954756255760)) (node (node (lf 61026049810471) (lf 1071933684510982156) (lf 61026049810471) (lf 61026049810471)) (node (lf 135254830153943) (lf 1107978974740906026) (lf 135254830153943) (lf 135254830153943)) (lf 69826975227999) (lf 8043600157037493141532))) (node (node (node (lf 42334217805837) (lf 88519813005320) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 137447141310484) (lf 12416622761) (lf 12416622761)) (lf 1827037) (lf 3506473)) (node (node (lf 972878685320454280) (lf 1125991177113255974) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564857) (lf 135247849947158) (lf 1564857) (lf 1564857)) (lf 1648386740367253550) (lf 3342703)) (node (node (lf 10920724719606218145828) (lf 1071931485487398920) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 113813078204559) (lf 8781541981979301953572) (lf 113813078204559) (lf 113813078204559)) (lf 135805189939383) (lf 6641539518842936737816)) (node (node (lf 8781505959783715651750) (lf 8781388847497343172622) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711885001) (lf 1125993373519151146) (lf 16711885001) (lf 16711885001)) (lf 2105597) (lf 8855419025868775440412))) (node (node (node (lf 1216014783430656015) (lf 88520081948684) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 138001528610987) (lf 1126035154961088532) (lf 138001528610987) (lf 138001528610987)) (lf 958573) (lf 3408193)) (node (node (lf 120958896832669) (lf 108862456348742) (lf 120958896832669) (lf 120958896832669)) (node (lf 1630279) (lf 1125991174495322138) (lf 1630279) (lf 1630279)) (lf 9372026984762366017710) (lf 3506553)) (node (node (lf 1342104577880981547) (lf 738667307118788620) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027399313) (lf 1125990074984267812) (lf 14027399313) (lf 14027399313)) (lf 69827377979451) (lf 8043708241229526974488)) (node (node (lf 11879686289) (lf 1071934784022396942) (lf 11879686289) (lf 11879686289)) (node (lf 1126021967399051466) (lf 130849266352196) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3449251) (lf 8043564129339985739806))) (node (node (node (lf 79724190736521) (lf 90168610816020) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091061) (lf 891803990382395414) (lf 16980091061) (lf 16980091061)) (lf 15503777959) (lf 3293515)) (node (node (lf 270365) (lf 630578716099051528) (lf 270365) (lf 270365)) (node (lf 50033081294923) (lf 7248429082) (lf 50033081294923) (lf 50033081294923)) (lf 2007157) (lf 3383707)) (node (node (lf 90673421238059478307602444) (lf 747674508521160716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14765719765) (lf 9076689888258703278118) (lf 14765719765) (lf 14765719765)) (lf 68727732084845) (lf 9150296715071022415900)) (node (node (lf 16443187381) (lf 5503139860) (lf 16443187381) (lf 16443187381)) (node (lf 14832803997) (lf 9224281872839343685702) (lf 14832803997) (lf 14832803997)) (lf 3490065) (lf 7600977379558972555294))))) (node (node (node (node (node (lf 2483101701) (lf 9150566932148176764958) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 747687700647411732) (lf 1499191) (lf 1499191)) (node (lf 6376087631) (lf 1107994367904022598) (lf 6376087631) (lf 6376087631)) (lf 3211543)) (node (node (lf 7674638256168252833928) (lf 10805084180) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341807) (lf 93463052107798) (lf 4228341807) (lf 4228341807)) (lf 16712081577) (lf 3490125)) (node (node (lf 1319065) (lf 6051171642093026263048) (lf 1319065) (lf 1319065)) (node (lf 129206509478091) (lf 137447141638170) (lf 129206509478091) (lf 129206509478091)) (lf 8389566517) (lf 7895891089861657165840)) (node (node (lf 97318390243469) (lf 891789696731480076) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 1071947978161930278) (lf 48934106488855) (lf 48934106488855)) (lf 68727329366077) (lf 7527046286976412385308))) (node (node (node (lf 110512261177481) (lf 8043744288718243676218) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655833) (lf 909820588183601172) (lf 3825655833) (lf 3825655833)) (node (lf 17114587343) (lf 1099009158747635820) (lf 17114587343) (lf 17114587343)) (lf 3473693)) (node (node (lf 1252047977422454807) (lf 10805198874) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819226783) (lf 1107994367903711254) (lf 12819226783) (lf 12819226783)) (lf 68727060930637) (lf 3408225)) (node (node (lf 161631833538599) (lf 8781388844198808289288) (lf 161631833538599) (lf 161631833538599)) (node (lf 1695823) (lf 891802890871013412) (lf 1695823) (lf 1695823)) (lf 1684412239320891446) (lf 7600977371862391160848)) (node (node (lf 131403519221931) (lf 738668406630416398) (lf 131403519221931) (lf 131403519221931)) (node (lf 5973401673) (lf 909820590465564714) (lf 5973401673) (lf 5973401673)) (lf 140204578889967) (lf 7896044218846057807900))) (node (node (node (lf 94568470151309) (lf 88519813513224) (lf 94568470151309) (lf 94568470151309)) (node (lf 16711622809) (lf 1098989367538040852) (lf 16711622809) (lf 16711622809)) (lf 1810649) (lf 3326251)) (node (node (lf 1270046982769180699) (lf 108862456250436) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1548465) (lf 909817289648668698) (lf 1548465) (lf 1548465)) (lf 132507192090831) (lf 3506545)) (node (node (lf 11342766245) (lf 909801898767892488) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125297806) (lf 909817291930681380) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2039929) (lf 7822131139562495524888)) (node (node (lf 3288719405) (lf 765690006542303246) (lf 3288719405) (lf 3288719405)) (node (lf 67626206978075) (lf 1071965570347876420) (lf 67626206978075) (lf 67626206978075)) (lf 3195139) (lf 6420223629252828135454))) (node (node (node (lf 927837191354318991) (lf 88520215658510) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124061) (lf 765702099425329174) (lf 4094124061) (lf 4094124061)) (lf 565285) (lf 3547567)) (node (node (lf 34636696870927) (lf 111061479817290) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393167559) (lf 5503483930) (lf 118211393167559) (lf 118211393167559)) (lf 1974385) (lf 3244411)) (node (node (lf 129205167038635) (lf 909804095509004300) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 891803990382641190) (lf 1744981) (lf 1744981)) (lf 1702428837122097210) (lf 6420178592157042720796)) (node (node (lf 1499317) (lf 93461307113492) (lf 1499317) (lf 1499317)) (node (lf 6241869901) (lf 134148204101700) (lf 6241869901) (lf 6241869901)) (lf 3178761) (lf 7379535385880762466334)))) (node (node (node (node (lf 4630618117) (lf 7527055302971760164908) (lf 4630618117) (lf 4630618117)) (node (lf 65424633159703) (lf 90165456699412) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604055) (lf 1071967769371230282) (lf 8523604055) (lf 8523604055)) (lf 3408153)) (node (node (lf 46732801155093) (lf 10805411860) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309023) (lf 1107978974740693014) (lf 4228309023) (lf 4228309023)) (lf 136355549855912) (lf 3227987)) (node (node (lf 2751766533) (lf 765686706262409224) (lf 2751766533) (lf 2751766533)) (node (lf 128657491869899) (lf 7453232293481722200100) (lf 128657491869899) (lf 128657491869899)) (lf 139104664576213) (lf 7600761199080276983824)) (node (node (lf 792728653582860428) (lf 1071933684510654476) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 65426780905495) (lf 1125991174495895590) (lf 65426780905495) (lf 65426780905495)) (lf 139105067245757) (lf 7527055294175667142684))) (node (node (node (lf 109962438312073) (lf 9371927876426256826426) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825541145) (lf 108856349327380) (lf 3825541145) (lf 3825541145)) (lf 778329) (lf 3211559)) (node (node (lf 31337759301641) (lf 141298250580004) (lf 31337759301641) (lf 31337759301641)) (node (lf 516153) (lf 1107996566926999574) (lf 516153) (lf 516153)) (lf 7315497005) (lf 3514795)) (node (node (lf 126455515512999) (lf 765686708007419912) (lf 126455515512999) (lf 126455515512999)) (node (lf 61028197556295) (lf 1071946878650187812) (lf 61028197556295) (lf 61028197556295)) (lf 140204444672215) (lf 7526974227183351070744)) (node (node (lf 105015105904783) (lf 78069889155086) (lf 105015105904783) (lf 105015105904783)) (node (lf 8120901705) (lf 93465736790058) (lf 8120901705) (lf 8120901705)) (lf 9445881518900173848766) (lf 9297996768450533867548))) (node (node (node (lf 918828892453732493) (lf 76974471151628) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 67623924883483) (lf 137447141425172) (lf 67623924883483) (lf 67623924883483)) (lf 1777825) (lf 3506477)) (node (node (lf 1286173) (lf 17247862852) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 1098968476816801818) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 140203907735727) (lf 3277175)) (node (node (lf 97318121808009) (lf 1071931485487726600) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436416017) (lf 90167201906724) (lf 5436416017) (lf 5436416017)) (lf 13872528070710259286072) (lf 9297870665461944008728)) (node (node (lf 3288670225) (lf 78072573886478) (lf 3288670225) (lf 3288670225)) (node (lf 67626072694859) (lf 111056177938500) (lf 67626072694859) (lf 67626072694859)) (lf 3260675) (lf 7379454321087469649950))) (node (node (node (lf 26939175854089) (lf 88520216166414) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094009373) (lf 90165456699414) (lf 4094009373) (lf 4094009373)) (lf 1892551) (lf 3227975)) (node (node (lf 86441664369572614550765582) (lf 141303619682412) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 137447141310490) (lf 1646665) (lf 1646665)) (lf 1153054011731607728) (lf 3391869)) (node (node (lf 128655344124075) (lf 1098955282677137420) (lf 128655344124075) (lf 128655344124075)) (node (lf 46734814781461) (lf 1071947978161815590) (lf 46734814781461) (lf 46734814781461)) (lf 140204578791611) (lf 7379409283991684235292)) (node (node (lf 1990839) (lf 7247937556) (lf 1990839) (lf 1990839)) (node (lf 6241820701) (lf 1108016358136594500) (lf 6241820701) (lf 6241820701)) (lf 3244301) (lf 7896044219945569435678)))) (node (node (node (node (lf 1122313) (lf 9297996778346138517550) (lf 1122313) (lf 1122313)) (node (lf 135802102669479) (lf 1107975676205760532) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523603999) (lf 1107996566927278154) (lf 8523603999) (lf 8523603999)) (lf 3522841)) (node (node (lf 10182981046451145187332) (lf 10805198870) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8523341855) (lf 7248314390) (lf 8523341855) (lf 8523341855)) (lf 16040943819) (lf 3391829)) (node (node (lf 11544101029) (lf 1107960283042840584) (lf 11544101029) (lf 11544101029)) (node (lf 59928551710733) (lf 9002758795676143108132) (lf 59928551710733) (lf 59928551710733)) (lf 136905641074869) (lf 7526983229984559317008)) (node (node (lf 1433647) (lf 891789697536802828) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 93465736675370) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609204125884) (lf 8043591149838238384156))) (node (node (node (lf 24740957921293) (lf 10805583892) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 130849266237460) (lf 12416639145) (lf 12416639145)) (lf 1056857) (lf 3326247)) (node (node (lf 101165808427144) (lf 891803996489564198) (lf 101165808427144) (lf 101165808427144)) (node (lf 466993) (lf 137447141425174) (lf 466993) (lf 466993)) (lf 69826572574799) (lf 3211631)) (node (node (lf 22542605918217) (lf 909801896486141960) (lf 22542605918217) (lf 22542605918217)) (node (lf 61029271330831) (lf 7453376408669798318116) (lf 61029271330831) (lf 61029271330831)) (lf 140204310323415) (lf 6198817661073102192664)) (node (node (lf 131403384938639) (lf 6125057700878335901710) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564384969) (lf 1071950177185398826) (lf 14564384969) (lf 14564384969)) (lf 1056889) (lf 8043708243428550230044))) (node (node (node (lf 43433863553039) (lf 88520081833996) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001394393259) (lf 137447141638164) (lf 138001394393259) (lf 138001394393259)) (lf 1990887) (lf 3359035)) (node (node (lf 33537051025421) (lf 134149076582468) (lf 33537051025421) (lf 33537051025421)) (node (lf 5167947781) (lf 909818389160312858) (lf 5167947781) (lf 5167947781)) (lf 140203773452463) (lf 3424633)) (node (node (lf 11342749833) (lf 639588117464072204) (lf 11342749833) (lf 11342749833)) (node (lf 14027432137) (lf 1071946878650515492) (lf 14027432137) (lf 14027432137)) (lf 9445854497302812229816) (lf 8043591147639215128600)) (node (node (lf 11879702673) (lf 1125977980356034574) (lf 11879702673) (lf 11879702673)) (node (lf 104576584825608357357961290) (lf 1107996566926999620) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326211) (lf 8043555122140730982430))) (node (node (node (lf 82209907429036952849072140) (lf 1125988427059118094) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107373) (lf 1107975676205760534) (lf 12685107373) (lf 12685107373)) (lf 16040911015) (lf 3195211)) (node (node (lf 999903581619609742) (lf 1126034055919255668) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 13490512009) (lf 1126008766681628698) (lf 13490512009) (lf 13490512009)) (lf 16846348531) (lf 3506557)) (node (node (lf 59926403964941) (lf 76970377560076) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632852) (lf 891803991187963942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9298289549712696230074) (lf 7895918118056491204636)) (node (node (lf 11363464596172608667668) (lf 91262015455252) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16980353243) (lf 1126035154961088580) (lf 16980353243) (lf 16980353243)) (lf 3293455) (lf 9297996769550045495326)))) (node (node (node (node (lf 22541666230281) (lf 7896161326730020814902) (lf 22541666230281) (lf 22541666230281)) (node (lf 135802505322663) (lf 91266713174036) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967070879) (lf 137447141638226) (lf 14967070879) (lf 14967070879)) (lf 3293467)) (node (node (lf 47830836387863) (lf 137449758998550) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325179) (lf 137447141310486) (lf 17114325179) (lf 17114325179)) (lf 15772246187) (lf 3539287)) (node (node (lf 30239724216359) (lf 74774038659080) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793849485) (lf 7305676355290286866468) (lf 121509793849485) (lf 121509793849485)) (lf 1117027414004367540) (lf 7600833256674315042832)) (node (node (lf 61026049810447) (lf 1098955282677858316) (lf 61026049810447) (lf 61026049810447)) (node (lf 135254427492550) (lf 1125993373518823466) (lf 135254427492550) (lf 135254427492550)) (lf 115457138711704186634747966) (lf 7379535384781250838556))) (node (node (node (lf 9887652997286160605188) (lf 88519813021704) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12416622745) (lf 108858899480596) (lf 12416622745) (lf 12416622745)) (lf 1827033) (lf 3195179)) (node (node (lf 32437673631771) (lf 93469293445162) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564849) (lf 1108019656671526934) (lf 1564849) (lf 1564849)) (lf 1648379043718479918) (lf 3375473)) (node (node (lf 10920724719606218145800) (lf 1098953083654275080) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 131405532717199) (lf 9002902910864219226148) (lf 131405532717199) (lf 131405532717199)) (lf 9372063017957968363734) (lf 6715326495137909162008)) (node (node (lf 8781442908838841073806) (lf 9002749776382260445198) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564270233) (lf 9076870034442821681194) (lf 14564270233) (lf 14564270233)) (lf 2105593) (lf 9150566931048665137180))) (node (node (node (lf 1216014783430770703) (lf 141296640081932) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16845856939) (lf 4563615766) (lf 16845856939) (lf 16845856939)) (lf 892997) (lf 3440961)) (node (node (lf 1302559) (lf 108862456561734) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 93463052107802) (lf 47834058006599) (lf 47834058006599)) (lf 8855513644349823500462) (lf 3539321)) (node (node (lf 163830319906859) (lf 747674506507747340) (lf 163830319906859) (lf 163830319906859)) (node (lf 50033618231379) (lf 9076870031144286797860) (lf 50033618231379) (lf 50033618231379)) (lf 68727731871803) (lf 7896161310237346398232)) (node (node (lf 16174686381) (lf 1071934784022609934) (lf 16174686381) (lf 16174686381)) (node (lf 137453719216330) (lf 134148203888708) (lf 137453719216330) (lf 137453719216330)) (lf 3482023) (lf 6862999530218191224862))) (node (node (node (lf 97316511015049) (lf 91270269943828) (lf 97316511015049) (lf 97316511015049)) (node (lf 12684992669) (lf 909818389160312854) (lf 12684992669) (lf 12684992669)) (lf 16175128777) (lf 3342667)) (node (node (lf 270361) (lf 6051162634893771505672) (lf 270361) (lf 270361)) (node (lf 181424653697099) (lf 130849266352154) (lf 181424653697099) (lf 181424653697099)) (lf 8389599349) (lf 3441023)) (node (node (lf 97318390292645) (lf 747674509460684812) (lf 97318390292645) (lf 97318390292645)) (node (lf 16376332501) (lf 909818389697478694) (lf 16376332501) (lf 16376332501)) (lf 68727732084829) (lf 9297870667660967264284)) (node (node (lf 12685058213) (lf 7247970324) (lf 12685058213) (lf 12685058213)) (node (lf 16980353229) (lf 1071965570347974726) (lf 16980353229) (lf 16980353229)) (lf 3522833) (lf 8043708244528061857822))))))
set_option maxRecDepth 524288 in
private def p20259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f2318c05f05fe18be2f986e50ced18b6630862e8c4f0c0421ac6790d1d0e1e35186ea841b0cdc33741a18342006c00c80e1070e10d40028003041a258400e801b000a000c4b4897109f2189c22d8499093e25b44b381a306660c0c0918c330ced189e002800308f22594310c38b18ca0b8a304c47508b5176624f845a8b9b126422d45c584e632aa26dc499072108360d08005000608341e98968866f1b342fa420d8786068421a8005000608341e88968841b000c004801b003203841c3833709b6260c10685a5832e12ca26dc9a11332269419cc49709f20e42106c0e1041a006c61e420d800a0024001820c866f006c00280090006068c09186310b9a17d402f820d864e259c4c18209893e0c3a0d0c01b003203841c38435019e00740378071020201ac10681a30342015c19b833909b60014001842d0606099c33b867b0b92174430386e9014e02941048621195617942b186fb0b66103c2d244db803204041818005000619dc33d85c90ba2181c30e85d886730f4419c439188e6116a19cc06b000a001c0238339072112ce24e84da872300140048a22866f065c06780050012001c34d8337008e01240b8831107220b84511818316662c9c5978b2909f211e424b845a87230014001866b0cda19c42e285c90ba21ad430c8609019a02941338209072232ac2dc84b28bb30334052826704a218841ebc6fd0cad0e1e1078c9c866f033c0028009000e0cdc1e98047172a0ce60c18a0e866f0fac1e180cf000a00240018007066e0b8433a85d90c1a029c052840507160e1c1eb82b50d421bf43104337808e0cdc0c18627093e2c9c19c830e8c4f2d245a6849909b7097c0b743379722136c31383370d01189e5d48bab175a159627c849508b50ce619d8b2e866f0cec5cc420d8036038461e8435019e01ac00480070d36006c10686b50b8a18b2106c3270c4e09cc15a83370186001c0018005020201bc21a801b003203846448649041e033c0358009041a0ccc17e833107a20f5425984e7024618cc2e88609014e0e140238339030615942378b3d08e62d022b2c2ed16710ce619c8a2509b711d423c8bbe86732e7c5cc84db173908361f5800700060014080806f003600646448649041a083c10380cf02460c9c1e1801900de01c4080806b0012000c003862f0c6617242e886e30c12029c1c28ca30672011c0248311096612dc22e85650d12060c35f8455061e2d2c23c8b368d7f0bb464a468997261a06187849b173d0ce620383390d12179434086bf192213a42594627866e0fac0038003000a04040378435003600640708c890c92083410480cf1956036c31186270bb6177c32e86851936006c0708c3d0b72006c038806b0012000c0038c910c5a171435a84b30d3518b6316812299230bf418d43378036038419b8c3d80be17d42e6863102451a6e0238b9703062cb219bc01b01c20cdc1338ca089b7169c24a84da866f10d400d80e11942000c002810100de006c00c8c890c42179437d869b0cae08241068cab041e094461e8337066a048c31786330b92174434686e30c12158c05385b3057219742ed862301b610cc1f78c90987b3224106820f195a158c61e86e2995b16cc20985a4994332840664c8b8b661692310c6210cb6322a655c5b507e60ae406d865d19531bc43114ca58b7213a415c86c30d8a1982324c26f02f6192432685db0bbe19743138c8b9916326a216c0cd0c3a174433d830287230014001820f1936196c32e85e50bb6195c34d86fb0c46036c216843307d60fbc1f985a5194a0b841c88251019a186430d85c90b9a181c3478c91014d0e466548391014e181c2e486e30ac532a61b18563194f1a3c373c6cd0dcd329633685c90c321b8c066856304a10e1e1c5838707ae10ec35086fd0d49328e206833507160cc41c3843b0d4a179435086fb07ae16942b24ca1987a186264fc183008d327605286090ba218cc0924c9b8412083415c4c9989f2116a64bc6fd0d3532565e58bc90aa613e42a14c9398920c0221ac4350036323e0cd884e987f18fc0af484f987e057a21ac01b003203840cd8c89041a0824067806f02020014001817104de10d406d86230bb6197415c884f00d6011a21ac0e10032006c0cd8c89041e08241068c8f014e09bc0028003020201bc0b880cf00d6048c31785c90d1a10d41c5804712d110d61f584350572196c2f2869b07de10cc2168c9186c60e42647c19b003618242e886330245323632886530bb6177432e86250572322e21a80da991304840528c878c66321635c860899070f4c63446738d4619ca640c19b02c531fe0058c7d98ba0004627861a98f717643234c798c8a174e00085d50ba531de1818c4902c531d62ec863698e718dc1728c718bb219d2637c6e50be531b633b830298d711ac22d4c698712319e1728c6586ca318e3368c618dca1a3233cc6cd0cf1317e27d845a8c031b843004c5d81a2032a62dc6a30d25316635c869098af06740af4c558346049a04dc0d10016026a2f6c6e10bd9314e1808c51800219e4627c6cd0b9531362df85bd04061472625cc47060531263228c478d4619f2622c32f18870c0c1728c390ced310603e8064987f18fc61ec5c90c5e048a61dc45f08c222ba61cc6e50cd919063668640986f049c61ac63f18671b943174c31833a058a617c47b0a81) (ReplayFast.packedGroup 6 0xff62ef86c287f3042c10243f183a20d4427543ed8de21bba1f1c48308b50eae2f1861686f3044c247437589c61154270435f89ea313218ec3650637000434886b90b9d0b1623a82ec8587190434742bd8dc2179a15ac63718e20b8a159c3cf06c505660ed811302b101c621d80710d510a0e21d82830b410a4621d8c8b050707e4352427b84f6037213fc46b0932326206ec10501b909c600289fa844713cc22d41f78cda0b8a0a1c443088a0b3a096c65d0571007600e8005001227ea078c223057102f627b853e8173178c35840718a9e01be2ee86d6803b007400c801b00de01c40808051000a002400380e1025a02f415e82c50596175405c87290e6e08f411b82450e7a1cfc3a685b701e2031c30c85c90c0e029c06e83e307f20ff43a48747080a0a42078c285028502e61658017017102f609680e1003a006400d806f00e200140048003000e005c05b80f10e521cdc3a1810503ee0aec05e80dd07fa100420187470e8a1d3c50581130e7209c413f874a817b07dc15d80e10032005c0018009000a0404038806f025a02dc0788729020a1cf406e83e307f20ff420084030e921d1c3a2874f017a16d428482830abe162437986f50bba177c34c868506f20f4418d4291874a0d7c21d83750d4e0a36378869685070a0c3a080c705320a7c30c873f0ea2172411285b30c0e0ae40538663074a103c136c5e10d5a10ea05ec3ed03ee0a0c078801700060024080807100320074070812d016e0ad41318741018e0a6414f829b0c321cfc3a880bd0b92015c30380a7074a103c292843b0d4a1a9c2f285db0df61a0c2d0831b07aa10b20fbc0e10032005c0038003001201c4037801b025a02dc0788729020a1cdc0fb827b01ba1004201826d0e8a1d3c39c8271052109fe1f684ab051909b613d81db02261a220fbc017000e000c0048005020201c4037801b0032038409680b701e21cdc394873d03ee09b413f811b141509b608280dd059e100420181db0e8a1d3c39c826d05230fc4258828d82fa0c7432786af0d0d090e32686c50de9088e32d81f98dfa1bea0fbc005000e16c42dd85bd0b7e1d443a7874d04da140c11681f90ca2176c32e82b905160a4406380a50c3205ee372860681e3005c00c812d016e014408180f101e60a9c15d843d085203740bd41a196aa0f445a6414384c6089415c814303ed05ee39580570e61050e32886f10cb904b60708019003601bc0808051000a000c003812d0ab2050c11182bd058a17540d08737047a08dc39e873f04d61a841ff826102b607dc3298c8d0bba0a34325873b02f6059439c41a1858a0af4111823f048608e435a87cd0f961f24130826b02b607dc3298c8d0bba0a3432587c702f605943e241438342038400c801b000a000c00380170ba202dc39b81430ea908a6066868f028b1b3430d4143802e00642e880e1003a001c0018009000a040400d812d016e1d0c39b81a100de050c14182bb057e0acc161815910fa081424584fd04321d3439f8229028a17143a385190e9d0b0e07085d1016e1d4c39b42b3800e000c002810100de006400d8737003a1d0c16182bb0506156439e826b09161d3411685c5191a07e43a784fd0a0a164c1fd8746828b0eac1f7837b0d2e1a642ed85dd0daa18942a882b301b5050e00b80190ba2006c067806b000a002400381450286282a344c8af115a0b3a0a1c737019e327c0ff8142828b006400d873700d6001400480071416327c08d81db031205120a1c55904c205143a08143049e28620a2c5590d1209841278740825b0684070801d0032006c02880050006001c00b812d0eb20af42ea875d0e6e25740a2895e8ebb0b2c05c4759825a06840708019003600140018007002e174405b87370eab25740a3895e8e9712243a546a184d61a823a9c14714351b8e27b845a8173090c05c46bf89e6192624e845a8ba3014408180f10ba2030c32446b584ce088c11f824304721f243e586a1850a32340fb469b88fa116a05bc107016d1926160805101e60a9c21f841f085219243aa80570eb9175608180f08ba30b0402880f3053a0a9c21f84290c921d6402b875281731f3c1df80b887ff1f341218740863f21fc44082ce83df0ffc2cb40bd8fb602f439d412d819e01ac0028009000e04b40238183141505765b0845d16b904b60d080cf01c20064035800503de011c024815d025a13e427d86a082bb00140048007141504b6188817101c20064002800902ba0c0433b867b0cfa17242e885d50c0e187432280a5019a081c12481f30406044c18f815f032e04b450d431f94561174516415d82e2038400280090d36288c0ae8249147a0c7c10380a50c0e172461f431f830e06240f9820303f6044c51888891436221c18f849b059e165c09682a90ae11a8652e8a4f071a029c335c36518c2181a0aec0cd02ba17ce30e86b90c8507be0d080cf00d6001400480c30be6065c02b8047009205c4188866b0d36115c27d81ef02662882335c3d10cd628a234dca31144628f450d819f093618c451b468991062214167468188ee04ca335c2ff18920582318c47708b517ce06181a1019e03840358005008e01240b883110be60f4450e8a4f0c620ccc5258657892a11dc62f45f3878603840028009144628c451e815d093618fc18785c9064e17cc02f40bd820e0efc05e4649820e)) (q (ReplayFast.packedGroup 6 0xc9c176874380d210941ce467b8cf631643a1838d15311d0e3318742921b117c5b748af88be11745b84889828e04ba078c0f10b4522161c68883841e1cc2021c177008512960ab82f70921128e25284a3095e12fc0af8c7b0d79220623782e88d9f0cbc367487d8012172a3c0c7810012001450547819246004c48643af84fa165a11dc23b0aad08c60938125033214a429383af0b4608c43c0461988be118430c47c5832e049a30cc61916551d560088a1a8c33117c30c46e5829604ba30cc7c50c32189c36cc4611585186618984610f8a1d5459386d9065e186453486cf0cde1904257815f08e2065c4408a0a8db311841898755164e1f1430c8b2f08e2125456183d106ca319c3468331137206dc36c86e48eab0c4c23086190f8a21f423e8a0b14d212bc2518881032e1d52440c12f026605341038731124521f630c847d08c20c4c597882f892a317a409c0050b9d1f16230838d0f89202e1aa84ee8ff30c0c3e3c43506c505260a4812e8f870dc41b046b387a21aca3a9c31b06c118663e1875308c215d430c87f90c4e1f1a3fcc19d070a0e2422f8b2708de0bb419384a48c331d4c3e184610aea067430c84af09461d560af863f0c8a193c62d8755097d18660ce84af0946057c3fc863e8aeb117c59744a585fe186433f84a518f6057a2b9c57508b215ca3fccc330c9e049c29284bc8fb7001c2e947cf841e049a376c6ed06011f2e31582b88f930c9c06f80688f8f117c56147c588be29a23e1c46108d6125422f845d04462cc23d8c6c309c51b9661c84830dca0b9234ec69d0da11e062a8806f0dfd1d760cd81268eb330dc0af413b827602e23aac2fd06c91d4e230875188be2c2a3a7c3d115a91d3600585d28c1313ec24a86088e970f0c18047478336057a3a2c38505da0c9c18182ff07a21d0e1898aea8e7f04d408b473d840e04d4098473b8ba6065c322815e8e730a84167473785c6318c1b04731815a00140548c850b9d1cae2e0867f05fd1c9e00285c086b30d6404246d58daa0fb42c44723800a174a37ec389071a29aa372c3270a52166427246d9840e04ca366c303070a0c9c17646b987a20ba41758327070a1ace18184350cc5189e1e886270cc51ac60db812e8d5f065c0af46ab832e04ca354c17102351a9e24a847504451a9613b81908d4709b4381469d98b60d820fbc1f70b7d199618b82fe8cc70f441b2465986620b92271c52906ca16641e18578831709e40c540ff81fe138a1ffc3ad07fd186e1d6861a8c0f16d430345518b6e15422a7c5b70a9d16862d985a08b4716cc2d1459f8b66167a03ac10100e915362db854c80f7040403d4077820201da05ac0ff016902c607f80b0816703fc05945898b6a16222c6c5b50b19162e2da858a8c571abc31545c18cb21702306c6590c19181632c86048c3f1a8c30f460b8d46182a2f5c6a30bd511a636c84688cc31b6434e461d8d721872301c6b90c0517be36685ee8bd31b942f444698d6611a221dc6b10875185e355843a8bcf1aa421d45d78d4e10ea2e3c6a508750ae633182b88b87198415c40018b8600022e0c5d7000116fe2e3800081db03ec0764079820201e2077c0fb01dd16ee2dd861683bb04240ee45bd8202179a1f8c5b907e1056611e815883df16f40f740878212021a042c1090109020e084808281eb040c07a44ef8b8213ba05dc1070175165e2de85968b5f16ec2d745578b7e155a079c10301e503de08180f68b5b16ec2d645ab8b7616aa2cac5bd0b2916462de85908cbf04fc15c865f0c731b6431c40b9857210ec05c86648cb7196c15c46678572199c33246fb88ea0d0c17646f380fa012a378c07d00c11bbe18186ed886a0d920e2c389079e319a0dfc1bf057e071233ec1ab00d10e1e2b483870cf9173e2e780008dd306ac09946e180da017236bc3d306c517de35185f68d9f0e3c17246cb87a60d922e5c5cb00011b160c183248d871ae436746b78d721ba235ac3cf0d5b314418146a187a231a234cc59b0ad11a5e1ea83028d27193c34646918ba618d2344c17302c11a1e00081630c82172a342c38b0cb91a0e2b48ca706c919b61c7865c8c8f191c2b486590dd919761728655800219b437285c683ef1b940fb46538d461a4c1b246518b36130a327c6e50d6d193663981268c7720442ae88128c6f324c0b046298e461c9c02c87168c4b015402b87dc8c4703842fac05f0002313c2fa461b81fa023411780b48a1f143c22d41dd83ba020a30cc4bf05fe311c35d4617883a16ba30ac35707ea114a274c5b909d118462de82410a2a155a307c1dd0321062e16781fb0315181e139858a89d710ec27580ee89c708cc1d9843b09c602c203fc07f029e00b215ac2b5024917fe0d5816e8bfb08c40a043ff811a0fbc1ff45fb8d5e17f22f3c1d106a201da2f2c4f108da116a2f1c46f05d9177e2ef87c30f6203143c045df8bbe1fe4060882e8bc311bc22d45df818602fc40545dd849e058206dc0ff07e6022c06d45db8d8a18ea1ffc0ff07fd174636c86108b93197c15c45c583d6046a2d8c0ff016a01ec2c9c6110db217e2284c6fd0ca91416357861481b709cc06d44eb89561a92271c6110db21aa2270c5df0bf512ae37e862887ff02d41ff80da89071b9436544438876154403786a8885b178c2ff44038b8216fc2388147091d0ffe31186f10c1d) (ReplayFast.packedGroup 6 0x342e10184f50a4134260d781a5059d341e1b783628be3000c036805d0be200fa682c497061d340e1b18ca70acd34060fe81f299ff1144225832119fb0424082804899f7117c4304cf9871a312244ec3890716227267bc10902060cf40314cf5915a11844664cf3914633c622f88aa99df22fc676c45f118533ae2a9851c99d30424081806099cf17442e440ed882e0a5c0764ce584e61622458c46708be22c2671c44f088a11ec23e83a099c3154c2494719864e018a11ec4fb04aa15c211ac23d046a04c2286c2f705d109062478491077a090428684f90aad1c1e014802f06ba07720c9c719013a1c1a0c7c18f058e064a2c9c3310cb910fe0e8835109d10e8e11983b30166164c03c439f874610fc1cf4cdf80a60a4c077454d846615320c3c18703120b3a644c47d036a0184151813289bf0cf4185437585da137c1ba849519111ac623b86b099bb11ec3714cdb892e0cfc1854cd987160d8266bc131054208d41af4cd5830605b2663cc9b05da0edc1ce45918b22165c21e83f70b5e15e207bc2ab085603da454c1831151233e23688ce915305ac0b688a9198d334e24f82a9053e05ba668c49f05420a640b742b785520ada667c5730af213cc2cb4ccd893e0c2c1048ccb85d20bb4292c4190a49331e0c18c3d198a331c08d47f9879e1fe2441c8830b11331e13a8cc6999312640b54cc783aa0b3a2f8c5ed0be1054e0a98118998b060c61e823d0235330e23b81b70265330608b8279023132fe1e78364997b109c2d642b7884e0ada65dc47d0265009605680248ddf0f3c3774cb58356126423b8cb50bfd14961db852484af095c0b64cb9893e32de23e816f196b04bc0b58299046e09da659c16f04ee05aa658c3330c5f0c0c317805e995f10a421584e4995b127c0b6427783b609dc167460586c6181434a4cab8212040c651c1ab00c132861c58c66993b0b24166818c993711f41744681835a1a0264ac42501e5324e18982fe99230a7420f80f4991b080c0f94c8b89360c325aac49508d6088a21cc433086e10e42ae828b16a908b611685030a99322621182a50a7616aa63bc3c10175132626484ee88ff13bc2ca847f092a1446111859684fb144413e845b092a16521c8c4f7072122a60b5829b02d918560a5821702610d7e1af88a88a4b0d7c30a418b86be062a229c35f08a50b3e1af82ce898714942614c4f87860c9c1874c3b98ca202240cc0c10f5d205e40b88190ab620521bcc3790319194e32984e891df0cf41874283882e0a5c14148d9852e168a399c777013a1cca467c4f70c911f5e62787868fa71d943eb80c30fa522ce03e802a86bf0d7c61d88b286bf22cc1af845f08ba2362459c8cf08c6119c477835f116512c6373864102c212c42b34c71849e058a632c82d017e1f02630c3d5049e31da627c0c10fa931360a681bc9897037c0cb80689893166c34147e38fde1f8c0508740987f161c05c4c3d8306045a5b0c4f707392976070805e8c8f191c0b149998346048a441c3ed0bad1d0e62586448ddb0f3c37647018d22049232ac64102c5194e1fe8700856f13642d741018202185c2f384e10ba201e415b80b483b307642774403837e07040ea813084631954170407f84621864201807e89470bbc248407f846212d430c845f16c2194c5b589cd033a128c193832f178611bc03f82ed12720e1451988831529194e118845d08be18643a184a3065e194c5b38bc90e9e24d4517888515211d3e0ab89a48ca708c43a184a3064e117422f861908de0bb4174838505ee194c313891d15da13cc3a7869506c20d9c1018a5c8e9f1c9c4fd4653895e0bf40af86530c891d0e118819d0e86117c5b3832f071226623a1c23116c2117c0ce81970a4611bc61e874f064e0bb417482f50e86270a61ec231033a117c30c8b61138612d403f89290cfe1c9c50d474f88be1d3c181484f833a213a201c4b502b611c40a38403111204c408b8119032e074c11a82a104f2128c0e082cf064e30de081810900c52eb6197865c9757109c1a24ba9871a1cc25b0c333033e128a5aac58907da04b25a4c249166f31e40b040458016034402285ef0b95297608c848b0a3d1cfe0b8873e8d531aa40b04a2d83b60642469c5cf0c3a0322468cc33145a292a454c27903a60b3a453c47505d10ebe2bc857107ee0eba42fc85f10ba0b3a39cc8a9114e0b3a118c23113421ce430c845f08ba2fb44d2813502ae24f40918c33145a28da39cc61908be2dbc0a3847111a6046408b827911a22dbc444813103a608d439c4a2d800a16fa4b3c96702bd286663c815e8e8b11744c84355862e0c4c4be423184620d543a24965871e220a486c1df09dd0d5624a846b08be11741118bde846318640cb83550ab2268450c8389121a117c22e8bed15d613ec10186630c4e1a3434784af187219040b082e30492259461c8c3309060b941968230944b1b0c319490d9112243250cc45f178d26961018118911311c444449a1892a11ac62f49998d662b524b6c58707d202e24b3c171022d259610381f292bf0e3410780aa8d4f0e24171435586aa1a9c3a2c45f17b91a9e353845f0cf711745ef43558c32065c23788890c1224340cd845f13a219ec03f893d06aa1d143138aea86ab19fc3938a3680ff11bc17b84a500fe13bc1aa82e88cf711bc291867b0e8a2bac35c86b305ea))) (q (q (ReplayFast.packedGroup 6 0x3e40e682670b92174415c85fb078e1fec24488050cb60f5c33386f90dbe0b2422582510b2e13f42a8425180ea099c05f80730206041416482cd0202202430385890a0612a43f087d3022606340ad8250878f00841a78393816a0a26068807a839b040c2dc85b7100a121c4034075815e042408180f9020a0b2422587790e220a2403a87c10b2e073428a85130f2e1ee4131822b011e0eb441b83790f0a121c3de81d10b92174405a802109161eca1bcc01f039e339c05a41cd820a01d43e080af0f7e08cc1d981050f7e16dc22582c90b2a165c27984fd02061de414481090e2203e422882cd16aa154427786df0f7a0744333826504c61e243cb80b30af2115424e837881671114160856b0bca345203ac103020a1de414481090e2202bc228857b04d201d43df8233076602cc2b98393039a07240e887890f261ef4267890c872715ec2b983b3046616d422280f90582199c36f854f0a4616bc24a821189f615da059c105020601cc22282c111e202cc2d585df020604143bc84170b6a042438880f904221ef40e883510cce02e436f85850aa1084608181050ef2105c2da81090e2203e422882cd09de12d42d186ff0e061c1403786670aa207242c2879304da13441a687b6816716d408281090e2201cc08180f908a2148c2a786d30dbe07e433381cd039207443c487930f7a243426784b50b3e177a03ac57b015e01d42b98073020a042438880a11092008400f87b309161e12050c109020e00ac245802880570424083802a80f300c400f884880eb15ec227844505960b0403a85af0b56155c24a84f30aed01d613485b5020604143bc828902121c44057807301f2114416685230a621e7404e8227113e169c27787bd03a2196c284821080e7111408282c10ab201d42d585ad08e601e429585310a5e01cc059824f015e028405f87bb0f3a028c1c940a182061f9440180a10727173444840b38206112c16485590b2a1fc44168827103a028c44c857d0aa6226a039c559088a0b042d585230b5a112c1648595020603e408383c707a60f3427f853b0aba16d403980c10ab61f8c3f783a90bce19841c940738b6a040c08480f9020a1db438687990f4e0274113828f07520e4c44c869f192e160c1d5865b0b8e01cc05944ff820604142af407980ea112c16485590b2a040c082807909fe157e06280c30abe1dfa27fc559088a0b042d585230b5a0424082856109fe156c060870d06a20d343d584cd0f4513fe27f853a8aff0424081871503a21fca2b0c103020a1fd406087ac8abb040c08288188ab70424081871506a20d343f984cd0fd514ee0818105020e1cb4060874089ff0f341e3841181f201c2125c5bd01a202c203cc559088a0b0403a85ab0a4616b422582c90b2a040c08280790496093427f84110f7e02fc4034411815e148c08480f9020a16dc11983b30a9e1b4c36d86df0a120ff4333855b00e2157405f84150822039438887b70f7608440e484d90a761e2a2aec4b50212040c38d843f0392201426787dc8ab712d408481030ab602fc38d843f069a201426687fe8ab712d408481050e2210fc1a687bd099a1eda27fc24f08960b242ac85950206041408087c10afe160447688c3042712642f24101817e0fcc40440af820604140838749017e1cd2038c5b704660ecc0384079896a042408180f9020a041c3f88725105a1ea43ad882b0b6a0fcc11983b30a9e1b6c36e83fd087e20a42668823082a0d34136407588960b242ac85950212040c07c810508a2041c2ef85b30aba156c3f88725105a1ea43ad841707e601e405781cd03a2073c0e4863b1052203440b890d090e1224268882b1042208c1d98021069e015430b810109c2034403a40af820a1ea422582c90ab2165441683f304e6040c3f88417052e041c3ad81090e4a16cc07c80af0cce1b7c109882909fe20ac2428821069e0ec405c44ff88960b242ac8595105a041c3ad83b309fe1542109c0f90cce1b24084843f0e4902be08187f1082e041c3ad81090e4a16cc07c822f04662034415848710520d4424584e910421b1c1d8826c80f3112c16485590b2a040c08285df0aba156c3d4882d07e609cc3f88417052e041c3ad81090e4a16cc22280f908a20b3425a84ef105212e40e88351096e205c411856104260d141a380510cbe185c2e380b909c212ac03c80af01dd197e1d483b1104e0b9c4104561820e1d6c084872502061fc407c82cd058206f40e080510ac22074094880d003e08bc2e1c07909c2170a109c44b059215642ca855d0ab6114416684b509de20a425b81090e4a074425c859b02061fc408287a9105a09cc20b8297020e1d6c2d980f905821f2c0e1811d0cbe2034094881d013a089c32d85090425197e0e8801f045e197a3e5c4b502121c9422882cd09de20a40e881050f5209cc083875b02061fc407c805119ee06ac2b084a111be22ec326809f1131158604e82270f9603ba2aec103020a15842ae8c3a8ab7040c082855b103320643fb456588ee1592690c3890f8508e6098802f092608e463b4d1f8552135c0e1847b0b5d34760e98194942b346c50a836f1661346e1b6837114153466129816c9a2f06ac0974d158b562d542d74d13893e0c2a688c499036605ba162c2c50a4a229a317c333034618ba687c2eb06a60bb2114c6cb07a608a2686c3330d59) (ReplayFast.packedGroup 6 0xecc2a8826d0b0e0d3433387a3039213443c6408b80320424082807501821c342058073089e0b2c08180f908a20b3404587ab09de0f5c26584cd098a02cc3c687a300ce02c42ae81c900a60d3443888770b6a169c5aa88750aae21cc2b085490a9630fa045c10500ea030429d8073089e111416582c10146022c2b085090f32027444f85a70201022e25a8109020a0304386835103a216e4205853b01f20ecc045810507d202cc3d740a380ea030408280af0f1a0064084870d081614ec22282c908960b042d785ad01b2148c2b083b301c60fa43d785970ad613f4058854d0a6e14e436987a70f3212ac0518cde815f006403a840b018214ec22281050592112c16682c1015e16bc2d6852301b215841d980e307d21ebc2cb856b09fa02c42a685371a3e14e436987a700a21e6425580a301dd038e03a853b02120414060870d06a2102c20840d9888a0b042d78109020a0304386835103a216e4205853b01f20b242258509039a1e643d3809d044e22641d485530b2e226c4b6855c815f042408280c10e1a0d442dc840b0a7603e425a84d309ae13643d18055016202bc2b08509039a1e643d3809d075213aa057c3b3015d02c608282c908960fa41f287af0f4a143c2cb40af82120414386835103a216e407c808b84da1b1c27440198212041403a80c10e1a14ec039810305620a5c07380e305260a3c2ef878d0f320f5c28487ab0ac20d441d1801f0032174c3c1863509fe04a409084c9117a134c2d3821080eb040c08280750fe202c4414808b052e0a4c2ef83d71029022e08280750f52040c3f88451059a02c441484ef0166319413983f3096a041c3ad808b10560ecc11980af02121c9403980f901b2177c20b85a30e061c141368667069a072441184d11029036622882cd09de042439281030fe203e41eb84cd102a208c0e48415069a02e206bc41711b102fe36a855081670b24225859516aa165a058c10700ea1d6c045882b076608cc05781050f52042439281030fe203e4164844b059a07441a880bf18ca16542cb84f3016602c4135826f01a6035c40d88110b62005c00f880d022605640c684710c9102ce08187f1020a0a5c05985de816303941a881d101720ae406a80d90bf614142de80e1016103960e880e4817f07441d9823304e602fc072c0eb01d2039415c85fb0a0a092a05fc27307e60d440e883b3046602e421d80e701c610b42de80d101fd022e0578075020e1d6c08287a902121c9408187f100e6113c16580f90592112c128808b045e089c115880d103a206c24385091052177c1a88417017e165c2ab848b18ca148c41083f307620a0a05fc1070eb604143d481030fe203e427e85170a2a209463283ef075a220a057c07502061fc403981050592114422582cd0b7216cc2da88391052177c632856b09de132c288408b80ea0a24128808b020e1d6c08287a902121c9408187f100e603e4164844b059a0ae409685c90bf6141405a83ed0c72208405f880d003e186c41280af0b2e319424283f30c0e0504414810b06a212a403d88110066065205fc0750512094404580be8513040c3f88105052e0a3c2ef85091039094608280750f52040c3f882c9089609ac139881b0a56319205fc1070eb604143d481090e4a03e415c80b50916208205ac5050bf60ec41e340af89fa144c63283f30b11022e0848725039e07444068487105101d60398109020603e408280af00ea02fc133871b011610bc21b8433075a0ea41d883b31002200c3fd8807016a07342ef82510512199c0e781d10fa212244024289820608bc24587d084a3113c16581030e0a1be42d085230aae13f428983cc839b113c22282cb058214bc080cd150aad02d60818105050a0a2c3f285090bbd022e0818075017e042438d8267015e01cc16580f9020a0b2408087d1003e073c11781cd0bbe094440285b906a20a2414287e50a12201c05a85b100f6022c2fc87e100de18e42a885fd09fa0fe205ac22f039e007c081810505920b34019803701a21f4c05a81950c26042c2ed85fc851308bc0e7801f05720de42fd828884a30424081871b01f2114416684ef099a0f5c3ff80670fba0d343128287106a170a0e6c0af045e042408180bf0e36073c00f826701f2114416685b305160de433382b901a21c142fd807b08620d442d18805096a13ba080c10300ea02fc084871b015e01cc07c81050592112c0e68251055e089c119822b0fca201c3f08487100a0d4428485df07fa148c2998803081e1684381826d020214ae28a859687fb040c08280bf0a12177c084871b06a2099c22780f90c2208ec08088090ae613f447c85890dea1bdc1fe826d0b3a10fa284c44f088a0b042988d150475094603a80bf020601cc0828251050e0a1414587dd0fca177c09483d7100a13fc40484c909a61424108c445058208442d545098b4e128625088f08993111416682c1099113fe164844b0b2a133e0598596899316bc2d681bd09ee104e24e857687af114416684cf09dd094603a80bf039a0424081871b00e603e408282c908a2112c1668251039207443ee8805099213bc24484b509a2133c3fd87ff0bbe333c1a784130b2a168c08086a284a301d405f81cd0212040c38d8267015e03e42e482b90ba217ec1e387fb04a2122c40343cd8b122022128c075017e040c05781090e36)) (q (ReplayFast.packedGroup 6 0x1ec00f876280df00640818075018a030c082844b0592165c3bf826907d201c4084870900421dec1a881d10b72041c394844501f20b0411580770b5e148c04585e7017201bc142822d0ed614243be408b820a040c083872907520ecc3bb81cd0ef901de03a8019018a040c08280c308960b242cb877f00421dec039857309410146038810500ea006406281090206030c38480210ef60d440e885b9020e1ca403980f909fa01443bf83e904d2162437b826d075a0ea41d987750eee1df428b81cd0ed2177c115843880a313f4038810500ea006406281090206030c38480210ef60d442dc81070e5203e402885150a321df43ba823307660f94221405188960b242ca8071020a01d400c80c50212040c061870900421dec0e885b9020e1ca403980f908a20b34160876904c608ac03b85df199e0a2c24d849d0572199c2fd87050b4612e43b381c100a216f4019832303221dc401d87d280ef112c164859509e615ac22d407180ea006406281050206030c22282c1080a10241e583c90eee177c057810500ea006406180c50206101c3b984090bbe0b2422584d500e209a4131877f0ed209f42cb4071803201d406280c30206041420485df080e1dcc26c8767050e12d40838729080a1ddc0e6877d0466042438480210ef60d440e880f91949008603a801901860314081810508a20b3427780210812101c2ef84cd0ee5008603a8019018a030c03b80710206041422882cd09de02cc3bf826907d216d40848709020e1ca4039844f059603e413686f70c7a162427e808b0ede0084046877d090e155c01888490b4e15ca046c4fd02060414227844b0a020e0c3ba408b89fa040c0828451059a13bc059877f02121c24083872905960b2424284890efa1d8c281801f039e17f41fc876880ef040c08381050e520ec41d9876f090a1df2038c019020601d406280c3020a114416684ef01661dfc13485b5096a042438481070e5201cc07c8431069a0d3c3b9876f011e134424285df0ece1df414581c9046603c200cc07500e6042408180f9020a0b24228844b059a14ec00c876d0e2a02c40458561046601c42188351069a0d3c3f987eb0fce13bc04784d108fe12d42ef87d90aba0a540e4827301e101c603a853b011615841d982330162040c08280190eda0fac084871500e603e422882cd00e2177c204826d08761c0c21683ab00ee13bc25a85a305620f1c05a87e7003e12243e6407780ea14ec0458561076603e4081810500321db41f580b100e2177c204826d0d8e1b7411981090e2a1fcc2a8845d07e101c603a853b01161584081810500321db41f5844501f20b0404680770b5e148c0384077816201d429d808b0ac20ecc081810500321db41f580f9011a10ec21681090e2a03643f580bf07ae1f640e48057014201da05fc103003212d405880750a76022c2b083b3020a1db41f580f9011a09b436380be81b312d405880750a76022c2b083b30206041400c876d07d603e4046826d0d8e023c05fc7f30afe13a205ac3ab085a0e4a057c5af0b5a14dc29a88e50936116a046c019020601d420387eb011e15fc20287ef0a76022c2b083b30466042438a81050eda1114164845108960b0404685af0b5a148c29a854f0dba02d43f382e71756126c2f285970aed023600c857f02061fcc03a853b011615841d98233020a1db41f581090e2a01cc25a80b3087e157436386c104e617ec1f680bf0c0e13f428184a709521f7c3f4808d0fa5023e22882cd099a13ba045c0b10206006403a8105011e02bc045840508121fbc0e685de8163040c00c8073020a0b2422585b30b6a20e42ef84cf0fed02be0818019020a01d429d807307520ec43f787e7039a177c05084850afe040c3f981cd011e042438a84450592114422582cd0582041c24587cd003e08bc03d85f90bf618e4363813f09d2047425a84b9096e1f643f581bd05ce0d1424f8ccf00522122050c10302121c54082876d08a2112c0198039064a1fa2047c10302121c541a8834f0fe612143f3408b80ea040c08280190eda0fac08487150a7603e413685d708761bdc654828d085a0eac04587f3090e12143e687e7039e08bc1e3408b80ea040c08280190eda0fac08487150a7601cc16484510896074404584fd0b2e157430384a709521fa43e9808d0fbe036c0198324811b040c084871505960b24046803300f6007c10281130f990236228844b0649022e08181050eda0b242258ce50fee165c28987ed011a0dec03cc45f111d006603a853b0212040c07c81050592112c060840b0e1a022c2ef85b300f21eac1a880190b2a165c66784fd093602842b085130a2a1e943ca83e5075a023c2eb888d051a0f441bb40a1820a01d406080790816040c04585df0b66112c16480190b2e13f42ca8ccf093614ec11983b30212041438687ab06a203e4228844b0aa21b7413683e706421e8200cc109020a01d4060870d00f21eac1a881d10206022c2ef85b30032102c29d807301f215742b983e911e202842b08233076602e413685870dba1542050c109020a1c3405088490042007c3cf848b0f05028e32985a280f3040c082808b0bbe16cc00c810900ea0304386840b0a7601cc22882cd020e13bc25a80b30b4615742b986ff0e061c141f488f100de028c2b08487090a01e43c140a38212041438680f90466) (q (ReplayFast.packedGroup 6 0x110a254c3cf094f170418e867f0d990d6623c8358872b325c1ca44a588c63072250c31b0dad121623189e08873117c21c447f87a21ab2221c46314a50e0e1e78382887f0f3c21dc31b1a0d10e62318b04886f117c2318aba886b00bc48d4433870a1d4a218c7270d2910be63d8396885b0f445c1441f94e222641e54417833a0ea220ac24f1901102621185ac86fb154c204851d07f60df20e8c47503a1104620885ce86ef03841bb85ce817b116422a8553017a15ac28e436386c614fa010c5530042124c0f1880a8823321405543ab87860eaa1abc44908820d5c1ed830887f31254111433b89e210220ddc19d0ba618d432283f882830cec24b814105da116c16082cd088a113c67b81bb073a14d4272440b89361b8a204c5530a3d074619d849702820bb422d81d1088a113c5b04407955a039c557440585de0092200c20701450ff60ce83f982be1cfc09143f38306046a1f8c1d105d90fbe2a9853e87db12740b743d7849e0eb2017c15705ee0f5c01743eb828e04c40f3811887d3154c08d83e78a3e0286050851c85e70bcc2774185830a05a21f2c49b18bd0f8627d864887bf0bdc11cc14d04710f5e0588492817f02cc26380be879b0d0c05943cb9112051c08c8cd7022d0f264448147032e259a1e3c20f024908d60a3823486b3150c29f835905d90efe24c88a8876b22a40c181ce81d70d0c0db80eb198508d608c8117198204c4097823503a606441508cff030d03a60d580e88767060c662811b03d207fc68481688283125c0a043b18af6342a1ccc33307310eb663c8c3087570c4405c43a982ea057a1b9c37314510e660cf862286830e641a082ec87471094031439787a21a5433f83938d9a198a1c8c3d107070c0c21a8d0687030ccc311437f8b321302143c5d3050d0dee140857086f305d40cf8a1886ef1874066405f864e017a1bacc5b0da10d4626f833d19ee0d42187c33d19ee3332182c30f060a0c2a139c33f04e50d8e2a18359854a32f2182c3051936149405a42f585ea0e5c175435199960c3a1a7c37106c50d3619886ac868b0034191c01112c50c861988c42861b0e2c33143078662188a171c2b512f50ac600782b08517038414542c5885203d215cc5a70af10ad6006800b14150ac6009895c845708ac6318cd8855f003c0058a22854f0a9c007800b13d10a9e4b9801312b50a5e14b800f001628d214bc98d002625aa14ac37119b10a4e595801114650a3e561801113f5098e131830e851b0cd40d1862285170e3c0554289802a004c50342878c8a1d1a139c273061d0a16643895e85071974627831c84fb085c09942758cea1a5409642739a2206cc648806883ef0e2c0fb426f84be05b2136c3d101e109a6016802884c701f4117841f00c5095e10e86e884a3001c0088910849708742a1424187160b9211dc19d143108ce0b886f2845f01f46208063045b0a9c07a422b87160b8a113c38905c900b605b80bb077e00b2108c3b506f9037621e84470735011e023804b080203720a1c2cf0286113c1cd41f9870a02d20e8c30f061610641fa83da809b011c1ac804c805f0bdc01741cf820a042402341cd84f209d465641c9855215020cac2f105c5063614c829b197505661e8830082830cec18782c5061504fe1278c30825b0b94627836482430bdc175411387a2314a080c381088e0dfa047c185011d03fe1c5875281f3033c0b8804c81e30c6c1b1408b846e022a077c457048103ae23a837481d332dc65d40e7892a0e42072ccb9197500862368020803f11b400f40e3996a330a06dc46d0c29036627a8c8c817f11bc25240b9893e0c3205ac47d05d902ce237850c8163091c63b40af893e05ba051c4f50406323412486a881430a041fd8594811f127412b408d866a068c326408b8542088203dc3e1087a0f7a03bc4f50a3d01d608481050e4200e43c44073867e3412038c59b0a5101be084810702ae00a2028c157022d006600c8cf28043154c246401f8aa6123a00cc10902060414039807500320314061870900421dec0e8835100e2007c25a80510bbe0a2c0514051803e12d4038810500ea006406281090206030c38480210ef60d442dc80f90592112c045846b087e1b1c13683e907ca1dfc3ba85950b2e15ac287401f888a0b040288455003e01bc2f285ae80df007c27e805108aa01c4082807500320314084810301861c24010877b06a207442dc81070e5201cc07c82c90896177c667828b0b2a1dfc1f482690b121bdc37c847108de09b433388bd11c60ea41d8822f044e0ad200fc05100e2041403a8019018a042408180c30e1200843bd835103a216e4083872900e6113c16582c90896165c00f877f0bbe0fa4134828b00de0ecc23685570ef90146038810500ea006406281090206030c38480210ef60d440e885b9020e1ca4039844f05960b24228844b00a2165c3bf83e904d2007c2ef8573051623c447984a7096e1dc43b9806f07520ecc3bb877d0aae14b4190830708b501be0818107020a1ca422780f90b8e02e40fc8227046616843b5877d0a4608ea00fc10500ea00640628103018601bc3b4844b0592165c3bf826907d201c4084870900421dec1a881d10b72041c3948073088a03e422882cd058216bc2d6808b09ee15dc2eb8617093612741f684e10b16129c25487710fa60c8c0c680330226) (ReplayFast.packedGroup 6 0x8e01180ff13d60dbc009813d04da2a8206ac0ff01aa279c009813d06de10d206ac0a101fe035424e83b5027a27bc153836f04da2aaa21ac26d1511107e1e8838906411016233826d14d904f607f89ef004603fc55280130142126c07f828307120df455e40d581fe101406a846714cd035609e80ff08ce118c06a413d81fe04f2202c02301fe119c53543f1893a0ed21e5c45f16750eb619786a08727117c5154361987230cc17084a3024508d665581ab0bfe345c0b5825d029609da07fc11f004603fc22f8af481ff047c11a80a101fe126c011845f05b20b5c2638bfa846b047c05080ff092a126c24e84550046119c22f83911676300c11a83608723117c5d240ff81fe047e115838b023e1d4a07fc02308be03fc1b78a3e86c306ec5bc40ff87220e341b086950b82004c07f439181420df4011845f180d0df623686e2861b2c8c24f8b4685ab087c0da8132857b0f3c1978ca083c7124c0f184ee84570b6416a822a84e70c6c186426b893e09ca0e3c5670af6071a121c4f119d508ce00785c0844b118c22f8bb883ef117c5c641c789e2154c28d40a18142117c0e3836f13fd071e22f80a114c2008c57a846304560bc40ca891f0e9e2c120cac46702fb117c565411f85a607da07fc02301fd028601180a101a6117c51f811f05a618841e98a56823f008c05080ff81a6117c51f838b04560b543a940d388be27ba050c01306de028407f811f06de004c231845f08ce05f40ca81c7044a034c546422584da2ac20e3c455092e107c55c81bb15190656233845f08c60dbc08f8195038e116c2368a8f01a62b020e3c4f909ea2afa0cac36f0142004c1c4875282fb299c0698a78823f02841b7801308c6117c23380ff01ab0dbc55d84f501aa2af40e584db1556047c55c40d587120d843468c39032a29c43a7891a81430dbc231845f08ce008c0508ba51812034e1e986d7049e1a3c68181450c8231740658c7102c2035406981c70b1a090c0be40a18046119c22f846306de2a94050801304da2fea050c49f03960e7c60380a116f211c41f585d909ea2cfa0e5c4f908da17620a0c23302bd047e197839081830f4c5fe40a1871a083c1b0868d1866120c3e78527032e151c0b5816f03da07a40f8881f01420402011c46f004502fe31a8998812f166c2b14023812e0f8405f80130182008c24f85d9061e0fc427a81f1064e05bc0cb811f08ce118c53a8623137d047e2ec84f508ce118c56740238182117c2338023168e1ae417b83931249030605f809707c2056c22f810b0182127c2ec830f07e213d40f885c5064e05bc0b8819708c6130425c89e1160a254406885f08183025c05f810b07c2008c28283ca817f025c22f80bf002a030424f85d903e2284466a82968183117c06040bf812e02fc08f413d88ce279208fc3e108be295c4f78a5513fe0f4c067c38d0639030e1b7826c817f025c22f80bf002613e42ec80c18a2e290a05fc09708be13e42ec80230a32118c23382f5182a2d1c101837c8047117c5308afb08be008c4ff40a587a20c0a04bc46f08be025c0528ae108be28ac1b78013174e0f942508bbc814b119c05280130a32117c57040a593f228241c984ce812f050423380bf019e1014233845f075a004c04b80a5168e2d5c49283e507be2d741eb8b12814b117c01783eb129e06ec496409786de004c233845f10261c8c05680010ea6180c6428c590c8a0af41c28099012e341c175826b01a2030406182ef014a05840b18025023e08940e5817d027a18e432543ad88be290c5288a1107ca00bc1f58a57122a287c12780090759101641781d10797117c5218c19168e0dbc36b802f0d2a1c9c4a340cf8796117c2318467160627fc5828acb019e004c4d283eb026a2b6c0ce84350246145431a82e90bd610121e5c45f03a22bea05fc141017e0f2c1cb84d90a2d0f2e23184670796008e01180cf88ce117c565802f123d008e1b7801308ce02b4409887d00021d4c3018679057a0e1404c809705da0bac0fa80cf064e0bbc17f802500460c4418a813500d604640248974879728044fa8a0310f200bc1e58203121627dc08d800902e208ea05fc2fb08c6119c22f882f00f6145c1b780bf08b613d40f88101160a1ae41c983d1104a093c17b8954817f004c05f85198b820e5a05fc45f160e2b2c1e780bf1a0e10c448f451788be27fc35c839305ee2452114c0e10451145657d833d1369144e107838d0f9e2894038451189e2154c1ac439387a2002443e85c10cf21a541c9450d89ea116a21ac2870ba605c431a8117026a26621c1c19718e105060a0846f08ce117c4f78013083e2a3453881bb1571050622f847508ce143408e838302822aaa1c1c46708ea117c4f7836f05f60e0c19382ed070a0d8434a8727086a29c21c1caab070627ba286c47508be107a1c1c82f0705107e20f8a8287070e441c18a64894704d4251450983362772282c36f002609b2281c463162d140622f8b5c89ff119c22f846316b113ae22f8b5a89d3139c25f44e188be284226fc69118a9136600985c089ab126c11144d3815a02a2268c45f17010bf617e82da899f00bc48744cd89e20df2264c45f0991132e22f8b46819b038406644c988ce2d3a25cc4b91771131e1e887c702b11306231846708be00bc5ac44b996b223b4454899e8957067c0b1444388be))))) (q (q (q (ReplayFast.packedGroup 6 0x5140ad801b007a0c5403c886701a2118c3b8872f10e6027c04e86bf0f6a1e6c67183da80f30c540b68103020a03843b880d100f100f60b6888d10da034401dc0e1018e14b42a540378212040c082803b0ee200dc38b403b8212040c082803d00761c220adc0750a6a0414676815b111a239c068831902ee1e1a0adc2330cfe040c0828315097a0f443eb817711d101d6084810500ea056c29a84c5009e216c2e5864102c6065c2e0867f02120414027810304c2212c03383270ab509860b6837707a221720adc07502da00ac0848105003622c464f884b06ee0f0c2a6407580ea13144588109020a327c67d4075849200642e0867f07860424082815b0a6a013c42d830106262182015c109020a1564130802b088a14fc03a84c50a7a05b4084810310ca216c1ea856106ee212c2e0867f0e321a5a2b0c013109914fe678802a8a7b327c45844c5821204142628854888b00ac678807500560f74222800f08be314c1ea88f0888b00ac03a845f11cd0f7618a831911cd0f6e29e8220837b0f3c629416587aa314a03ac4450592112c160853f07b606f2015c2610ab222fc2b0885707b200ac05c83c311460f6463e88868057228c46d84450212040c22588c907ba0f5400c802b0b82172c33f814506060c040658327007a019c0b280748ac3098445f8109020a327c67a40398212040c08287d50eca00e438941618b9619040b08177119909860ad82c90582098429f455f821204140098049109915762e9864502c6067c4318497190218c4429455b992621822acc2490a7d153e6288301062e23322a5c0e111a514fe00c844508960f6a29dc2b50b8112e625c85ca889f004418e43d98016221a1d0c5d30dd506f605c8260832706b46644143821204140a1416d9132117c4494143809206f40e7402b914621ac1bb889280370f8400d849d08ae00aa02bc46f07c1006e00d8cf704be14ea00dc8cf028605b40848103089e111408383a10a9618d42a7853f07b2064c08481031946097c2598019032e0f0c031832700ae197400d81228a7f153c0848103194612cc0cb853f024e1cc443f45518b4a049a2a7c10902060f6412f8019112e0f0c38c8c668a97050c2a585d287b3227429f889682db050c44a81090206328c45b84b3032e05b431a87cf119e23820b6c7231115050e2a68847093a111416582c908960b3416083d919ee050c12f883f19ee21141c581090206328c420816f02da065c38c883f0212040c08281070c9a19740c98733006a20ec0848105009206f4421454d84be00622a5c003000e00140848105109a327c43d45498d22048a29bc33301490f8e63c8c7080af22e463388b680ab0424081810500aa18a402b880f006e1e3a02bc05300ae1ff2015c109020e00a41f1802a898b14d4027405988e61504262848c80ab0424081853700aa152401e871300b21c722a4c1090206041438580590e11015608181050076015401c87648a6f152401c85368a930424082871f007a1c3a29fc38b071e23aa29dc44508960f6400c4537820604143c880530ee514d616482cd19fe0642299c74302bd06f60de845108961b14458453187160c720dec2c9059a06f40c8452f88f232620decc9d00de14c40b881bc863f31e42ee41bd837a14bc677831f11720a1c437431f8a660f0c2e785cb18b2190468382cb05920b3416088670e8e0c7a299cb49003106f667f8109020606f419f8067032e14bc2e9864502be33ba0dec2cd058206f4674453187d63272297c009002620f2296c3c304920062295cc5b188e1b341b24525853e0982210c421073901de10180768a3f11ec10e81dd82620754099408783c2021a0ebc471026503060eb8af101822fe20ebc1d718020f5457941d787a20f3c57b4083810607740eb81688a37060c0b4451782fe053e0a781168a2b002c2df41b1833a048a04dc3710c0a026a0d3c1b1034d13be27785058a0a0f441e98bd88a0b2f8c1ea8bce89df2bbc57383cf15c906860d08ad315920f3c56341a183420f541e98b44885b10b45c58ad907aa2dfa216c42d07a60f3c56b442d885a2b720b5c49f02d50456101811487eb0fd403d44e989f2087423d854489b7193c32844d989ea3402267c66b01550fd61ed83f51a2513060c081ff02350b1603082c500c902660568005013112f618a830086e72e640d18b6486db0db41b944b9866e1b82251c45f12a50d5e22f891486a7117c499402188da0082095c35306ad022e095808a805f11bc01743eb88e20faa012c00500490b5623d82d484af11ec12b42f588de0bd215ac00f056909be24e826e824311bc09040e39956038a241c5b90b6612f221ac07d0df60d0c0318c41084a08b20d3c1a7059d03a665580e884fb065c1f640ff88f606ac655827d01fd101e231845f18090d6e1ad890c880b11c4059812105ee0534210849307720e721e4c47109a908d624e8471046904f60ab8118827711b405982f7004104e60cb888881ff345c0d582d51965035619e82ec814304e409d402381fe008c05040d389d20d82050c45f14c1008e22f84050046034c09e80d501420f44683868f0c820f22050c0ff1555008e011836f0809008e0698023027a035407f80a1080a004c1368a7f03761d4c1c48406880b03fc4f740d381fe10141b780d2880b03fc153813d08090a9e00a801313c9) (ReplayFast.packedGroup 6 0x282c032820f0f9e26e427184d3032e0184491436387121cda176c471161508e656180e5804603920e3c45f14e10086010809981ca2caa04bc4eb16650086010805380462b0a010c02305f6025c11c836716620e8c23784d5166a014c193833d137200845998099049e0d8a010c46f09aa07440104053804611bc26a8b3507a60bec1d182ed00a60e1458e86cb049e1a3c62486e7038e2cca11cc23908de025c01181d116622ccc26a8b3502761b5c4918c591026282a11cc09700460bec59883a308de135459a83d30dae166c34786e70ad2093c04ccb1d093e143204bc09908de08e420d802305f60e8c283809707ca2cd204bc3d30dae329c04b441b8472026423780231666102c59a83d30836141c681441b849e072c58e42398a1602662378d1b05f6008c1d183e514d2282c59a86d70d1a1a2c63786010132248c17b80b304720c9c19e8b0b1372068c52e440f81c202b44098c85014d0fee0f082c481e73254079842905d90fde1e8852a878310bc63843bf864e0f02089c3170016044a14ec3d1069d018603e822d053a01821d1cb2f03a22ca2031c2ed0746018a104c49f041219f464885fe83c7078c246437386e60efc4e1437386e6066c0cf8b6e81eb0a8c07a41dd835208040ee408f87da023c03343b987ee165a125c47b04950b0627882c084930054124434388e21b9202ac47700a90d061a188a6835b11e41a041938a86108c2a040dd96da1184585403d8a8a150406e82eb084a0ee401e40558d0206b40c98499025e1b9402a816e87df26e41eec461139d0f6e01183d988c228d21e0c1b700d10b8e4bd83eb12f902a60118a36804b02b42f4817b004a1cf405441bd862e06f2076c01100260b8a06bc0ed01ad0efe4e8819d138d0ef62ba8b56874f05cc427434b881a0d2a0e7c1cf074e2df41c58b88874f0e341c78b76872b004451d434b874e0b7c1a583950b8d0ece2328bec86ef0aa414d857086db15dc20e857080930a6c024421f9396008c4ec421787a23432100c21f042e00ea0fec1fd040200ea1b1c4ab033e136c31f41878bba093c0c3435f85e20cbc118428985121d54585422d80fa0b1200dc0050035023623e812e80cb0e3c107808c80c7018c11680648523103c2d9829085d71104226839a85d30bac21082e886af11bc286430b99820642182c45f08c625420eec47b05aa077401d42d785ae0b6426343018012004c1ab42ff85fe004c007800911f50bfe17f89110006258a17fc00b000a2402179c2f31272001451942f38026002448942e788c6309a170c9cf13aa01fc4e542cf96022bf403f8af8859b07ec02442cb877a155a164c46f09260bcc24740218aa613c4236836305ce0082163c55309e20cec1fd851c858311b41f742ab88e60aaa15cc47d026101762fb805c846f08dc01d42ab8b4e125426e429985760b1c0e040558532015213ec00f01e109de122803a848f0f04123855684c3083c1c780a88493002400788fe81db1c0c31580ec839f29f454283891501069e23289e283170db45ca83711445061e322861f0195058e0b18b2282db1d44589416388be2c720b0c46717a1056e20d85e28287002c068854a827304e421582ab01fe038c2d7413988560aac084c49d093216b2083c24f0c8d041627b84950571040e233846115d1039622f8b4e818f119c5ca40b989360d4204fc3310ddd02766398122800300040d3409580020efa03cc001076501d6000830480df00040c340678002342202ac00104ed014e0008ccc809f0004072404980020d7a021c001031500f6000845280770004167403992be312c3e74037866208c2019c47b193100ae1c58bac80330f3c180400180020064228844b02860c9200dc0ad1026180c04a40198036112c228800100320c9200dc887000a0044421806f11590066084810519ea327c45f81cf02e2006443582870ba622d4322813902bd006639d8ce88003042408280010032012442b4019800200644358033114500660008019005605b467b8c371916231c19383c31942232a00cc019078600040848105005600dc435801b0a6a013c42b83d90a9e232200cc00102120414015803710d6006c29a804f10ae0f6445f80190492058201bc001114633f442b803387b200cc0688886806705b42e7861d00750006000800f0abd00060b682c9059a00f40198039000233c40708191006d000601c802b0002126c0848103059a0b04083830b064e008c4378cf719b623742e0867505c20bbc17888470062313403040398056000405c8d1300360f0c1938039004621ba01cc16d0072170434a82c105920b2c16687391a0e21e201ec02b000205b40a18851007a02e4689801b07860c9c01c884a807b05b416582c9059a0b0401e884b19ee30dc42c83270d0a217a01ec85505960b2416682c10b821a5401e83c310be341c426403d8032092427d855c80730ddc311824904f900060848105007a0004428804f0a7a14d2000c3dd007a00ac08481030002006c2e085cb0cfe190445088a505fe0c9c455807900cd00de01b8038800300f443480750a6a172c32080010bda015446088e702ee057c02180530071015629a85c10cfe117c46182ff06020c9c1e180550032065c124868680f305dc3574075805600f42e0867f0a9a1d2c452403d805605b41658103020a0b0408380750b96)) (q (ReplayFast.packedGroup 6 0xccc52e454f88ca308a2a6c1a3041b297410682408a9704440878c8e820b169c27b8495020a0ee61dc85708a930bdc23786b88a8714dc33b8c33021e266229fc0150a7114965ee84df88be306a062c19b0d5a149406286868987068c1988c391866193c32c84c318a90dfe2368ce086c311b42e986bb0b7e0cd40d184df0cba0d84103838509ce0dfc2a2434d87a20d3229ec46108ca305229dc46517cd14e62308bd08a6b117c5ab417d866a1972047c535011e2b0c047817d0a6b023c081452d95c60744575452988c22e92292c19b0be9071e0e38a688a3b0f2c593412d98b619cc1c4812c8043126c010451186de2822279c9bb09b3008c4dc439b8026269a047c49b011e13ec010c02108b5023e047838788ce049a0c7c015024f11845ed40c788ce02762308a96811f13cc04e818f018e119c0478126864710c43e1412787ca11b41cd408f88ce126c07e838907ca097c2598197070e31d412f84b3011e065c23281271536081c26c40c7831e13cc24d83230716144400a801107ca097c2598197070e031a288c4f3031e0c8c233851107ca12cc235846d032e2fbc4ea83350c45144624d80fd041e31d42a8450b802227a21a0c0111445094600a825085072a5c0e689ae831f063c04e84f309360d041c5850b00220a0a285c49b08ce031c1c580fd041e183463a85c10156049c12880df032e1bc21a0c4f30647126c191846706820df454e43418022126c2e080fc8647119c4f4418f893613cc191818f00220e2c141418f89e60c8c1c5849b031e0df41a043a98c8a0ea21a0c49b14760054141432389e6126c1be849b031e119c54e418f81fa31d419185c1031e005410789ab0eba288a191c0fd002217020c7c5c1002a27a204ec09d0646126c27d83e504d6063c1a041c38ba618d4093820703e607f423381c28897119c1cdc46117d10c8e1cd844b073613cc233832308ce126c2e080fd0a0e264a1cdc39b08ce2e540b98a330e9a19142328c5717be2d545ee439b89e6126c00685c101fa174c322846706fa0e6a283c49b06f90e6e5ce817318ae26845f740c786fa28ea04ec11d018e02720e1c46517bd031e24d84fb07ca097c13784b303860e6c26b8570813b119c04e80c713990d16233822788c22e5a063c467018e0d1408640c7818e027623384f3013a089c006846112b1089e2e98645013a271c4ab817318ae11844d089de813b126c230837d1342089c006810f0222267404e8c8f07122612113c49b06fa043428385c1044e2efc1468a8e8a0f2d542328b9a844f19d4113833517310a2e107828a89e7134c22bc46f07c9102e230893a850311e4205423d925e2e6405f89c6839b066c1d4418f88ae126c12f826f031e0734140823d03a714e40f941c384be09bc25981d303860aec0c7410d850e043403044db871a0e1a269c46708c22f12266c0150525122623089da88ab1a443e7434184be09bc259839b06810e461c88b90889b119c5e5442988ce11945e440bf826e1f6c05f43ed95c611d45754387841e1f3c319845708aa31643d8437784aa00ea1a0c3770ae20db42d7431b87120c720a4c1a902910c0e35681f9063903ae1a080eb09121ac2175c3870605034e19780d318d90b961c28cbe847716fc11d8c33021a06c216cc31b0565092e16c803681a70674197864f01a5071619781c483c704dc21441958b360fb20c9c19509b501662a984f108f60874125819305d60b9402c81e2840313cc03841c988f6080401d81c9197507e619381f888531a440d841098326042217ac38d041e134c64383c6813b0cd40d1809c853f0bd42664261815a09820ecc1d915c904262a0829f0ade042429241d988be2bea097c12f03b2007a05dc44d017509e62148bc8828f087423d8131127611840a38922832309e40c841db83b61a92279c6d10c16134a229cc3503610fb60ce8452831f063c68e83ec844711bc11144eb849e31c42f980cc898f093c26344e387160c8226ec00f001223f226dc6d915d11356576845d15d1131e1e9868287070f4c1c144c588be30b21c1c24f0d961a0c34785990c820e0c27244ab801e004c4b444a588be1292246c45f1709114e10784530f9d11ce10783c708a72894294445188be11742308b308897119c4c54445972a110622f8bae82ef05dc0068003124505de4bd8007120105d60af817702ea25ea215c4f30b1e1472214c465164d1086526807f149109de0ed827687ef096401d42e3931626541fb82e312ee262c4ca83d312c625cc62d86cb069e0e141c5838d1322261c288899287ef25dc4c589730842316c365838b071a261c4c9847903a20fdc4c4442193160b8e4c682e308522624210896312e625dc215898704e6117417f80ed0e9e2642215c3970d72170417b82fe85c711841714429884219144b989770852264c19c81cb131e04fc4c144298da20e34107807108ba263c4c88423892e1432210c63512e611744c8846112f60b8c4d2846d026a0f1c4c9441d8712196220dc21d0d010fee002838906e21d4a07ec38904e903ee07d80fd01910e8e009801514210e6e1408d1c85cb0edc1cd4065857e0fea030c19b0a910086010845508ae039411c8099164e0bb4235846d165e2ccc1c482750c1a31d403280610a7625ea032c327066a26e401c8a6880c30e2464182e5166a19c462c86c314d2) (q (ReplayFast.packedGroup 6 0x2cd419bc24f19f10bb60118a6885a30b440b1802314d226e459a8ac3033e0f4c27542d181ca008c59482eb05a2058a175c33d193611f41a8845901aa087416a82b90812122c61742d188fa03541c2802305d62cd2038c37500e10b261e7824b849e04fc322861f18b6032c36b809307ad090612086d6812f186404b4041800a03440368c5d075601020adc49f067a23bc0ad83f484831a3c373869883cb07941644209940e0dbc58540e58042147201bc331006d008607280208397047c53b403785a200da07fc24b0ff100865978021165629a41c58ac3098e2ca407f89b9066a09043378671066e316452e86cb032e12cc59a40ff8042127c07f8b3504be023c2ff8b0a81ff008407f8021093e2c2c10481cb16650826107812d0da2140a07fc49f01fe0824599832719062b0a010c3bd09760bb40118a6f141e13ec00985c10cea19fc0108b530a862d141978c93169d008601186cf00422d12176cb2b14d20e2c56184c71652023c17683e48a87023c24d8cdd1621131e19786b289770ef4072816316562cd45348ac307160f4c12786cb098e319c34784bb0ca90bae59982eb15850e8612783a10ad114de599861916590b4e2e0867507121a9c1698752846308c4168c2d10e5512e61e884e2811b0e3c046420d866a067c1064003800612e2285c3350d09140e1c4807085d7166c26341f9879e166c62481f905d503a624e80e88a03119c5b544f1879e12f2272c02f1615138619987f889bb0f3c1814213842604ea264c2c31861049e26481271655080653d801714d1006e068801a8353093c63f408d841e0802032c1a900ca0232268c50d05610d163a2898c854708cc33f422d88fa01f40318c89064e08b40cb8c60844b0d140b141c3844a070a07bc0f70baa0a8c2a244cd8946130e231845f1829128e5e8845d17a9123e2688b68891307440b0448588ce087a165c2cb091d11ce2658b28872b0c041ca446588ba2db21efc3df06810e5651b800512790a9e1538464802b0e5400a8013142d11962858a68872b0e54599434186822c72138c30104e22472228c301123200144f44437860224bc0028a22882f0c04494800514350fa6128878087372cd40038942856b0ad42ad89b8856b00541cd4285860224a4001897c81db0ad4076828512c50f7e00a801314110f6e26e897300062462004c0090946250a004c005001228f21ecc93b08ba24fa1e3c3c7120a002c48b43c7800600144b843b387aa13aa1c0c6350c8a0ff21bec37d139e11744e9437d88be12121b0c43706c10dee51a845d14710d8654d845d152d0d7e5f6845d17c90b9e22f82e680c30a1c39f8060812f112c04b431b89c2282a183c45f18550ac622882b10a762cb2158c46308ce2d62155c45f1385042622c8108852713c41f4424b85a6092a032c1d500c9056e20c815a850b0054158424988e20f7a0bbc24902ed005e0858016850700241af42238a062c2a0fbc1f716e1087e2308bea83872e6c22e8b96836711d42e641a588ce11845b640d78a022cd202fc38d08e6035c02f41a3871a0f1c316866283170bbc45940178346062c00b84fb04be12cc0cb81af034a13340e141a39342062c26685cb0c82119c5ee8b95082e2f6a0c5c1a3002e062c10f8223032612741e8829308d606cc68886490ada13941938ca08447087c0c581a303260f4424e837d00460a1400880cf09f617845e5421f8506068c5aa821f0446064c149c38b07a23114011828d889e28da111c21f03161274111837d0346005c0c9802300722f2a10fc18b093a088c0d1821f16aa008c54c8a5f13d20cbc1e880110d59087e0118a908317062c10f81a303260a0c1c5802307a231144d083b28317087c0d181930046062c14280110b82174c4d086950c8a0a745f6841717cd0a160118a2f08de0e5c2e080070a92244201cc38d0cc61acc346832702f630cc01c418b80462e6c0c58a23002209b2141c02308ca2a6a11ec46f072d087e5aa802307b600442308be504762e5a069c0d317250816230846717c905862308160839b13b4155407f952e01fc54e41a787120e2c54e41a388ce023c29c41058aa60812069c45f174d031600883d8802f005c0c940bf892a13dc2d3837b0209017e14283c6802f023c00b805f017e0314244801107a2069c0d18c45071627cc27b846d0c92034c4d441a787a20e2462281a3934226b2062c0bf00be12242e0867f07a20c6c23080a513be2d5407381a6814b0cbc05240bf843e017e4d0805f002a004405f8a3300220f442a184e313e102fe5228a4113da0cd42a6405f80be0d3419880c5134213ec05f8bb1156612cc0cb8306817f16fc146836109862ad202fc9a100be008c549828d17a5017e554828d181d005e047805f08ce005c0d18007017e27220d1c4670b8227242378397139902fe4e685491211005e047805f08ce268414185d30346191400b80bf178e11bc1f08be5039a08f2141c0110526150c51b41a39342119c08e85d30b96191419b81a308de0f8414183730c4615441938333039a02cc4a741a38b8219fc4d081a30a6e2f1a0d1cbff1546068c1c0405f8abe272c2af805f017e26845e9405f8abe26842ab85cb066e24dc5e08a9317a602cc07081a300bd157e011855d88be30322adc0111355156622f8bb685070a0c5434557802228c22a8ca871732) (ReplayFast.packedGroup 6 0x13c04e807108c206ac5f2404f809e089a071c37917d1037e5998c8307120c9c1c140b987161b2a04bc3310d6501c649b8bd317a21f6c0cf83a88097007c1de402b803e284a012c02b01d600941c38026804b012c16a802509ee01c404b802319ba147c10e80e303e607f429d409788c201c601580eb00e2117c01580eb00c5012e04b83870095025e02580970172008c54b8be9146a064c00883d1019d02e6230804a812f012c012802b08fa02e40b0404b805603ac0258071803e2d5a025c025005603a41128025005611f405c809708e500ae01282350056195c012402b8056012a02cc47107c900ae01580df0a52008c01580df004a01c427d847108b6113402c827880e3148c01580df004a11c41f280f5071a01c421440f595422a9c30c8aa48057009432b802a81c711ec10e813302620954084824503b900ae012847107ca13ec22d80df01c611840158059056100ae015801114a9038e0128389056201c6038847109f603d40da81fd024e04c4103821501c5049e27d812902960ddc0f940f589f6075c1a182070432079c071c03b0b1e10ac290854706ce1a74293402b9852305c0158abc81bf009406f801f0cae2cf206fc0250cae008205ac32f0cc901d600f8b3c80a711ec029406987920ac2012c025024d012e1c38148804f007c5a840258046012c23e80eb004a0c3c0318193004e0582012c04b01d611f401180250326018c03481ad05aa087427c85ad057215042a9848b0d7214f2034c023009603ac0128063032601a45c9813b144501a6011804b004a03ac0c984ef00d2018c23e807501be0e5c1168c7b0169037e0118bd317ae0cdc549407587d20c0c0118bd7019e2a4a034c0eb00c62fdc54f8a3d0022033a031c01f165d009602580eb08fa008c19e80d519360e141db82ef025601d403182eb073a10f420c8425061201a4192819700fa087c08186cb0d1a1a5463d8c71150e288c012892e80eb01d4597404b804603d403d84ef0096038c12b839f01be2f345e08a91178e04e45e540df8096038c0728257004603d427781a702ba05340b082bd0519012e01180f509de012c5938bcd17222f045178a910326004406f80cf1795037e23d821d0d56037a025c02301ea05640db8cc303260874025818502b5012e07a80231652012c59a4159804613bc072819302b211ec10e8133032e05740d8838b0d961a3c3208c71068209cc5c941b180462a1c06f8a9282bb28f40e28a9e82b3008c0ac81a7029a1b2c3468531089e30e429f80150d9e28da09cc38d0b361bbc4198327027219f2083c3271905037e63881070c8a166462d82e509d1012e1e780f500f603940c98cc3040e07b410e839f0096299c53b824f0dfa209a025c38b0dde012c06f83be81eb03d4072815d0362134a0e2c0110a6106c60818185804603141e9802308c214c454b40f9849e177407c80ca82eb1b5c0b6c2c30bb90576011821e81eb06dc23b8cc3067e125c0348caf01e902d612780b503f21a244c7415b979a2f645fb8a9f0d4209cc193800d073631044ca4159979a2f645f883ad17ed05365498a99038a2a720a4c021167104ee1e88011060504be1c7866d0f921042061c07d04d102d64c98bf702e61772038c4710291015e165849080a70ac40a6837f05f204ba025c38b099d007e04c84b501ca007c02b804a809f1274029404b896a0394038804b009e064c0d080b5018618bc10b80e1054d030e4e08239134d02d6239804f809612d400f80e5093e013c0118a6915862cd4032852f0029013e00f849f096a039402783570b821a5450a86d702b9013e561846306ae2b3a025c4b500e20394027822f004611f417d8193096a26e419986b3070a02d46878347084e29a4274838d1665007e04c8163096a039400f818502760ac200fc16302b612d407280c300ea11cc1f4819d096a17042e585bf00461a5433f86411866064c5058b2d053a056462b817503622cc41888171026a154c02581e5003d030e0b184b50186056c08e83e9033a008c11e820082b701d425a80e502b60fa40b6819307a20c0a0d5c3990325061603a815b096a030c011853682b7008c5944087842e064a03ac4b50186023c0b684b501ca030c24d805389f61a6a027c07101860394239837500a6013c10482890941013e24f8033080a0fa424f8075064e013c0cb83d3010e188c26c408793ca29dc53486510d26341a038c0c301ca056c0c9847308de0e5c2a483e90b810196107838d00e21b2a013c47d0356019468b86e90d721b9410c803b058a094c1ae8027030a021a11ec4551665030e04c822505a2030c1ba816d033a08f418d824100262b0c1e984eb14d109061f18052847b269c4d883d3049508e61e789b906de341c3fc8695064e1c9c0598906845f2c6c10484e1136d030e16880e5045e064c11c8a09163a0f7c061423985f606840c98375047211e41cb8c7b027e0824144826c8473093c11c813f18f608f211ccb1904120902117c2d101ca08bc58e8463164a117c27a830d0bc108be07281c706a206b41ba816d045e28340c98b2900260f5a117c33d047203b411783e8875712c4347437580462cd21a8c16d01ae0654568801507ad08e61eb8238832b0e340ca42d185a2058c17d81a10326039423e82ed00460d441ba821d166a32ec0cb83c086eb008c59943518046)))) (q (q (ReplayFast.packedGroup 6 0x27c01180750032027c0808bd514620dc40178155126e2a4c03d84ef016e056a03ac09f0046006404f837b01222fd41e781090ba60c741c0807482130244002802f127d0246084809102090426002802f07b1024e0de8be680eb0e145f686fb00c2274a00cc075013e042400c84c280eb027c08484a300330064221801306de118c22f82d9185900661bd807517922fd41e780190a622a6a00cc019079e0014049893f00a205c40c38aec80331fe415982d9064e0cc4347800513a6190433c893f188200640cb8311028101d603a837102ba001408283710ff211741938331065e05541ec805100de2f941be81b91881042604f81090986027c251810982160444231896f05460422088c36f0026118c0888c0b134623d447b8233062a09f433482db078a0b4c1188753023e0d2a088c013087d042e1bd810b02c62f2400788d711aa2fd44c88111037a11a20b1c37108ba0a5c0aec2d90209056e056876082b3056c5f1415383f6054a04fc159013e2f7a0acc46302b1056e57384ef0351056622e8bda82ab07ec0aa8118829f05d4049818681230dc416c4089811202443ab414d84060a4a0a5c00b0a2a174c619864502931004092414789fa118c1a2411582fe054408a413b88be267a09cc133127a006c4c7413182621d62099ca3708c62962098c19d072904b62568566825700ec037814e801f003c4c8801312dd003e007800b147104a60ab830b00a100b6157898300262582014c15700a204f466080290c1e08fc01640cb81962a1a093cbeb09522f42088c5c10d2a0acc35a836906d60cb419485e68213296c2788a468053045c660860f0051041e0c18050820b2fd422e8bea81ff05fc08b81d502d103de5ce8a87173e144c5cc40f582e20c7a079c463098903ae12783d50c6d017e54f8bf70346017a073cbf301ce2fb2074cb93065e2e62071c6350f89036e27b849d04ba16a406440d7833a0cbc29940cd834e0d92065c023151503261dc8578817f01d45e440ab88c60c1a053c5a709ee12541d780bf0235027e22f8c1c812f19ec5ed408798ea31ec1fe407588c611745e2405d83360e04199805c80e30674284406998361174610405b9822117460640318926091c0184059832e146a02ac205077900965888007804a001a025c49718d500562798099000e012c00f8b15002a2d541114015800e012c00a8b0d003e2c540e88b0f140e2c6c1e78b0b051210ea025c0150a3a012c02a82b109ea06ca02ac2b116aa074402a8b4d1642066c0c981a1082a093c34386450c3e316c06586d70126283202ac19308ea01541ef80d7085e105202ac5d30c8a035c25084150a222c72029c7270d2a0d3a01bcc9501ed005600a8098806b11ac2864015806a014c19880711666005401b405380420ac401a805300d2169c19083850581014e17d80530342138c53c4053879e014c2718a6880a70cc407f404f88d60f8201ac2b108e60084019c46b084500ae23584990a19007624c8c6a800f001c04c8007003a1364015802300c500ae2b2802b038e0e2c0118b350672027c594402b8836159410e82ed00462c9c59a8b1d03a232ec59481970766064a00ec00709e6001c015801d0066072c599403388ee2d040e88b4b105e2d8c00a84dc803b001c02a801d032600cc20f8b2880670154003801d0066064c1c4809714d900ce11582d2803b01540038193003a29a401982d714d900ce003805500a600740d0803314d5007600380550326014c03d81a1005611dc1c680e1019e0d94346868f18de05ec0a280ab014e033406482070416099c340804f01e632ec401819714ba016c1938035003a331c1ff843d0422200202ac02b00a6016402a849708ee001c0b1802307122b0c06d8b3480b3001c01581d1164e125c23b84630a1a2cfa029c6570055013e5628b1f010e2d0a019c30314d900ae003802b003e26f2015c007004201d4124800700662b344938a7316be2d441c6840f005500ce00f800788ce0e1c0278033000e272c02989d5135e0e2c02c89d10aca275c1e7844f135501664d7838b098e26ca029c9cb056a014c4eb83cf0a6226ba029c0530cae2742029c32f0d4226ca003c04f00660164003856501c6004402940e38a720cc4342809c800f01640278033000e038a029c53f13d20cc41c584b90dde2812003c00700a6051a071c193069a2f4c2858a92810f093c043407198d201a61e8819280b300cc02780590326069c04b853e80b300cc02781a700b2164c5eb40598b7e30e420e8538809f0e1c1ee804f0672013c03884f908f61762027c033009e016432b806881b7041c1c14069892e004400a8a3d00aa04b41ef828f0c8a04442ee4059809e00cc02c8011002a28dc51e833519060a3a027c04f08ee125c268404f806601a40278a37147a28ec19a8c8313f5013e0198069034e05f42278bf107a62baa019c0330022013c5174087871a08a2027c03304920942019c3dd09a60e1c019804f090a13742444071843a13e428f80db03ae0a640e082a90536021c617403389a6013c0198387090a13740b04033809e00cc0388386806711f427c8033043a036c28f849f1976100c14c818d0392021e08281f280e301c411280c7010e038c5f740878b821a541c68461090a1b2c574407188fa127c268404f8cae01640278bc1178e021c5e1404f8492) (ReplayFast.packedGroup 6 0xb9c084404194c628044908885161100f6266800308da148c00089a100560e540398271070219fc1e880a50a56008c05f402b804600042e785d318b20e045758a37053a039a001c00109f604740018203027a2d5401989a502aa046c09a8171001201bc12d80d9040e1d64015819d129500ce101824306760b1c236850f042202f2001c0010066268401f802f02ae01440a9817100b609a41678421005201f4038815f000618fc009817b17c2273454a828b178500c60288157007a015c094890d06b60204018403f800226841798002807b054408b81df00ad00ce00084fb023a11b4019802f027a055c0288153007e010415f821b0b52064401e80c3037e0222020c03300a2054c0378028807f029c12d804900de073402140338002268402f852480571d64092819d11a1002651681db057608840f94003837601a2000c009000213d400185d90017080c27a89a5023612041f340038002080c09e8009022a13d41f984c1134a055408d8293026a00ec1f382590a8e03640018207024a18cc3618701078e0f6c1c685268007000400489a5040613d408d83e70aaa03ac015813d07e60bfc001855d0b96002c33c80c1097a265a005c5cb0cf2002c14184de80070bfc5e78ae717b6262c5f1831702c9000600080230949000600080090a2e054c001804d093e13041da803b00ce0964656815704d21c1c05d8082800700040048107000213bc09e81f5012e128c1bd80ef0222026c0898be68003002402380330982025c17f8155009a065c00080670b82174c2e5837b01de04141ec811106fa1a5435e86350bde051408f806d00060f4c36b80d10d9603ec02081230906103419583a506d600fc132824d01410136260816b015e05fc1fb404b82822442023c4c103060fcc6628c3d008e078401d82590a3606bc0268085089209ea019c09705fe128c1bd80ef020a0f641e780530125006622c816703e5002e4a28903129602d44a4400980161d3c005820309ea00240198019134a046c09a818907ce035c14980eb019600b40118a29176a2ec44988bb3011a2e8a016cb95144624bc17a8b9c80330064011804a80330184004800b005a00cc1018019172a2e4414f8091067a2204043836700ee122c4d24091823a0dcc07b408788de2e5421980d480c30024005804b00c205341c9807586de117c499811917750186004800b0066288c5cf8b99125e05345ce808d150d012e004844480670064019800b83860026005806109ea080c4d2811b03120f9c06b80eb0032018427a8203134a012c03a8023010e00240488a3c810f1d3c0304009826a008c149800903762a6449e82f517dd00260028009072a11440ca894080c303d400c806100ea00bc01183d9000a04ea039c0870729018607a806100ea008c082811100a20f4c1278171029e2cda030c07500c201cc221807500c20dec039c02307b2001409c4061803201d407a833900c20dbc18280ab0232101a030c33902aa0404079806107b20df403980b7073e0d841e180cd0d1a05ec05f80ad071609843af837117e5050649f89351a422502079c00507b102260f481e70559002e03a8019001603cc0e880890406269408d8023146e04d40b8884e81e701d404480f3004628f2079c089001601d4048c2030236008c51789e902e227ec0b680b88113002c03a89a500460242005c0f3005e03d403a808900460b8c00585c10ba61a541c08bc715320a545f6408981e6006409e804b011204a209dc1d10273174c1c0811f85ce0d7a08cc2f106c5044621c84d4819b341c1a780cd1791042e0d3827481e7042c0798104821701d400c80230216046408d813502e20bfc42785c1063e1a5452f89fb0a5a0a54576410b80ea008c00c81f503d60bfc2e9838100962a6409c8aea821324f45f68bc707f62fba07ac44306f503be1a2814702750226276815101dd01d600c809f09ea080c03a89a502360f9c0c480d7011203ae237829309160ba2044c2030e9e02241498a4f156e30044a689651849035e22383bb0b2a342a044c20309ea046c0b8804b05e6035a03ac0751336293c04f80891349035e2e98b370702093c57f4075813e035c25580750406046c07a89fc80eb035c255809f0406269408d813502e22cdc0a5807481af28cc04f89a5026a052c4c5405f85e606ea00cc05f00460064220805f80322e545c981c304062694543813515be068c1498b9c8033006402f80d701d6008c52040eb8032017c06b80230026304c101811b01ea2be206bc203179e28c45ec811b01ae13bc0ec8171029d035e101811b01ea076202fc01900be035c01180d7149e03ac1898a4881d7080c08d89fd02e203aa06bc203146628f41e7811b13f605c412785dd02ea190c1b386b70215017e02f802300be004c00c8203023605c422f8afd063e307a058c5cb0b7e1904619814880eb093c4bc405f8032080c03a8109134a046c09a84ef02e2017c0588aef153e068c1498bf6816302c416e85d3063e129c1c083ec816300140a7802f1239017e10184f502360f9c05889a502e204d40888bcd15de2a7c06b84b90526017a088c111063e0c74571838b14bd0446002814f15c6297c48e84e30c42062c4d9410b8762159a084c9a501230b8c044c135029501d65f18019040613d408d807b15ce13bc0b883e7030e0c7c05880888033)) (q (ReplayFast.packedGroup 6 0x2b744c08b8f0226123a008c9a500060f84259825f01b2004404540138002064c0098023002e002427a801d0002007c22580650409007600e8002803f000c00f80628027000401180030026018c0278b34802f0004011800304fe018c00b84850012154c00080210006127c0c9802304fe018c00b850509ea00a41ac8213070a094418e40298002018c0b08205057a134a010c5e5001300240038028803f005424c800e8007001c016801f0046000c56a8a7b16ce03741c580210056123a016c02d003e008c0018b6c805b007c011800314f600b400f802300061184272402d803e008c0018b65143624a42308723161619140168b73071a2ea41918207014607da016c01f0046000c56a841716ca24a450d88130d6e31642308b0b005a123c1408b7507a6093c096831e805b000c00f802314362b5414e801103ed007e0038003003d00962808024800f0fac003402b898e2dbc014862700562d9404a835516d900ae1e886630d2a11ac1fc8a1b16ea17040a784af16d900860108b7316da037400888ae804300b45ba80b90d2a008401580dc805b2db424d80fd08c20084585802b83ee1704101813d082d006e5408a1d005a24ac00d804503ea05c4015811b004900b650e802d004a00ac022402d80a205c4022402b82f22e12014c1f70043118c232401f891a2daa006c1a500190046019814c801f344423581f108b5003600f8b14800b0aac4e24003800208940078467001e0014001800f0042003401584350052005c0008011051e28f451b813f021e114a015c2510002118401581d11276078c02a402b88de094400b8126801b003c015802d001a04341ee402d92ae152c016402b8006003c010802b002e0004059833d005e2f642a48192805f000c0078021005604841c280b3067a0c9c1e6802f0006003c010802b08c22634059832705ee11bc0b9819d18ae18fc32784bf09ce124409a83a6805f1bbc5e9402d821a255a015c00102ee005c2058137005600b40b983a717e20c7c575402d800205dc11d898e805711840008177002e11d40e8812680430e1c007c0030002003c0e8802b03a20082007c001001e0084015c01f0a6900860008062801f003c01180010006003c5948001002a1bec1c2860914162cd41e68cbf0862248a007c0010131000e0018467001e000c00083ca801f000c2338001001e000c0108497006a13fa007c00308ce000400184cb0002117c5a783a314220dbc2e082310ea603c433482df05f9000e0018001002a0016002800107dd00162a5810c800700ac00b802d001e000c5e68a2f15c62a441e9801107ae033c5e383391795000e00b81030006174c2e086450d2a0014017823b17e100be09f80b91531001619c84970215000e00b800100220fa407682a7147a001405c824f0992000a007c01717862f8c0c78a9515ce0f5c5ee800f06722f82016c02b002e13bc016802f179a23145178ae315222f0412780110592059401c847f05b20c741d0868706920dac1b48199052100be0008017005e03142e08695090a02e404e402f94be0a3c298402d89de2f8c5e78a33031e056457381650ba6172c4c583110c8a051407c402b800203945938b2b158600ac594808f0672125c23580df166900ae0008b2b14d20e2c56183d113422cd4596824f01720eac376402984760812009c0170909003e10785d301c604ba004c0010561001624b833f04c5000e0548a4a8003000427d80030936002412f83e5006202bc07f80130192001400782b71a25004e06c89a519a208da007c4fb093600c41f2825f006e032400281ef19a616ec20940098002003c0198009040604f400989a50196008c09a802c80271114004c0130002003c101811d005204f427d89a5023605540b8800900de096c0f98207026200aa014c0010066003a009c00116aa003e0e1803f005e03d401f8029013e010401d803f002600f40ce811102a601440b8875906c2003c107837d041a2f2a01fc03f0002115c001403f81ea00fc01d80410086004c07940438376010a020c0010a0e000a01ec01306bd00ee4d0800080070004001849d04be00c401d80d909660a8407f8237134900ee00084fb00061274018825f019200ec01b803d0b5e16441b6403d8002000c00283e0806f00dc1f0403b855212ca01bc49d04be13ec01880c909ae12ca018c1811a31001612f849d09f6130413784b30192036c16681d28007000c069803108de00140018203027a111421b80230a322b7a018c003000a00045aa8203027a11140198031144e2e8403a8b9280630e44018835305061562018cb9d15be03a435040058386000e00180050057269409a80b0800b00040018b55040604f401984fb023a26940aa811b02a205c400481890076096c06c82070261000e00284cd000600a60a9805102e20a1c1be800f82ae030c0144003800a054c000813d03fe2684015803102ae000c08e800f018604ac12d802304d201fc170837300d6136c02e8bee8057133401b800300022684291802a806f001400089a108da04f40ff815302ae13ec08e800f018604ac0df803704b6086c2d482ac801f0a5c22e800e800b133401e80011342000c002804708de17042e98381072e0102023c1bb008d00161ca807304e20e0434a867f07a20294002846f0a550016180804b000a28ba023c1330087) (q (ReplayFast.packedGroup 3 0xc5c2848f00160014070801712fe0fc41f9842d03d2016465840178002004e18b801a801f001c004800d000228740058003009e12640078095085a00140a1897e801b001c006800900490036004800d004e00460048386801b0024001827f0932007400784f503e200540b78197031e174c31a87cf0a9d002e0048afd000e2b64000846115910026009800909ea0074003800d0026002427a801d000e000c2608203134a046c1f980110016176422d842d00f6006400b83e7091e035c13b821b054a04f40758487050a0e7c0e7853110621bbc41984b716f5005e00484f50006001c008800b0bb2080c1f980131442) (ReplayFast.packedGroup 2 0xc06380090002000c0038005004629ea004c003038d0016001800715020004537400380060024002800b00020044013826b0029002e0048007004a000c002849f0016002400383b5170a25fc00d831916d500160058009000e000c0068001091e2e140028079002625fa002c00700120034000800f170e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20259 : (runProg 6 (evenMask 217) (s20259,get4 s20259 0) p20259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h73 h74 h89 h98 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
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
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s20259 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5293,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u89 Z1340 89),(R (R Z7198 u74 74) u77 77),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2389 112),(R Z7781 u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3412⟩,⟨⟨Z392,(R Z6184 u74 74),Z392,Z392⟩,⟨(R u96 Z1560 96),(R (R Z7325 u75 75) u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u116 Z2663 116),Z3671⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6721 u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7472 u77 77) u105 105),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2958,Z3884⟩,⟨⟨Z1126,Z6970,Z1126,Z1126⟩,⟨(R (R (R Z2187 u74 74) u98 98) u105 105),(R Z7607 u118 118),(R (R (R Z2187 u74 74) u98 98) u105 105),(R (R (R Z2187 u74 74) u98 98) u105 105)⟩,Z3166,Z5072⟩⟩,⟨⟨⟨Z159,Z5712,Z159,Z159⟩,⟨(R Z1411 u75 75),(R Z7226 u74 74),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2432 112),(R Z7827 u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3451⟩,⟨⟨Z522,(R Z6302 u77 77),Z522,Z522⟩,⟨(R u96 Z1603 96),(R Z7362 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u50 Z2745 50),Z3733⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6789 u77 77),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1971 u98 98) u118 118),Z7504,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R Z2997 u114 114),Z4808⟩,⟨⟨Z1165,Z7033,Z1165,Z1165⟩,⟨(R Z2240 u75 75),Z7652,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3234,Z5139⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5978,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 Z1452 96),(R (R Z7265 u74 74) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2474 112),Z3521⟩,⟨⟨Z622,Z6462,Z622,Z622⟩,⟨(R u96 Z1646 96),(R Z7397 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2812 u51 51),Z3827⟩,⟨⟨(R Z1015 u52 52),(R Z6846 u98 98),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2021,Z7537,Z2021,Z2021⟩,Z3047,Z4926⟩,⟨⟨Z1198,Z7094,Z1198,Z1198⟩,⟨(R u112 Z2287 112),(R Z7733 u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5185⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6082 u118 118),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1516 u77 77),(R (R (R Z7302 u75 75) u77 77) u118 118),(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u50 (R u49 Z2529 49) 50),Z3617⟩,⟨⟨Z735,Z6594,Z735,Z735⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7429 u77 77) u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2837,Z3866⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6905 u74 74),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7565,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3121,Z5037⟩,⟨⟨(R u96 Z1244 96),(R Z7164 u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2347 u77 77) u105 105),(R (R Z7752 u98 98) u105 105),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3337,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5305,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1368,(R Z7203 u74 74),Z1368,Z1368⟩,⟨(R u48 Z2404 48),(R Z7790 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3427⟩,⟨⟨Z470,(R (R Z6196 u74 74) u98 98),Z470,Z470⟩,⟨(R u32 Z1575 32),(R Z7335 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u116 Z2673 116),Z3680⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6738 u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7484 u77 77),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2965,Z4751⟩,⟨⟨Z1138,(R Z6993 u98 98),Z1138,Z1138⟩,⟨Z2203,(R Z7616 u105 105),Z2203,Z2203⟩,Z3181,Z5097⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5743,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1420 32),(R (R Z7231 u74 74) u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2436 112),(R Z7844 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3460⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6324 u77 77) u105 105),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1607 96),(R (R Z7370 u75 75) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2749,Z3760⟩,⟨⟨Z967,(R Z6808 u98 98),Z967,Z967⟩,⟨Z1978,(R Z7523 u98 98),Z1978,Z1978⟩,(R (R Z3025 u51 51) u57 57),Z4904⟩,⟨⟨Z1180,(R Z7041 u74 74),Z1180,Z1180⟩,⟨(R u48 Z2249 48),Z7663,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3250,Z5143⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z6026,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1466,(R (R (R Z7273 u74 74) u105 105) u118 118),Z1466,Z1466⟩,(R u112 Z2478 112),Z3528⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6538 u98 98),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1650 96),(R (R Z7404 u77 77) u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2817,Z3832⟩,⟨⟨(R u116 Z1022 116),(R (R Z6864 u105 105) u118 118),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u48 Z2032 48),Z7542,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3055,Z4932⟩,⟨⟨(R u32 Z1209 32),(R Z7128 u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2308,(R Z7738 u98 98),Z2308,Z2308⟩,Z3320,Z5195⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6110 u77 77),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),(R (R Z7310 u75 75) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R u50 Z2548 50) u52 52),Z3641⟩,⟨⟨Z739,(R (R Z6634 u105 105) u118 118),Z739,Z739⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R (R Z7448 u77 77) u98 98) u118 118),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R Z2865 u52 52),Z3870⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R Z6910 u74 74) u105 105),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2140,(R Z7589 u98 98),Z2140,Z2140⟩,(R (R Z3131 u53 53) u57 57),Z5060⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),(R (R (R Z7178 u74 74) u75 75) u98 98),(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R u48 Z2351 48),(R (R Z7761 u98 98) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3352,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5459,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1383 u25 25),(R (R Z7210 u74 74) u118 118),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2408 48),(R Z7800 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3434⟩,⟨⟨Z476,(R Z6246 u75 75),Z476,Z476⟩,⟨(R u32 Z1579 32),(R (R Z7353 u75 75) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u116 (R Z2677 u114 114) 116),Z3703⟩,⟨⟨(R u50 Z902 50),(R (R Z6754 u74 74) u98 98),(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1924,(R Z7494 u105 105),Z1924,Z1924⟩,Z2979,Z4763⟩,⟨⟨(R Z1145 u118 118),(R Z6998 u98 98),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2210,(R Z7643 u98 98),Z2210,Z2210⟩,(R Z3206 u118 118),Z5107⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5853,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1431 32),(R (R Z7249 u74 74) u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2458 48),Z3501⟩,⟨⟨Z588,(R Z6382 u118 118),Z588,Z588⟩,⟨(R u32 Z1629 32),(R Z7376 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2754,Z3764⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6822 u105 105),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1990,(R Z7528 u98 98),Z1990,Z1990⟩,Z3032,Z4913⟩,⟨⟨Z1189,(R Z7068 u77 77),Z1189,Z1189⟩,⟨(R u48 Z2260 48),(R Z7669 u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3264,Z5147⟩⟩,⟨⟨⟨Z300,(R Z6042 u77 77),Z300,Z300⟩,⟨(R Z1488 u25 25),(R (R Z7283 u74 74) u118 118),(R Z1488 u25 25),(R Z1488 u25 25)⟩,(R u112 Z2485 112),Z3564⟩,⟨⟨Z676,(R Z6554 u98 98),Z676,Z676⟩,⟨(R u50 Z1724 50),(R Z7409 u77 77),(R u50 Z1724 50),(R u50 Z1724 50)⟩,Z2823,Z3856⟩,⟨⟨(R u116 Z1028 116),(R Z6875 u118 118),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u48 Z2050 48),(R Z7548 u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3078 u52 52),Z4936⟩,⟨⟨(R u32 Z1221 32),(R Z7133 u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2313,(R (R Z7743 u98 98) u118 118),Z2313,Z2313⟩,Z3324,Z5203⟩⟩,⟨⟨⟨Z360,(R Z6150 u118 118),Z360,Z360⟩,⟨(R u32 Z1534 32),(R (R Z7315 u75 75) u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u116 (R u113 Z2605 113) 116),Z3647⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R Z6686 u118 118),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1822,(R Z7453 u77 77),Z1822,Z1822⟩,(R u113 Z2921 113),Z3875⟩,⟨⟨Z1095,(R Z6915 u74 74),Z1095,Z1095⟩,⟨Z2146,(R Z7594 u98 98),Z2146,Z2146⟩,Z3153,Z5064⟩,⟨⟨(R u89 (R u73 Z1299 73) 89),(R (R Z7184 u74 74) u75 75),(R u89 (R u73 Z1299 73) 89),(R u89 (R u73 Z1299 73) 89)⟩,⟨(R u48 Z2362 48),(R Z7765 u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3382,Z5263⟩⟩⟩,⟨⟨⟨⟨Z152,Z5541,Z152,Z152⟩,⟨(R u89 Z1397 89),(R Z7215 u74 74),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2428 112),(R Z7811 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3443⟩,⟨⟨(R Z483 u9 9),(R (R Z6274 u75 75) u118 118),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1599 96),(R (R Z7358 u75 75) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2720 113),Z3710⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z6769 u75 75) u98 98),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1943,Z7499,Z1943,Z1943⟩,Z2991,Z4778⟩,⟨⟨Z1159,Z7015,Z1159,Z1159⟩,⟨Z2232,(R Z7648 u98 98),Z2232,Z2232⟩,Z3211,Z5127⟩⟩,⟨⟨⟨Z262,Z5951,Z262,Z262⟩,⟨(R u96 Z1445 96),(R (R Z7254 u74 74) u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2467 48),Z3510⟩,⟨⟨(R (R Z613 u74 74) u75 75),(R Z6422 u105 105),(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1642 32),(R (R Z7388 u75 75) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2796,Z3823⟩,⟨⟨Z995,(R (R Z6841 u98 98) u105 105),Z995,Z995⟩,⟨Z1998,(R Z7532 u105 105),Z1998,Z1998⟩,Z3043,Z4922⟩,⟨⟨Z1194,(R Z7085 u98 98),Z1194,Z1194⟩,⟨(R u112 Z2274 112),(R Z7679 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5173⟩⟩,⟨⟨⟨Z320,Z6066,Z320,Z320⟩,⟨(R u89 Z1503 89),(R Z7287 u74 74),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u113 Z2515 113),Z3613⟩,⟨⟨Z680,(R Z6560 u98 98),Z680,Z680⟩,⟨(R u50 Z1732 50),(R (R Z7416 u77 77) u105 105),(R u50 Z1732 50),(R u50 Z1732 50)⟩,Z2833,Z3861⟩,⟨⟨Z1036,(R Z6896 u118 118),Z1036,Z1036⟩,⟨(R u112 Z2071 112),(R Z7558 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3105,Z5004⟩,⟨⟨(R u96 Z1236 96),(R Z7145 u105 105),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7747 u98 98),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3328,Z5224⟩⟩,⟨⟨⟨Z378,(R (R Z6174 u74 74) u77 77),Z378,Z378⟩,⟨(R u96 Z1556 96),(R Z7319 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2615 113),Z3665⟩,⟨⟨Z777,Z6710,Z777,Z777⟩,⟨(R u116 Z1863 116),(R (R Z7461 u77 77) u105 105),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u113 (R u89 Z2934 89) 113),Z3879⟩,⟨⟨Z1114,(R (R Z6939 u77 77) u105 105),Z1114,Z1114⟩,⟨Z2161,(R Z7600 u118 118),Z2161,Z2161⟩,Z3157,Z5068⟩,⟨⟨Z1333,(R (R Z7190 u74 74) u77 77),Z1333,Z1333⟩,⟨(R u112 Z2378 112),(R Z7769 u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3394,Z5267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5298,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u89 Z1342 89),(R (R Z7199 u74 74) u77 77),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2390 112),(R Z7787 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3417⟩,⟨⟨Z403,(R Z6186 u74 74),Z403,Z403⟩,⟨Z1572,(R (R Z7327 u75 75) u118 118),Z1572,Z1572⟩,(R u116 Z2664 116),Z3672⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6724 u105 105),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7479 u77 77) u118 118),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2959,Z3885⟩,⟨⟨Z1127,(R Z6972 u98 98),Z1127,Z1127⟩,⟨(R (R Z2188 u74 74) u98 98),Z7611,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3167,Z5077⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5727,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1413,(R (R Z7228 u74 74) u98 98),Z1413,Z1413⟩,⟨(R u112 Z2433 112),(R Z7830 u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3452⟩,⟨⟨Z531,(R (R Z6310 u77 77) u98 98),Z531,Z531⟩,⟨(R u96 Z1604 96),(R (R Z7363 u75 75) u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u50 Z2746 50),Z3756⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6796 u98 98),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1974 u118 118),(R Z7507 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2999,Z4817⟩,⟨⟨Z1167,Z7035,Z1167,Z1167⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z7653 u105 105),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,Z3235,Z5140⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z5990 u98 98),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1456 96),(R (R Z7267 u74 74) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2475 112),Z3522⟩,⟨⟨Z628,(R Z6474 u118 118),Z628,Z628⟩,⟨(R u96 Z1647 96),(R (R Z7401 u77 77) u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2813 u51 51) u53 53),Z3829⟩,⟨⟨Z1016,(R Z6847 u98 98),Z1016,Z1016⟩,⟨Z2022,Z7538,Z2022,Z2022⟩,Z3049,Z4927⟩,⟨⟨Z1199,(R Z7097 u98 98),Z1199,Z1199⟩,⟨Z2295,(R (R Z7734 u98 98) u105 105),Z2295,Z2295⟩,Z3317,Z5186⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6086,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1520 32),(R (R Z7303 u75 75) u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u50 (R u49 Z2530 49) 50),Z3618⟩,⟨⟨Z736,Z6598,Z736,Z736⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7444 u77 77) u98 98),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2838,Z3867⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z6907 u74 74) u98 98),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7566,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3126 u53 53) u57 57),Z5057⟩,⟨⟨(R u96 Z1245 96),Z7170,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2348,(R (R Z7753 u98 98) u105 105),Z2348,Z2348⟩,Z3339,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5306,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1370,(R (R Z7205 u74 74) u98 98),Z1370,Z1370⟩,⟨(R u48 Z2405 48),Z7795,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3428⟩,⟨⟨Z471,(R Z6198 u74 74),Z471,Z471⟩,⟨(R u32 Z1576 32),(R (R Z7336 u75 75) u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u116 Z2674 116),Z3697⟩,⟨⟨Z883,(R (R Z6749 u74 74) u77 77),Z883,Z883⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7491 u98 98),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u50 Z2966 50),Z4754⟩,⟨⟨Z1142,(R (R Z6994 u98 98) u105 105),Z1142,Z1142⟩,⟨Z2204,(R Z7617 u105 105),Z2204,Z2204⟩,Z3182,Z5103⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5744,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1425 32),(R (R Z7233 u74 74) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2437 112),(R Z7846 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3465⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6330 u77 77) u118 118),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1608 96),(R (R Z7372 u75 75) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2750,Z3761⟩,⟨⟨Z980,(R Z6811 u105 105),Z980,Z980⟩,⟨Z1987,(R (R Z7524 u98 98) u105 105),Z1987,Z1987⟩,Z3026,Z4907⟩,⟨⟨Z1186,(R (R Z7043 u74 74) u98 98),Z1186,Z1186⟩,⟨(R u48 Z2254 48),Z7665,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3260,Z5144⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z6030,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1476,(R (R Z7274 u74 74) u105 105),Z1476,Z1476⟩,(R u112 Z2480 112),Z3530⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z6542 u98 98) u105 105),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1653 96),(R (R Z7406 u77 77) u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2818,Z3852⟩,⟨⟨(R u116 Z1024 116),(R Z6865 u105 105),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2035 48),Z7544,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3056,Z4933⟩,⟨⟨(R u32 Z1212 32),(R Z7129 u98 98),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2310,(R Z7739 u98 98),Z2310,Z2310⟩,Z3321,Z5196⟩⟩,⟨⟨⟨Z353,(R Z6130 u98 98),Z353,Z353⟩,⟨(R u32 Z1531 32),(R Z7311 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u116 (R u113 Z2602 113) 116),Z3642⟩,⟨⟨Z740,(R Z6646 u105 105),Z740,Z740⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z7449 u77 77) u98 98),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R Z2866 u52 52),Z3871⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R Z6912 u74 74) u118 118),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z2143,(R (R Z7590 u98 98) u105 105),Z2143,Z2143⟩,Z3133,Z5061⟩,⟨⟨(R u89 (R u73 Z1290 73) 89),(R (R Z7179 u74 74) u75 75),(R u89 (R u73 Z1290 73) 89),(R u89 (R u73 Z1290 73) 89)⟩,⟨(R u48 Z2352 48),(R (R Z7762 u98 98) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3357,Z5260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5501,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1385,(R Z7211 u74 74),Z1385,Z1385⟩,⟨(R u48 Z2409 48),(R Z7802 u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3436⟩,⟨⟨Z477,(R (R Z6254 u75 75) u98 98),Z477,Z477⟩,⟨(R u32 Z1580 32),(R (R Z7354 u75 75) u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u116 (R Z2678 u114 114) 116),Z3704⟩,⟨⟨Z920,(R (R Z6757 u74 74) u105 105),Z920,Z920⟩,⟨Z1930,(R Z7496 u118 118),Z1930,Z1930⟩,Z2984,Z4769⟩,⟨⟨(R Z1146 u118 118),(R Z6999 u98 98),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2212,(R Z7644 u98 98),Z2212,Z2212⟩,Z3207,Z5110⟩⟩,⟨⟨⟨Z247,Z5856,Z247,Z247⟩,⟨(R u32 Z1432 32),(R (R (R Z7250 u74 74) u98 98) u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2461 48),Z3503⟩,⟨⟨Z590,(R Z6384 u118 118),Z590,Z590⟩,⟨(R u32 Z1632 32),(R (R Z7379 u75 75) u105 105),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R Z2758 u53 53),Z3778⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z6824 u118 118),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1993,(R Z7529 u98 98),Z1993,Z1993⟩,Z3035,Z4915⟩,⟨⟨Z1190,(R (R Z7072 u77 77) u98 98),Z1190,Z1190⟩,⟨(R u48 Z2261 48),(R Z7671 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3274 32) 48),Z5152⟩⟩,⟨⟨⟨Z308,Z6050,Z308,Z308⟩,⟨(R u89 Z1497 89),(R (R Z7284 u74 74) u118 118),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2487 112),Z3566⟩,⟨⟨Z677,(R Z6556 u98 98),Z677,Z677⟩,⟨(R u50 Z1726 50),(R Z7410 u77 77),(R u50 Z1726 50),(R u50 Z1726 50)⟩,Z2828,Z3858⟩,⟨⟨Z1029,(R Z6877 u118 118),Z1029,Z1029⟩,⟨(R u112 Z2061 112),(R Z7550 u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u116 Z3080 116),Z4968⟩,⟨⟨(R u96 Z1229 96),(R Z7134 u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2314,(R Z7744 u98 98),Z2314,Z2314⟩,Z3325,Z5211⟩⟩,⟨⟨⟨Z372,Z6158,Z372,Z372⟩,⟨(R u32 Z1535 32),(R Z7316 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2612 113),Z3649⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z6698,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u116 Z1850 116),(R (R Z7454 u77 77) u105 105),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u113 Z2924 113),Z3876⟩,⟨⟨Z1101,(R (R Z6922 u75 75) u98 98),Z1101,Z1101⟩,⟨Z2156,(R Z7595 u98 98),Z2156,Z2156⟩,Z3154,Z5065⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),(R (R Z7186 u74 74) u75 75),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2364 48),(R Z7766 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3384,Z5264⟩⟩⟩,⟨⟨⟨⟨Z153,Z5603,Z153,Z153⟩,⟨(R u89 Z1399 89),(R (R Z7217 u74 74) u98 98),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2429 112),(R (R Z7823 u105 105) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3445⟩,⟨⟨(R Z484 u9 9),(R Z6282 u75 75),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1600 96),(R (R Z7359 u75 75) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2724 113),Z3716⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6774 u75 75) u118 118),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1946,Z7500,Z1946,Z1946⟩,(R Z2993 u114 114),Z4779⟩,⟨⟨Z1160,(R Z7021 u105 105),Z1160,Z1160⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z7649 u98 98),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3222,Z5129⟩⟩,⟨⟨⟨Z263,Z5954,Z263,Z263⟩,⟨(R u96 Z1446 96),(R (R Z7255 u74 74) u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2471 48),Z3512⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R Z6430 u118 118),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1643 96),(R (R Z7389 u75 75) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2807,Z3824⟩,⟨⟨Z997,(R (R Z6843 u98 98) u118 118),Z997,Z997⟩,⟨Z2015,(R Z7534 u118 118),Z2015,Z2015⟩,Z3044,Z4923⟩,⟨⟨Z1195,(R Z7088 u105 105),Z1195,Z1195⟩,⟨(R u112 Z2280 112),(R Z7680 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5178⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z6070,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1505 89),(R Z7291 u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3614⟩,⟨⟨Z697,(R Z6566 u98 98),Z697,Z697⟩,⟨(R Z1734 u33 33),(R (R Z7418 u77 77) u118 118),(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2834,Z3862⟩,⟨⟨Z1042,(R (R Z6901 u74 74) u75 75),Z1042,Z1042⟩,⟨(R u112 Z2073 112),(R Z7559 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3108,Z5007⟩,⟨⟨(R u96 Z1238 96),(R (R Z7153 u105 105) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R (R Z7749 u98 98) u105 105) u118 118),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3331,Z5225⟩⟩,⟨⟨⟨Z379,(R Z6178 u74 74),Z379,Z379⟩,⟨(R u96 Z1557 96),(R (R Z7322 u75 75) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2616 113),Z3666⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6714 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1871,(R (R Z7463 u77 77) u118 118),Z1871,Z1871⟩,(R u113 (R u89 Z2937 89) 113),Z3880⟩,⟨⟨Z1116,(R Z6949 u98 98),Z1116,Z1116⟩,⟨Z2162,Z7601,Z2162,Z2162⟩,Z3158,Z5069⟩,⟨⟨(R u89 Z1335 89),(R (R (R Z7192 u74 74) u77 77) u98 98),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2386 112),(R Z7771 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3395,Z5272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z5303,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1359 u74 74),(R (R Z7201 u74 74) u77 77),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2402 48),(R Z7788 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3420⟩,⟨⟨Z404,(R Z6188 u74 74),Z404,Z404⟩,⟨(R u32 Z1573 32),(R Z7330 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u116 Z2671 116),Z3675⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6729,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1899,(R (R Z7480 u77 77) u118 118),Z1899,Z1899⟩,Z2962,Z3886⟩,⟨⟨Z1129,Z6980,Z1129,Z1129⟩,⟨Z2189,(R (R Z7613 u105 105) u118 118),Z2189,Z2189⟩,Z3175,Z5083⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5733,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1414 32),(R Z7229 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2434 112),(R Z7832 u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3454⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6318 u77 77),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1605 96),(R (R Z7365 u75 75) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u50 Z2747 50),Z3758⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6801 u118 118),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1976 u98 98) u118 118),Z7509,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,Z3018,Z4854⟩,⟨⟨Z1177,Z7036,Z1177,Z1177⟩,⟨(R u48 Z2243 48),(R Z7655 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3236,Z5141⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5994,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1457 96),(R Z7268 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2476 112),Z3524⟩,⟨⟨Z634,(R Z6533 u98 98),Z634,Z634⟩,⟨(R u96 Z1648 96),(R Z7402 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2815,Z3830⟩,⟨⟨Z1017,(R Z6856 u105 105),Z1017,Z1017⟩,⟨Z2024,(R Z7539 u105 105),Z2024,Z2024⟩,Z3051,Z4928⟩,⟨⟨Z1200,(R Z7102 u118 118),Z1200,Z1200⟩,⟨Z2300,(R (R Z7736 u98 98) u118 118),Z2300,Z2300⟩,Z3318,Z5193⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6098,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1521 32),(R (R Z7306 u75 75) u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u50 (R u49 Z2531 49) 50),Z3619⟩,⟨⟨Z737,(R Z6602 u105 105),Z737,Z737⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7445 u77 77) u98 98),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2839,Z3868⟩,⟨⟨Z1070,(R Z6908 u74 74),Z1070,Z1070⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7568 u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z3127 u53 53) u57 57),Z5058⟩,⟨⟨(R u96 Z1247 96),(R (R Z7174 u74 74) u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2349 48),(R (R Z7759 u98 98) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3341,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5368,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1377,(R Z7207 u74 74),Z1377,Z1377⟩,⟨(R u48 Z2406 48),(R (R Z7798 u105 105) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3430⟩,⟨⟨Z472,(R Z6202 u74 74),Z472,Z472⟩,⟨(R u32 Z1577 32),(R (R Z7338 u75 75) u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u116 (R Z2675 u114 114) 116),Z3699⟩,⟨⟨(R u50 Z896 50),(R Z6750 u74 74),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7492,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2976,Z4757⟩,⟨⟨(R Z1143 u118 118),(R (R Z6996 u98 98) u118 118),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2205,(R Z7624 u118 118),Z2205,Z2205⟩,Z3184,Z5104⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5745,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1426 32),(R Z7235 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2456 48),(R Z7847 u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3498⟩,⟨⟨Z567,(R Z6362 u98 98),Z567,Z567⟩,⟨Z1624,(R Z7373 u75 75),Z1624,Z1624⟩,(R u50 Z2752 50),Z3762⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6813 u118 118),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1988,(R (R Z7526 u98 98) u118 118),Z1988,Z1988⟩,Z3028,Z4910⟩,⟨⟨Z1187,(R Z7049 u74 74),Z1187,Z1187⟩,⟨(R u48 Z2255 48),Z7666,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3261,Z5145⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6034 u74 74),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1482,(R (R Z7276 u74 74) u105 105),Z1482,Z1482⟩,(R u112 Z2481 112),Z3531⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6550 u98 98) u118 118),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1655 96),(R Z7407 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2821,Z3854⟩,⟨⟨(R u116 Z1025 116),(R Z6868 u105 105),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2039 48),Z7545,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3075,Z4934⟩,⟨⟨(R u32 Z1215 32),(R (R Z7130 u98 98) u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2311,(R Z7740 u98 98),Z2311,Z2311⟩,Z3322,Z5197⟩⟩,⟨⟨⟨Z354,Z6138,Z354,Z354⟩,⟨(R u32 Z1532 32),(R Z7312 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u116 (R u113 Z2603 113) 116),Z3644⟩,⟨⟨Z748,(R Z6678 u118 118),Z748,Z748⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z7450 u77 77) u98 98),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u116 Z2873 116),Z3872⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6913 u74 74),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z2144,(R (R Z7592 u98 98) u118 118),Z2144,Z2144⟩,Z3144,Z5062⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R (R Z7180 u74 74) u75 75),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R u48 Z2359 48),(R Z7763 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3372,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5537,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u89 Z1388 89),(R Z7212 u74 74),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2410 48),(R Z7809 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3437⟩,⟨⟨(R Z480 u9 9),(R Z6258 u75 75),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1581 32),(R (R (R Z7355 u75 75) u98 98) u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u113 Z2718 113),Z3706⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z6759 u74 74) u118 118),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1931,Z7497,Z1931,Z1931⟩,Z2985,Z4773⟩,⟨⟨(R Z1147 u118 118),(R Z7000 u98 98),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2214,(R (R Z7645 u98 98) u105 105),Z2214,Z2214⟩,(R Z3208 u118 118),Z5116⟩⟩,⟨⟨⟨Z258,Z5883,Z258,Z258⟩,⟨(R u96 Z1440 96),(R (R (R Z7252 u74 74) u98 98) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2463 48),Z3505⟩,⟨⟨Z591,(R Z6410 u98 98),Z591,Z591⟩,⟨(R u32 Z1635 32),(R (R Z7381 u75 75) u105 105),(R u32 Z1635 32),(R u32 Z1635 32)⟩,Z2787,Z3810⟩,⟨⟨Z989,(R Z6839 u98 98),Z989,Z989⟩,⟨Z1996,(R Z7530 u98 98),Z1996,Z1996⟩,Z3037,Z4916⟩,⟨⟨Z1191,(R (R Z7077 u77 77) u118 118),Z1191,Z1191⟩,⟨(R u112 Z2269 112),(R Z7672 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5159⟩⟩,⟨⟨⟨Z309,Z6054,Z309,Z309⟩,⟨(R u89 Z1499 89),(R (R Z7285 u74 74) u118 118),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u113 Z2511 113),Z3572⟩,⟨⟨Z678,(R Z6557 u98 98),Z678,Z678⟩,⟨(R u50 Z1728 50),(R (R Z7413 u77 77) u98 98),(R u50 Z1728 50),(R u50 Z1728 50)⟩,Z2830,Z3859⟩,⟨⟨(R u116 Z1030 116),Z6882,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u112 Z2064 112),(R Z7551 u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u116 Z3092 116),Z4974⟩,⟨⟨(R u96 Z1232 96),(R Z7135 u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2315,(R Z7745 u98 98),Z2315,Z2315⟩,Z3326,Z5213⟩⟩,⟨⟨⟨Z375,Z6162,Z375,Z375⟩,⟨(R u96 Z1546 96),(R Z7317 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2613 113),Z3651⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z6705,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u116 Z1852 116),(R (R Z7456 u77 77) u118 118),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u113 (R u89 Z2928 89) 113),Z3877⟩,⟨⟨Z1102,(R Z6932 u77 77),Z1102,Z1102⟩,⟨Z2158,(R Z7596 u98 98),Z2158,Z2158⟩,Z3155,Z5066⟩,⟨⟨Z1307,(R (R Z7188 u74 74) u77 77),Z1307,Z1307⟩,⟨(R u112 Z2376 112),(R Z7767 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3385,Z5265⟩⟩⟩,⟨⟨⟨⟨Z154,Z5658,Z154,Z154⟩,⟨(R u89 Z1401 89),(R (R Z7220 u74 74) u105 105),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2430 112),(R (R Z7824 u105 105) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3446⟩,⟨⟨Z518,(R Z6286 u75 75),Z518,Z518⟩,⟨(R u96 Z1601 96),(R (R Z7360 u75 75) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2725 113),Z3719⟩,⟨⟨Z936,(R (R Z6783 u77 77) u98 98),Z936,Z936⟩,⟨Z1950,(R Z7502 u98 98),Z1950,Z1950⟩,(R Z2994 u114 114),Z4799⟩,⟨⟨Z1161,(R Z7027 u118 118),Z1161,Z1161⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z7650 u98 98),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3228,Z5133⟩⟩,⟨⟨⟨Z267,(R Z5962 u74 74),Z267,Z267⟩,⟨(R u96 Z1450 96),(R (R Z7256 u74 74) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2472 112),Z3514⟩,⟨⟨(R Z616 u75 75),Z6446,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1644 96),(R (R Z7390 u75 75) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2809 u51 51) u53 53),Z3825⟩,⟨⟨(R Z1011 u52 52),(R Z6844 u98 98),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z2016,Z7535,Z2016,Z2016⟩,Z3045,Z4924⟩,⟨⟨Z1196,Z7091,Z1196,Z1196⟩,⟨(R u112 Z2285 112),(R Z7681 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5183⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z6074 u105 105),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1507,(R Z7292 u74 74),Z1507,Z1507⟩,(R u50 (R u49 Z2527 49) 50),Z3615⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R Z6574 u105 105),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1765,(R Z7422 u77 77),Z1765,Z1765⟩,Z2835,Z3863⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z6903 u74 74),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u112 Z2074 112),(R Z7560 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3109,Z5031⟩,⟨⟨(R u96 Z1241 96),(R Z7154 u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2345 u77 77),(R (R Z7750 u98 98) u105 105),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3333,Z5230⟩⟩,⟨⟨⟨Z380,(R Z6179 u74 74),Z380,Z380⟩,⟨(R u96 Z1558 96),(R Z7323 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2617 113),Z3668⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6715 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1873,(R (R (R Z7469 u77 77) u105 105) u118 118),Z1873,Z1873⟩,Z2946,Z3881⟩,⟨⟨Z1121,(R Z6961 u98 98),Z1121,Z1121⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),Z7603,(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,Z3163,Z5070⟩,⟨⟨(R u89 Z1337 89),(R (R (R Z7195 u74 74) u77 77) u105 105),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2387 112),Z7775,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3397,Z5277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5304,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1360,(R Z7202 u74 74),Z1360,Z1360⟩,⟨(R u48 Z2403 48),(R Z7789 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3424⟩,⟨⟨Z405,(R (R Z6194 u74 74) u98 98),Z405,Z405⟩,⟨(R u32 Z1574 32),(R (R Z7333 u75 75) u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u116 Z2672 116),Z3677⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6734,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1900,(R (R Z7482 u77 77) u118 118),Z1900,Z1900⟩,(R u50 Z2964 50),Z4745⟩,⟨⟨Z1133,(R Z6992 u98 98),Z1133,Z1133⟩,⟨Z2198,(R Z7614 u105 105),Z2198,Z2198⟩,Z3176,Z5093⟩⟩,⟨⟨⟨Z186,Z5738,Z186,Z186⟩,⟨(R u32 Z1419 32),(R Z7230 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2435 112),(R Z7843 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3455⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z6322 u77 77) u105 105),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),(R Z7368 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2748,Z3759⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6802,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1977,(R Z7522 u98 98),Z1977,Z1977⟩,(R (R Z3023 u51 51) u57 57),Z4868⟩,⟨⟨Z1178,(R Z7039 u74 74),Z1178,Z1178⟩,⟨(R u48 Z2247 48),(R Z7662 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3248,Z5142⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6002 u105 105),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1458 96),(R Z7269 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2477 112),Z3525⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6534 u98 98),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1649 96),(R Z7403 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2816,Z3831⟩,⟨⟨(R u116 Z1019 116),(R Z6858 u118 118),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2027,(R Z7541 u118 118),Z2027,Z2027⟩,Z3052,Z4930⟩,⟨⟨(R u32 Z1203 32),(R Z7108 u98 98),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2305,(R Z7737 u98 98),Z2305,Z2305⟩,Z3319,Z5194⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6102 u74 74),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1522 32),(R Z7308 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u50 (R u49 Z2532 49) 50),Z3620⟩,⟨⟨Z738,(R Z6610 u118 118),Z738,Z738⟩,⟨Z1796,(R (R (R Z7446 u77 77) u98 98) u105 105),Z1796,Z1796⟩,Z2840,Z3869⟩,⟨⟨Z1077,(R Z6909 u74 74),Z1077,Z1077⟩,⟨Z2136,(R Z7588 u98 98),Z2136,Z2136⟩,(R (R Z3130 u53 53) u57 57),Z5059⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R (R Z7176 u74 74) u75 75),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R u48 Z2350 48),(R (R Z7760 u98 98) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3351,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5422,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1380,(R (R Z7208 u74 74) u105 105),Z1380,Z1380⟩,⟨(R u48 Z2407 48),(R Z7799 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3433⟩,⟨⟨Z475,(R (R Z6214 u74 74) u118 118),Z475,Z475⟩,⟨(R u32 Z1578 32),(R Z7341 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u116 (R Z2676 u114 114) 116),Z3701⟩,⟨⟨(R u50 Z899 50),(R Z6752 u74 74),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R Z1923 u69 69) u97 97),Z7493,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2978,Z4760⟩,⟨⟨(R Z1144 u118 118),(R Z6997 u98 98),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2209,(R Z7626 u118 118),Z2209,Z2209⟩,Z3191,Z5106⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5746,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1430 32),(R (R Z7248 u74 74) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2457 48),Z3500⟩,⟨⟨Z573,(R Z6364 u98 98),Z573,Z573⟩,⟨(R u32 Z1628 32),(R Z7375 u75 75),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u50 Z2753 50),Z3763⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z6819 u98 98),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1989,(R Z7527 u98 98),Z1989,Z1989⟩,Z3031,Z4912⟩,⟨⟨Z1188,(R (R Z7058 u75 75) u98 98),Z1188,Z1188⟩,⟨(R u48 Z2259 48),(R (R Z7668 u105 105) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3262,Z5146⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6035 u74 74),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1486,(R (R Z7277 u74 74) u105 105),Z1486,Z1486⟩,(R u112 Z2483 112),Z3533⟩,⟨⟨Z671,(R (R Z6552 u98 98) u118 118),Z671,Z671⟩,⟨(R u96 Z1658 96),(R Z7408 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2822,Z3855⟩,⟨⟨Z1027,(R Z6874 u118 118),Z1027,Z1027⟩,⟨(R u48 Z2048 48),(R (R Z7547 u105 105) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3077 u52 52),Z4935⟩,⟨⟨(R u32 Z1218 32),(R (R Z7132 u98 98) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2312,(R (R Z7741 u98 98) u105 105),Z2312,Z2312⟩,Z3323,Z5198⟩⟩,⟨⟨⟨Z359,(R Z6142 u105 105),Z359,Z359⟩,⟨(R u32 Z1533 32),(R (R Z7313 u75 75) u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u116 (R u113 Z2604 113) 116),Z3645⟩,⟨⟨Z749,(R Z6680 u118 118),Z749,Z749⟩,⟨Z1818,(R (R Z7452 u77 77) u98 98),Z1818,Z1818⟩,(R Z2890 u118 118),Z3874⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6914 u74 74),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2145,(R Z7593 u98 98),Z2145,Z2145⟩,Z3146,Z5063⟩,⟨⟨(R u89 (R u73 Z1296 73) 89),(R (R (R Z7183 u74 74) u75 75) u118 118),(R u89 (R u73 Z1296 73) 89),(R u89 (R u73 Z1296 73) 89)⟩,⟨(R u48 Z2361 48),(R Z7764 u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3375,Z5262⟩⟩⟩,⟨⟨⟨⟨Z141,Z5540,Z141,Z141⟩,⟨Z1395,(R Z7213 u74 74),Z1395,Z1395⟩,⟨(R u48 Z2411 48),(R Z7810 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3439⟩,⟨⟨(R Z481 u9 9),(R (R Z6266 u75 75) u105 105),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1582 32),(R (R (R Z7357 u75 75) u98 98) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2719 113),Z3708⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6762 u74 74),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1934,Z7498,Z1934,Z1934⟩,Z2988,Z4775⟩,⟨⟨Z1148,(R Z7002 u105 105),Z1148,Z1148⟩,⟨Z2223,(R (R Z7647 u98 98) u118 118),Z2223,Z2223⟩,(R Z3210 u118 118),Z5122⟩⟩,⟨⟨⟨Z261,(R Z5887 u74 74),Z261,Z261⟩,⟨(R u96 Z1444 96),(R (R Z7253 u74 74) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2466 48),Z3506⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z6414,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1636 32),(R (R Z7382 u75 75) u105 105),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2795,Z3820⟩,⟨⟨Z992,(R Z6840 u98 98),Z992,Z992⟩,⟨Z1997,Z7531,Z1997,Z1997⟩,Z3042,Z4921⟩,⟨⟨Z1193,Z7082,Z1193,Z1193⟩,⟨(R u112 Z2273 112),(R Z7678 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5167⟩⟩,⟨⟨⟨Z310,(R Z6062 u98 98),Z310,Z310⟩,⟨Z1501,(R (R Z7286 u74 74) u118 118),Z1501,Z1501⟩,(R u113 Z2512 113),Z3589⟩,⟨⟨Z679,(R Z6559 u98 98),Z679,Z679⟩,⟨(R u50 Z1731 50),(R Z7415 u77 77),(R u50 Z1731 50),(R u50 Z1731 50)⟩,Z2831,Z3860⟩,⟨⟨(R u116 Z1031 116),(R Z6891 u98 98),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u112 Z2067 112),(R Z7557 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3101,Z4986⟩,⟨⟨(R u96 Z1235 96),(R Z7136 u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2316,(R Z7746 u98 98),Z2316,Z2316⟩,Z3327,Z5217⟩⟩,⟨⟨⟨Z377,Z6166,Z377,Z377⟩,⟨(R u96 Z1547 96),(R Z7318 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2614 113),Z3663⟩,⟨⟨(R Z774 u77 77),Z6707,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u116 Z1854 116),(R Z7460 u77 77),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u113 Z2930 113),Z3878⟩,⟨⟨Z1105,(R (R Z6936 u77 77) u98 98),Z1105,Z1105⟩,⟨Z2159,(R Z7598 u105 105),Z2159,Z2159⟩,Z3156,Z5067⟩,⟨⟨(R Z1328 u25 25),(R (R Z7189 u74 74) u77 77),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2377 112),(R Z7768 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3388,Z5266⟩⟩⟩,⟨⟨⟨⟨Z158,Z5687,Z158,Z158⟩,⟨Z1404,(R (R Z7222 u74 74) u118 118),Z1404,Z1404⟩,⟨(R u112 Z2431 112),(R (R Z7826 u105 105) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3447⟩,⟨⟨Z519,(R Z6290 u75 75),Z519,Z519⟩,⟨(R u96 Z1602 96),(R (R Z7361 u75 75) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2726 113),Z3724⟩,⟨⟨Z941,(R (R Z6788 u77 77) u118 118),Z941,Z941⟩,⟨Z1959,Z7503,Z1959,Z1959⟩,(R Z2996 u114 114),Z4805⟩,⟨⟨Z1164,(R Z7028 u118 118),Z1164,Z1164⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z7651 u98 98),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3233,Z5138⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z5966 u75 75),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1451 96),(R (R Z7260 u74 74) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2473 112),Z3519⟩,⟨⟨Z621,(R Z6454 u98 98),Z621,Z621⟩,⟨(R u96 Z1645 96),(R Z7395 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2810 u51 51) u53 53),Z3826⟩,⟨⟨(R Z1014 u52 52),(R Z6845 u98 98),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2019,Z7536,Z2019,Z2019⟩,Z3046,Z4925⟩,⟨⟨Z1197,Z7092,Z1197,Z1197⟩,⟨(R u112 Z2286 112),Z7683,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5184⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6076 u105 105),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1510 89),(R (R (R Z7297 u75 75) u77 77) u98 98),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u50 (R u49 Z2528 49) 50),Z3616⟩,⟨⟨Z724,(R Z6582 u118 118),Z724,Z724⟩,⟨Z1770,(R (R Z7424 u77 77) u98 98),Z1770,Z1770⟩,Z2836,Z3864⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6904 u74 74),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2084,Z7562,Z2084,Z2084⟩,Z3115,Z5036⟩,⟨⟨(R u96 Z1242 96),(R Z7163 u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z7751 u98 98) u105 105),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3335,Z5236⟩⟩,⟨⟨⟨Z385,(R Z6182 u74 74),Z385,Z385⟩,⟨(R u96 Z1559 96),(R Z7324 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u116 Z2660 116),Z3670⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6717,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7470 u77 77) u105 105),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u50 Z2957 50),Z3883⟩,⟨⟨Z1122,(R Z6964 u105 105),Z1122,Z1122⟩,⟨(R (R (R Z2186 u74 74) u98 98) u105 105),(R Z7605 u105 105),(R (R (R Z2186 u74 74) u98 98) u105 105),(R (R (R Z2186 u74 74) u98 98) u105 105)⟩,Z3164,Z5071⟩,⟨⟨(R u89 Z1338 89),(R (R (R Z7197 u74 74) u77 77) u118 118),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2388 112),(R Z7778 u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3399,Z5287⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20259 ok20259)
