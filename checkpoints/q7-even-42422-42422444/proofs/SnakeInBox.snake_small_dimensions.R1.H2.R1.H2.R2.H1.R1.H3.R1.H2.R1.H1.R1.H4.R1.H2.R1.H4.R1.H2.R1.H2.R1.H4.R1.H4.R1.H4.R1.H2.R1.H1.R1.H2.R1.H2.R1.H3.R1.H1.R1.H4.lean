import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s42077 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3408153) (lf 9002704744784033169430) (lf 2113542)) (node (lf 87421577519247) (lf 8043681215233716191248) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228309039) (lf 8043735291414593568844) (lf 4228309039) (lf 4228309039)) (node (lf 138003407790235) (lf 6051207670890045292552) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 1155085) (lf 3244363) (lf 7748398207562563272730) (lf 1155085)) (node (lf 97318121808009) (lf 7822230218754297856024) (lf 97318121808009) (lf 97318121808009)) (node (lf 47834057990151) (lf 738678859104550926) (lf 47834057990151) (lf 47834057990151)) (node (lf 2105565) (lf 945832893064839180) (lf 2105565) (lf 2105565))) (node (node (lf 82209907429036952849072140) (lf 3539327) (lf 7453367402570055188518) (lf 82209907429036952849072140)) (node (lf 7010555477762724118670) (lf 7379517370382741323804) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 765700457674129434) (lf 1695823) (lf 1695823)) (node (lf 1117027414004367540) (lf 7231799294908138962958) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 101715094462601) (lf 7379382255796850196496) (lf 9224471024023693590598) (lf 101715094462601)) (node (lf 3825639449) (lf 9298059819944828796958) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 1107978974740693025) (lf 1761367) (lf 1761367)) (node (lf 16980598973) (lf 882787994900283412) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1543577607) (lf 3408159) (lf 9076545764274534137878) (lf 1543577607)) (node (lf 1319071) (lf 9372080975723843518480) (lf 1319071) (lf 1319071)) (node (lf 516145) (lf 93469293944874) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 7231862342004387381256) (lf 6241755165) (lf 6241755165))) (node (node (lf 95118293082253) (lf 3539285) (lf 9002956948562189631514) (lf 95118293082253)) (node (lf 102815948431499) (lf 7896125281440327368728) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502125765) (lf 1125988427059118094) (lf 119310502125765) (lf 119310502125765)) (node (lf 1638568) (lf 7748326142271943819276) (lf 1638568) (lf 1638568))) (node (node (lf 1269907) (lf 878304192119652376) (lf 9224317884044176670758) (lf 1269907)) (node (lf 11879653521) (lf 8043708243428550230044) (lf 11879653521) (lf 11879653521)) (node (lf 13893197967) (lf 1157516374705487908) (lf 13893197967) (lf 13893197967)) (node (lf 140204310421719) (lf 6125057700878335901710) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 87421711769739) (lf 7526974222785304559632) (lf 87421711769739) (lf 87421711769739)) (node (lf 67624059232299) (lf 8043555127638289121320) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804116066455) (lf 909835981346619425) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056893) (lf 747687700647411732) (lf 1056893) (lf 1056893)))) (node (node (node (lf 22541666230281) (lf 3195179) (lf 7748524306153106620438) (lf 22541666230281)) (node (lf 98967590600869) (lf 6346391613663047041048) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105533) (lf 1157533965012746248) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 9002776794681489833992) (lf 6376054863) (lf 6376054863))) (node (node (lf 25840603766799) (lf 3441009) (lf 7748398213060121411620) (lf 25840603766799)) (node (lf 95119232770189) (lf 7379409283991684235292) (lf 95119232770189) (lf 95119232770189)) (node (lf 181425459003467) (lf 108862456250388) (lf 181425459003467) (lf 181425459003467)) (node (lf 202318730371120) (lf 7748398199865981878284) (lf 202318730371120) (lf 202318730371120))) (node (node (lf 47830433718279) (lf 963877533244899358) (lf 9002920928561263624234) (lf 47830433718279)) (node (lf 33538661720085) (lf 6862963501421172195358) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027399313) (lf 1125990077601628196) (lf 14027399313) (lf 14027399313)) (node (lf 16712114361) (lf 9224119712466432475150) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043618172539944263826) (lf 7895918111459421437968) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 16845889723) (lf 8043744281021662281772) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 1098993765584617505) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 1125991174495322132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261243017) (lf 3440961) (lf 7305649328194964455450) (lf 110512261243017)) (node (lf 12215238823) (lf 6420241640352802766872) (lf 12215238823) (lf 12215238823)) (node (lf 178125984563269) (lf 765688905285771276) (lf 178125984563269) (lf 178125984563269)) (node (lf 778329) (lf 9002956938666584981512) (lf 778329) (lf 778329))) (node (node (lf 96217938911371) (lf 3244411) (lf 9076707901557701165092) (lf 96217938911371)) (node (lf 97318524510375) (lf 7527046286976412385308) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 882794047717539862) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727329169461) (lf 9002956940865608237068) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 819742003801809042) (lf 981901280086278228) (lf 9076707919149887209540) (lf 819742003801809042)) (node (lf 16577405111) (lf 8043591150937750011934) (lf 16577405111) (lf 16577405111)) (node (lf 48933972369429) (lf 945847189870624806) (lf 48933972369429) (lf 48933972369429)) (node (lf 1144052860663513306) (lf 9002902898769591320590) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 990879889489084556) (lf 9371720687753653223440) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8389107757) (lf 8043681238323460374586) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 6124958618387998687240) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375377) (lf 1107994367903711252) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204363) (lf 3522841) (lf 7231862349700968775702) (lf 1204363)) (node (lf 105014031999119) (lf 7600977371862391160848) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325111) (lf 9371909876321398472788) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029609626) (lf 7453160220494521352200) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 42334217805837) (lf 3391821) (lf 7748515301152875118618) (lf 42334217805837)) (node (lf 11342749833) (lf 7600896311467144855576) (lf 11342749833) (lf 11342749833)) (node (lf 118211393167559) (lf 765700456868823054) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 6051207673089068548108) (lf 1777825) (lf 1777825))) (node (node (lf 97316511015053) (lf 878296495001272336) (lf 9224254833649393369126) (lf 97316511015053)) (node (lf 3288719377) (lf 7822257242551085383708) (lf 3288719377) (lf 3288719377)) (node (lf 100948774286038799349235726) (lf 891801247240732698) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523817079) (lf 9002686725987477143566) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878685320454294) (lf 7895891089861657165840) (lf 9224317903835385970762) (lf 972878685320454294)) (node (lf 12416639157) (lf 8043699237328807100446) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 891820483057057825) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243728991) (lf 1098960780235292692) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 7453250300183650320406) (lf 2617368583)) (node (lf 1351717) (lf 6420169582758764707864) (lf 1351717) (lf 1351717)) (node (lf 499745) (lf 137449759055994) (lf 499745) (lf 499745)) (node (lf 16980353243) (lf 6272640657369000624136) (lf 16980353243) (lf 16980353243))) (node (node (lf 112710479093893) (lf 3490139) (lf 9224480007033692536858) (lf 112710479093893)) (node (lf 102266125508746) (lf 7896161310237346398232) (lf 102266125508746) (lf 102266125508746)) (node (lf 14564270279) (lf 90170758299668) (lf 14564270279) (lf 14564270279)) (node (lf 2064588) (lf 7748371178268217606156) (lf 2064588) (lf 2064588))) (node (node (lf 46731190542357) (lf 878304192388087836) (lf 7305793452179133595690) (lf 46731190542357)) (node (lf 16308986037) (lf 981870488190664732) (lf 16308986037) (lf 16308986037)) (node (lf 14966972559) (lf 882795697723179044) (lf 14966972559) (lf 14966972559)) (node (lf 1144050661371822262) (lf 7453223274187839537166) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120407060603027) (lf 8043483056850111528976) (lf 120407060603027) (lf 120407060603027)) (node (lf 67624193450011) (lf 8043600163634562908200) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076770979996205891734) (lf 945864784204152902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105597) (lf 909817289648668692) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9740061028098951421958) (lf 3326251) (lf 7748542320551616135190) (lf 9740061028098951421958)) (node (lf 1368103) (lf 7379409281792660979736) (lf 1368103) (lf 1368103)) (node (lf 1450145) (lf 1107974028146950152) (lf 1450145) (lf 1450145)) (node (lf 8523603999) (lf 7748515291257270468616) (lf 8523603999) (lf 8523603999))) (node (node (lf 43432789794823) (lf 3539313) (lf 7305793448880598712356) (lf 43432789794823)) (node (lf 11879686309) (lf 7895918118056491204636) (lf 11879686309) (lf 11879686309)) (node (lf 120410282221707) (lf 115459526115348) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846332147) (lf 7305793435686459179020) (lf 16846332147) (lf 16846332147))) (node (node (lf 47832447049751) (lf 107213658914856) (lf 9076743933653255077930) (lf 47832447049751)) (node (lf 16443187381) (lf 7822194193255813709854) (lf 16443187381) (lf 16443187381)) (node (lf 185823237144659) (lf 1157518573862993958) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827377979451) (lf 7748398200965493506062) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1286173) (lf 6420223621556246741008) (lf 1286173) (lf 1286173)) (node (lf 16845856939) (lf 8043618184630142189620) (lf 16845856939) (lf 16845856939)) (node (lf 16711885001) (lf 1126015366369067090) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 945849385739436052) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812294652502148) (lf 3547567) (lf 9076536759274302636058) (lf 900812294652502148)) (node (lf 89462576903014139050622984) (lf 7600833261072361553944) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 117111747289221) (lf 891789696731193356) (lf 117111747289221) (lf 117111747289221)) (node (lf 761889) (lf 9224479997138087886856) (lf 761889) (lf 761889))) (node (node (lf 783713206245908618) (lf 3375485) (lf 9224317882944665042980) (lf 783713206245908618)) (node (lf 11879702695) (lf 8043555121041219354652) (lf 11879702695) (lf 11879702695)) (node (lf 14027432139) (lf 909809593067249686) (lf 14027432139) (lf 14027432139)) (node (lf 1675407238955171892) (lf 9224479999337111142412) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 963870386419851410) (lf 1117012567442522202) (lf 9224317900536851087428) (lf 963870386419851410)) (node (lf 12819292311) (lf 7379535385880762466334) (lf 12819292311) (lf 12819292311)) (node (lf 64327135158293) (lf 882798990016725025) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144052310303523002) (lf 9002920913168100835342) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1302559) (lf 7379508356586416799760) (lf 1302559) (lf 1302559)) (node (lf 12685107357) (lf 8043735281518988918842) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 7453124191697502322696) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490065) (lf 1107996566926999572) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 9463472261) (lf 3293467) (lf 9076536757075279380502) (lf 9463472261)) (node (lf 8191210140627843104918) (lf 9371864802941729341456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819292335) (lf 9372063002007264231514) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 6125012661583527231496) (lf 6241869909) (lf 6241869909))) (node (node (lf 1207006484530167821) (lf 3490127) (lf 7453376403172240179226) (lf 1207006484530167821)) (node (lf 1400875) (lf 9297996766251510611992) (lf 1400875) (lf 1400875)) (node (lf 117661570228418) (lf 891790796242821134) (lf 117661570228418) (lf 117661570228418)) (node (lf 1990851) (lf 7453160222693544607756) (lf 1990851) (lf 1990851))) (node (node (lf 114908697043081) (lf 981891930814890000) (lf 9076689888258703278118) (lf 114908697043081)) (node (lf 3288670225) (lf 9297996768450533867548) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 945844442769276954) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523800631) (lf 6125012664882062114830) (lf 8523800631) (lf 8523800631))) (node (node (lf 50029859676187) (lf 5829873768000938803216) (lf 9076897078030818508882) (lf 50029859676187)) (node (lf 12416622761) (lf 8043735266125826129950) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 909834881834975265) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114816759) (lf 765696601867108372) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 9224137731262988501014) (lf 4765048839)) (node (lf 160531650773029) (lf 7526974227183351070744) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564861) (lf 725162012505718792) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 7748380183268449107976) (lf 14832803997) (lf 14832803997))) (node (node (lf 7526974222789667537028) (lf 3440993) (lf 7453232293481722200100) (lf 7526974222789667537028)) (node (lf 33538124898341) (lf 9298140881439586730008) (lf 33538124898341) (lf 33538124898341)) (node (lf 13490495625) (lf 91268122460180) (lf 13490495625) (lf 13490495625)) (node (lf 16913105068) (lf 7231871351402665394188) (lf 16913105068) (lf 16913105068))) (node (node (lf 1243039678521868309) (lf 963877533110681628) (lf 9076680883258471776298) (lf 1243039678521868309)) (node (lf 16308953235) (lf 9372080982320913285148) (lf 16308953235) (lf 16308953235)) (node (lf 7583965257) (lf 1157533966891794468) (lf 7583965257) (lf 7583965257)) (node (lf 2039929) (lf 9224110705267177717774) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776339) (lf 6346391609265000529936) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107371) (lf 7527055302971760164908) (lf 12685107371) (lf 12685107371)) (node (lf 5973401673) (lf 1126008766681628705) (lf 5973401673) (lf 5973401673)) (node (lf 3227907) (lf 1125990074983677972) (lf 3227907) (lf 3227907)))) (node (node (node (lf 84122371432581) (lf 3506479) (lf 9002956946363166375958) (lf 84122371432581)) (node (lf 2751782919) (lf 7895918115857467949080) (lf 2751782919) (lf 2751782919)) (node (lf 1614019) (lf 88520081440780) (lf 1614019) (lf 1614019)) (node (lf 14967070879) (lf 7748524298456525225992) (lf 14967070879) (lf 14967070879))) (node (node (lf 9961593105863934074886) (lf 3342709) (lf 9076680879959936892964) (lf 9961593105863934074886)) (node (lf 12684992653) (lf 9297870667660967264284) (lf 12684992653) (lf 12684992653)) (node (lf 981896882577490058) (lf 725164212468531222) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16577880275) (lf 7453376395475658784780) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044238889312262) (lf 107214061568046) (lf 9224480015829785559082) (lf 10256777044238889312262)) (node (lf 134702591025317) (lf 6641611579735509680158) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605361361107) (lf 1157532867514368038) (lf 133605361361107) (lf 133605361361107)) (node (lf 1702429936633724986) (lf 7305793436785970806798) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 85837127663781805736280084) (lf 6715389541134645952528) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124085) (lf 7896161325630509187124) (lf 4094124085) (lf 4094124085)) (node (lf 51133398278219) (lf 7231754255613330292744) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195149) (lf 891820483057057812) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11476770955) (lf 3260741) (lf 7305658335394219212826) (lf 11476770955)) (node (lf 101716168335525) (lf 9150359763266782461976) (lf 101716168335525) (lf 101716168335525)) (node (lf 954873085387358340) (lf 1157540562351046668) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 106390194915959185433296928) (lf 7748272099076415275020) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 927837191354310794) (lf 3473789) (lf 7231889380094826070054) (lf 927837191354310794)) (node (lf 11745452199) (lf 7600842270470639566876) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849485) (lf 1098966829831716886) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104664576213) (lf 891790796242714638) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48929945346069) (lf 1144052856904466556) (lf 7748542346939895201862) (lf 48929945346069)) (node (lf 16577388695) (lf 8043618172535514284062) (lf 16577388695) (lf 16577388695)) (node (lf 134704738771141) (lf 891806195512819754) (lf 134704738771141) (lf 134704738771141)) (node (lf 14020102025499227619388) (lf 9076743918260092289038) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 34636696870927) (lf 7527091316375616405520) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091061) (lf 9298140900131284402234) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 9224011622776840503304) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227925) (lf 1108019656671526932) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 13221601413) (lf 3440925) (lf 7305658333195195957270) (lf 13221601413)) (node (lf 270367) (lf 8043735258429244735504) (lf 270367) (lf 270367)) (node (lf 17114325167) (lf 88519813898248) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 7748326140072920563720) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293049483) (lf 3293523) (lf 9224263834251578359834) (lf 95118293049483)) (node (lf 163830319906859) (lf 8043681219631762702360) (lf 163830319906859) (lf 163830319906859)) (node (lf 48933166948361) (lf 909815644944941070) (lf 48933166948361) (lf 48933166948361)) (node (lf 581671) (lf 9224047653772882788364) (lf 581671) (lf 581671))) (node (node (lf 7674638256168252833928) (lf 878294296514854936) (lf 9076707902657212792870) (lf 7674638256168252833928)) (node (lf 11879702697) (lf 7600977378459460927516) (lf 11879702697) (lf 11879702697)) (node (lf 13893198023) (lf 1125984577425514522) (lf 13893198023) (lf 13893198023)) (node (lf 136905775538359) (lf 7748326143371455447054) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1270064574955225115) (lf 6641530507245635469328) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16711622825) (lf 9298140884738121613342) (lf 16711622825) (lf 16711622825)) (node (lf 118211661586583) (lf 1098986069003108385) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783967) (lf 945840589646282772) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 22541129293831) (lf 3424553) (lf 9002893895968383074326) (lf 22541129293831)) (node (lf 95119098552453) (lf 9150287705672744402968) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105535) (lf 1157516372826439688) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 7231889363602151653384) (lf 6376087639) (lf 6376087639))) (node (node (lf 7527046286980976582788) (lf 3539297) (lf 9224119724561060380708) (lf 7527046286980976582788)) (node (lf 11068316686594672508940) (lf 6346391615862070296604) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1663051) (lf 141298653020180) (lf 1663051) (lf 1663051)) (node (lf 1687726) (lf 9002758782482003574796) (lf 1687726) (lf 1687726))) (node (node (lf 17044108140551) (lf 878304192522305566) (lf 9002902914162754109482) (lf 17044108140551)) (node (lf 133053122248850) (lf 7379454321087469649950) (lf 133053122248850) (lf 133053122248850)) (node (lf 14027448521) (lf 1098968476816801825) (lf 14027448521) (lf 14027448521)) (node (lf 16712130805) (lf 7453232281387094294542) (lf 16712130805) (lf 16712130805))) (node (node (lf 120409073868947) (lf 7379409277394614468624) (lf 120409073868947) (lf 120409073868947)) (node (lf 138001394393259) (lf 7600977387255553949740) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901657) (lf 1098989367538040865) (lf 8120901657) (lf 8120901657)) (node (lf 3318163) (lf 909818389160312852) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187370117) (lf 3506491) (lf 9224470997635414523926) (lf 110511187370117)) (node (lf 100617059377319) (lf 9297870665461944008728) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 725164211797442572) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 7748542312855034740744) (lf 17114587343) (lf 17114587343))) (node (node (lf 113809185431691) (lf 3473785) (lf 9002902910864219226148) (lf 113809185431691)) (node (lf 25841409253391) (lf 7379454319987958022172) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921869) (lf 1157516373765963798) (lf 44535388921869) (lf 44535388921869)) (node (lf 1990867) (lf 9224263826554996965388) (lf 1990867) (lf 1990867))) (node (node (lf 118209782161559) (lf 107214598438966) (lf 9076689904751377694788) (lf 118209782161559)) (node (lf 65424633159703) (lf 8043564129339985739806) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929206032956583854226) (lf 909818389160312865) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204578857179) (lf 9076680867865308987406) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 121506572230797) (lf 7822194185559232315408) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094074925) (lf 9371783759039157452854) (lf 4094074925) (lf 4094074925)) (node (lf 52232909905995) (lf 9002641686692668473352) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326221) (lf 1126007667169984532) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13624270987) (lf 3424585) (lf 9076545766473557393434) (lf 13624270987)) (node (lf 11879653543) (lf 7822203197156533583896) (lf 11879653543) (lf 11879653543)) (node (lf 43435608825863) (lf 88520215658510) (lf 43435608825863) (lf 43435608825863)) (node (lf 2105567) (lf 675616911396077580) (lf 2105567) (lf 2105567))) (node (node (lf 44531361898509) (lf 3383707) (lf 9002776811174164250662) (lf 44531361898509)) (node (lf 105015105872015) (lf 7379508363183486566428) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832738501) (lf 738678859909857306) (lf 14832738501) (lf 14832738501)) (node (lf 136905641074869) (lf 1107963581577723918) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84626873552489231146975240) (lf 6346364587667236257808) (lf 9002956972751445442630) (lf 84626873552489231146975240)) (node (lf 9076653869361651826838) (lf 9371783745845017919518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269854716114) (lf 945849385739436065) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16980599029) (lf 9224480000436622770190) (lf 16980599029) (lf 16980599029))) (node (node (lf 52228882882575) (lf 9371783738148436525072) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341815) (lf 9372062984415078187066) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356763) (lf 882780298318872584) (lf 138003676356763) (lf 138003676356763)) (node (lf 3162391) (lf 7231817313704694988822) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 1138821) (lf 3424537) (lf 9076491721079005593622) (lf 1138821)) (node (lf 122606218076311) (lf 9150485859658302554128) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228309023) (lf 9150539935839179931724) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675210) (lf 6124994647185017716744) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 24740957921293) (lf 3260747) (lf 9224137733462011756570) (lf 24740957921293)) (node (lf 11879653541) (lf 7379517368183718068248) (lf 11879653541) (lf 11879653541)) (node (lf 5302181895) (lf 747686058359308302) (lf 5302181895) (lf 5302181895)) (node (lf 1810593) (lf 1098955282677137420) (lf 1810593) (lf 1810593))) (node (node (lf 82209907429036952849072136) (lf 878285499884830736) (lf 7748515307749944885286) (lf 82209907429036952849072136)) (node (lf 1450033) (lf 8043600157037493141532) (lf 1450033) (lf 1450033)) (node (lf 44535523139599) (lf 882790193923629082) (lf 44535523139599) (lf 44535523139599)) (node (lf 1135041812513849524) (lf 7305586271203111387150) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 119307280507017) (lf 7526956208386795044880) (lf 9224480031222948347974) (lf 119307280507017)) (node (lf 8120639541) (lf 7600977379558972555294) (lf 8120639541) (lf 8120639541)) (node (lf 48934106587159) (lf 1107978977626996778) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549853) (lf 891795194289242132) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 9224119716864478986262) (lf 2617319431)) (node (lf 1319069) (lf 5829873772398985314328) (lf 1319069) (lf 1319069)) (node (lf 516129) (lf 107762945105988) (lf 516129) (lf 516129)) (node (lf 8389369885) (lf 7305649318299359805448) (lf 8389369885) (lf 8389369885))) (node (node (lf 112710479126669) (lf 3359063) (lf 9076743924857162055706) (lf 112710479126669)) (node (lf 102816082649227) (lf 8043699234030272217112) (lf 102816082649227) (lf 102816082649227)) (node (lf 13490512069) (lf 88520752545812) (lf 13490512069) (lf 13490512069)) (node (lf 16644636840) (lf 6125057699778824273932) (lf 16644636840) (lf 16644636840))) (node (node (lf 14161240211) (lf 963877532842246168) (lf 9076897053841562697766) (lf 14161240211)) (node (lf 12550856885) (lf 7896161312436369653788) (lf 12550856885) (lf 12550856885)) (node (lf 14966972615) (lf 765702107411333156) (lf 14966972615) (lf 14966972615)) (node (lf 140204310421687) (lf 6272631653468280750094) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 102815008792731) (lf 7600761199080276983824) (lf 102815008792731) (lf 102815008792731)) (node (lf 67624059232283) (lf 7379508369780556333096) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061571270) (lf 909835987185123398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056889) (lf 765702099425329172) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40133852274697) (lf 3244331) (lf 9002902903167637831702) (lf 40133852274697)) (node (lf 94569275629700) (lf 6420178589958019465240) (lf 94569275629700) (lf 94569275629700)) (node (lf 1515697) (lf 909815644542287880) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 9224137723566407106568) (lf 8523604055) (lf 8523604055))) (node (node (lf 43432789811215) (lf 3457393) (lf 9002776810074652622884) (lf 43432789811215)) (node (lf 11611234469) (lf 7526983236581629083676) (lf 11611234469) (lf 11611234469)) (node (lf 181425459019851) (lf 111055640731668) (lf 181425459019851) (lf 181425459019851)) (node (lf 1657395039200477232) (lf 9002776796880513089548) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 47832447000599) (lf 981891931754414110) (lf 9076707904856236048426) (lf 47832447000599)) (node (lf 64324987297813) (lf 7379472335485979164702) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 1157562554194542628) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 7231889366900686536718) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043618172539944263818) (lf 8043492064049366286352) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001528610987) (lf 7379508373079091216430) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 1098993768604794962) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 882798990016725012) (lf 3514795) (lf 3514795)))) (node (node (node (lf 756688309946753156) (lf 3473729) (lf 7453223280784909303834) (lf 756688309946753156)) (node (lf 1384489) (lf 6641602569237720039448) (lf 1384489) (lf 1384489)) (node (lf 178126521434181) (lf 765700456734605324) (lf 178126521434181) (lf 178126521434181)) (node (lf 778321) (lf 9076743914961557405704) (lf 778321) (lf 778321))) (node (node (lf 113810124955787) (lf 3277179) (lf 9224281854147646013476) (lf 113810124955787)) (node (lf 97318524510351) (lf 7600833263271384809500) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458639373) (lf 891795194289332246) (lf 51132458639373) (lf 51132458639373)) (node (lf 1675407239156768852) (lf 9076743917160580661260) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 963857191877664914) (lf 116561319690324) (lf 9224281871739832057924) (lf 963857191877664914)) (node (lf 101717107859607) (lf 6863008537417445982238) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995624981) (lf 1098969579348983846) (lf 51132995624981) (lf 51132995624981)) (node (lf 1144052860663513274) (lf 9076689875064563744782) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 990895282853224602) (lf 7379481334988652527632) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107741) (lf 7822338323837052616762) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 6272532570977943535624) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408145) (lf 1126008766681628692) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597579) (lf 3162395) (lf 7305649325995941199894) (lf 1597579)) (node (lf 122606218043535) (lf 7822338300747308433424) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 1135026961187209306) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 7748308125674411048968) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1206988891270283277) (lf 3457357) (lf 9002893898167406329882) (lf 1206988891270283277)) (node (lf 11879653513) (lf 7822257240352062128152) (lf 11879653513) (lf 11879653513)) (node (lf 963883583378350274) (lf 882783596853862414) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2105553) (lf 6124994649384040972300) (lf 2105553) (lf 2105553))) (node (node (lf 97316511015049) (lf 878297594512916496) (lf 7453376409769309945894) (lf 97316511015049)) (node (lf 3288703017) (lf 8043618171436002656284) (lf 3288703017) (lf 3288703017)) (node (lf 12322848423588720623630) (lf 1157533966220705818) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 8121147479) (lf 9076473702282449567758) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320454280) (lf 8043465042451602014224) (lf 9076897073632771997770) (lf 972878685320454280)) (node (lf 12416639145) (lf 7896134291938117009438) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003799) (lf 891820489163980868) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711704186634616894) (lf 1107967979624251412) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764852231) (lf 3260709) (lf 7748398205363540017174) (lf 4764852231)) (node (lf 29140078370853) (lf 6641530511643681980440) (lf 29140078370853) (lf 29140078370853)) (node (lf 466977) (lf 725156514947497992) (lf 466977) (lf 466977)) (node (lf 14832853149) (lf 7231871349203642138632) (lf 14832853149) (lf 14832853149))) (node (node (lf 112711552835717) (lf 3318163) (lf 6272640672762163413028) (lf 112711552835717)) (node (lf 102266259726474) (lf 8043735262827291246616) (lf 102266259726474) (lf 102266259726474)) (node (lf 13490512009) (lf 141298250317844) (lf 13490512009) (lf 13490512009)) (node (lf 2064556) (lf 9076536751577721241612) (lf 2064556) (lf 2064556))) (node (node (lf 46732801155093) (lf 900827138327379996) (lf 7453367404769078444074) (lf 46732801155093)) (node (lf 16308936851) (lf 9150566931048665137180) (lf 16308936851) (lf 16308936851)) (node (lf 8191291231262545068174) (lf 1157532867380150308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1117028513516011702) (lf 7748371179367729233934) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 102814874558603) (lf 9150287701274697891856) (lf 102814874558603) (lf 102814874558603)) (node (lf 67623924883483) (lf 7379535391378320605224) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076798002144061472918) (lf 1107994367903711265) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105593) (lf 945846087204503572) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9740205143287027277830) (lf 3391789) (lf 9002920917566147346454) (lf 9740205143287027277830)) (node (lf 30239724216359) (lf 7526983234382605828120) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105521) (lf 1125988426656464904) (lf 2105521) (lf 2105521)) (node (lf 14967070935) (lf 9076680864566774104072) (lf 14967070935) (lf 14967070935))) (node (node (lf 43433863667727) (lf 3178869) (lf 7453367401470543560740) (lf 43433863667727)) (node (lf 11879686285) (lf 8043492070646436053020) (lf 11879686285) (lf 11879686285)) (node (lf 981897982156300482) (lf 134148203487252) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16443662547) (lf 7453367388276404027404) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632915856673923078) (lf 981891932693938220) (lf 9224317886243199926314) (lf 10256632915856673923078)) (node (lf 12685058213) (lf 7895981169550786134046) (lf 12685058213) (lf 12685058213)) (node (lf 185823505580115) (lf 882796790993436705) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727731871803) (lf 9002776797980024717326) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15944730714125) (lf 7527028265980833103888) (lf 15944730714125) (lf 15944730714125)) (node (lf 16845856923) (lf 9371783757939645825076) (lf 16845856923) (lf 16845856923)) (node (lf 14564270233) (lf 1126035157578367094) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 1098971775351734292) (lf 3178761) (lf 3178761)))) (node (node (node (lf 900812294652559497) (lf 3178821) (lf 9224110711864247484442) (lf 900812294652559497)) (node (lf 10920724719606218145800) (lf 7822194189957278826520) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 954875284611965122) (lf 891801246301208588) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 729169) (lf 6124958620587021942796) (lf 729169) (lf 729169))) (node (node (lf 927828394321764490) (lf 3391869) (lf 9076897052742051069988) (lf 927828394321764490)) (node (lf 11879702671) (lf 9371720694350722990108) (lf 11879702671) (lf 11879702671)) (node (lf 13758980293) (lf 909815645481811990) (lf 13758980293) (lf 13758980293)) (node (lf 139104933028083) (lf 738668406630416398) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1253401) (lf 1135026965952036954) (lf 9076897070334237114436) (lf 1253401)) (node (lf 16577454263) (lf 7527109338470707314718) (lf 16577454263) (lf 16577454263)) (node (lf 64327135043605) (lf 882798996258062378) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 9076707889463073259534) (lf 2072701) (lf 2072701))) (node (node (lf 17044242358287) (lf 7822230214356251344912) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091067) (lf 8043744288718243676218) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 7748272096877392019464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522833) (lf 1126010965704917012) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 11074084997) (lf 3326235) (lf 9224110709665224228886) (lf 11074084997)) (node (lf 8191210140627843104910) (lf 7822347307946563190800) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819292319) (lf 9372081016405773746266) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 7231817306008113594376) (lf 6241869901) (lf 6241869901))) (node (node (lf 86321394720907) (lf 3162451) (lf 7748524308352129875994) (lf 86321394720907)) (node (lf 32438747504683) (lf 7600959361861928157208) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646665) (lf 891801246435426318) (lf 1646665) (lf 1646665)) (node (lf 1982658) (lf 7748308127873434304524) (lf 1982658) (lf 1982658))) (node (node (lf 7674566190327676371080) (lf 1135014318145765392) (lf 9224263840848648126502) (lf 7674566190327676371080)) (node (lf 7583703081) (lf 9371783744745506291740) (lf 7583703081) (lf 7583703081)) (node (lf 14027448519) (lf 1157540563290570778) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 7231817309306648477710) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 6198808649475800924176) (lf 9224471030620763357266) (lf 50031738724379)) (node (lf 12416622745) (lf 8043744273325080887326) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 909834887673495620) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114816735) (lf 882790193923571732) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 79187223900077411688054791) (lf 3211559) (lf 7305793441184017317910) (lf 79187223900077411688054791)) (node (lf 160532187643941) (lf 7600761203478323494936) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564857) (lf 725164211529007112) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 9002758780282980319240) (lf 16980353229) (lf 16980353229))) (node (node (lf 7527046280383705464964) (lf 3473761) (lf 7748380198661611896868) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 9371927857734559154200) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399305) (lf 141298384551956) (lf 14027399305) (lf 14027399305)) (node (lf 17114456239) (lf 7305658327697637818380) (lf 17114456239) (lf 17114456239))) (node (node (lf 1243039680132481045) (lf 981891931620196380) (lf 9224254835848416624682) (lf 1243039680132481045)) (node (lf 16308986003) (lf 6346436652957855711262) (lf 16308986003) (lf 16308986003)) (node (lf 5436416017) (lf 909817295487451172) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955258445950812216) (lf 6272640660667535507470) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102815008776331) (lf 6420178585559972954128) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107355) (lf 7822203208151649861676) (lf 12685107355) (lf 12685107355)) (node (lf 5973401625) (lf 1126008769299300422) (lf 5973401625) (lf 5973401625)) (node (lf 3252619) (lf 765703198936973332) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92918464454789) (lf 3391797) (lf 9076743922658138800150) (lf 92918464454789)) (node (lf 3154436103) (lf 8043492068447412797464) (lf 3154436103) (lf 3154436103)) (node (lf 1630403) (lf 675616912134291468) (lf 1630403) (lf 1630403)) (node (lf 14967038159) (lf 9002902895471056437256) (lf 14967038159) (lf 14967038159))) (node (node (lf 9961593105864873598982) (lf 3252619) (lf 9224254832549881741348) (lf 9961593105864873598982)) (node (lf 6936768500368374268044) (lf 9371657643955939688476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 981897982089117834) (lf 738672804677034006) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023667) (lf 7748524300655548481548) (lf 2023667) (lf 2023667))) (node (node (lf 10256777044239291965446) (lf 954870335466537012) (lf 7453376426261984362564) (lf 10256777044239291965446)) (node (lf 134702859460773) (lf 7379481342685233922078) (lf 134702859460773) (lf 134702859460773)) (node (lf 133605361377491) (lf 891803990382395425) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204713140467) (lf 7453367389375915655182) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 85837127663781805736280076) (lf 7379472327789397770256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124077) (lf 8043744285419708792884) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978131) (lf 7305541231908302716936) (lf 67626206978131) (lf 67626206978131)) (node (lf 3244301) (lf 909834881834975252) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13624254603) (lf 3293509) (lf 7453232287984164061210) (lf 13624254603)) (node (lf 92919941079177) (lf 6862972505321892069400) (lf 92919941079177) (lf 92919941079177)) (node (lf 954875284410613892) (lf 1098966829160628236) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1827037) (lf 9002650696090946486284) (lf 1827037) (lf 1827037))) (node (node (lf 1187857) (lf 3506557) (lf 7305676356389798494246) (lf 1187857)) (node (lf 105015105904783) (lf 7822203199355556839452) (lf 105015105904783) (lf 105015105904783)) (node (lf 13758980237) (lf 1107974029086474262) (lf 13758980237) (lf 13758980237)) (node (lf 139104664576181) (lf 909805195020632078) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759301641) (lf 5756068777307456864272) (lf 9002920943954426413126) (lf 31337759301641)) (node (lf 105015642742935) (lf 837756399626174494) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206597) (lf 1157533967294447658) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792889672658288700) (lf 9224317870850037137422) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52228882915343) (lf 7379535378184181071888) (lf 52228882915343) (lf 52228882915343)) (node (lf 12684992669) (lf 9371927876426256826426) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 738665108095533064) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 1126034055449444372) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 13221798021) (lf 3473693) (lf 7453232285785140805654) (lf 13221798021)) (node (lf 270365) (lf 8043744265628499492880) (lf 270365) (lf 270365)) (node (lf 17114325151) (lf 88520082333708) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 9076491713382424199176) (lf 8389369941) (lf 8389369941))) (node (node (lf 112710479093899) (lf 3342675) (lf 7748542322750639390746) (lf 112710479093899)) (node (lf 163831125213227) (lf 9298059816646293913624) (lf 163831125213227) (lf 163831125213227)) (node (lf 12101460473106039095304) (lf 945844441963970574) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16711753897) (lf 6125012663782550487052) (lf 16711753897) (lf 16711753897))) (node (node (lf 10403111059) (lf 878296495538143256) (lf 9224281855247157641254) (lf 10403111059)) (node (lf 11879702673) (lf 7822338307344378200092) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 1125988427864424474) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204444672215) (lf 9002704740385986658318) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1270064576834273307) (lf 6715317483540607893520) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16711622809) (lf 9371927861033094037534) (lf 16711622809) (lf 16711622809)) (node (lf 135804116164759) (lf 1098986072023400516) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114783935) (lf 1098962979258581012) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 40133315338247) (lf 3506473) (lf 9076680872263355498518) (lf 40133315338247)) (node (lf 99517145063557) (lf 9297861658262689251352) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548473) (lf 765700456466169864) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 7305676339897124077576) (lf 6376087631) (lf 6376087631))) (node (node (lf 1171471) (lf 3285391) (lf 7231889378995314442276) (lf 1171471)) (node (lf 97318390292621) (lf 6420178592157042720796) (lf 97318390292621) (lf 97318390292621)) (node (lf 50033081294923) (lf 107756703195156) (lf 50033081294923) (lf 50033081294923)) (node (lf 17047339182) (lf 9076545758776975998988) (lf 17047339182) (lf 17047339182))) (node (node (lf 30238650343447) (lf 900827138461597726) (lf 9076689890457726533674) (lf 30238650343447)) (node (lf 133053390684306) (lf 7822176178857304195102) (lf 133053390684306) (lf 133053390684306)) (node (lf 14027448465) (lf 1098968479837356068) (lf 14027448465) (lf 14027448465)) (node (lf 16712130745) (lf 7748380186566983991310) (lf 16712130745) (lf 16712130745))) (node (node (lf 120409073868939) (lf 7526983229984559317008) (lf 120409073868939) (lf 120409073868939)) (node (lf 138001394393243) (lf 7822338316140471222316) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384981) (lf 1098989370558283850) (lf 14564384981) (lf 14564384981)) (node (lf 3326211) (lf 945847186716147732) (lf 3326211) (lf 3326211)))) (node (node (node (lf 92919001391241) (lf 3350935) (lf 9224480004834669281302) (lf 92919001391241)) (node (lf 100067236446375) (lf 6862945483724127797272) (lf 100067236446375) (lf 100067236446375)) (node (lf 46734412161093) (lf 738678858970333196) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 9002920909869565952008) (lf 14966972575) (lf 14966972575))) (node (node (lf 96217938927759) (lf 3506553) (lf 9076689887159191650340) (lf 96217938927759)) (node (lf 34637770743823) (lf 8043537106642709839900) (lf 34637770743823) (lf 34637770743823)) (node (lf 51132458688581) (lf 765694402843910166) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007157) (lf 7748542315054057996300) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 981891933633462330) (lf 9224263857341322543172) (lf 100615985488019)) (node (lf 11437260579666835849238) (lf 6862999530218191224862) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 8929206034056095482002) (lf 909818394999078950) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204578857147) (lf 9224254820455253835790) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 121508719730843) (lf 7895981161854204739600) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094074909) (lf 7896161326730020814902) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195859) (lf 9224002615577585745928) (lf 67626341195859) (lf 67626341195859)) (node (lf 3211535) (lf 909835981346619412) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11476885643) (lf 3490121) (lf 9224119719063502241818) (lf 11476885643)) (node (lf 101716168335497) (lf 8043564126041450856472) (lf 101716168335497) (lf 101716168335497)) (node (lf 5839069255) (lf 725162012908371982) (lf 5839069255) (lf 5839069255)) (node (lf 1826977) (lf 747674506507747340) (lf 1826977) (lf 1826977))) (node (node (lf 44531361898505) (lf 3441023) (lf 9076563787469136674854) (lf 44531361898505)) (node (lf 12819226791) (lf 7822230220953321111580) (lf 12819226791) (lf 12819226791)) (node (lf 13758931085) (lf 747686059164614682) (lf 13758931085) (lf 13758931085)) (node (lf 139104664330421) (lf 6051207674188580175886) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84628054252200188107210772) (lf 6420151563962208682000) (lf 9076743949046417866822) (lf 84628054252200188107210772)) (node (lf 3825655849) (lf 7822320294045380313118) (lf 3825655849) (lf 3825655849)) (node (lf 1098997070630109380) (lf 945849391041364010) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139105067245789) (lf 693636807732150292) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614550798358) (lf 7527172381168909221904) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341807) (lf 9372080998813587701818) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855819) (lf 891787497707831304) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211543) (lf 7305604289999667413014) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 1204357) (lf 3473689) (lf 9224065673668950442006) (lf 1204357)) (node (lf 105014032031887) (lf 9298059812248247402512) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 8043744303011894837332) (lf 4228243487) (lf 4228243487)) (node (lf 8191345281055680184474) (lf 7231799291609604079624) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 42333143965709) (lf 3293515) (lf 7305793443383040573466) (lf 42333143965709)) (node (lf 101716168319113) (lf 7379535382582227583000) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839052807) (lf 1157516373229092878) (lf 5839052807) (lf 5839052807)) (node (lf 1777873) (lf 1107962482066096140) (lf 1777873) (lf 1777873))) (node (node (lf 82209907429036952849055752) (lf 878287698908119056) (lf 9002893904764476096550) (lf 82209907429036952849055752)) (node (lf 3288719405) (lf 7379535384781250838556) (lf 3288719405) (lf 3288719405)) (node (lf 43435743043599) (lf 882794047985975322) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982617780) (lf 7453160223793056235534) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 119309428007049) (lf 7600743184681767469072) (lf 9002956974950468698186) (lf 119309428007049)) (node (lf 3825541145) (lf 7822338308443889827870) (lf 3825541145) (lf 3825541145)) (node (lf 52232641470487) (lf 1125993373518610465) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445872513900345000124) (lf 909809593067159572) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3490079) (lf 7231889371298733047830) (lf 4764803079)) (node (lf 1319065) (lf 6198808653873847435288) (lf 1319065) (lf 1319065)) (node (lf 499769) (lf 108862456733766) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 7453223270889304653832) (lf 14832853205) (lf 14832853205))) (node (node (lf 112711552868493) (lf 3359067) (lf 9076897047244492931098) (lf 112711552868493)) (node (lf 102266259734699) (lf 7896134288639582126104) (lf 102266259734699) (lf 102266259734699)) (node (lf 110514274869385) (lf 88521021014036) (lf 110514274869385) (lf 110514274869385)) (node (lf 16644636840) (lf 6272631652368769122316) (lf 16644636840) (lf 16644636840))) (node (node (lf 1728659) (lf 981891931351760920) (lf 9224471006431507546150) (lf 1728659)) (node (lf 12282405011) (lf 8043735265026314502172) (lf 12282405011) (lf 12282405011)) (node (lf 122609439662223) (lf 1157518573728776228) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204310192311) (lf 7231862345302922264590) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120407194837147) (lf 7822122127965194256400) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 7379517376979811090472) (lf 34638576050203) (lf 34638576050203)) (node (lf 8191327264458147414166) (lf 909835985037639750) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056881) (lf 882795691481792532) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40134926016521) (lf 3260715) (lf 9076689879462610255894) (lf 40134926016521)) (node (lf 98967322140804) (lf 6641539518842936737816) (lf 98967322140804) (lf 98967322140804)) (node (lf 1515681) (lf 945844441561317384) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 7305793433487435923464) (lf 6376054815) (lf 6376054815))) (node (node (lf 43433863553039) (lf 3482023) (lf 9076563786369625047076) (lf 43433863553039)) (node (lf 12684992683) (lf 7600770212876601507868) (lf 12684992683) (lf 12684992683)) (node (lf 120410416455883) (lf 111061479538708) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200477232) (lf 9076563773175485513740) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 30238650327047) (lf 878301994170105896) (lf 9224281857446180896810) (lf 30238650327047)) (node (lf 11363716799950966136852) (lf 7527046288075924013086) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 50033618231379) (lf 765703198936973345) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 7305676343195658960910) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 9297870661063897497616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001528610971) (lf 8043600166933097791534) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885013) (lf 1108000967859552338) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 891806189405683732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900803498022609028) (lf 3506497) (lf 7748371185964799000602) (lf 900803498022609028)) (node (lf 22542605918217) (lf 7379472332187444281368) (lf 22542605918217) (lf 22542605918217)) (node (lf 178126521466949) (lf 882782497342234636) (lf 178126521466949) (lf 178126521466949)) (node (lf 778273) (lf 9224317867551502254088) (lf 778273) (lf 778273))) (node (node (lf 113811198697611) (lf 3309947) (lf 9002956954059747770404) (lf 113811198697611)) (node (lf 11879702699) (lf 7822194192156302082076) (lf 11879702699) (lf 11879702699)) (node (lf 12249052440094493458500) (lf 891801246972297238) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1675407239156768820) (lf 9224317869750525509644) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 963870386017198226) (lf 981902379597906006) (lf 9002956971651933814852) (lf 963870386017198226)) (node (lf 135802102669479) (lf 7379517371482252951582) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 1107976778603741222) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144052860663316666) (lf 9224263827654508593166) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8117414157133615939724) (lf 7527055287578597376016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107381) (lf 8043699252721969889338) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 7231763262812585050120) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440913) (lf 945866977925742612) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597587) (lf 3244315) (lf 7453223278585886048278) (lf 1597587)) (node (lf 7010483411371519295630) (lf 7896125277042280857616) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 1144034160576168026) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956382669815962) (lf 9002686722688942260232) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1207006483456327693) (lf 3490125) (lf 9076680874462378754074) (lf 1207006483456327693)) (node (lf 12416524425) (lf 7896044216647034552344) (lf 12416524425) (lf 12416524425)) (node (lf 113263121064130) (lf 882794047180668942) (lf 113263121064130) (lf 113263121064130)) (node (lf 1712289) (lf 7231799293808627335180) (lf 1712289) (lf 1712289))) (node (node (lf 114908697059465) (lf 878304191582781456) (lf 7748524314949199642662) (lf 114908697059465)) (node (lf 3288702993) (lf 837755300114546716) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720590862) (lf 909811792090505242) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 8121147447) (lf 9224047654872394416142) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 9150269686876188377104) (lf 9224471026222716846154) (lf 1269787)) (node (lf 12416639129) (lf 8043708244528061857822) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 891820487016497220) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093889002893577273406) (lf 1125982378402168852) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 9002776802378071228438) (lf 2617434119)) (node (lf 1315079681447624741) (lf 6862891440528599253016) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 401441) (lf 725157614459142152) (lf 401441) (lf 401441)) (node (lf 14832804045) (lf 7305658325498614562824) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552966797) (lf 3375457) (lf 7231871364596804927524) (lf 112711552966797)) (node (lf 1417261) (lf 8043744270026546003992) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 91262015512596) (lf 14027399365) (lf 14027399365)) (node (lf 1671340) (lf 9224110704167666089996) (lf 1671340) (lf 1671340))) (node (node (lf 46732801187861) (lf 918841536836894748) (lf 7748515309948968140842) (lf 46732801187861)) (node (lf 12550856851) (lf 9298140883638609985564) (lf 12550856851) (lf 12550856851)) (node (lf 5436465229) (lf 891802890870751265) (lf 5436465229) (lf 5436465229)) (node (lf 1144050661371592886) (lf 9002749776382260445198) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120407060603019) (lf 9371648630159615164432) (lf 120407060603019) (lf 120407060603019)) (node (lf 11585104751533025091610) (lf 8043618178033072422952) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798001593970114710) (lf 1107994370789785670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 1098968476816801812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152083120300038) (lf 3440941) (lf 9076707893861119770646) (lf 9740205152083120300038)) (node (lf 25841275035655) (lf 7600770210677578252312) (lf 25841275035655) (lf 25841275035655)) (node (lf 2105505) (lf 639588115115261964) (lf 2105505) (lf 2105505)) (node (lf 14967070927) (lf 9224254817156718952456) (lf 14967070927) (lf 14967070927))) (node (node (lf 9961448981879765196806) (lf 3277173) (lf 7748515306650433257508) (lf 9961448981879765196806)) (node (lf 12684992677) (lf 711654510547943452) (lf 12684992677) (lf 12684992677)) (node (lf 8043708269824413548682) (lf 135250735710228) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007283) (lf 7748515293456293724172) (lf 2007283) (lf 2007283))) (node (node (lf 10256777031044749778950) (lf 878301994572759086) (lf 9076897056040585953322) (lf 10256777031044749778950)) (node (lf 16443220149) (lf 8043555122140730982430) (lf 16443220149) (lf 16443220149)) (node (lf 185823505596499) (lf 882796797234806822) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827243499579) (lf 9076563774274997141518) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025421) (lf 8043537100045640073232) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001260044443) (lf 7822320306140008218676) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711884953) (lf 630578715964833800) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 1107978974740693012) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597722763) (lf 3195205) (lf 6272640667264605274138) (lf 9597722763)) (node (lf 10920724719606218129416) (lf 7895981166252251250712) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7822338331541218279556) (lf 909815644810723340) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 729121) (lf 7305550241306580729868) (lf 729121) (lf 729121))) (node (node (lf 927837190414786698) (lf 3416479) (lf 9224471005331995918372) (lf 927837190414786698)) (node (lf 105015105904807) (lf 7379481341585722294300) (lf 105015105904807) (lf 105015105904807)) (node (lf 112713566560397) (lf 945838390623084566) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905641320661) (lf 747675606019375118) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13745439023113) (lf 1144034165206794330) (lf 9224471022924181962820) (lf 13745439023113)) (node (lf 12282290327) (lf 7822257243650597011486) (lf 12282290327) (lf 12282290327)) (node (lf 102762974726248130400632852) (lf 1157532867782803498) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727732084829) (lf 9224281842053018107918) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 34636696870935) (lf 8043591143241168617488) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685058221) (lf 981886980865081402) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 9002650693891923230728) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178773) (lf 1108000964973576212) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 13221568645) (lf 3375389) (lf 6272640665065582018582) (lf 13221568645)) (node (lf 8191210140627843072142) (lf 7896134284241535614992) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325175) (lf 1144052852273938544) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 7305604282303086018568) (lf 8389369947) (lf 8389369947))) (node (node (lf 95117487743115) (lf 3227987) (lf 9002902905366661087258) (lf 95117487743115)) (node (lf 1342104577880981547) (lf 7822320290746845429784) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 40136939708425) (lf 1157533965415399438) (lf 40136939708425) (lf 40136939708425)) (node (lf 974919) (lf 9002686724887965515788) (lf 974919) (lf 974919))) (node (node (lf 7674638256168252850316) (lf 878287699444989976) (lf 7748542329347709157414) (lf 7674638256168252850316)) (node (lf 7583703057) (lf 7527172387765978988572) (lf 7583703057) (lf 7583703057)) (node (lf 114912858267791) (lf 1098966830100152346) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672243) (lf 7305604285601620901902) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 50031738740763) (lf 6346382602065745772560) (lf 9224480037820018114642) (lf 50031738740763)) (node (lf 16711622837) (lf 981871587702292510) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415255) (lf 945863679390810145) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114816703) (lf 891797393312530452) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1122313) (lf 3309863) (lf 7453367393773962166294) (lf 1122313)) (node (lf 160532187676709) (lf 7895909108658213191704) (lf 160532187676709) (lf 160532187676709)) (node (lf 1564849) (lf 738678858701897736) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 9076545756577952743432) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046286980976582794) (lf 3490145) (lf 9002758795676143108132) (lf 7527046286980976582794)) (node (lf 33538124898317) (lf 9372080980121890029592) (lf 33538124898317) (lf 33538124898317)) (node (lf 14564270217) (lf 93461307203604) (lf 14564270217) (lf 14564270217)) (node (lf 2080974) (lf 7453232280287582666764) (lf 2080974) (lf 2080974))) (node (node (lf 1243039680132513813) (lf 878296495940796446) (lf 7453376411968333201450) (lf 1243039680132513813)) (node (lf 102266796671122) (lf 6420223629252828135454) (lf 102266796671122) (lf 102266796671122)) (node (lf 7583965201) (lf 945846087204503585) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070710259286072) (lf 7231871352502177021966) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 120407194820747) (lf 6641539514444890226704) (lf 120407194820747) (lf 120407194820747)) (node (lf 16845873339) (lf 8043618180232095678508) (lf 16845873339) (lf 16845873339)) (node (lf 5973385241) (lf 945866977925742625) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 882796790993436692) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110510650499205) (lf 3359031) (lf 9224317875248083648534) (lf 110510650499205)) (node (lf 3691307015) (lf 711652311524687896) (lf 3691307015) (lf 3691307015)) (node (lf 1663171) (lf 725162012774154252) (lf 1663171) (lf 1663171)) (node (lf 17114587351) (lf 9076689871766028861448) (lf 17114587351) (lf 17114587351))) (node (node (lf 87420906365067) (lf 3424633) (lf 7453376408669798318116) (lf 87420906365067)) (node (lf 1433647) (lf 6346436651858344083484) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 738678859641421846) (lf 1679437) (lf 1679437)) (node (lf 16846315731) (lf 9002902897670079692812) (lf 16846315731) (lf 16846315731))) (node (node (lf 100615582834835) (lf 981891933230809140) (lf 7748524331441874059332) (lf 100615582834835)) (node (lf 1098981675520925860) (lf 7527055295275178770462) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8043744303020015894674) (lf 891803996489564198) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139105067229371) (lf 7748515294555805351950) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 85837127663781805736230924) (lf 7527046280379342618640) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 7822257256844736544822) (lf 4094124061) (lf 4094124061)) (node (lf 51133398278171) (lf 7453115184498247565320) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260685) (lf 945863679390810132) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10403045515) (lf 3342661) (lf 7748380193164053757978) (lf 10403045515)) (node (lf 11342766245) (lf 7379481339386699038744) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 1107974028415385612) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 9076437672385918910476) (lf 1827033) (lf 1827033))) (node (node (lf 9346855575561) (lf 3539325) (lf 7453250308979743342630) (lf 9346855575561)) (node (lf 12819226795) (lf 8043564128240474112028) (lf 12819226795) (lf 12819226795)) (node (lf 14027432133) (lf 1125982378402258966) (lf 14027432133) (lf 14027432133)) (node (lf 139104933028053) (lf 945833992576466958) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 31337759285257) (lf 5829855753602429288464) (lf 9076707920249398837318) (lf 31337759285257)) (node (lf 135802505322663) (lf 9150422816960100646942) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 909820588183601185) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14020102025499227422780) (lf 9076897040647423164430) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 52231030431771) (lf 8043618164838932889616) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091053) (lf 1135009369001164858) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 747672307484491784) (lf 138003676356819) (lf 138003676356819)) (node (lf 3293461) (lf 1126035154961088532) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 882795696314450053) (lf 3490077) (lf 7748380190965030502422) (lf 882795696314450053)) (node (lf 270361) (lf 9298140877041540218896) (lf 270361) (lf 270361)) (node (lf 516157) (lf 10805583892) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 9224065665972369047560) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552835723) (lf 3391829) (lf 9002920919765170602010) (lf 112711552835723)) (node (lf 163831125229611) (lf 9371846792941266337816) (lf 163831125229611) (lf 163831125229611)) (node (lf 12101460473106039078920) (lf 1098966829294845966) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2031816) (lf 7231817308207136849932) (lf 2031816) (lf 2031816))) (node (node (lf 1237139) (lf 878297595049787416) (lf 9002956955159259398182) (lf 1237139)) (node (lf 11879686313) (lf 8043699236229295472668) (lf 11879686313) (lf 11879686313)) (node (lf 14966972619) (lf 747687700647411745) (lf 14966972619) (lf 14966972619)) (node (lf 140204444672183) (lf 9076491716680959082510) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1270064576834289691) (lf 6862891436130552741904) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1531963) (lf 9372080983420424912926) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 1107993271278157892) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099733975230) (lf 1107970178647539732) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 22541666164743) (lf 3522857) (lf 9224254824853300346902) (lf 22541666164743)) (node (lf 99517413499013) (lf 9371648634557661675544) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548465) (lf 882794046778015752) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 7453250292487068925960) (lf 8523604059) (lf 8523604059))) (node (node (lf 17043571204103) (lf 3375473) (lf 7305676355290286866468) (lf 17043571204103)) (node (lf 11879686315) (lf 6641539521041959993372) (lf 11879686315) (lf 11879686315)) (node (lf 1486237360290627659) (lf 107762944606228) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 17047339182) (lf 9224119711366920847372) (lf 17047339182) (lf 17047339182))) (node (node (lf 47830836387863) (lf 918841536971112478) (lf 9224263843047671382058) (lf 47830836387863)) (node (lf 133053390700690) (lf 8043537107742221467678) (lf 133053390700690) (lf 133053390700690)) (node (lf 14027432137) (lf 1107975676205760545) (lf 14027432137) (lf 14027432137)) (node (lf 136905775325369) (lf 9002758783581515202574) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6862900449933387776138) (lf 7600770206279531741200) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325099) (lf 7896134299634698403884) (lf 12819325099) (lf 12819325099)) (node (lf 14564384969) (lf 1107996569813041226) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 1098969576328445972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187435657) (lf 3375425) (lf 6125057707475405668378) (lf 110511187435657)) (node (lf 11678318759) (lf 7379454317788934766616) (lf 11678318759) (lf 11678318759)) (node (lf 1459212463857270853) (lf 1157515273583230988) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587295) (lf 9076707886164538376200) (lf 17114587295) (lf 17114587295))) (node (node (lf 113810124972175) (lf 3187075) (lf 9224263839749136498724) (lf 113810124972175)) (node (lf 34637770711055) (lf 6420241642551826022428) (lf 34637770711055) (lf 34637770711055)) (node (lf 42336231399437) (lf 765700457405693974) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867061) (lf 9076707888363561631756) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118208171532435) (lf 954875284275494988) (lf 7748542345840383574084) (lf 118208171532435)) (node (lf 12416639143) (lf 7379508364282998194206) (lf 12416639143) (lf 12416639143)) (node (lf 1744981) (lf 945847186716147745) (lf 1744981) (lf 1744981)) (node (lf 140204578660539) (lf 7453376396575170412558) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 121508719730829) (lf 8043555114444149587984) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107765) (lf 8043744286519220420662) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 639585915219591176) (lf 67626341195803) (lf 67626341195803)) (node (lf 3244303) (lf 945864778902454292) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13624369291) (lf 3162443) (lf 7231889373497756303386) (lf 13624369291)) (node (lf 12416524455) (lf 6862999526919656341528) (lf 12416524455) (lf 12416524455)) (node (lf 4899528711) (lf 725164211931660302) (lf 4899528711) (lf 4899528711)) (node (lf 1810649) (lf 765688905285664780) (lf 1810649) (lf 1810649))) (node (node (lf 44531361882121) (lf 3473791) (lf 9224137740059081523238) (lf 44531361882121)) (node (lf 11745419407) (lf 8043591149838238384156) (lf 11745419407) (lf 11745419407)) (node (lf 14832738445) (lf 1157516374034399258) (lf 14832738445) (lf 14832738445)) (node (lf 1135043461982863572) (lf 6124994650483552600078) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 84628054252200188107210760) (lf 6641512492847125954576) (lf 9224317901636362715206) (lf 84628054252200188107210760)) (node (lf 3825655833) (lf 7896107270340352737310) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269653364932) (lf 1098971775351734305) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139105067245757) (lf 747680004065902612) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614550798350) (lf 7822320286348798918672) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341791) (lf 8043744296414825070664) (lf 4228341791) (lf 4228341791)) (node (lf 120410684874907) (lf 1107960283042840584) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 7453178242589612261398) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 1597573) (lf 3490073) (lf 6125057705276382412822) (lf 1597573)) (node (lf 122606218076303) (lf 9371846788543219826704) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 9150548947436481200212) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675162) (lf 7305586267904576503816) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 42334217707533) (lf 3342667) (lf 7453367395972985421850) (lf 42334217707533)) (node (lf 12416524453) (lf 7527109335172172431384) (lf 12416524453) (lf 12416524453)) (node (lf 12027664488512367419398) (lf 765690004797399054) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 2105561) (lf 1125976880844013580) (lf 2105561) (lf 2105561))) (node (node (lf 79724190736521) (lf 878288798419763216) (lf 9076680881059448520742) (lf 79724190736521)) (node (lf 3288719401) (lf 7527109337371195686940) (lf 3288719401) (lf 3288719401)) (node (lf 52232104534031) (lf 891797393312587802) (lf 52232104534031) (lf 52232104534031)) (node (lf 2023543) (lf 7748308128972945932302) (lf 2023543) (lf 2023543))) (node (node (lf 828750302635278472) (lf 7822104113566684741648) (lf 9076743951245441122378) (lf 828750302635278472)) (node (lf 8120639513) (lf 7896125284738862252062) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003847) (lf 1125993376136511530) (lf 65426781003847) (lf 65426781003847)) (node (lf 2089087) (lf 945838390622994452) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543626759) (lf 3178789) (lf 7305676347593705472022) (lf 1543626759)) (node (lf 1319057) (lf 6346382606463792283672) (lf 1319057) (lf 1319057)) (node (lf 499761) (lf 111061479989322) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 9076536749378697986056) (lf 14832853197) (lf 14832853197))) (node (node (lf 95118293049477) (lf 3391835) (lf 9224470999834437779482) (lf 95118293049477)) (node (lf 95669055742090) (lf 8043708241229526974488) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027399367) (lf 90162369667092) (lf 14027399367) (lf 14027399367)) (node (lf 16980222125) (lf 7305649320498383061004) (lf 16980222125) (lf 16980222125))) (node (node (lf 29139004497941) (lf 878288799225069596) (lf 9224480013630762303526) (lf 29139004497941)) (node (lf 16308953269) (lf 8043744272225569259548) (lf 16308953269) (lf 16308953269)) (node (lf 13893165199) (lf 882795691481792545) (lf 13893165199) (lf 13893165199)) (node (lf 1144050661371822294) (lf 7305649321597894688782) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 102814874558611) (lf 7895909104260166680592) (lf 102814874558611) (lf 102814874558611)) (node (lf 67624193450027) (lf 7822239234749645635624) (lf 67624193450027) (lf 67624193450027)) (node (lf 9076798002144061571222) (lf 945864778902454305) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105599) (lf 891802890870751252) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40134926082057) (lf 3309867) (lf 9224263832052555104278) (lf 40134926082057)) (node (lf 98967590576260) (lf 6862900447727854010392) (lf 98967590576260) (lf 98967590576260)) (node (lf 2105529) (lf 1098966828892192776) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 7453367386077380771848) (lf 8523604047) (lf 8523604047))) (node (node (lf 25840603750407) (lf 3506545) (lf 9224137738959569895460) (lf 25840603750407)) (node (lf 11611234445) (lf 7822131141761518780444) (lf 11611234445) (lf 11611234445)) (node (lf 113813212455051) (lf 115454224113684) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577896691) (lf 9224137725765430362124) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836371463) (lf 981891932425502760) (lf 9002956957358282653738) (lf 47830836371463)) (node (lf 12416622757) (lf 7600833264370896437278) (lf 12416622757) (lf 12416622757)) (node (lf 1522266157846528083) (lf 765703206922960934) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827377979483) (lf 7453250295785603809294) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8043618172539877081226) (lf 6346436645261274316816) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12550758555) (lf 8043708253324154880046) (lf 12550758555) (lf 12550758555)) (node (lf 14564368537) (lf 1126015363751493665) (lf 14564368537) (lf 14564368537)) (node (lf 3358983) (lf 909820588183601172) (lf 3358983) (lf 3358983)))) (node (node (node (lf 900812294115631236) (lf 3522881) (lf 9002749782979330211866) (lf 900812294115631236)) (node (lf 26940786647049) (lf 7527046284777389129752) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747322053) (lf 882794047046451212) (lf 117111747322053) (lf 117111747322053)) (node (lf 761945) (lf 9224470989938833129480) (lf 761945) (lf 761945))) (node (node (lf 113811198828687) (lf 3342715) (lf 9076743930354720194596) (lf 113811198828687)) (node (lf 97318524477583) (lf 7895981168451274506268) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249052440094493458444) (lf 1157533965952270358) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1675405039931916340) (lf 9224470992137856385036) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 963870386419859607) (lf 119859854573658) (lf 9076743947946906239044) (lf 963870386419859607)) (node (lf 12819292327) (lf 8043600158137004769310) (lf 12819292327) (lf 12819292327)) (node (lf 46734814781461) (lf 1157560355305472038) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135045111048782010) (lf 7748542316153569624078) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 990895282853224588) (lf 8043564121643404345360) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685107373) (lf 7896161328929044070458) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961290) (lf 7305550239107557474312) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3457297) (lf 1098989367538040852) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 106662426919044) (lf 3277083) (lf 7748371183765775745046) (lf 106662426919044)) (node (lf 8191075032088930599054) (lf 9150503874056812068880) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 9298276025712291807322) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 9224047651573859532808) (lf 1810525) (lf 1810525))) (node (node (lf 1207006484530069517) (lf 3457359) (lf 9224254827052323602458) (lf 1207006484530069517)) (node (lf 6789194545579406164104) (lf 8043618169236979400728) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117661167575234) (lf 1157532865903755278) (lf 117661167575234) (lf 117661167575234)) (node (lf 9445732885817342951584) (lf 7305586270103599759372) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 97316510998665) (lf 954870333050617872) (lf 9002902911963730853926) (lf 97316510998665)) (node (lf 7583703085) (lf 9150422815860589019164) (lf 7583703085) (lf 7583703085)) (node (lf 14027448523) (lf 909815645750247450) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 6051225688587089690638) (lf 8523800663) (lf 8523800663))) (node (node (lf 32437673631771) (lf 9297843639466133225488) (lf 9224480033421971603530) (lf 32437673631771)) (node (lf 16711622839) (lf 7896161313535881281566) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215052822) (lf 1157533969039278148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093889002893308837950) (lf 747682203089190932) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 4764917767) (lf 3326245) (lf 9076563778673043652630) (lf 4764917767)) (node (lf 1315079681447624741) (lf 7379400274593406222360) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 96718788214909369626001440) (lf 88519813005320) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 7453232278088559411208) (lf 16980353237) (lf 16980353237))) (node (node (lf 6346382602072256233604) (lf 3408225) (lf 7305658340891777351716) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 981868289167409176) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270277) (lf 91270269943828) (lf 14564270277) (lf 14564270277)) (node (lf 16913105068) (lf 6272640659568023879692) (lf 16913105068) (lf 16913105068))) (node (node (lf 1243022086335823893) (lf 927848736091652124) (lf 9002893906963499352106) (lf 1243022086335823893)) (node (lf 16308986039) (lf 9371927859933582409756) (lf 16308986039) (lf 16308986039)) (node (lf 5436448841) (lf 891802896977936420) (lf 5436448841) (lf 5436448841)) (node (lf 1144050111280234678) (lf 9076536752677232869390) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 120409073885339) (lf 6198817656675055681552) (lf 120409073885339) (lf 120409073885339)) (node (lf 94905178124558541550600218) (lf 7822320299542938452008) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401685) (lf 1157560357452955718) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 1107975676205760532) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205152083657170950) (lf 3457327) (lf 9224281846451064619030) (lf 9740205152083657170950)) (node (lf 3154452519) (lf 7822131139562495524888) (lf 3154452519) (lf 3154452519)) (node (lf 9445588753034933305504) (lf 725157614727577612) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587355) (lf 7453376393276635529224) (lf 17114587355) (lf 17114587355))) (node (node (lf 9961593097067841052678) (lf 3309941) (lf 9002893903664964468772) (lf 9961593097067841052678)) (node (lf 11611185293) (lf 9150296715071022415900) (lf 11611185293) (lf 11611185293)) (node (lf 927853687049044106) (lf 137449758998548) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16846348531) (lf 9076680866765797359628) (lf 16846348531) (lf 16846348531))) (node (node (lf 10256777044239291973655) (lf 981891932828155950) (lf 9224471008630530801706) (lf 10256777044239291973655)) (node (lf 16443154597) (lf 9297933719155262193694) (lf 16443154597) (lf 16443154597)) (node (lf 120410953392339) (lf 882796795087323174) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702428837122097210) (lf 9224137726864941989902) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 85837127537679366701088780) (lf 6420241635954756255760) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227824150619963546) (lf 7822338320538517733428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 6051162634893771505672) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 1125993373518610452) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10403029131) (lf 3227973) (lf 7231871359099246788634) (lf 10403029131)) (node (lf 97318121824421) (lf 8043555118842196099096) (lf 97318121824421) (lf 97318121824421)) (node (lf 918844288368394372) (lf 945844441829752844) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 663585) (lf 7453124193896525578252) (lf 663585) (lf 663585))) (node (node (lf 927837191354318991) (lf 3441021) (lf 9224480012531250675748) (lf 927837191354318991)) (node (lf 96218744414351) (lf 7527055294175667142684) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738507) (lf 945844442500841494) (lf 14832738507) (lf 14832738507)) (node (lf 136905641320629) (lf 882783596853755918) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 31337759301653) (lf 138551552344176) (lf 9224480030123436720196) (lf 31337759301653)) (node (lf 16577388711) (lf 7896044219945569435678) (lf 16577388711) (lf 16577388711)) (node (lf 134704470319301) (lf 891806189405683745) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020102025499227619420) (lf 9002956941965119864846) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 52228882915351) (lf 7379517363785671557136) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685058205) (lf 9150566947541339553850) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 9076437670186895654920) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195157) (lf 1126015363751493652) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 11074117765) (lf 3391773) (lf 7231871356900223533078) (lf 11074117765)) (node (lf 1318945) (lf 8043708236831480463376) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 9372081032898448162936) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 7453178234893030866952) (lf 6241869853) (lf 6241869853))) (node (node (lf 112709673787531) (lf 3277139) (lf 9076689881661633511450) (lf 112709673787531)) (node (lf 1342104577880981547) (lf 7896107267041817853976) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 44535120437257) (lf 909805195020738574) (lf 44535120437257) (lf 44535120437257)) (node (lf 974887) (lf 9076473701182937939980) (lf 974887) (lf 974887))) (node (node (lf 7674638256168252850312) (lf 878288798956634136) (lf 9002920926362240368678) (lf 7674638256168252850312)) (node (lf 11879702701) (lf 8043681221830785957916) (lf 11879702701) (lf 11879702701)) (node (lf 14027448463) (lf 1107974029354909722) (lf 14027448463) (lf 14027448463)) (node (lf 136905775538391) (lf 7453178238191565750286) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1270046982769180699) (lf 6420169578360718196752) (lf 9224480056511715786868) (lf 1270046982769180699)) (node (lf 12416524441) (lf 9150566932148176764958) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164807) (lf 945863684692525124) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578693311) (lf 909811792090447892) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 13745036271623) (lf 3408169) (lf 7748515298953851863062) (lf 13745036271623)) (node (lf 99517413531813) (lf 8043483061248158040088) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564833) (lf 747686057956655112) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 9224119709167897591816) (lf 16980353181) (lf 16980353181))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 9076545771971115532324) (lf 7527046286980775231620)) (node (lf 11068316686594672508964) (lf 6198817663272125448220) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 7969930299079227113608) (lf 93469293232148) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2080942) (lf 7748380185467472363532) (lf 2080942) (lf 2080942))) (node (node (lf 1237015) (lf 878297595452440606) (lf 7748524317148222898218) (lf 1237015)) (node (lf 133053390700724) (lf 6862945487022662680606) (lf 133053390700724) (lf 133053390700724)) (node (lf 14027448525) (lf 945846092506480676) (lf 14027448525) (lf 14027448525)) (node (lf 13872528070710125068344) (lf 7305658328797149446158) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 120409073901723) (lf 6862900443329807499280) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399583387) (lf 7527172396562072010796) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973286937) (lf 945866983227408458) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 891803990382395412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92919001325701) (lf 3359035) (lf 9076897045045469675542) (lf 92919001325701)) (node (lf 10846928735012546469894) (lf 9150296712871999160344) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1728707) (lf 693631310643806220) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 9224263824355973709832) (lf 14967038111) (lf 14967038111))) (node (node (lf 96216999387275) (lf 3449251) (lf 7748524313849688014884) (lf 96216999387275)) (node (lf 34637770743847) (lf 6862945485923151052828) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388921925) (lf 747686058896179222) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056435) (lf 9076689873965052117004) (lf 2056435) (lf 2056435))) (node (node (lf 100615985504407) (lf 981891933365026870) (lf 9002902928456405270596) (lf 100615985504407)) (node (lf 1499191) (lf 7822203200455068467230) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 1157533967026012198) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139105067032763) (lf 9002893891570336563214) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 103914386186381) (lf 7600833256674315042832) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107771) (lf 8043618185729653817398) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978075) (lf 7748263089678137262088) (lf 67626206978075) (lf 67626206978075)) (node (lf 3293453) (lf 1107993268392067092) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11476787339) (lf 3342663) (lf 9002758790178584969242) (lf 11476787339)) (node (lf 97318121824393) (lf 7527055291976643887128) (lf 97318121824393) (lf 97318121824393)) (node (lf 47834058006599) (lf 1125988426924900364) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 9224011624975863758860) (lf 1827025) (lf 1827025))) (node (node (lf 26939175854093) (lf 3359103) (lf 7748398214159633039398) (lf 26939175854093)) (node (lf 11745452175) (lf 6862999529118679597084) (lf 11745452175) (lf 11745452175)) (node (lf 14027432077) (lf 1125988427595989014) (lf 14027432077) (lf 14027432077)) (node (lf 139104933028021) (lf 1098956382188765198) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 48929945329673) (lf 6198790635077291409424) (lf 9224281872839343685702) (lf 48929945329673)) (node (lf 135801968320663) (lf 9297996769550045495326) (lf 135801968320663) (lf 135801968320663)) (node (lf 990910679573217476) (lf 909820594022334506) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 14020102025498824769596) (lf 9224470993237368012814) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 34636696838159) (lf 9297996761853464100880) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091037) (lf 9298276008120105762874) (lf 16980091037) (lf 16980091037)) (node (lf 122610245001371) (lf 765686706262409224) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326229) (lf 6125012669280108625942) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1006706695) (lf 3359007) (lf 9002758787979561713686) (lf 1006706695)) (node (lf 270353) (lf 9371927853336512643088) (lf 270353) (lf 270353)) (node (lf 516153) (lf 88521021857818) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 6125057697579801018376) (lf 8389369933) (lf 8389369933))) (node (node (lf 86321394720901) (lf 3424597) (lf 9076707896060143026202) (lf 86321394720901)) (node (lf 102816082665643) (lf 7822338305145354944536) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614661) (lf 1107974028549603342) (lf 114912455614661) (lf 114912455614661)) (node (lf 2031784) (lf 7305604284502109274124) (lf 2031784) (lf 2031784))) (node (node (lf 14161207443) (lf 878300893584719896) (lf 9076743931454231822374) (lf 14161207443)) (node (lf 11879686289) (lf 7896134290838605381660) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 747687708901818404) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905775308983) (lf 9224065669270903930894) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 87421711769747) (lf 7379400270195359711248) (lf 87421711769747) (lf 87421711769747)) (node (lf 33539064422427) (lf 7527046293573482151976) (lf 33539064422427) (lf 33539064422427)) (node (lf 122609976533143) (lf 1126007669787672644) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056895) (lf 1125984577425457172) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40133852209159) (lf 3162411) (lf 7453376400973216923670) (lf 40133852209159)) (node (lf 810742502202318980) (lf 6198817661073102192664) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1548449) (lf 891801246032773128) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 7748398197666958622728) (lf 6376087583) (lf 6376087583))) (node (node (lf 43431850270727) (lf 3408241) (lf 7453250307880231714852) (lf 43431850270727)) (node (lf 103915460059301) (lf 6862900449926877265948) (lf 103915460059301) (lf 103915460059301)) (node (lf 181424653697099) (lf 108856349040660) (lf 181424653697099) (lf 181424653697099)) (node (lf 202318730371152) (lf 7305676342096147333132) (lf 202318730371152) (lf 202318730371152))) (node (node (lf 30238247673863) (lf 954870333990141982) (lf 7748542331546732412970) (lf 30238247673863)) (node (lf 1482805) (lf 6420241643651337650206) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1107975679092113444) (lf 14027432081) (lf 14027432081)) (node (lf 16712114393) (lf 9076545759876487626766) (lf 16712114393) (lf 16712114393))) (node (node (lf 8043492070650799079562) (lf 7822131135164449013776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325083) (lf 8043735273822407524396) (lf 12819325083) (lf 12819325083)) (node (lf 16711885015) (lf 1126010968322555978) (lf 16711885015) (lf 16711885015)) (node (lf 3449251) (lf 1107976775717404692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261177481) (lf 3408193) (lf 7231862351899992031258) (lf 110512261177481)) (node (lf 12215189671) (lf 8043537104443686584344) (lf 12215189671) (lf 12215189671)) (node (lf 1459212463857270853) (lf 747686058225090572) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 9224281838754483224584) (lf 778333) (lf 778333))) (node (node (lf 113811198713999) (lf 3219847) (lf 7748542328248197529636) (lf 113811198713999)) (node (lf 11142112670088899641358) (lf 7379472334386467536924) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 51132458688525) (lf 882787994900373526) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528305913909) (lf 9224281840953506480140) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118209782210711) (lf 963886881576763476) (lf 9002920942854914785348) (lf 118209782210711)) (node (lf 12416639127) (lf 7822230222052832739358) (lf 12416639127) (lf 12416639127)) (node (lf 48933972369477) (lf 945847192018108454) (lf 48933972369477) (lf 48933972369477)) (node (lf 138005018534075) (lf 7748524301755060109326) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 846764701413228684) (lf 9150359758868735950864) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4094009373) (lf 9150566945342316298294) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 6051171642093026263048) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260687) (lf 1098987168514752532) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13624500363) (lf 3195211) (lf 7305676349792728727578) (lf 13624500363)) (node (lf 11342766217) (lf 7379508360984463310872) (lf 11342766217) (lf 11342766217)) (node (lf 5839118407) (lf 738668406630522894) (lf 5839118407) (lf 5839118407)) (node (lf 1810641) (lf 891789696731086860) (lf 1810641) (lf 1810641))) (node (node (lf 82208726765350394861289480) (lf 3506559) (lf 7305793449980110340134) (lf 82208726765350394861289480)) (node (lf 12819226767) (lf 6863008536317934354460) (lf 12819226767) (lf 12819226767)) (node (lf 8117504253868195217548) (lf 765696601867165722) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135043461982863540) (lf 6272568603073497448462) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 84628054252200188107194376) (lf 6862873421732043227152) (lf 9076897071433748742214) (lf 84628054252200188107194376)) (node (lf 3825639465) (lf 8043681222930297585694) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269854716100) (lf 1098971778372239402) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16980599005) (lf 765694402843820052) (lf 16980599005) (lf 16980599005))) (node (node (lf 86441664369572614550765582) (lf 7896107262643771342864) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 7896161338824648720460) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855771) (lf 1125974681820758024) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375385) (lf 7748326147769501958166) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p42077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32546428cd9236633f264ac699192a342c8d98ce68e4f1eac3d386870cf2359c36987270e51359e8cd93011ace1a646d753018d2e1a546ab52fd83d64bf2471c8bb11c54bfe4738750a5fb178c5c952fb8246180a97cc5e509854bde1b68168a5eb1d448f2854ca5e7046c1008168909321243a8885b11cd4bc610080f0a5df279450480cb1375279e97789c30196279a977c0c3018a2d628d9c1eb004e1f76069800123661f72976c21b02520e140bf46f18de21a4a975c3f325b1079e344867d07de079a974c31f02294b9e22b81c70ab6195c10a52e586d20cf42068160a46314dc91852e380220782970c53d0c4e1a3a361c7a50d854b7e2a08114a5bb1bec3178784a5b71ea41ca86f70e854b6611181e6a5af0f8c3ba5293802a4a4a968c159071a4b4294cc671253207fa96ac7a10c361b843bb51db8002476c0cb47e7870e16e433887e702f54b4e03984cca5a317040c452cf85de0aaa966c7ab237d4b2e276807301614b2615686b0a58f231c3f4c8b70fd14b1618a853502014b0e2cc8162a583114c00a84a508dd4afe479881d916e207295ec6c70d254ae62298bf38d9a1a4a597c6c925752c4e5f98b2f162606545694bf3a5722de40c88bf2a577114c34952b98326063c5cd4aeb87560a6a4f0caeb135a02244f04aeb810a021c57552b7894a019295ac12103894ace1e48606a563153c2bb52af80fe003a956c077001d49d603a9274a557046c91c52a9885e05f4430880391ae200a953c861085d4a961958246a547149c35a52a19006235c3f2485591f2215294fc21b032218fc45ac8b503a5201e45b8806a53b01e4007529b87c60752937c6dd24dd4a6640f88ac8fcf200c46b88b08f831f043f3481f91f2207a94bd26b08c54a563d5868b0d0e12dc34e5293896211ba948c465251f49ac119528d8f5609fc34f47eb85de09723e2c7c50fd54a2e0378125001d4a263d582750d3d205e230926b0461200640b88ed1001230e3e088c2a50f005c1aa52858246003a93cc49324f14a0e00b800ea5030044007527f90f2235c460527d8026003a41ec7c5107949ee1448242a4f31eac34e52778156003a93ac11b001d49ce039800ea4e301f400746c5862a14d4362526f87ba1dda475c8ed11d549b62328875105e08d2935c82d10e722ac43952698db21a4a404c7c51011499e090800ea4cb1b5c1e581210679498e03a81c6a4c3153444bc001112e22ec3da525f879606f292ec201037d496e8ce8894a4b305b492bc001009e1f2c3d6525590621f2e46e87caa4a7166444c52518246493e03a800ea49b0d0c11a524b8bbe152a924c7a90d51491e3d386590d1d06ce20681b30425491618e8237051d48ee29e923aa4871e9c35b41ab8a72003c9038451096d069e0d581a7001d078e11181e2a48319c48f6921b115923de1f782230352078a0e1c2230c56070a3e4c7c911ee47b291fd21d0c8d48f611183e90812113a91dc467096d48e6037800e8387193434741c1838600240e044a188a214e4326923309421a3c26285c308e548de33c867b089d48d6233862d09fd48ce312862708e532ae6558ca9089d48c6262852a90bf217c217522f86761b643668578894314e4250868ea45b002c03e848f0a5548ae2288470a43b487421744a1894214aa914c6971fad489e13c8378a44b0de4911c6d30675488603780ae91ab1f1445c47bf8f7e235245ac671102e23b4457484b91da212a44ec8ed11391f0e3e188b50ce1487e33a852a911b22dc446521d90ba486e47c88f68ff7237c3fd50e3a1d21784871485391da214a90cc54b242f067490ac895101b234c406521380e2003a908c3c106ce483e36b833c98bb296436e8a5698b7317462d844e9a870c741f6823705a535066a08d43089d48363678692a4170fb418e844e830f08940c3420d84420832659ccaf1966113a904c7950d6d35266a38d49089d481e229800ea40b1a440074845901e22ec4224cb9996e32e42275203897e46c68d8829aa4031144007487f8442103410647db8fb6237c43f51ff8a9647f626091fb908622528fcc8d30fb9134e22a84d2a3ef11448fac6d70d25215e47c8856a3e70f2415551f18f221cba245c453091547be3c886b48f1f135426046478f3e191c3c751ed8f3e1e3a8f5c8ed102d47a63d291e78d8610bc46188c510c5479644a88e191a623828f1c071058202ba8f0c6d30d2512460058490914723e4451489988a612423dcc54b11321ba43dc88ce8ffb22ec3fe51dfa3b20a728eec2d90539476e8d9880ca37701b48dd47bd8f7a21228ecc8470f6f00043dc87b6a3af130c8ead1b10539474e46f87daa3a31784440d1b509851ec63d880009087234c44047b3908608c43d98828905f1ef441751cf8f5246f28e6c455003213b423951cb904e20fa8e4c86b1125468e00091a30469471e40587ed91ba1fb28e2c1cb0335470e4558898a38322ec44b51bf89461a728dec4eb0d5146ee00c800ea373072c09a482791ba209a3e7c8dd0f9d46de26091b5800222048d9c8d30f6146be8d78460a363211c442c8ab110946be43e886b91ba21aa8d6c06d020e03b28d5c125067946a608e800ea34f08cc8d2c0012347209c46e87aca343072c048519f80da003a8cec8d310851c9e39383710b4920ce46f8832a3371e9c8ccc2f10d6d0c4e29883130d85) (q (ReplayFast.packedGroup 6 0x4e2e9c58886a62b128c98a537f89624dfa2f7c59924a6123c29c85eea7cf173c9f2c4c127c721f44358464a75700949d553e185aa0a722f7c48f277e12a42f753178f624edc4219316817302e400180b4893f144c24f53df86ae4d729eec61108c94f6e1c78742a7b3144c253848ca7af049419d53d5803e00029d0c48d2742123a9e9c829233a0a6a3c7c5cf0f1d4cf616a933ca7a3128c23753cf8b9e15642ae93cda6da11929e5c0270f754f26439888508c24c5e98b84bea78f1b549e2c4570d2517d634a8697221917be2f785f50d1d4f0e0928558a783006423753bf8daa156a9dec27d04b94eee2a488951126210c43584bf262e11729dcd1fd0a994ede9b68460a76b00843d853b384fa0d8c12f53b183ae06f29d7c0210e4d4eb616a930ca757007c79353a9892611aa9d3c4c323f6152a9d2c2e9274709e412e53a18a46169a9cfc36d0f654e760df822303b21a3a9cdc5690a914cbe2f0932ea73347ec2615397802a019a983d30709814e56258922aa727225c2a4539188e64e3e2ae854aa71b46bc25f538b8f7a0a629c4c015094a48aa9c3c38710cd127e24f848ca70b128c246538384ca08c29c0c7270aba47042a4537f802a48aa9bec0251c054dee412842ea6f3140467e5377911e22b29bac4a3091d4dce2df8742a6e3472c14c536f88a21a4a9b6c86b00014dae1ce91dca6d30cfc1ce8336a6cf173c260536585b20a629b1c10700cd4d86131825ea6bf007c3dd535d82da00849adc15126b31ff43935357803e1eda9aac7bb26a7221c25f5351840203a29a7c3b506754d2e1dd934a8efb1b243b487670f2a1df4227534d8a7e045a9a5c3c5089d47a629a91e8a6931d4c34953478c6e0fdc96c534584de09729a1c2e904b94d0607a808ea67f161c2c5900aa67b1e1c35e533b84c608c299cc35704c14cde1ab9264a66b234c999c4c30b02140444c53318bc2123424785010b024cbe26191fb11a54a6e2f0929aa65b1ec4000919d104e0a6c995c235073a235a994c48d112a140442184c2a64f00843db5325a38620b2991c7d7108d4c8617e825ca63f149c24647b384c2097c16a82630f654c7616a8298a6370a7498cc2d504c14c5e24993158a0212323d9c7b305311dee364877b0ecd4c4e2b3926ea62309dc12e530f803e03d43d887d3011d4c361b68260a6171b5c08e836d06794c261b69264a60f21f44438827260b1ef4118930385324c0613182d504b94bc6037801924014bb6228920aa5d70ab412352e98aca152247fc7c311fd4b9e1a792dea5cb006c23948f988a623e2971c501097d4b7e36b83cb25af048419d529f8036091a94dd1fd11a549be2a4922da3921192905c6c90d2523e600b92aa91db1b5c08e833c91bf140426148dd867e08d246bc33f0675234e2f0854c919b1b0c46188ac8fcf08743f348cb8c2e4a7a462c075245922ee2da92ec9173047497248b78f424b5a459c7a324dd22ae10d929a91530e4490547378f461cda39ac7a30e69074e10d81d283a3086c0e841cf8436073a0eac21b03a91e2e3cf878a8f1b1e7c3c640ff843e03fa399c7a30e651dc63d08770820b087c0824101843e0402360c7a50d811afe3d286be82ff08740bf417b843a05ea0bcc21d02f105f610e817c8ee71e843b947778f421dda3b7c7a10edd1dd63d08774912322dc454487b916e224242dc8b710f5209645b88248f77216c3dd481390b6204a3fbc85b0fed1f6642d87d8902322ac40847f591561fd23ebc8ab0fad223e462888e91172314445484f918a213a44fc8d7113d21e646b8878914f23b4453488991da2222019c8f90065229647c88a4916322ec466480f9176203a3f9c8bb0fe51f4e46987d28f9b237c3e648af91ba232a338c8b90ce122b6459867090cb22c43384863915e19c23e3c8ad0ce110be432842e8f5b218c21740338f8e00ca000c7ad00011eee3dd8000a37711448dd41fb843207ea0fec21903f9040e10f810283ff08640ff52dd84464b8a053c0a725d548c63269230a5ab1ea496e52d3844e4ba2968c22725bd4b2e00c92ca88e3006c23852cf88aa4b4a962c3dd25a94a5610f92c48d8b1e94362523388a248ca91dc5c3247506ce11081b2a48b0e4492252358a7a48d28f1c01723c5046611381188227089c0894117844e045a237c45108dd0456113811483c3088c0f041df8446077a0f2c22303c9133e22a84ce842b088410a421184420842236c45108d911ce22884728aaf115c2ab455588ae1552189c7a5062511ae228846a891f114c247448d88a612322acc4570ab1156e22b855a89971154265418b844a062a0c4c2250311133622a84cc89a3115426847438f561d0a107c221041d084e11082128f3b1e9c3ce47858f521e123dac0710f694a4e2289292a51b089496848f78c5623da6b9c07f09a523562268d7290c309ac21788611073235c41c4867885e19c446a886690bb21742174869885e21a4433519b840203aa6d7c5271131359e03681070165342e08d820124c533f603a92f099cf4a3494a4c8580ee4b3a3dac2c705511c9e3da80008cf301dc078444d8f4e1a2c33c86b50d6e0bdc2958c851ace11343934cd981ea034264ac01125551ebe3d78000889b01fc22684390da2048c2fe83c7067a0dc49734c858f4e1ad435b82f705aa14048cd87ab0e4e1b646b3872906e2) (ReplayFast.packedGroup 6 0x177c9d3551587ca0c6422755138c6a4b62a88c86d08c5543e31892d8aa1b091c1c88242850b004c1428244aa170b0400b87a90722091aa84c6570425541e4098886aa0b03d4026550385fa0982a80c62d0d1d53fe2d08164a9fb01fc26754fb81820122a7cc16d009d53de2ef94eca9d301dc17794e9190953d62c3932ea9e70aac1f382a6a9e30bc415354ef84fe0972970c5bd25c153b626191fb0a990ee616283b90551539e12e94e7055502d616387b5016a53ae1f481af03c553a612e94e7854e1024a72c38b29b5538e15594db054d5386209815f0cae0852a6ec2f129be537420681b3042a0a9c130825d06c6536aa6ec2f129be52dc155841329b9537e32d865d0d79537603d8212a9b70c741f3844ea9b315ac23154d78a961fdc44d54d599aa30c4a66c227044a5332a69cc5f1aae3152a68ccfb039632baa66c0132999355e11082251aad533e1108223078e06f2a66c27300c5532e1138221298d5326a608464a98f0bbc07454c591361522a61c4d508c953068e4854aa97f124c0354aa5844e08840744a51844e08841128aa51312030c52854bd8db2155aa5dc6ab0d5a0fc4a5cc6330f0952de1788260a96b195c10754b38b76194c34754b18bf61342a57c6d7067552b62068651036e0842a55c34f066d52a636b8338a94f01b408380111a6202c4a52c3f303c5528e38f93da8a9f16ec2a785a6a943047c2cd86d10aad4afe311808903a64afc3ba549f82ae0622a4ec30f0d85526632a9498a93703bc076865702be104c03a8210a9331054392879ca92f13ac2675495806e023256fc5cd0736062a4e9cadf010a02244e94adf95be021c4cf54938b9a0622a48c01125b12006400817a81f320943e180f903f9523e178945ca78313ec9e0548d80e20a9c20582a8a9171ae420c86b4a913189c3168558a90f02dc058831f022d504627e86ac887310e4a0845ef887217ba3bec4390ef94e7621c939ca69710e49a552e188724b82250c4390941070e21c81c2915310e4454523d887248f2347c4390d1d113e21c844ea90b0af41535483a6da118aa40c45523e9490e9218b98a8ff0644588547d88aa1a4aa3dd1c3119d51e6992854aa51f4a3c2315477855a0a9aa3ac4070f1951ce2b2926ea8e319242038866a8df1b543494be5a4361e3258ecb1d1712063c5f24d8f824617fc0df4ae19b1e2b82a36cab9169a064c5a0546b818603049515469820e0192a33c3cd055150a62809428a4b3008492c444d898614042268898a59b0044945528987560a7293cc87308c5492603a919aa4872fc40c78b2ca3ab16642ad51b18bca0eac8eb4d8f83222d126b6c07b1acf0f1c1544d5786da05826a8c071016534c60088d669a5722144164d258bc2152a690c7bf10c9339e2498462988315942314c39a36213023e4c3150a6a1f243614b6f85aa03c20a1cb6f16c6050c5234b798e8e2de246ac07f055122d603f82aa8f5701cc27684ce8f530b0400b82428f4f1b3c2d3444180261102340c21b07be022445a444d8b021532225d1d5097d11061398242887349e492182d50f561ea422584410d024b3434e844d09621aac35482ad09f60b4c944843911aa31046ab8299088f008c8ec44398896111c22084390d32352461c8299004a4762345c34304651a1e44d939a8d031eac3d4868b0d0e1a7c34e82630d02339c25b828924921aac26a82ad0f4e205c69086991a611e9e6738d8f0d323542340d24909aa1eac34f92430d021e9c12c92890f5234946b68d2b239e1eca692c7ab0d3e1e9c94482630f5234948e7c2ad0d55349692182d51a4a0a64230886b107d349640b8d248d03473c3d4868b0d021aac3549465858e13fa9c5c8710bbe47042a552a3a71612fa3d3d2430f4e112c21c92a30601518e4358462a88f511c36151cfa8c6473a2a9c8990aa635caa31c7a70a321ad2a30c263055a08c2424c8490539517e1568298a8bb0b1c03882a6a8b704942ad545989ba4c4aa2bc05502314b1e36292c72529515626a855d25c9514e2ef854ca8a301ec1e682aaa89f4c4c659544d878e0aaa3e4c7c91179512e2ef93b8a8930acc4138230a88f230c47e544580e613cc26751cfa39e11343d587a90d161a1c22584410d3a1aac354869f096e13cc14482d2a887000c08a8113064201a2a20c6250c1150fe00d846ea87b0d7413e825ea877105c109543980c20e5c0c54c8f991a323c34754378daa17fc0918558a86b124c350543381e203aca18c31b023150be0118e50a85b008c0168e06a857047419d5429908612faa13c58b26b950963ec88869d373a6c0368f10a847162c2a45421a33a4ed2a0fd1d90535507613a825ea837072c04887d30f614c8e9918090a83309c41ae825ea82f196c1095415a5d60a6a945c4572515494622b9250a8271c9c4078198a8230fb418b844ea81f007c98b4c7198e231bc2274d139a263444227520985f64822a06c6c90df61d9aa05d1d905314eee2b286e888bb11744378843097e14049dd8898a81315947de534f8dae0d2c9a75407a02e159480f54058b8e0622a01c7bf0e6d500601187baa43b48743c653ff869e0ce29fec5671f6d4fee0e48090a7f314fc96953f789264eda22ec45d0926123c9ddc58127754fd622991f4a7e70a249f8c4ab0d414fbe2a493ed8926160424753eb84ea09729f4c4d508e5))) (q (ReplayFast.packedGroup 6 0x9c0a08b7b16ba2d9407f8b7d0afe1bec19187e325621b6c5c08b6911d62dfc311874b0ee52a0e0018005028a005c008883100820524110822315822c045418d5706e230dc59cc69718912c06618813915f3089c11187bb00024edc43a882709aa118c05c812b15db0ab411a4a8384460884560822502c22c0409d8c3090630524222822104461124112958318e62b0456c828f106209640b08b01027630c401b800093df1b3419c483184460884560822701d22bb40608c2d02da355c63d4149888a089c11082230892089461a816d008233540b0814915822b64147825901d220c45764149844a088461a816d19aa05840208445044e1124093814917462d74147825901d22f0c418c0c119010526112822102c2111411184491aae0c8c14781bd17562ce40c78cf8828b55dc22282270442088c21f8449086e319c0a4814513722b045418b3918a2049cac18b5d0476316a139c25901d105160028149028a04e462a8223044e09cc4cf8d57174909ce0028225044205240a2813918aa05840018227017a00dc6278c2b01d603a4035825918be1a642938c6a828b0524abb8c67088a089c111843f089210dc628814504e6267c57c8a831856004c9b08000828b31440a48227044620c44cf89f3028a049c4f7832313d120c662881492aee319c222843f089210dc5e68a8324aa317c5d2957f15f20d5c6158257002620c49b0cc7318b549560a48a8318a255dc6338445044e10fc2248437044a495461594cd00d6316cac1957d04b255fa92ac24918a255cc0a44c7390d6209c231812b04652a0e113822504c601040358c2a8293088c1128149145d153e28080ea84e70014001822104460e740c781bd18b105265d28145044a2a0cac38249000a19ec6ab94d306de31d4139854f029109ce1128a97091e16346354149844e08945d28145150626041108a49179a29d412c806b2aee319c54a8c510ad604b4639801c828b2e940028221044a0d5c0b08c55027e4d840a4413f844208940a2813f14910526002822504420d5c0b08c5524aa2e94abb8c67029209cc11d8c2b18a205b40278a7f0f9a04b4a884149800a0894110835702c23154abb8c67088a10fc224843718b63144ac18a492b0e052454b92b1152a04b48d355838252049c9475581a64e20b292ac221044a2ce409d8a5c974b2e946284bcd8006089c1109580974b089c1128bcd00d630ac62f957718ce1a242228683086e0074ac18ba52b0a56241bc86a30e724952ac4d5852b0e2f34113822500d655dc00e8c67000a08840b192b1152a15ac0968c7398e60d3c53f52b18d121a0c9585587844a088452480050006088c0df8a9903223162ac2cbcd044e08940358c2b18be55dc00e80050d1208843418129024e05b462a81632b0a01045d786990aee166463555858d12089c34189fd13d20d3c2bf4ba5844e08945d28a83008227baac1d57718ce001434482210d0608941ab816118aa0d640b68c750da60ce41a792558afe31cc2b58a94979b317c0038005088a088421f822518a22f341ab816118aa0d6463a86d3067208ec95e8354979b098c0018227044208945e6898114924954ac0c2d5018203a46275255aaee319c222843f089210dc92a8c2b0026316cac082570d3200b4635869718aa123c2d08c74ab0320d44188873104e118c0968232a4ab008c027925504ad2f36131957718ce00143448445044210fc3418449086e08940948127251e316c009823b18562f340b6857718aa058c2cc92798d3231aa57cc0352aee319c222822704461124112899f145e00dc0208ad92afa0b54abf835704b20a3c62f823b04ae314457c8835025649e2abfc225044628bc1108ac1000a0584580813b18a955f611182211582089c4cf800301d255f45765577aaee55ee13186a0aaef005400c8c2b18a255dc0b6957aaafb0304627557b800a0894110801918aa0584a6983712af31a5c63a5577802a0064615801b000a1114224822514ba0a3c6ab8c5524af008492b55758f9a1ebaab9c00502da534aab8c6d7076a1d8a06fc53b01bd55be1c8838904bd55b63fa88730f6e04cc01f8462aad7005c1678246aad3178c2a655678766113aab2c0750402342c08d81bd2ac718ac96c556189561232aafc69f0d4217241ca86ef0da61d0aaaec06300d21504969555b805655662829354aaaf0e24122555580160c8418c80ecaaa70c6434f52a187120e444a245ad870e16e40be92a1020516a62d686750b51554622984550a7214aa432c4d709b62192399c3870e65553e32e8214aa9b00a400f8e2caa97178c2a5554984c2097c19c833d08160c641c8834d089d551e2e185bb091d551616682c9089d550e2a491c9a392118aaa0c3f125a954fe28d84ceaa7b23ac41b553b8a42133a1b9c37304c154e62c48548aa6f1fdc43a553582da04ba220c27300264fac12284412a67097c2088389087154c61c6825eaa5f123444c952d8b7a169aa95c41b0cba084aa94c53b0231549e13a838f04bd1ea616087a8a91b0b0c35647a9854e0aa4a4687a881bf0c6c06f8114aa4b1594a6455238c9e1d743ce55218832103c45a551f8822102445a551d8cb2546e20a879caa33006c23984d1287e170c32686250a721a3a970c48d1132192c970551589ba1182a85c65728751ea600b82c10f52542ca8a8246aa2f) (q (ReplayFast.packedGroup 6 0x49725c0d49502612df6231887123822a525bdc65d0f392d961a78b5d8d9a1c0a580c01325592be617982e3089d2a760908a9b86760e2419e4a998812091ca728244952f14dc36a94890daa4efca598558952b159c2a5447188a211c2549c2b3237208d4541c7f3105529fe008919e94bb177c503c54b23ca1d3a502d4970c9a1342501c2f728a1280625186a093ff048492f49fd800a02c24f9c2270446005c05849e9869e09124c0c69519c922ae2c08162913f207c411cdad10431a5c6aa481f8d321a546b2481b8ace532240ac6890d0615e42354801844e088407547e5844e088417b852101dd1f8e11382210a3603aa3aecc9b0bfa31f237dc699190519ae09094ce8c3b099440b45518d3233ea210c445087e112421b8c710bfa316220fcd09092a30ca20ec69918bd0a5624a803884e70bdc07442678442089408f92c283fb1a6468441d58e721bfa0e8d27918bd073e34c8da282e735c424a8c3a829307440fd881f10290516344867b0d1a1a0c6478567193504fe222843f089210dc638856718cd03ee110822500de058c66840b58d2a345a01cc689044e08841118683044a0014abb8145002e00e44cf8981137202d4094812713fa27a42bf86f90df61b6c5018a05070e16e41f1862301f64ac4500819103a6500c40c40fb844e08844dc82251302088c4cf816313fe04f466a8ce12b06098c35140b5844e088401c89b9044a2604111899f028a004400b9577000a000c222843f089210dc6178c1d197a32ac05a8149256204fc4fe8ca30c3a16d40b0817303aa03ec0fd8ca50c9206f40e78a0681f7089c11089b9044a2604111899f042e10dc0c789f3039e281c32481ff003e03ec3f2838504ce0f6c0bd8803254d0756410882323d6200c0ea842502f5073e392952282e7107420f880103a9052611382211372088c4cf81bf14020644652413f888a051421f84370892005c6558011185e000c01c9577197a04fc1328cb304c6097416a8267044e08844dc8225130204e40b98005016a3074111899f042e4ac44fe861d0f621f948ce83db0456075440e842f03ee0ff463c8295298e32da09fc227044226e41128981027204fa05ac227044226e4112898102c627fc09e8ca2807305140088039185e02d40208037087e111400b8449086e32acabb80fb197904fe21f8445089210dc65580fb844e088c00093b7104e13540a48230816b0514abb8039002230bc0028221044608945178a4901f6064454c813f0c3a02d209fccbd0442089454a8463256221d40b187bb0042328a05ac145007255dc65e80fb031a08941108a49044628bc0c8818f150a04fc54c8017039e02d43ab8273153623cc40e88aa816b051401c8225044628bc1108a4901f6064454c818d031e2a1409f8003087e10dc1e782270d0613cc05a41cf888a10fc34182250db615941aa8cc914fe17ec3708785153504fe1128a99044229241118a2f0cf61a0c30487450eba1d5c54e8a9b0c92101c4558be5102903ee1128223145e00e4abb80050006088465281bf027e187407d413f844a08845248cbd152a118c958886b02c62a5c6518147000103ee1108223000a000c0a28039194a06fc07d85ff002e111421f8683044a04fc36d83550f0a29fc3708a9a827f00e41128223145e073c40d87c11032227c40a881f01f6150c652822114920014001856d0cc219ac09f81fd0842040209fc221044606fc2fe8cc50b9e089452480bd0186220207dc003000a088c1108145007232940de81bf044a29245179577197a1a2433d82270d0633242bb8a950c3a15940e7881d11e609cc301813f01f603040618cb714ea2a4c14f84c5017109ce3a2875715360f8c3b940fb807208941118a2f2aee051434486830aee2a5430e81cf23d6332465e855f000600141108ca5037a0e740df85cf149230740088c2f042e1804667813f018203ec424864910c504fe11080030072089c63c80ff8a4203aa01cc1452aee03fc11282211492088c5178011002e00140018227027e15440de8a85031e30cc67c87e30072008c01080bd14ba33ec6688c7d04e605822a8c003000a005c008813f044a08845248223145e001c2a881bf153206446198cf915061f8a56cc32302c12a0e0028023004233ec6ab8cd08fc71f94000812d28c5154609f8225044229241118a2f0d121a0c3f18a83067e04b454a85772562154454b8ad914ba520c0a3803918612b66112822114921114113844904c60a3c19c825901d229d40608c2d24ae31ea541c445087e089453f883197e60d523f2c001104e089c11193b7046a13540a4c2ad017104fe61e8d29027e05243f18ce1004200043e5804f04c609946a6825f06ae4d742c0848f1b1616341b78d9c8fc708941118a2f0442058c0b092b1152a04b41918a7e829308941108a49044628bc0de8a85031e341209fc225044229241118a2f037e2a640c88d0481ff051400880172aee0014110822501fe30f40b6804119c2058c6ab8c3d02da3384344844504461a0c2248d4d051e1a6456c8d8b025216642bb8bae81ff000c0028145002e00440a48831027e2be40028041028a004461880ff0052355c61b40ff80820c441c280ff0fca20e4128826a827f05140018005002e00440a48a83024e04a42318875105e08d41ef883106220104abb868904421a0c57c8139027e) (ReplayFast.packedGroup 6 0x2e1454f846518060f5431f85d101060ff42dc886f070e03e41d7919d085e0c2414c495d9a2a1a24341845108ae34142ba84dd12da25724fcc45503fa27b636b89dd8ece4d243b449718dae1da24b6c56b19492446113822313ba021457443a78f22323a1d0c3a719f507f61108223038207f44888cfa83fb088411181c10742340433d843703fa1e748cc491183fa088411181c1074f1a5c68b41fd8442088c0e083a11a02346c1d382f119f624444b68d0f1ae614640fe496da70e111421f8449086e177c34986d11a252446488896b88a64782488c221044607041d08d010f12343c1d382f119f60bdc63e80291a121414440478988aa478236ec22704422e3450b80c1178d0e9e110822303820e8468082ab001647821d0c221044607041d086dd074e19ec21b91e10e1b1e7435b43a7844e08840058943129e244407483a68dbb0e8411082230382346c33d84370d6e1e7436989f8874f030463e43a1887e1a0c5108a1d0f0a1b7411082230382346c4f6870d0e9a1d244b58689088a0e8460791e10e850e8621f8683144228743c286dd0442088c0e08d1b13da1c343a682250e922ac41d083a7183e085c1c391e718151c361d083a70d12111410b82250e1a1d0c3c4874b156630441c38c0d062a47a23c4c2210446070460f8217044a304c55a8b31173a305c30b863f0b72233460a470d8da61c344b886928e1b1b4c3a5896c8dbb088411181c11a36288450e843f0d061e14ace878917f6478468a8689088a345c3a18bf90dba2f2c3868bd9064e1a4a3c4c2210446070468d8a21143a10fc341878513da1a24222959f1a2e1d0c3c48a910e8e566a548c2210446070460f8217044a2fc45888a9117ee185c2dc88cd17e9567e11082230382346c8f0959d8442088c0e0938712b555f629084d294430a4433d8449086e1e74510957d060128861108223038219ec21b879d05fa33ecace86b314421a4aacec7211b5e07f2510c22704422882acdc70917dd28763668a1ca5ab0c543614a1d943a566c50e82210446070468d843f044a25b43a48693001a2494499896b06764b54652812912c125b64b68692ab37256c3495387888a10fc224843708aa115cacf4a21801603aa466c3150a6a233250ec2210446070450e8d1a943f16e49c34a1d8d9a088411181c113f3111421f8449086e4f144fc49f780e613cc26849ed8442088c0e08d1b044e10fc34189ed10ae1e14366843f0442088c0e08d1b044e27b442b8445089210dc4fb89f99a26177ca3e8d0e93db088411181c11a36089c21f82251352262c4fa8a1f0e9228744f692d52b3a28624f6c225044e262c11189a904420704acd89ec93ef04949eb92d50ab1215e42b874b0e8e27e242bc9f70e9a28821d6c857075956c6ac98298ab5f089c11295ad8512018aad5c0790a422002ad4cd050d121a3420f84b70071569e03c82270442564aad2c4932b471ce434e55a185e2097242cc7390d3d0ebe1fe80f910b20eba5cdc2d925452de65bc874b0e922e6a5bccb7916e1567e68985df1a1d564616a822704421404ac8559d82523292ac8c0ef2b21566e0938ca4ab3301b4400559385aa03a2ac8c0c518f9563e4758774a8eb088c1108927044a288c2d985b915921c6c56747c590121f14ac752958a6a2dca3f3c8db0e6d07d6324947482f70c542dc838707c61f9c0fa81f303de10bc3f4880702f51f9e1f186230a6a0c542dc838710ce19c40f881ed0f8a4a540e587e68807256c1108b710446101c2018b130e3a2f5a958c8070fd216dcac84b3d84420e1434d8b3c92031a242228221120223d43c587070e861b6c37a95928e371a2433d8445086e1c6c958874287f308844a1822307f20ffc5b395958e3a2c4a5ccc221031e089c4e183d50d124b6c9ed958517321b6c3b9959511e11c76344867b086e1c7495893daab2f1b5c3b3559591861b12ac9c7731731564602185332b1f05fc0e58104ab1b1c243c5558b8df22c92ac4c221044606540c9874b15a1561e1138221136e0c545b94b0f8442088c5ba8191161d2dde110822316ed2cb61108223044a28b40c88a4682f74a540e5817a9657089c10b8223044a2c2c5968b2b135228dc59483a307521e841c391e7862a14d48f34b979656063c5cb5585831e188c5cc55838442088c1128a53031e28da690c7a3070e16e46908734aaff04ec1be937b03fd51fe11082230e9a1d2492152378442088c3a38b77a8fe2dda19bc36f0da60cdcab88338866f1b4c1b787910e520e5412f836f0da61e44abe83c1066e540c13c86930d6a113c91b845508a61a34295557d86de1b4c19e9571801a1a4a19bc3b52ae20fc419b55778b0e4e6aab9c27f04be01a4351838d292504b609684648ef7189c3bd55238c56078aa88c48d1132539624985812a853eb6a728fad0ace433aa52c62b294953962b285691f49534e2559330a99f04841d9833aa9670acc11854958436087c10c899100ba2b02a44c21b043e022a9b0c1a5258718ac0f252b1a4161e7293cc15f24bf195c108525d815a544a92bc31f023115ce2b885730d1d495627584d0a42f0bdc15551eb80621eea8f2c48f0a7222628e5d1cb046932ae1fa831705a5323e3678768983b55a42f19216979b134429b84d297871b243bc8766975f00542364bab859e13ec3564ba5910e130a5d1c0050006)))) (q (q (ReplayFast.packedGroup 6 0x4a9c3df83a5269225c21d2c225044605ec51b8adb162e1a6c0fe83870b7210fc34187850db61cda193c101074a088c0bd8b0b04422b2c1fe822713521a24222821702061fa41d4832703fa1d0c0ff92db17862bf461483d1085d0c9e111822702f626a41d281030fd22c2c1108acb07fa089451b86890cf6085c3d183870b5a10bc09b813b027a0f445818b2715fa169c19393c48753088c113817b13520e9408187e124361fa4585822115960ff41128a3701f21c1c1d481fd0b5a04ec09e81ef16062c9c3c5872516250ea6080822302f62c2c1108acb07fa24cc10b81ff075210bc1e88afd07aa15b21d4c22302f62c2c33080f883ff0894111817b146e24cc1be838116062bf438e856c83eb119c6cf410182f6088c1108acb01f2040458983f9074a2c2c0fa944714390406111822102f62b2c11389a902022c840ff80c10d662bd20ffc17b0446040459089dd0752186c592822101f2187c58e865f16160f5c3d083a515960ff41128a37044e26a449982172afe2c0c38e81fd070e1eb421787c1104a040c0ff8035008604f458b8b27091248ea080c22302f627741d4861b164a088407c861f163a197c58583d70f420e9456583fd044a28dc11389a91266085c061957f16061c740fe83870f5a1f044478103020200d40218081162e48d491d84b908ea14221d4c9dd07520fe63a2867b086e088411180f913ba05ec585874916261e744998b2b07ab1c5434943a9844605ec58583d70f420e941108acb07fa089451b893301f21a2422282170eea23a447988f5243621a41be838707022c0c0fe8afd0e3a2c4c324878b0f861c1c2da958b0e850e96111817b1616089c4d4840301f105ee07c817b031e088411389c30c46199c21383a9074a56144ee88b711e2230c3628a1c874b03e40bd9583031e188c333842707f207f42dc822104460ffc58983fb16b20e9411389c307aa085c50e85350de651b43538b89010a188437b88c70fd222343e1810109ce141c3598b8c8def089c11086c513851bce29a80830572212c45f86c28ccf03e40bd86618f4a2872311c227044203e40bd818f138616ce18a8a1c884f088407c817b031e250c1ea9583042e088c21f8683084e198433385b30b6a16e42db8b93172207f45bf871b167a2c4c43489010e8a51fc37a8784884f088407c817b031e250cac18223084e0df41c3838116ce07f45b0871d162615b44ee958528fe22dc47986230c862e4c38f8b991439188e113822101f205ec0c789c3042e100c3e1456d8d1210fc34192db0dee323c3c24427842e05ec1ea84270f5a230c113822101f2063c4e192d51439109e113822101f205ec0c789c3080714d450e417b92b62fcc0bd43dba6922c4a0bdc22713ea05ec18a8bec82f70f6c4ee817b17d9073636c93c482f7188c3d081cd044e27d41128a8f04422dc44ad80f9042e088c0bd853503fa100c36288c71192230c3f48869142e0df45d680fb0d361c745f08b130b6e192445643db887e1a0c3c2895b23e908be46186c2839b03e44ad843f0d06109c1ef81cd07b60f8c5f88bed0ada08bc36d91f50f0915b611389f50a6a04143f488c70d8508be5da8bc9044e27d41128a8f12b6010401b8bad0f6e08dc416822f0d261bcc69d44079112139a07ec221044603e45e187710256064449c89f9162618f43cf8227136e185c59686db042e1bd437b8b6d16b616d4094838101f904ae07c8771165a2f0c36d82270442085c1118929133a2afc4fc863f16261e7c20386f50dee2c2457b86110b6a0e0409580fd999e17942f18cc50ada27dc450889d18a2202443180fd02fd101e1108223157e101c31f8b77246e185442f876e8ee32f0c36d80f90442088c0c98195124e27e4589874d0c7a0ffc4298ad107ae1dc442fcbe511d1214e11082250446288c37a86f7158e2af40958cce868b088411180f9178624cc4fc8b1315960ff4ac186db042e0e8ca3f86f50dee2c9457e83810256217c4298344943b08841118b29031e2e5250bc041070a04140e6886893f319ec21b92bd0f3907f607c81fd17dd277607c82210446490a4b6c3ff0f15174616182a48aeb46e4184c7ed000107f61108223172d03ee07c822104462f5c5b1819115fd03e60fe83a701f207f436a845713b903e6222868903fa2f0c3a182210446070468b80f918b210fc22484371a26174407d8cd10b1627e42ba8d05075e0c222bac221044607040fe80f918b227dc6878bc31a2a307c3448683044a11644b6857517fe2aa46038b8f17ce301459184d70b720f5446549f9886e10fc1108223038211142248d130ba203ec6688d170b1607f45e180f918b2345426a84fb1a0a25b493740fb8442088c0e080f918b207f4113813713da03ec05780b10d4e565a07dc00901f527b61108225000a058a4aec07309a11746344867b0b4610dc21f82210446070422284490ba2344a40ac4d524dd17461108223038207f45e18d1501f231641d78d0512da5394222868917861d0c34e43af89464f0207cc1fd0d1a1a0c04089f901f213fc22889ec81f3088411181c113f2343c0fe8bc312ba1a4c36a86cf1a2e03e440a84a306131a5468440f9888a1a240fe8bc30442088c0e089f91a1e257434986cf0e8610dc21f84490daa344c68a8745183e089c10b8683044a34142ba84dd12da2f8c6008a0b1636) (q (ReplayFast.packedGroup 6 0x5fe1bb826082fb1b4c1b8833882f71b3438041798c521e120b3c3170601050e1f587550f09041600b82cf0485040618c841104b20c0207ed281022903ee33d843701f21d6c369879c81f3088411180f9020203f40c98195020a2c4c0b380fb0cbe198c0a18ad107ae1dd447888c30446089c110899125aa2b320a1c221044603e40828b13020203f40ca8193124e4d2421f86830285059e110822303260654493843f0d061d14ac4814393f21e1207dc0fb0f4603e408080fd0326065411082250446288c2dc81051626059c1138991042e050a0b3c2210446249c21f86830c2a18445688ac726921bc43c24143919a2b32082c0fb01f2040407e8193044208941118195144616e411389910f46085c3a6863d02862b4430a83d70eea23cc08287c2828703f41ff81010c7a1d3407d80f9032608841128223032a288c1c3822713221e8c10b81430c262b0c3538acd28da0c541e9921c828703e408080fd032606540a183ff0c7a1d3407d8221044a088c51185b90f46085c3e3921b2b19050e111822704422644082c535159903f608080f902860644110822301fa2f0c49c89f9162618f430b80fb165a16e43d18104828703f45e180f902022cb41138223133a050c0218037160a059c30986110bae2c1c9db81f51611059e08080f90442088c55f8227133a2cb407e8bc3125227e4589863f0db603ec2dc87a3042e059c46d81f10f85059e2dc87090e65050e110822301f204040b38abe81fb088c08080f901fa0644596843f0d06050c30a86130c2217545bb8b090f0a05e407c810101fa06441118167844e26745868535062a03ec59683870b72059c0f5817d045e20120bcc223160e24a4113899d008600dc58293b70d26119c36a8d9682cf089c111899d020714d418a81030fd2231c3624143844e088c08080f901fa06444ce8b0d0c7e03ec59685b90f46085c46640fdab0e088411389b701fa4a5407c81010442088c58981430c7a2afc30b80fb165a16e43d18217087e1a0c3e188f3116e2ddc4b88784828710fc34187450f0a48da082c221044e26dc10b81048257010c29987c50ce103f6080822104462afc30b8227136e03ec07c8b2d0b721e8c10b80fd020b23345b940fd81f20404110866302f208842ee8223157e185c49c843f0d0622fc47588b716ee4d243c240fb820203e41138221042e088c112812b0322185c0c989b7148e24e45ba80fd0d362da494a8b732b0e16dc3d286c5118e4ac43e1837d0c7a565407d40fd820203e409581910442064c5ba8939044a291c11389b70c2e088c59b8041020a1b6c5e189f901fa2c4c5bb923707c61ddc477880311762db437c8b5b024e333a082c0f9020204ac0c98225044206445238227136e01041888b7512721a2422282230e864a540bd810501060214a368b6b0d4e1a4c5bb87150e321c5c3678b790286059c67b417b8442089c4db929506221fa446381798d862dca095c10101f2089c11181f3025607fc0bd8b2d133a05e40bf81f18a6a2c320bfc2270446267456b8041062205fc0814179844e088c4ce8ad700820c441c28221157e111410b843f03d607c458687a50d8a479c46388c9100e20f40bc826d04520d041aa8af683fb1684247417f844e088c4ce8ad706221fa446386c3161905ee080817b0e0e03e41108223032a249c0fe8ab7159a0884112822301f204040ca8a23044e26440208311070a085c3d285350d8a22f446388c924361fa441e8103020a09b413580290e4e1ec43f987d302fe51d4589874d12d905fe40383850f8605fc3098611237208ac04841ff81f204040f9822104461a6c1938195124e07fa193c2270442085c1118b2d133a2afc5868b050c7e1e9418a85350d8a16dc02188c70fd2216c3e18103093a184c30880bd279907fe08080f9044e088410b8223044a06544c88a23159a2b043d283150a6a1b142db8043118e230c3f4885b0206126c24e802b0f7621d40fe88ad0c264f720fec10101f20884111863d0c722c4c38d8ac883e708841118b0f032a2b3a0bdc1010d1211140958742820303e4113822302f62c2c4d485b30442088c0bd8acb044a28dc11389a9161624cc07c8445087e040419381eb0182030c57a8b210d6607fc21283d307a22ba457e856d03fa16e40f9817d00822b6c11b883083e7088c0bd832704422b2c11389a901822bd40618b210d662c2c07c8b13068a07cc1fe8be50ffd07fe110822301f205ec08083271596089c4d480c115ea030c59086b316261e7c1a281f303d62c2c1fe8225146e1a24222821707460e940fe81ff10ba4a9c90d88030f1605f438385b50e861bd459243a58b720e1c95443a3868a088c0bd82211596089c4d4832701f207cc0808b0b07fa089451b8933042e01040218adb162e1a6c0fe87a3070e2174953921b0f7e0e943c683da868b088c0bd8221159603e40808b0b07fa089451b8933042e10fc3418344864f0404111817b161603e41108acb07fa089451b8933042e10fc3418327068b1d141d187850db627e4589879f068a07f42dc838728064a9a193c22302f62c2c07c8225146e089c4d48327006a010401b8adb0f6e20b41d483d3073e0f44574823115fa491411b8c81190a348a1d4c225044605ec51b8101044e26a4193804115b6010c58b869b03fa0e1c3d18b0b04422b2c1fe8933042e) (ReplayFast.packedGroup 6 0x532e2b39474a98f048483f4c018f6e3002a60c02d279952f66d785270b3a2cc2a58c1211f2927d608380b090c327d4404437f86fe2182a55c027276d528e2939510a93f16046d75493901e0672a3fc40305ee149c0d88678a8f7104418054758f7651c644d887516111cce23287330a9551b60048daf05fa540c293844101e151a61ff8c82a4bf002429384031b5e0bdc078840d24bd2f5e004852117ad519ea5686788b2312a42c8848e98170494605545b823a3e02a26d4df04214ac609292b0a88f225c8f854398ad2152aa0ad42509812e962828bef17492ffe08e8bfea7df047481a5295824a4a529eec56523a94f5e2c49472a73b04847cb5387824a048484d534d89aa34c29a4c8d308fe130a9a2c50523654c0e10d821d025d120624088d2a5c30bdca2e51fd8bc247f496bc5651a492dd65ba91b8a5ab1f5c41652bf8aca46aa958c11d201d4aa60b5925ca54f0acc8d152a5823a40aa94ac11d02423ffa93cc125023a3a4a937c65b042149762498068a48715ac8f45237824a305a91ac63503c1487615987b2a42f0acc9264bf58ace15945fa51f18aca54e28f4c3430ae9479e2b391d591421eec8d5c48508fa550a8ccc1df1f330fa477ac3f3055130a603192d100d12236457888c91e7159c6144891912223ca6abc5670aca3a0a69dd303296534862b49538991f20f44644c298aca3f2a60fc5671141305e0908f98982b104435b4c13a3a6033a608c4951c31303e0179006981b2fec4164c0b823a40da603c6992165301601880251c61300e423829a9803211c9b24bff82423fe25fdc02b0f6d2fe61a191a297af2f5c2694bf78b1200bc9304bf5823a3e225f8c107015d2fbe01587ba97db225c54a4be58aca4f325f1c56727992f861b2826097b305ac0994bd788060bdca5680f0956b009455a48f58aca23d25e5c0651793018c2498263102d2f1e2c49260976b0ddc12f4a83868615a45414bada64a1a2a541c13315061a2a38ec7ed104e21aca61871c861305b401083430ad60c240994b9d892a53625ccc56708c521a6017858910d12e5e24a856511992e5624a8567119b23342314b8d805e1eea1a0c107000a0d025c2c3c905512dfe2f086f696f715a437b4b798f7622825bbc4870f7621da1a0c61b0682019a5bad53708c92dce58e806296e315ac9e64b678756507a5b1c31b089d2cc60048b308e3b001400483430e392d8617e91ac96b315942b38fde967b0dbc54b4b31820e46b40758417882e0842596c4d529912cae29094449653178444b8546964b0dbca5b4b218ad21cda58ec1870312172c0334b17815e02cc31a81e29627098c9474b1189fa1a3a587c64d288127d6ab0827f04be0f5c4fa4b0d905a2c2e43991c316134fbc2314117822e0d52583c3b1160b0fb4154464b89a6133c32586270c0d2c0e057934d016d2ac61118227015d045e1f783ed156210f41f783ed022e02ba57fc02f0f6d2bf6267864d0c0d2be613e825a95ef17848ff4af586de096a574d539092a4722379c2190de52b6e01791b695af0ab446a4ad1882210e2567c6991ec12b0634c8f6291ef23dc05b4abf8d323c9a55ac495276d2ac605b853f015d2aa6204844e952f09fc12f47ad8ee21eb2547c409151d2a461f481e28eaf1d5c1f58784951f102c1304a218ce619d42bf4a1f8cfe1a142bf4a1d8f221d8250bc87508c528161c6818893f3105c10a49f589121a924eec87508c9267634a8f4c92e3075c227496d826a072405b492985e253ca480c2d10596113a45fc125117d23d6a60846291b7178426048cd90e24704a9c48bf86de0ce245dc27f00d122de1b781210671228644d88750a9211ec231489d87921ed22c9c4a90b26123a446c7310dcd2226312862d09a121a63dd889b11a5217e2f084c290bb32742b58c7890a748b42a3484b8d2a3cfa418c5012ac120962fd94b1152e134a404c4ab091d201e0169316900b17848db4803910e13023ffc02d0f7515f61e392d68af715f433e857a8fd31e1c3a847e38dd222c441547e189aa4f323e2c74b0dd11f06a3d86e68f5b3bd42b58f6e8f4b1464a22478b91a21b9a3bec6750c0d1dde26784d309aa173ca6447718aca159c77b47558f76226caa547338b9e1cca3a4c519099e4b842694737805e16249c9473389aa134238ec135249a1c6e0e482ad016d1c6626a93f68e2b0aec17282a68def225c2a546f5843a287a379c79f28e11b1620495668d03188434046a780de4e72338c0132b5d19ae10e8d208ccf539c1304663aa32133a330c0f90ef908be29b822e8cbf0e2caab463d89d62812311c07315490f861f092be8c3f0b849a2461b802251a230ac6d928b51846015954c8c1b0014952460b8b721cca2eac11f23a916d61c6949e8b6753a4a8145ad80ee532a2b6c11d1aad14d611094dc8a1301dca6345078d9e47c2273c2f10d79127603d944c82fb04740be4441882649e2213c3f324b9100e03b921687ff01e43f143fd88362dea1fcc41b2a9d0f8ea66844087b701ec33543d78b7e528a1eac07b28cd0f4e09294bc87530e6ca4943a58b9650e21d1c6d923550e1e36c93d6814f18c405343458d9a0d3ca558339073a0014a0a4341872e0622193c53b02290c5603f84d086230d4c120422f8a7211ba0ffc3b115f107d630686730c1507ce1f38435077a0b4a0f8c2e904c1))) (q (ReplayFast.packedGroup 6 0x1a5c34c8fe097d31e9c0ae8fb70f5b1a547df47a78ace057408e81210f4e1eb434b8be9208a5824af9803116fd2fa62b3815d005a1a6484b8b7f22e91eb609087a70ace05743d690792be2444488c8bdb805e2dfa3d6c15d0f5a04745f447ad8ace0574006858b0a92226c34a869306664f2c2018f368f4f0034004922d0a021a4c19982ab05aa1eb45ed84030242047460487a71e1530260ae8699212e46cc7b14bdb8d2e1eb23d3c5670f4d1eb600686930666048408e87ad09aa0c542e78a9511362f6caf893cb08063cfa5edc11d001248b42a1800d0d260ccc15586b308b21b342bd83310ace05742d48bdb17d31a5480c4bdb8b162f6c3888c0882bb150c0ae47ad8ace4c4c232887123821eb42c58ff72a96408a3d6d1272a9641e23d3c0291f19192e3bc86a882bb0034004811d0242192c08e800d17d247d43d387ad02421a4c366800906660aa41568d571de6565441795df0a020aac16a8567236605747cd924d1ed258ac7bb4f9b9e6258ac7944ef3ab2a20bc779924d23b2412a779d1d92019355eaca800905520ab441785671aae4934835962b20c5355e84e962b214d2fd634b905c8f5b2fa4306c00d0586183434947a797ea3e6c3d3800d17d21a4c19894b702ba3e6c5fa8be900120034349833305560b543da86cd0f5a544428091b31de6555c77b47ad8aca1eb46ab8fe71f7a1374ae4415d82ba2fa27cdc009001a1a4c36691f502420474aea8f9b0aca58ac325939c97eb002400686930d9a47d4090811d17ea192caec4f8d8f764f3444d84d52bba152a5facf8d17ea58aaa65c2c5076f0edc1544f91801a47827bdc4d50d5d2fa67c88be902423dec09b800d0012192c7e395df2b2a149cae84f919f2247640068be90d261b34aab8fca9f232fa47c88567024200348fa962b210551b61a782469e3f07ac60e4be982423dec09b8459001a001400491f50c9607d478f946d0d261b34199857b17d2532caef802d004e00842938de92ae63ce25f4cfe71fd615945f4546d8012003409b81210c963c7c8ec933109264cd400691f502421eecaab93cb005a1a4c366961b28da3bda78fcf1f273a577caca85272c053c7e00691f502421a4c36695db0ace577caca962b0a4e3c7aaedcf9f2c5a3e6a47bc9f709e60b3c47b956aab670cc498c9288aa330d3cab54f7f85aa4a227bdc459001a0024349811d024247d436683330c9607d45fa857b1ef656cc814904f17d3178c5f44f7b88b2003434986cd0af62fd40048121023a192c8fa81f506663decaed95189ef73dfc7bd8f8d0bc22fa61d58be8abb71404aef5519aa6e5464aed560f8ef2583ab28c5cf2389593e34b9148ac1f1c0c37f88892c1d5936163964b89e61ab2b24c0272c4d591e26a9645855a1ab2b21d215238948b62b384cf09a613542e7922cac831de4381563f803e51d2916d22d15290546010816d02a158f630280f8ac7709d41215639803e5532b1bc2c7282158d6b158f40ac6718a4354563183d60672b17c4dd262d58b62b2962ba74e5442b14c56528e1117626e845cac4f177c999c7bb24c2221c999562589ba0acc61c4b098aca2c22451c2ad0f65163e451858eac47008c5bf5557aaae4722b10d4011135587e3de9334ac3b007c71b561b9f823ef447ac5e311e9586600f94caaa33177ca8c51c98aca472496b56178bc2446ab0ac76b0d55518e2499462ac2752ec12356118ace577c9d3c5df0a024e9ab07c5c50aed583608e9052ac17047480e5609823a4132b03c1211fed58160909074ac074f2c0908f16ac0300b45b355ff867e469a7bfc11d1efd57f601381eb02a7054c39347a7826e1e9a387c70f0ea10a5e16a8296abf71dac3a755f9804e07aca498726abef04747c555f5823a3df2af9c121023a400aaf8c11d204157be0909078abdb135498955eb82423e720a9c7fd02a557a639c8728abcf009caf2c58b24c13c7e9e58f1eabc742dc36390b4abc30bc433347018d8e1c02aefc5672a21576e08e95da9f1b04747c655dd8b9e0c523d3c00d00120634325c5190e922264349864b0cf61a243d355db82424012ad9c11d2b651c0639c8700abb304747c255d78da63e72aeac1211f3d3e460908f90aba7048484f55d1a7963d1aae7c6972285573600691f4ab97179426055c980524c5aae3c69721cd55ce2559572ab8b0ea435155c380464c5aae0c6971fd156fe2939560aa674fac13a82452a66090aaded56f087153e601094f8ab77149c92fc2fd0d7105760ae925eab731dac5b24f7b823a04847bd55b78ace1172adac5a11b5d30060148c00ab6704847fe559f824a41228ecc5672a221404a9b4679a3b247720aec52705ee36bc0ae8678ab3b2184706559b80521eeaacac56728e1563609281211e3151fe2ae846295f7021457d525fa8fe497aa2fd19d28bd2c4627b8b10ab170d0c2b58b74aaff05b4abf93aeab130ab49a64b7589ba2dd269dc2b309ba4f2441688471a75561e2b591b8ab0b13749e455838ad63f2243cc16d0265206643c8818aaff1fcc099556789aa1182292c5191131145629285150d1d555e24993309e67149c799554f85aa1ae298ec2ad26394cd62f09334aa9b17843dd93359136221c99a55378bc254669cc8a94a9d3072409a459d8d1e16742918898a9cf180426854e581e6072405854dd8aca51d2a51c5672945) (q (ReplayFast.packedGroup 6 0xcfc65a86d9024a087410d821906ae4c0c3f787fb1b0a1fc42ab93c30b024a342f8814f2d62336c0af8a228fe332d40dd833f260636149668c610fe21f4c10d821f2d5e17fcaa0808b011a0ab47bd56b187de5ac2b57cd85196a06ec19f93030fde1fec1918457043a08641ab86150b02053c66d8c9502be07041f7950e9b0b32d40dd833f26061fc4406821d0436086467f81990b9e18549e18441251a288c1f7967a8377086c10c8387073a06ec67f819710161fb46c28a910c565aba6c2ccb503761b6409296b308823612b59ccb50db2049410e821b0432288c9468d858aae157482541bb870e049422b92df1b0a5accb5a81bb036e552400756b5843a086c10b821f043218549e19499251a16ec4b98a230e8e538432b862f021a1a3ab59c3870db2533c0d793c30c625ac696c949125155abe31893c2aa93087410d821f0432288c02889908e8f087410d8a3714761d1c51e4aa987122aa2a6bc6cd001a55225c2c56929ae46e2568c389170a2b448f956ad8ef22f0c3b1864f0c4a18121b9c2fb06e55aae006869106720cec1c5923cad5309d45da56a78d9a0ceab52cf191ece17947b9565785ea595ab50d6a12d475a8c2f085e322c55a8e8b485e522b95a8684790890bbe421ab4fd0e320d641942ef9062a1c7438c2f285e321bd5a7699f858921b55a6e03f83bd05da0aaab4cc01b0489585eb0b912120ea179488a5617ac2e178c2ef9072ac2f585c83d53c38db24f0ab4bc627098a1822b4ac34f04815a4e092859b2d230dc40b45685ad0a07d2b47c6d306de1cba97bc11d25ed3bd603d8ef503791df6312877d0af15a36a049103220a15a47da5409ad1a50247dd568d8ad6159c88e568ba466181ab44c35f07260582b43c121023a0842b42c6070c4e53f2b41c3a3067a1b5c0fa5681857e0aa2937c0e924de03b2b3fc3fd0cba05f4108567d8da60cf2b3dc63103c559e631a81e4acef01ec9334c73877a0f243ce4a9995320cea027c7cb04ca31cc02756758d961562b39c6ad0d520fd43178784ace3350c350566f89ba1302b36c389071e1bfa87dd0fb21e559ae1c5828eaa0348ac23785bb2a0159a63cc8728accf13b423755838aca560ab32c5e32bf133668fc8cd8acc70acc60056618a421dda054c0a92a251676ab08c2c8b2316442ce42ef80ee0bba45fc6d1117d1c560388714a56f005495b54e780fa539aa65c07b29954d8e00893628257087c095565f87220a3ab2ec69721b5596e34b8ed6acb3173c0e35461a8c234c2abec0792af9467e229919e882f041c0368daf0a4e03ac8d68657082d4abe22a92aeacaf0b9422745b385aa0aaa2d6c5ad0b6559563bc8760aca70bdca2e8eb29dd7124cab34ddd9dd6004c6ee544d9f4e004c6fd4be18fe604c217cc07905fa1484a2680f085df0bbc2d68be105f1586e2e795f8ac1f159c7f450fb8d2a43ea85bc695216d5826aa7829ca7c34f8407456078ace3ee2b01d561101212ac13f86530d4616fc2d355f78f7658a48c555f188aa482a3d4c0710f51577e28086b8abbb46949c155db8ace3fc2aecc5671fe516769ec859cabaf0a240098244a9c701dc15447eb800e54ca17cc7eb05de0be4a714733913621d439944918922134aaeac5670aca3f9a94ec4552539075636381d4aba31de435755c9823a581aacac11d207d2f9e2c3954291ef001400488f696472f9c591818f171d55ce0148f02aa23047481354c58ef21aaaa58c6c92c1d1d6626987590d694e7644d88750aca1cca964c121212d49fe090909097a30d0c5e8415dab9a05728ecc33f237146ae34b9174a097086c10e813096df1a548104b618d3241ca17cc37505f209823d3c219043a052a298c531093649fc35f466b8a5e19aa39bc5210d711c4e8d58b7e8683178c5fb420f913655a20aec12102ba00341078737041e00341a0869516c216240178f9b23c23fd21a0c341041e1e9c08e815d001a00247f18f831fb63f147c687130756552ca8b9219112a14040f481eb233a3bc45b792888683083c090815d001a0d0439bd4b10d2a575c3494341841e00341a0869516c2162401787370aca3e6c7fa92bd1fe53e6e44b956896c300348f095f696630a240824341841e1e9c08e815d001a00247f18f831f8a0d04389cbf316b10d061d585e32a96486444a81e903d64674778928905aa1484078420f8ace47541078567024204740ae8ffb21321c4c84895170bbe140454a93e51126226c8e084dd10d64f2c9d78e9f08c63c5470a8b31092619d41a04713841e048408e815d1ff6159c0068009245a1a4c29086d31e2a425c9e5858b2989083e8f387a7023a083c0ae8f8d0ace2a54449886b08ca470444d88950e264f2c5b087bb275e00b47cd8e5722ee444c7b2953709ba0bf428091ad1db13e6e26a919d0756281c14d8bd58ed64b225b0c56702ba44d47a2953716fe13749d78501005a3afc71d8b6121e51c4e7c68a95112a23848ce9027207e411c1d5953725121d44280933c841f159c3d38121023a057400680090a86116491686930a3a148436983310d9a0ccc10785a90af61c4c5ea91831eca162c0f58b8e97ab552c44d93cb1ec63d142c583ab17cd1c4e8229027208e0eac5ea871317cd1e9e00691e10f4d3e362f185e122ed1e9e3d38ef3801a52dc6abc3310d252fa62f191768f4f1e9c0ae8be91813) (ReplayFast.packedGroup 6 0x41c08780fc884f0c6c35d42b987d2077a0d2c413034a1944315821125ba318215bc063071614520e3c1c7082606bc0dd8217056e1ed415582a9062e0b14227838f07120e2c15c853b0fce4d8410e821f131626344be842725b2260c18a86730c6218dc10a8705130e039c36f8985097636e23f3c1af043a087c0e3841303760adc3da82ab05520b1418b8217089e0e2c1c782b90a764d841c4815b02be018c96c8015014e18dc352c7050aaa2af44c3453b81b64b4c33f92d885730c5c10e821b043e25cc06d92d10d490ade0dd81c7035e087410d821f056e0b1c29d82b912e514ee0d191988573071c20981bb056e0af410b82c5089e0e3c55482c3035e087410d8915145628e415c844101fa037429d832d001d14ee10d821d146628d4337866d085600d402a8a2f091611dc65f849b1a5a0d0c42d87e68573086c10e81c7082606ec15b82bd042e0b14227838b035e0e3c48a81b1001e015435142b78376071c20981af085a10ac214821d0436085c01a82a7057214ec06d884d122a289c07e94cb1552113c515838b056e289207ec413041a084c0ad867701f9213691e838f07161a7a29dc1af085a10ac214821d0436085c10f803512e625e41f4923d15520e2c4be82b712ed0ae610e821b043e0c6c17189730346084c3398a90838f06bc0dd821d043e08644ba81c70a760ae410e81af0436086451183e90376085c91e8aa9071e0e2c5228a3f109a290414f821d0432295c522866d0cd210ac459821d04360864511866f0cda10b4215863703ca2954a2886c30f0a230436d9402909b10b42158429006a0ade11582b711de213215cc21d035e086c10c8a2307d2087c4ba842d085610a410b80350102043c050923d155229041c58a45057228fc426822b11df20e413641c7843e06bc10c821d12ea085c0dd821b144635443da82a9038e0e3c1c48219043a291452b821b144619b4334842b1ad222ce52c87f11166500c4774d6987e618dc96c4d518822102415541af835e06ea642c0271b09202e2f081988a770c7c298c31b054d071e15582a906360fcc22741af871a085c0d784130b6a055c33a82150422071c03b8531078e3212298c379078e127491184390551071e2098211042a06c420141afa51a0e3410d8219006a06bc2ae85c7031205540e392af1aa201746b4892715925254956800f00f601c42988d6f073a0a8c247853b101619cc33f84770a562b1229dc2190436085c4058477158a14ec92386b69017086c10c8cbf1a0e065c40587ed209514c6038821b04322b24336831f064e14c26b7c21b04322b2433682a501be14c656284770a622b326b4c6311ad201c408780a1247a0aa26b4c1e125b20fa477a4d518436087c10c89071322003c318807b00e207820e3d5490c6235420d7d28d043e08640e38003000a0054008805900a255244df89c1137246646b48abd0aaa558c0d78ef49ad3087c10c89bf2a9200540028d510c5659d454c4d5180063e64a484a99843e086431a862b1376270c192c45b0a8a36520e3c21b043e08640e38a99137e2b1c49f805d1aa235a403d8077190e0c926b4c38d001e05540c4867d2cee07826a8c2191532087c4df805d00b624fc0388cbb9976003a54cd28d153201c40e38d4507a62af26a2c38d08a248ac02e806119b72c745aec155001d2a660e3838d16ba01ec6658abd245611cc02e80611532055458e4ccb88ae4a125aec1c716ba331e65a8abc99770554ae24cb5a51a0f4a643d28d071a078433e862b031205542aa4b5da45611cc249923529290c9610d821f04320c9433f81e113222b1c29f846d15790c961929395157b2af46ca8cc70ad6370255ecabd197615a46cc4abd8aca159c66543258436087c10c89bf158e045421e81de838f321c10d8219196a071c5ae8927157a0c940074abd80122af41f683f10d612d760e383ef07ee2d720e3ccb5190e0c940e38cdb157a4b640ef863700f633fe9028702957b086c10f82191322249ca4a8ac715862af402d845b001e091455b8d2704562ae415096a699b70c9410d821900e2336c493800e99b70e3465a8cff247a336a67fc2bb021e354266dc1c7064a5a9a0e3c325196a321c946833f06460f4c66d87b5038d336e10e821b0432249ca4a8ac71586116c9579677197636446818d950bc204bc8e38198838f077cab1807b038d32d66438cb5064b05541d4832502f532d610d821f043232d4038800f124e028c4834cb5a55e086c10c8a990a7e13fc31a8633124e4ab496986aa9533086c10f8219120e264400786351531321e1c68451245611cc249805d00c2525458e863502aa003c04d8a9980f607823f7c6cd069e2a620ddc7ef1b0206ec66d836d0d2e3512630c15b001d1fbe0dd837119b51e9e01487b68a2b0fcc227831d0a2915c631885788a2b0c7c03141bb837635e41ab8cb50f4e00b46a285710a2a35f42b4904b06de1fb46c08893284515c61ab81bb1af232d43d3802d1a8a087410c80151ad2159c82587ef06de1fec6c0858b029d14560178d6f08a6009c64382170a2a35a40ae8c61001d1456252846f091a48ac31685710a291e9e3d387f90fda412c2ae856726fe35a2630c00b0436087c0138c87253a29fc03a8d7518c233fc26e85e1098250940464d85a6b21e9a62ec3f30132077a3f8c21d0432317452241bb8376))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd20d6c219043e26d44e28907031a19a421489bf0dc207740d489c30e9606ec4488772835306b40d4800e83bb086410f89b5138a26fc37080150026015c29d89af0456329c69c85671a6a1b2c38141bb8cd219943a585450bd10396208821725b2544c2278637062e1ac206cc09b251a0e3404c81af043e08640dd92d90cfa06240aa80e51372016403080d881cb4b64318951309262ebc07241bb87e60fa44d88293136d039610c821f13824b64ab18631137e155454c40d98432087c94689c1120e0e340c68669085219940d38b1d136e055414981bb136206b41f989c325b218c431b89bf138a15143a585e9114a23a43ba409f88120de204dc09900de004404d81210375026e04c838d251a026c04f81d7035e085c10c810700ba043c051923d089e104406c8939052624da06cc219035e19840728011071a0d5c06c81dd0b8e32540c440d98aba116c23692ab19be3214645409f80de004410f8219136224d45a5805d01463254945800f16862d140d49405169a2d242368324813702640378011251a0e3410f8219015a02844dd8907138232540c485cb0b8e26e42368ccb137e116c66f8d950b12123c6c44099843e086404c809b01b2027c0f08011020e03a44d882d5062e0fcc47741e18136036404f838d043e08640ef81e107e619f44d88935031201445ae409f81b2087410f821912ea2904050809e81b3026415680d907de078c0ef86351a610366156809b0132087410f821901b200440838d3112ea06ec31a838d02aa50141d481e3137e0fdc38281251a8a2af206cc0d903c106ee10f8219120e003a06cc6350c6219f406c838d013606bc10f8219251a321c0c481550376241c4df89c1001e005402c8a99137106ee156821900a2016c02e823f08da14ec0dd82b908b624f400742b9927e003a0ddc93b001d036604d8099035e087410f821912ea291408582b9148e0a4c521841101be03640f086310c6a293c5258219043a0fdc52c92c511d223c4452888b03c2135410c821d07ee2964526866f0cd2199431584cd14a612ec3a58cc30bce159c27240d984320874526821f12ea085c0dd92c303ca113c52584cd14a618c431b838f09761c143f88db8813702640d7821d043e0864036809b01b225d406b8a4305260ae452340d981360ab404c806d000606bc10c838d01b2042c06b805b00ba48f491a80e503be07841f78631047e11b40ee853b08b619865b4829316a514ee63282b31a4d07765b6829316ad053e911825d06f103965aa829316d5036604c806d043e086406c92351375036610c821f0132026c0d7806d03be0fa44db8293136603944de8079251a07844e086310c5626fc64389c30a8a12ec6da409b813201b410f8219013626c404fc3f303bd026e62e809901b2042c036821d043229041c6805d247a48d410c8b4116862d1c10e8a41013201e40368009000606bc1ab8b45029e0eac04d809f02b2077c5a5848b07de11dca578db08137086404d8b46829f315c68684dd08de340a04fcc5319d213742378cde81373614017809b29121234634409b843a086c10c87d10faa1fec407814f0332160425d848b1b41026604f809b00ba016c0288099071a06bc10c853b0126043c051923d03ba198421881e30cfa06240aa8a390526295e49a800e947324e40074661871a48f410b821906ae113c1fb83ef047e19841498939166e28e45ad4661871a086449a800f02aa50141d48b4908da1c141c38abc83bb026c29d80a3021e024c04f805d00a202641c6821911de0fdc1f781dd126a003c0aa9405169211b43308cc683bb026c29d809f00a2024c08781dd11df0e3410b821903c6113c33e8411031224dc5ae41dd8132027c04d805b00a208fc29d80a3021e024c02e821906ae10c41fb81dd11de24dc59a8b511473003c115815518fe321466948ef871a06bc148830111de171c0c48155001e11bc22b857691df4a34247821908da198465a8abd171e24fc59d800f02aa0dbc477822b16bd23be69a933f1a79198638283a902aa33fa29dc1df03c210f433f81148137027c1c6821f0432026c94681df03c2270421e83e907ee0fbc318862b136e27144da89bf190e270c37085450e96371c3308dc08137087c10c853b1376026c31a8011013226c4483809f071a06bc1488a91136e0a4c4d9810119b514ee10f8219013223bc4db83e90a7523be04c8011043e08644d8809f035e0a4414989b30202019c2e58219043e0a444d88293136610441c681890a7610f4426c36d060114ee26a88b303c5026604f838d043e08641f9853b120e077c008809903c619f45ae8188813f087410f821912ea027c29dc3f3014214ec33f81e4813f087c10c821d12ea06bc148866f085a10ac10b80351482027c523829314860404208831b060228fc124835d089e0fbc522822b04d220e4460949d14a9027e10c821d043e25d448b83e9065a077c04f8093001d14ee05092d2838f0a4c52141bb814659e20d7c1bb035e071c03d807100ee14ec4268219043a087c4ba800311de510c33f853f03ca0fcc4c6c3f70d6123be10c821d043e25d402f92d12aba10f40f28635116718dc358484d8a7606ec0e3807700e201ec20982130fcf19cc0f0453b8376071c03b807100f606bc10e821b043e08645118973082654ac10986770cb6109e213811481fb) (q (ReplayFast.packedGroup 6 0x77404d890312fa25e44bf81a712ee263c070822b034a09a44c588370e96563a04dc1dd038e06ec1f4843b0132104c06d814f02be080404d41dd838e06ec1f480d9014e028404c81af043a087c12c81a701aa014c1d441c783760fdc1f4843d014e036412480a10126026420981af0522087410f81c70202069c08a80530cee0ea40d08212838f026405080930cd210b42158429043a087c01a8c290006001c0d282b912fa25e44bf898b12ee263c115874b03b906ee05380d90142024c04c8413035e087410b9361056e077c0d081e729c206ec227827703520054a4886310c6e15540e3823f80aa1a820ddc41308860e2c1b181ba83cf024c0ef8099056e036420982170402079c1c5932083cf113c13b82e7029d036604980990826079c23680d9056e077c100922481b311b40f380a70142026420981af043a087c1f483f7244a057c100809b1206069c07081a5001e005496e86310aaa071a04dc0a70142024c04c81af043a036c06e80d50752001c00a801300a64b7402a86310c6a122c04d81a5099a036204dc21d013608fc539446d814e028404981af0522087410f846d087a0fa41fb947b0572069a236c09903ce029c0508093082606bc10e8217056e077c22781a103520fcea4895131165071e10e821f131625fc4c48987131e151455e874b1786371a0d4c1a9038e0c6c1d6c31900c5079e05380a1012602640d7821d043e0d5c221843b071e0e2c9b081e729c230a400a94910cfe18c431b81150d49079e0ef82b70402079a15bc1a303bd079e9b081e701b6037406a821d056e0ea60d481c7838e003a15bc21d002a004ca4880552a2618c431b84cd0e0a0adc29d823f150a2a1c22d8a8a856f29bc5318a6914e229945338a6b09761b7c22d915e847f087429d829314ee29d422d8a7883cf087410f897d12ee25e4031822b03c3004c68e8cd303b700b46c241bb842a19cc33b9491022a018a0d3c97b12f20a4c4bf40a78142024c04c8413035e0a4410b83f30312145410b81af05220264209809301420fcc0c481a726c2087410f844f063e262c3348429014e52440ef89870c6e06340d1898f244a25fc3a5877502be23a44c488a50375069e1f9844f062e4c420c4c44305a6004c32f40a1812602642098217071a055c05081890346069c91281db07e6113c13b8317029d076e04c8093034e104c1c68157014206240d19225042e1aac1fb844f04ee0ba40a741a783ce16d20c4c0990126104c0ab80fd8fce0842049c0990826085c049838d02ae03f4083810f12e2083207ec099012602840ab838d0022104c0d78217043e03f410882150346075c53f890d089e2c7418e831912120a4c48540fd8132024c051c1570cea2812050c1570826067c2da86750421024e00880990826087410b821f0126041c036890300c60e2c0d2800f1316056c0cf84410422262432e865b235a0c6412c844f247a0cc4092837907ee52f450e885719ea36c42c48dc68127026420982170312028408780a3012626342274093835e0a4404c8189021e069c04980a129c20044209821d07120e2c11f80fd033e06a4007928b08a6248c48d8919123e071c11583011a5a34d41b283630b124cfc80840fd821e004420981af05220874106815b06c651ec0d480fd038f246c149891c8353248400741a78826068c91e835f041906260088099082606bc148821d042e087c15b806312f204044bd829312fe068ca9582130cb61aea06cc21d14de29a45368a6714ca12ec23b8da0813708741498a8514b629f45468a8904560ea204cc21d0136086406c809900de004448b926681b3087c10c821d013625d448b80990312004c32f80d914820c7c91e81a724ba29240d492d0834f0a240c440d98312004c10c821d0136245c04c81af052203640d38a47075a071a06cc2ad0312004c0d7865f043e086410e809b12ea245c04c8217047e0fbc06c8a430526069c5234189835e0a440ed81e103120fdc35543ad820206a60d4812124c506260d780990136086410e829103b607845208189122e069c0d780990136086410e829103b607845208189043e25d448b8217148e0a4c52180d907120e2c5228a3f0456497452492d1035249449318d3502ba4b64a89853b0c6211ca0f0c3f305a5062610c821d043e25d40298a3f00aa292400a80350a7607841f78a450456062452a43a988ee34b20f0c21d0432087c4ba805514925244a8981e083b7087c10c821d013625d40d7843d063e0c6c5208a430526291c0ed801500aa524429d9513149207863188a4b08b6293a0edc0990432087404d8917034d0626216842b0626323c13640d988222d8a04dc09b268e036402d8051013602648e781e1031209140ed4189871a08642e3863103124b640aa843d07e6295c03a82b9822a14fc35841db83c2473c06c805d00a2026c04c81af05224e54946821903b64b641f983e9126a2d2c5a78b49168206a41e98b4d05722af42a2874b0a7e13fc6e3807d2961076e946838d0cfa18d431581db031205542aa82b9064b0c7c16942b984322d2c5a18b45169a0c945a441e181b2026c1c6821707de079ca89818906d2113c18f86b0835b09343db40e5875a23a206cc09b251a0e3404c81af043e08644e080d9136603940ed83f307d20fdc1f789b1136e06b42e3818902aa48ba0eec2692a7a) (ReplayFast.packedGroup 6 0x53c0ac415b8d3234ba0acc445087e112421b8c3b1a9205cc30e414f855a03f2088c2ad1a6603f4699811108a6003c0ae81251b6d044662184590d121a3425b8da3092a55ec40b40fd844e08945e540e5a386221422640e18da60ce206fc40f079d037636693fe81b718b42bc40d98c622a4206ac34f02f5029e26e93e48147006cb4c94db048d02862e28742813717249ed4099846e1c0a04ac5bb0c5e1a3a049c06f00e61822030c53700bf13fc31986aa80bb0ed4a57405b80b242445f4917080b3015c8be85e52125015e2f085df2131014e22a927080a3218c45385ea80670d5c10f821b012600cc029805f0826055c02d809500a2241402c805700c2003c4cf80e101c601d403c949b1346226410889a708ee19446d08d070c2a26a42f08da680b300cc02f815700b2017c019838d02ae014c02d809501260d5c58e80518436014402e80dd01aa003c2298457125624bc04c84771262195c2e085a48133338c0ed8d5280b7087c10d80930066014c02f805b0492055c04a8099001e015c02cc0592b89026620980bb0cde10b421186650436087c07080e300ea03544cb84410422269c4d186510cba18544d682df10a2213c43d88fd0a1a47b42c3858d19d9016e482805b01b6097204ac41301465a1a02fc0530066024c10d821f04322644aa4892700b6017402f80d71975017e10c821b012600d40199495043e264402d8ab7159a086c10c8abb085a10ac04d824f04d5014e0198093035e086c10f8219006a014c02f8991292a016c55b8acd012a2b1419380df063e2aec55c8099013720e44608312813310b4215826b04da0b641598c4c812b086410d866f0cda10b4215809515a60c4c20a838d118e232442d883d093609ac23b8249159205643928378812b19bc216842b0846199436188bd1192486c41e91ed0d2e09aa029c033012a014c20981570cb60852029c21b01260864019821f1322016c55b810f292a014c0d78291006a026c10d8219156e19bc336842d085609ac41d885b08f6126a029c0950066024c0d7866f0cda10b4215821b042e087c10c80350132016c088810f00a6525455b8ac902b21704329868f014209ac41d885b093611d429585a50bda13c44ae40a184360864148809b849251ec1278aba812b025410d8219012600cc029928d159102664c894e1134d02562c088990066024c0d782910436087c10c805f13225254562805b021e11dc6488095157651ec04c802706da338a04cc1af0066087c04982190436264402d809506ae03343ef87fd06da087410c814b19c5025616a82d904ba354a02fc03300a7104c0ab80a3042900ce049821d0436087c10c8a2312e6104c01994e1146a014c02f821507f2083433b86510cb628dc51980950132289c0528a31259e12ec674809b1132368204dc589251636d204cc21d0126086c10c8a230066104c02f820d035e014c1fc82150cee196c04a806f043e25cc0878651146e28f448a8291085a10ac2118665013228a41808249001e06c4516874d0f1a23ec41c8101006a09ac512409980a6087410d8219144624541498a2d0362003a04ac21b043a087c213897280bf024c019821b043a086451194e1146a014c209821f12e624540ad800f00be289c18f8095022a0c9c96886770a7e28cc2458a2f042628c423b807d036a368425d8a3680bf087410d8093122a0864511815b035e00cc029800f043e25cc04c854100be045418d8a29052628b4a6f81b280bf086c10e821f012625cc04c805f122a0864511815b035e00cc029800f08260a440878c95012e01cc1098a310ca2196c51b8a330976325c04d884d1451026e16a82d904ba356204cc21d0436024c48a82191446056c0d7803329c228d4029800f043e25cc1488a2f00d20c840808a29052628b40d986770ca2196c08a8a371466122c04b807308ee28c425d8da080a7086c10e821f12e6014c11f403384360874049821f12e608645118915035e0a4401a80bb020e036c06e80d5145228cc04c813702b6057c0078a350026014c02a8a25145e122c23b8c69197e34b41598a2729120c943ea87d307ea0fb43f987b1147628ac825824d006623a496240998126086c10e82191446087c4b980dd1466036c51480d50216104c48a81af042e02645138293145a52b404d844f07d60f9419683b3076a003c220967f00aa28d43a38a2f091611dc6d8409b84360874049838914560264513838b144a08ac10f89730432288c06d8a29035e0a4c51680d5122a0d5c196835d03c2003a04cc21b043a087c0498973020e06bc14880990876062204cc0930436087410c8a23043e25cc06e80db01aa042c2098915042e113c1fa83e707da0e1c04c81212d0e1104328865d146a28dc3a3876519ea371c68c85891b5e134c7c64099801e014c0a740938132104c049809b02b6067c07e409b8142024c04c8413035e087410b809b07120fbc2278323014e0c7c08580d9034206a404c841301360fbc10b8389089e029c18f809307e50366109867303c9029e05380a101320fbc10e821f035e0c8c20982170712113c1d68515034d029e050809901260fbc9b0821d043e262c1c486690852108c009949106460d540ef863712fe1b6c0c6898f0e9603943b9409b814202640d78669085a10ac214821d043e00d405380d9049206ec1f483f7038e))) (q (ReplayFast.packedGroup 6 0xdc40b043a989aa30e21b1c3cb0bfe03e210ec6d9039e07860058692839f059c344867b044208940e7811d02c2058c1b881cd0b45073e0b381e11aaa335c0178d47055a088411181cf07520a5a0e7c1e119ae10dc21f8449088a32cc0b38d55005e073c110822313fe1b5c67d869308a2115c6a683631abd07860b3821d055a089c11086991ae2339401687b703c10eb62e79260875304840de839d283d0d8e2c485671651073e6ad8167039d08760b3867b0d1a14ac21b821c866308841118af101822b12193c8411066095a0b3c167056f4fd414bc67b087e1a0c21b829682cf114c11082250242059c34991f523c21b643668327056e058403a826d193231e46508c9b193a15a49d3416782420884112816704ce0584193c4530cf61a0c8fa86930c060cbc07c4167886e02ec0b3867b088a25ac1bc92650e190c4e34b8d8285bf500444342b9844e088429380ea856f08841118189837e062434942a18cf61a0c3018158852f0f3c30480f884db1a2433d86d90b4e2262134c67b0d0618141e58602845b089c111800913f9087e113822113ce1b720f3c0070d250686ab6882c813b0274224843f05a6079c00581a0843b059c35c41e7844e088c05880070343057c34940ab8cf61a0c3048158813b112421f82d3055a135401d80ab013a13ec694815f03ce30f410e8d4d04ca068495d821e834300ec224843f05a613ec05581e7187a04740d0421f82be364c10f839d01f20cec2e7833f098234ac116421f9b1635ac6c982270442480c280850501d6323210ec03b089210fc16984fb0156079c61e856d0341079e113822503ce085613f806283cf3534113822500ca12ac34c8d8a83c3211cad841b38cf608841118683037e06f41e68602834300ec15684d5087e112416984fb19c2364c6b580210f761edc44388470341056e222843f089210dc10e412d8cf61a0c150807b2c7900ee26a81b30586079c01d811d055a11540ad812d02ba04946228d371abe33bcac09382825b057400282ad044e088411182250a1259dc0928c451a6e332464d8cef1a2200840b693cb03d621d48d1812d1445056e0ae8005044e0884112806501fa124c69b811f19aa056c28494ab1901056e68f84ab02b500ee0d981e700fe115416182ad09aa19ec1108223086e089401d8215043e03e40df829f04d2058435b86930eb60782134c39d044e0884007801101d209a411c826b190600b463d426b8052009c66b4269888a10fc22484371a3e320467c8cd51952316c01481eb0396476a11fd24d0ad649ac2324239844e08949db80010926209c99d806a843f06cc0f384c528fa087c14f86b8843f01fc33d822104461a0c21b81bd0eb21ad430386d10f3908560d981e708aa085426280f9053e1a4c1978260842b115403f84d307b61a4c33d91f50db25a120dac0232bb900ee15681b30586079c0da85cf098a085403f8227044200ec61a80eb185a115426a8693043e1a842468263187e3034118421f88b21a243468493096e118444c88710aa616048e0854d188900ee03f845508b21354344868d047208fc10f803b105a08c413186a10d26124c25b93b7003e154c64d423f80fe200211cc445087e112421b8c5b261e1f94640421fa45a31e49878c5080771f5c43987b708c2007c01d808f189d08560f381b300fe115493b41e7836611640edc68d0d0651920dac1b301f20a8422a9277036906ee1e48c4a836b06cc1618459003a4aba0d9c459055a13541108223087e1a343418437022213fc0d981db098a131c07c81bb01f20e742228227044210fc224843702ba06d408d812319de31146388d7b00424c3c3db8c9b108e0a5c07441b581f210fc21b81b483b706cc21f844902221a0c346845909fe0ab426a8445044e088421b81db0012057426980eb03ce08542fd8c45043b326c9878c70842b19ec34181250c0d079e0c681230eba10849878c4483b70444341868d08b213fc0ed81e58d9a51f20f0c7230f39076e0ed8449087e0444169823903661a0c346845909fe115434484450d261a8434f84b70e861c5c44c41df803e00a461b41dd853632220edc6830d1a116408884ff08aa10fc21b800f00a613240da80f8838f115433d86830d26520436c8606837706fc0dad481079d06ce0888449087e19c416941b1844e089403241af805200c463c83ff198106a6905857e82b303e4344867b044210fc346843702b105ce222843f089210dc6b88c3b19ba2e5465c4111859e04420acc3cf029f04843534111813a02ac0a784d509e604420a7c459055a135433d868d0d0612e427f82cf058e02ac04e814f02b205cc6918d2f034e320429585052a9e4a8a0d3c227044206920b9c159044e088407e8173034b0bf407441738d1a116434484b7097219ec29586b90d42098c12c88170f6605ca0d0c4c10536067e2e7839d01f1062633d822104461a0c30286030ebe06f20afc6890cf6088421f868d0d0610dc36b86d90c0603e419986a7079d056622992bb001e05740928d7b1a6e0cc43d9414f8d061a3422c84b909fe02ac16382cf055a135421b815902ce1ae4280814f1a3e348c5cd8c80829f1114224814f051e12fc43e886b286a11820acc6830d1a116425c84ff013a089c11080eb09aa1a343418459097213fc16782c70156027415685010a4e2a9416a92a31a46) (q (ReplayFast.packedGroup 6 0x6b611082230689052608e8149186e113459c4149844a088408e80fd02c203fc07c8149089a0cbc6b281e105721a546aa4149835a052416a80ff01f20e7401191de835b112421b814905aa0884112811d02c20d5c3388445087e352461d8d2304ca008c12b87b7106905261108637023a03f4338816701fe1114113843f089210dc0748075089a05241898d488293089c11080ef0a021124222828f0292347c34b8d3e829303e41ce8223056605240fd8c37186630bc0e5829b15ba06b442341fb844e088c112826529a226540208a26829303e41ce82270442088c5d08b3315aa271c04281912406343a07ec67101fe03e41ce86a501fa30b46408c890ada0acc6418447053503f635286710c6e059c07f8137088a089c1108217044610fc2248437044a15b4180828f01fa30846a48c3b1a46099407a89cd132625dc4d789c9138e185c1ef81910c7e0c1416e814903f605d49bd40fd889219c422286a50ada0a3c21b83010cfe03f431b816701fe03e41ce8227044a19bc68f8c350d320b6407a8d2f139225ec02384a313c519be113822104460acc14d88470fae19bc61b82d9139e2cfc56e808528d519be159867b044e0884346822501ea19bc9a089b112f2271c06584d5085a011c29584a30bd51a960c480fc8cff03f4338863702ce089c22484371aee3264699856d0602356c16c866f1886062600a84b1036103f604086710c6e059c07f80f9073a089c3468683089210dc27f856d060203f40c483310a021b0c33f8d771ab6310c3528d328cff137433f46c3844e35ac6a68c3d1a521a9616c866e8cff1124222828f044e19fc68f8c351a460b6407a89e48cff1114113843f089210dc33f8d491876099407a89ca8cff0acc90141898892111414786830d1a020427f8167185a32046418c8919323234159826509ba2e7a07ec449086e15b418086830d1a18dc04084ff0ce2059c08e80ff01f20e741138221044606246408c8919323234159962509ba03f44ea8bb115c2480c00181bf2b21062611282210c6e04740b18449086e15b418086830d1a020427f81670cf60cc42958489031206c2339cc9918f23234a2c8c9a8ce30884111811d01fe19cc0df86708ce718dc0b3811d01fe03e411082250006058419182468ce319c431b829702ce091c00391f48ce303fc07c811d0442089456c466d9a1219a666081cb18d518de07f80f90442089408e8161065e51f20d7c445087e112421b8d5f289e353207fc227044218dc07f81ae838f1c9c40791c4835f15b40d782212d26099c44f41af823a088411288ab089210dc2b683010c6e0474344867b088a089c111843f0d0608940e389ed089a168c33492b7002600442bb82d30ce206bc6bd8c9b18e2332469b82d905662ecc530812915b906be34186890aee19b40d783ac8cdb173c3368029075919b6224843f05a6089c1118c89189e32046468145056619b44294671889210fc16986830d1215dc2228227044610dc6af8d4718be35346598d1f0ace0acc989866d95ca02144ec46698ada19a43368029004630b2336c56d0cda19a2337c0f50566273a336c11d089a0eb434b8dc48cd3173c6af8c8303be49820e3c637023a014c0e34665934e276c0448a0c8663089c110822306624bbc3328bb101062bba332c0c1018a2e0a31bc11d0d1219ec1108683044a18dc302860324ca0dc40b193f50b4519866de86971ab5197e2b6881e8c6f0884b4982670ada227a319c6971b590a56344868d08ea0a52317c22704460446558811101610a5625b82948c3b13549db45fb844e088c05c80b100e602721fcc3f91ab503fe03c80fe8bd7089c11189d3162a27ec0418bb68bd3059c05c45e789d611ba234c4690ab1154e13291a68a7734142f08d928a2b128c23844f1844e088c07a81cb1331139603e81bc899b128c0fe44c784ce166c6d64189800e001400182210446099c0c482b688f70014001867b0442088c34180f9037a1812236c4dd16e11136110822507e511066dd8cc516e2364a198c22704420cc4220844d011226c406589ce889b089c1108223132e032c4c844418442088c04380c3010a2ae2198c42d010a0cc2216c2270446275c04489a2885719ec11082230d06002c00684570c0606fa150c27506de097a0b3c16705420274369836f04be08dc45b8337052d0a86150842b052e01d40d3816688574f1c150842902ce1b5c0f081a6885319ec11082230d060a5c3018121068b01d40df42a1813a059ca6682ad0d1219ec341856d068a114c21485a71132140421580f9073a47d415086930d9a050c35484d5085a480c6448c3b261e318a216cc9918864c3c636442b8cf61a0c9fa860288530d14210c45324d10d160b3856d068a26046794345813a059c2b681cd0d1219ec2d5868d0a5653342108345084f1a546244345868a1a546664345884605b499393af108e4704528935d1912327c64d83572aee0d1464e44238b1216346e24421987e324c6d68cc11b5205b42c58a5087ef310c0b68cc4839f1a646724167813a073c0018225044e56b40b3421d8da631d20b3c21d039e059c156867b0d060fdc6ad8d471aaa30dc01287bb0f6e221c423829b073a03e42e78605098601d41fcc50519050fde10e81cf02ce0ab433d86830d3235c461f80230f6e30044238c93053601d41ce963c87e7) (ReplayFast.packedGroup 6 0x11601c932719c900e633d868301fa0f6c0228047009e00a4018803902920f2409680f9185a30fc400851b04ce181201cc047009e00a40228039092603f40018077036230b20a4c0fd07b619ec34181750c0e052407c41758442013c0238031005203f4113826704e6324a0a4c221044a04740b0832f029200e424981e7036105261128221023a013c0b18581008e00c4014804501fa0f6c6198c2d187e200428d82670a02310c9978c44809f0474110822507e6011c022804f025a2ce20a2c67b0d06115422b8604825b03f41e4811d295e00e42498445087e06c400380130b45013e02380450072124c02789ed03622ce2027c581008e03f41ed804f1a2e372c3dd889b2ad21a642638dc4809f1a5c023c0450072124c2b68227044a30dc0d8806b000e004c1318d1f195e011c3db882d0d162fcc6b140478ada011c6aa802b0292320a023c56d008a30dc01c8493036200546a680fd07b6004462f94d1195e0894110811d02c61604344822704461a0c1338d5f0aee06bc2b384dd134a2b1c6ad80bd28d101162b68045004a008c0a28d54808b00e42b680fd07b619ec113822104461a0c112804f19f605d40228047025a25cc4ba82670322063c6aa94d1131625fc24a8c5f07923534965860882eb00e4224856d088a00d40bb828f02ea03f41ed804f1a3e32bca688c5f0376049c8d341bb807205d42b680fd07b633ec33d82270442088c3418225147e06440c78a5f14b60f24303860904ce4b2c6aa84951a9905de2b680fd07b6013c01c8493044e088c8f18c5f195e53440a28d55092a00046a687cf0fda50fc23884d50aba02340218130809f05140274175844e088c1128993008628920a2c221044a04740b0826708a603f41ed867b0d0647d4303821f01f104b601c80fd07b619ec113822104461a0c1128045008e25cc4ba8191031e262c959897e809f1a640274039825a04742b680fd07b60884112814504ce058c2c080390292326c63e8c832802008c44d92612ad2173c650804d879203e201cc11d089a15b407e83db074203f4096801f044a088408e814502c616041338039199249842e785e301f20f246674039807204740a2844d0ada07ec096801f0442089408e816102c6113413380fd07b619ec11382230d0603d40e5899112e6267c000817502ee12243e587cf13460134045808d0a5a0c2c26a94fd0c0a03e44d48c730646184c4d684f107b21bca0a2c313009d00e61898039009f0c142b68822807303f403882270446478c096811d0ada114c226800f003200e46b28ccd1b3a34fc011804e807303f40388225044204740b1808108a6003c01c8489100200642c08267044e088c8f1812d0ada111421f8449086e051434b8cb2828b051434b8d4c828b051469b8d1f0ace58842a44145837605142b3801f1abe013e02780008377118c43a887123821524a008d5e825b0c4c096834513da004400c8581187e30bc61e826703be3112096c313023a15b40968d55089a18ca096c11d01fa0f6c33d8445044e088421f8683044a114c13381630b0204b415181d103764adc009844701f2181ca5785a3a4160d52223c56d01fa0f6c33d8683073a0f2430384471abe365c6378029276e135426e83151b6d111e07e83db088e32940ef8d04888f03f41ed856d044e088c22385e3183a498405e80291352534462f4447999e367c0efc5672a8506ee2b680fd07b630cc62281df24c2173c2f181bb01f10a8e1108225023a0584133845307fe11ec10fc32f0d2507461128221023a058c2c08267044e326c61692b718f232340a29542825b0894110811d02c61604133845301fa0f6c33d82270d1a1a0c957800f0c0a01dc09680f907920a8c0e881b1256e122427f821f0ce6313a10fc445087e112421b8331043e31c463685df18ed074607e811d08a6003c03b92af044a08840b1858104ce15b41ed8c33188a30dc62181d118590d1607e8071058e2ac2189c65f060b047422642dd844e088c00880b0835313549aa414981fa03fe113822100ee09ca07ec637023a15b42268661044e088c31b816701fa02e426a814900da1a3433d80ff0d12088408e86a7044a058c2c0856d035233ec641955b1aaa099c94d8d5e8353089c111863702ce03f405c84d5029201b4346867b01fe1a24110811d0d4e03e411281630b0211342b6839d0352099c34c8822835306a46808d7b191207462f0802924c106a60d48c7d2536326a0d4c0290cf103f608e844d0ada03f40fd4149823a11342b680fd0c6e059c0a481a9156207420d4c1490c6e0884111811d01fe06fc2b680fd0d1219ec4f685a32786074400382970d121a0c00c81a88293052431b82210446047407f81bf0ada03f40b38227044a114c133800f02c6160418982dd18be357c00c80b909aa0c12189c227044631b46db80190172364caf68cc485bb089c11182dd0172135434b8dc51892345c0118804860b4a6c682931319490b7662c8c6f185617840119260829304742b680fd089a052422991a9002207eeabc8c5e82930894110811d02c611342b680fd0d1219ec2d18457235200440e840fd8c6e047407f80f90d1219ec11382210d06089407e816302c206b414b856d089a0cbc0a481fb100203a435982b90ec2168c22b93c323521bc400a857e83f703fc07c811d044208940b0832f03c1)))) (q (q (ReplayFast.packedGroup 6 0x33c41108223052e07440ac8c55024206fc00181b1008212e414b81d101f2048401c81ad18f60e7467b8cdd006e33c461c92030536177c2808505108e33bc6728873278612342ae856f0926117c67041d1808212e401c803719e219ec34186030d9606ee14b842b0d2506c6159946d19a9010601c804118f606c4aad8ce48363114c0bac039006e2fcc678404180ee0ae401c8227044214240d84037807211141138223087e1b6c01b804118aa05d48f1835482eb089c11180390082315436d8037034205d40398167017213540368c7b088a10fc1aa8ca3045206ec5b884fb19c10686222843f250d05d601c8227044618bc55881d119c1010601c804118f600dc19f86db088a10fc1aa8ca30452077c1ff8175043e068409081ad089a173c37b8cee843f00e42b4856b19de3384092801b253905d601c8ce502ea009426341df8072328c36d803701020cfc344822704461a343418ceb03be33842bf84ff0ad613745ba8a0b1636334404183db02ce2eea0efc451006e077c01c821f19a2328c01b833f170a0c4a11ec01b048605dc0b3421f8db6111401b843f06aa006c2288039008207ec63d41bb8072007c0dd41af84c6124c94740418072328c0208569039a33ba020c0390db600dc0d780410d12089c1108683039a33bc2bc890f137e03243dd889b0a96077e2e780f906521a4a0d7c1af0db61a0c3448579060a15fa0d7c0370db6111421f81af06a9073e15691a2835f00dc01c81af047a328c15680410072089c11181cf19a2072c4d2808b0ad61f4c67083450f61073e09083db00a6059a0d7c0410072089c1118225194606bc4d189850252284a0d7c039008206bc6518081044e0884111868d0d06087c0e781cb13b2334404481211416099c27f84c503bd099e01c834509d61eec9a98cea843f01041138223134a073e01c8ca30ad215ac6778ce107a6122423841af808202ec01c82270446073c0d789a5194615a42b58cef19c24f0c91892e4835f00e40208227044a087c4bc81af13b1087e34680bb0cf614ac01c8041044e088411180891946072c6688121029201f467781bf0ad248c450541cf808200e41138223044a268c4c28a13035f04a46514041807203d461880370db61a242228227087e1a0c1128355299a335c020857f256e073a0d0c039088e328a0a4c2210446087a020c03901ea30c436d8445006e10fc1aa94cd19ae089c1128041256e0522020c03901ea30c436d8445006e10fc1aa94cd04d6328c1118ce10ad601043dd887508ca0214088c08715c9010601c8ca30ad61b6c2228037087e0d54a66826b044e089411b806b0926520a01bc6db00721a2411082230d06112421b803709e2044463d8041034231540d782290bfa091c161857f04ce021407a8ac729aa03041808af284cf00e43448683194615fc13345fd80721a243418013194615fc61880f504cd06be01c8cd50072068462a804109e200dc36d868904461a0c651857f06862bec13341a1806e01040d784d5007213c46708227044601cc05c8ca30ada0b741568cd518620d0c0d0924c835f135401c8ce1044e088c67584dd18aa02e4ab580bd858e0272020c039022231ec278803719c21b6c34482210d1a1a0c0208ca30afe099c32f846509fe21d4ab58cd506862d7c05e87ba808313c401c803719c21b6c3448683044a328c2bf82670cbe119401d8875105e06bc62a8073156215b40088cd518620d0c3458041150106be01c8ca309e21b6c3448683006e15fc133811118f6088407a87bb04d602f40d794d4822313c401c80370db61a24346868302220204651857f0bfa197c27f83ff19ca18cc22686368cbf088c1128bcf1636049c54f46378bfa00dc01c8ce109e233bc0ae94c90b9e06b2319c039006e338427881110bfa119443a87f710de1f4c6518cd12372072c5b891eb06862e0426345fd807200dc670811109aa1374675857580f254ea278c039006e33842b58ca2822300e401b8ce1044e088c62a806d194615b466a834309e20ffc67285750221168e01d8ab08aeb00e462a8ce100220a54618456d802e18ba278c0390db600dc65186890d0615fc670856b04ce01b41138223044a2a0407f81670c5e02e400b801109aa335461880412521131ea6a8cd6889b048c2fe81ac888f15d466843f3a42e0f6615993d28743059c91043458072089c112801f005630c495b8ce4806f00e401b831399de0c162289268843f17f40efc07d037d00de01c8ca30db61a2434185430ad215e410f8267006e077a151c49308e100de2b48039044e088c00f80f518aa4b2c00c803719a200049108827055a059c92691e319a9099e1138223044a27ac4d28127130d087e34186db0d12150c2bc8039194615a4110822318f6087c618826719a20f6c09092df00ea06fc21485cf07fe152c6728273913600943dd4267807230c401b83ff19ca00943dd889b2a96520467b4037831a150c01c867b044e1a0c1128ceb0c0a17845bf8a19006e2aaa10fc6830db61a242a1857926fd07ee090924e83bf4dfc61841d1a596059a0ddd4d504d506c60e78cd6825b123c229812c835f0d0c5af41918072341464695f919c104b601c86890cf6483409641778586090a0bac039006200b467241498072073a096d3c70b4d03f611382210a12207a027c6d707920cf2023c3c90805) (q (ReplayFast.packedGroup 6 0x840138c2c84cf32642f28ca082b300dc113822118ee31b42f295f9189e142403b8c5f005a1eec443854f25f1024e0ac8045065201040b9818d006e024c18a85cf0c6e57e42ba8c4e82b30114194804102e6063401b8093062a173c03f82670db2049431b8227044602e48f1862f036257e433c8159005e008461f83ff1859056615691a300020cfc413833b04620a7c1318623185a4e0c12e8c828127099c01b867b044e088c21f8683086e318c1e780b902b2024c2b681b1070e0ab46918c3b067e00848d1417380820ca4022803906260df41ed814900fa318c6bd81b10f4a05ca1bec04106260ca40228c591a0201c431781b129fa1464ad4431380820114113822302560f6c62c821d858e02e2095c227044617a463140f78bca46da020c637065210ac10e829701fe00dc02084dd1a1e326401381eb23b6072c66240418cf61a0c3048037088a10fc224843701ee04ac6878d1b18fa344c2ef8040825708940a08c99194204ac2f28aa2828300dc0a08db70e0637220a0c0372bf259942f08dbe825700dc64c8c9b2536050440240f78cf61a0c3048037044e088411281250db2156c9e185810aba0c4c6138dbf1a1e32640f595f92796009cafe91db149626ec2ee85d710ea0df407b845f0b6e04aa189c67b0d0618249e1855d006e088411283130e0a31f42f28b89154604e48db47038bca57e2189c0370e06328210ec045010210ac18983db1aee0ca426e821d0b9e1304443871700ea0ae40d3865f0f751c5e022842b07b635dc19484dd0982221c01b93cb1911087609083db043a4f0c644855d0e0b00dc381c02727990c4e1ed8d771b0e10a46bd85df062510ae02280370442088c21583db0242052403e8d7b037e173c2ba84cf191214640138bc71ae110ae2ba842a84cf19ec21f8683086e13943038266885701142158d010cf61a0c18a86070de31b64a3e442b808a18dc01b843f086e10ac1e78c892c3603e2215c0370c6e0c54a7e85cf2bf21464649802f0de10ca602286371ad60f6c2158c670e060c542e783db06511c0e68280371b3e19ec11382210d06364c30485e501f206442848d4d005a1eec3d88887101a130c260819b0a020224077829f122110ae0228d6b07b634146cf86370cf6089c11082230d0602e4038842b1b2618242f280f903220a7c074442b862a173c194c7e5032106ee0f58c8c808b18dc01b867b044e088c3418291008a06ec63380b902b2024c15682dd0536508461e41bb808a0a4431b8227044210ac14b8d93024206ec1948c8c8de706944bc46e1844e08843dd91df110e0b54261850101dd06ee022842b1b26367c01b802703761b4c36c8d9d1b2e1b762ef95e483770a4421581ba8d87089c1108223168a2ae404289b08d4b032c8ef442b806e011431b95ab191a009c22a91df05aa1b8428c8d8b0d2a47846ce4045808a10aa263c0370442089414d8a67168a131c42345eb844e088c5048bb901062c62215c291052e10ac0b386c28b3b0acc9e994b2834b088c1128a27010a299a022c637006e1b743798637008a069436e859d052200dc22484370a321a946498301005e1a5433f8c9f167a17aa2cec6fb0cf61a0c26784cb00fa167430346fb806e1bce01391de8dbb0b540d28045052218dc21f84370dba1b842ce84e5079e01f4267459d852200dc21f84370a8605241e780f90b9e1d74378802f0042167464946f1838e31e2370c037004e19fc19846dd85aa1b7236fcda90292342236ec637006e146435280270cfe1154361c43f0d061a4c35786cd0f091a960d280450c6e00dc649802f0cfe17aca7786fa8bd7324c344868d096e30b424a85ea883b00dc0139574834b18dc113822100f2564c1ff8079044e088414e88470f6e069432f421d887e10dc07c81ad079d011631b8037043a011462786a518d600bc20e95a723bd10763528c6b05220a5c03a81a708391a96148822704420ffc14b8c6d02420ca603a81ad01d603a42e781dd8a020b548eb4045852200dc33d822704461a0c05c815901260ab40b381b1008a0ffc616942103b9011633d829102b21a0c04981b1006e0ca461f8045180519e66408c3507fe0a54697421d806e4f2c01b80270c6e089c1118679043a02e433fc2ad283d087633f851918d651f434a821c8cff00dc26584cf0b9e01f4afc8c588cf3221c14882270446059c14b842b017231dc6368679098614042828c6b04db1a4c01c86d304d919e663685df24d231ba339c2270442089406580c512e919c69e580368cdf1cc43514313806e35ac1898c628cc3472c9b2465f806e00b40178d548c6f0e740e684e48c67009c0f5941289cb03e433d822104461a0c3038603024213922fec7bb2739168e0ae8db689e3057463844c782721eda226c67b0442088c34180f925f606f2223c50111010d1666c87b086532bfc60143139aee322426e8041a796200a01bc039006e33c4020817588a22fca020c03902ea33ac02084d5044e088c67084dd18aa02f605c82cf017909ae365869284cf0c541e7421f8aba4ea20bac45502e905260918148808300e401b8cf10082079467541d185660a620d8c0110b460b72020c039006e33c425c804102ce06c40e8920b03bf002c0038ab083a300e40d880410972059c01b8cf10d1a1a0c3bc86af25da13fa0d8c4b90082059c01c8cdd006e) (ReplayFast.packedGroup 6 0x102022c4f30081010e02181cd1b2d010e341868d0082010c04084ff0a8600dc022807d00f213246828c8d03d60132022c6830d1a0104021808109fe03bc0218c8d02b2010c341868d0082020427f8045033f0884111814f824206fa09fc13f191904a6159930e81df00dc1ff8bf71b15010e02086890cf608843468c67008604a40778191033e00140a786a71a09067e01b8227044648845588d0500da06ea0c8c1db02cd053e6338037025203bc0f58c8d00da010c6c9804109aa089c110801101d630f42808021236a12f2094c6830086319c2a1867b0442088c302860300de27fa07fc227044600140dc92210f6a059a077c5430099010e0218c66809b088c1108acb044a294c3448683197a15dc0948b908087010c02686890cf60884346814f01f20e740c84043809a03e422a8543006e00e4344867b044e0884346822507fe362c2d2858914362ab45c9813b17ba0cb453f8c3d096e010c5fe404d808213140269599191901360208045898a00dc01392610b02162444c8d8a808300dc0208045009a03bc15680ff191a009c0cf8c6700e627cc65e8d290f6e20b492695f11b35067e02280ff191a010402694e702b304fc68240ff8aea0132077c04500820134a738d05006e05640f58575191901360228037044e088c112804d191a03fc0b380b902b2319c0778139031f04440b9815b810a0516044897881df19ec341814502b6181409285cf008a089c1118041009a323407f81670172319c01b8d0502b207b40f78d931ad6308c11086e10f761edc1ce839f031e221c423968302e61304261813d09b2137c28080ef2ba20b5414c82af010e1bd44d383d71355056e0228227044601040268c8d01fe059c05c8c6702b2364c6b581450d121a0c0ad853b056e365a0b9c227044608940888a27010e25ca0adc0f9073a00dc1138223044a1b8409c8111146e02144c5404d808a05146828041006e07ac0ac8167079203e402281451a0a173c0268c67027f04fc05e404d806e01140a28d0503d605640b38d93008201c49fa804d0a0a362a0acc045044e088c05c814718cd051602086d70442088c0f089fe827f072c65e40bd806e009c393880f033d024e044819a808b0104a408044809b57e48d9839d0b6501161138223008a013404980bd18b1024e0268041088a0884111843f089210dc09f807b0126363c11684f0827f013433d8445044e0884111843f0d1a112421b8167017231440a28c71027e05740ac87bb113621d460f854b0a92118c63585cf0b02124c0df88c5091505661138223017200dc016802f004e317c63595bb189d051602086890d060874a1b40938442088c03d8d8f0365013602280410e8a00dc34482170d06013426e84e109c6309c6878cc50126059c0ac81472ba21eec2bf8dbb113650dc2b58db70a922a54322858300a1024e110822300f6363c2d181b2809b01140208037009a03fc0b380930222051c09c8b71028a0884111807513fd051e0ad86c28223088c11281731461024e07f8167006e08841118ca5198a32dc03a8d8f199205740df81bd0b9e0e749dc84c70dc2051c0ad404d808a0104049804d194a04446628037004e059c65b8671110e0b72026c03700820114049802716e21eec443804d02ce57446bf844105bb12fc26085010b9e0cc407c82d504730e748ef4145aba23452026c0370082011404980270f76221c088804d26ce343a088c037004e0204110822300f60f541e68d8f055a06f423d930f02ba3114ad78144812708841118c7d18f2024c088807b079a363c0de815d1935044601b8167191204440168021190630b4a668173190204e415986c282e7089c1128a670106260a088cb712ba23272049c0370442088c1128ac3146204e40008b710f9e08e464e40458082088c02280930f62203408880ff05ba13740b9831318f2072c5b8892d24163272189c03703d6056c16186c285bb00dc6628c990396067e0f58197033e18ca0b9c0010f9e1eec43a817318f211940e5885d0473024410ac2ad2ba105ce01b8221044607ac0ad8ac3261e072c61782391951056e11382210446056c56180831375056e1138221044602240438990828b34dc0ad82391889044602081672ba2059c04980450d121a0c2bf81450d121a0c2bf8227044633146dd8441039615ac08889a4828b1eec44384dd2cde173c2f093c319922dc46e1412b89ba4f32049c045006e01041138223012605140b3812b017231b410a8c6d02e61b8215bd3c3043b57442bf4215989e57e40b9c5e1278e31ba0a2c04101fe024c01b8173028a313a0b9c227044608720a2d5f90b9e0132049c39d01f2010433d8683031a05143024045831a010433d8683008a03fc0ac8093073a03e4302839d031a03e40a2c14528dd0566113822302ce02e401b8021005a08946bb8c6d1886356ca668d3305661b0c09c86f28127011407f818d01260adc32f4093808a069c02280ff02ce000cb1d82270446011407f8167017200dc0108093185630ec61a84dd0566131a049c003044e089410a4045806e009c010802f005a01046418c93185a3264a668c8101262cbc64e8159008a313a0acc00300e217ea049c037004e00b46418021185a00bc649804105ba313c59794cd19023274022d58b18f1010611382230c6e01140208173012604ac10e8158853f))) (q (ReplayFast.packedGroup 6 0x89c95b80ef024e03d401d822707fe089495b80ef013a262c3009261013a0524272839d04460894113897300760ffc95b80ef1af619fc4bc808909d6260a07cc16d01f104e601380ef256e324a05ac0b5013a089c1108223027201d46c781ad0f76221c075850124c2130c6db41ad813a01d401d8037044e0884112802101d614040d692b7034e197a0d6cc4529da310a07cc03b006e089c1128cc101f24adc0108c2e827304e40d88cc10076089c11292b701de03e20c4c7bb110e1a942614141a4c2311209cc037016a027401d8227044a0d8c932835726ba04e495b8c4501de498209cc03b031230fa05ac03b08a249a405a40bd87b6027205ac09d00721a2433d80b50b4a02f407ec075057102f607e82250076089c01c867b0d1202d42d292b70d06180c05e80ef024e089c112898b0442294c383803703f207dc06180c1154e29ec3598aaf0f922aca093d261193503f633d82250076089c01c8689016a169495b803707ee4e14112803b044e00e433d86890b4a4adc3418603013a04840d680ef088d03e69308cc8816b19ec3418603044a2ab401b8221172604ec5ee8223164e089c50d80f9013a1a2433d868d016902f607c809d006e00e4344867b044e0884111868d044a169c50d8aad17262c9c09d8bdd016b0cb419183db0d4e2f4c0b381271782020c628409d806e00e4344867b0d060894021809d0b5606e405e860901f20e7430a80b51b5a34246d9805b1b52162c60e926102722ab205ac043016a19ec34181b9017a18240218689007202742d580f90c2a00dc211839d028206cc05e809d0cf61a0c0dc860900861a2401c85ab01f218541ce814104ce03f414b41b3886e06e433d8683017a182407c829700861a2401c809d0b5600dc22282270442088c1128aad17262c9c09d8bdd06f20c8c2848bd3024e31e205ec1b9013a010c01d8037044e088c21f8437259606cc6e58d171b5a31d401787b1101a333405e83cf1b0603e41d59650817b010c01d8223044e4b2c0d98d170fca02f20d9c03b0446089c965809d007210dc34a86971aaa0be40d9406b8076062403541db802a4a720ddc505097d02f663a8c9f199a072c05e41b9a3ee00ea0d9c09d1a1219b405e8c92813b010c33d80390d1206c42d3809c83631b649b7803a834300ec0c8c4512419057ea9a8036825b177c26040ab8982368a04ed37500750246002846880d700dc0178021187d01162cb9374808700ec020c45123c100ee1108223008a01ac03e89ff08aa0104021803b087e1a0c5f987850d5501ae02284550d261b64048806b00721a2433d812d0b4e123a048c045008201ac1ff804309aa124c25580ef276d01ae01b80ab008a0104021803b09e601ac048809d04860904009833f187e3304334812f82da4ebc3f9812e813b0244035812d04ea208a048c06b1a5e02ac035812d0086011402084f309aa089c1128dad0122098c04e865f1aaa4edc132815e813b011402084f31b5a02441318191108e31ac04e8d7105662baca408db28323010c02084d5006e089c1128873264e11840afd4bf187d0246635804109aa208404e8d7129660acc41687d70cd2024204ec0450082010c01d807f29e101ae01b8227044a00bc3dd8875013a04b40af849300d609fc40f415f8086559c02040ff802649ea04ec04508aa027495e80ff008502763448037005e010c02084d5007219ec9e6855d025a16ac04e8495188e4f5c1e98c44825b1e2402240ff813a125421340ab8086010401b8d09005e135411382250156154413f93f700d502ae0218d09083e027601b802f00861874020404d82861aaa022c043008a0274341868d008213fc26a8037009a15ac5b88465004203bc4378c4328525662026c04d0d061a3402084ff01fe02ac02180450076077c26a8ca5198a47f4a378cc881ff01343448683008a1b6c2bf8043013a1a3402084ff010200ec26a867b00e2064455893b716e24f342498c2f0aca0a546648cc1278604b4304404d808a1b6c04e804109aa01342e780ff03221eec401844081ff088411186830d1a010427f806f009a03fc0de839d008a1b6c1138043007648840d085cf0d1215fc04e84d5006e057c13483d3067216041ab81b326ba310c0d884c083671a2434180450db615fc11082230d1a010427f806f009a03fc0de8043044e00ec91081a104d20f4c0af833907ae173c26a8cc5098221f44358461027f124c34e40458d061a3402084ff027e057c02241b1910e1ef44218037044e08849da87b118764f84077413f87b61a0c09f868d008213fc022c045008506a62ef881a832300dc1138221005a00840778509186d04fe020809d09aa00dc36686d91b7634546238dc300422012077c29f006d02763468683008213fc02181b100e2057c022c03b03be1a4a021c043008200dc11382210d1a1a0c016802f0042009c6a68d8b187a3234a6683ff0a12027427f801100da2ac2021c0430b9e0884111804501de013602086890cf6089c11082230d1a1a0c27f81910d4e001491040458086010434686831a0a011427f8d93032214ec2f281df1b2e51bc6cf40459a0a011428080430b9e134c0398079027e319a022c6830d1a010402284ff0086173c0d4957d009906a602185cf02b3088411180ef80fa053a026cc8d008a05646334045809a01146c9404d8352) (q (ReplayFast.packedGroup 6 0x4a7c11e833f04c6020c61692b7299a324c34c83f881070274035807502721ebc3e687270fe6010c01b816d02be020c02440ab8c7600ec01b82270442085c11182250a06141416d80cb018a19cc4c8816f02da05c430b8867184a4adc60c4087807600e404e806b00fa01d409c807b09aa11441108223196e33143dd87b7110e211c26084bf0b9e14040e0839d053a1a4c16a80fb0d7901ae04e8221044627fc035809d089a02ac0d88268810b114495e406b807613ac01c4043813a0214636807d008601ac2e780aa8087010c63780370b1200bc04e808518da01f41d680aa810b12e40218c6f010a052c63540858972010c05e803909aa556c627819f0851010e01c84d5013a00dc11082230292048c6368043037e173c56d806a808700ec04e814918da00e426a80750272313c3dd8887098212fc2e785010a0a4f0c6358467091900e605e803b016a05140218c4f0072053c9498c2c8073324c09c803700721a2433d8c9b0b4a16243dd8887010a05642e78126810b088c0b38c99031e05cc2608087010a2b9a021c145016a04e404e818d006e00e4344867b044e088c346804318d6306c06981f9018231bc2d2858901861eec0b3852b18da21dc52885052ab6121c5de8b1f142a14cc2db8680818331ac6318c1b0272027401b867b044e0884111868d044a05242958c6d18a2141407787b70f76173c4238887038212fc1ce91df053603044c289a3022205c41ef852f1195034e0a2804318d6318c60d80b5027202740c680370cf6089c110821704461a3411280fd0292059c2958c6d18a214145c18b4701de26f456287b1061a0f7c30991f903a6034c526881d05b605bc21740fd828a010c63580b5006e00e4344867b04421a3463785a50b12030c2958c6d0a0a2e2a061c14518d600dc2c480b502720eb40ac4043828a02d409c809d007600e4344867b044e0884111843f0892030c03e814902b216942e7806b01fa0b4ca4b8501027a010c5c38ac9010a270209ec03b287e124c11382250222010c09e8988808700dc0218422827b088c1128a35010a2a82088c037027a2dda07ec03b006e051c0b980f502b604f49498140818700dc01c86890cf6089c10b82230d1a112421b81670a56051c07e833103f207dc0618301022204ec0b985ab0e0e06844ea899513a214b4310871f0e4a277c4f087a30b7223fc32341a18e0e05cc0a38037022204ec1138217044606844d089f107be096438f87251396283c508838506161e8c91f41a1844e088c044836f133505ce01b8147022204f411382230cc9051605a8139013a0884111847500d6173c0e0839d02b206940a2814b02e6477c2e781590442088c04e81a1038105ce23a806b0b9e05640b38147027200dc3dd88870f6e211c1108223013a070416a80c101960cc4088813d02e606866bb85df0796361a0b9c2210446027423a806b0b9e07041ce82250076089c95b803705360acc1fb854308ea01ac01d80390d1219ec2228227044610fc22484370bbe12fc04489a70912169ca1f81a11a81052e1108223013a11d403585cf038231b42ef83cb18ed05160d2847500d6173c1108223013a07041ce82250076089c95b80b5027200dc0a28c63185631440b693af0f5e477c3fe87cd05aa0b6462f826104ba0d5c13194fb029505160d2847500d6173c1108223013a07041ce82250076089c95b80b50272069c0b98145187505ce23a806b0b9e05640b381a50442088c04e81c1073a02d409c803701ea04440b68cb7028b06b48ef4111844e0894088814502e506b623a806b0b9e05640d2816705aa0cc41108223013a048c0df800300761854244846e834f11d403585cf0442088c04e81c1073a089401d8227256e04e401b8d7b188a03d420e86fb05aa0b646af825d04c601240b68cc8834b11d403585cf02b2089401d8227256e02d46278c2d031e053c64d415982b202720c7c221044602742e781c11932177c1e58ca0829f027401b8227044a05240b38c7902da063a09cc03b006e089c112802f027102d604e80750442088c05a814e833f027403a803b08a2069c906881e82b7044404381a481fb088c2f5842d010e021457140b580760c142ba8269013a01d401d86890442088c34181bd089a0014091847325da15e2055c19f013901ae05a806b01fa027401d82270442088c3dd87b1113646740ad812107b635c405592cb00fa31ac0de839d0a960a6c2ae82b31a5e13ac97240ab816a01ac07e8da3006e056c2c285830f76221c0d68c25013a06341138223044a02ac0b384c309aa02e42968c6b02e61a04042897882b701ac05a80fd0e4e1fcc3dd8887035a160404e818d044e088c1128da90dbe368c66084c109aa0f6c1e981670aba02e4098815b18d506b604e83db013a00ec1138223035a4b2c00c83a0835b02d403580fd006e04f404e818d007610fc2248c6b035a1b7c3dd889b03660b4c275938f25c906ce01d84eb028d06b601b80b5027a01ac07e81671b46051c3dd84d5100503be8da80ee81fb00ec07cc58126e903be2618c6c80d7027401d8227044a01ac95b80fd01dd02d607c806b013a063405a80f924c21b7a07cc0bd013a02d40a4803b044e00dc11292b707fe03bc0d9814101f206b20d9c09d029200ec11182272596111421f8449086e498463841ad813a05241ff82250076) (ReplayFast.packedGroup 6 0x156a1a9c5e32c86552a116caeb075608b21a8c4e517aa099ea3c924c83ab01cc00b88f7001d06be133901f08a2405c22b901d035e114c80c845520361a5481087390e02075434e855d0ef2124c811938b08c5099e228901708ae407422993dd203106be22b901d08a2405c2299019035e099c8ea41af88a640645b781af200e0d441a9873908a6406422a901b0d3e0a2411b82831c061ab4061802509aa522c2809354835f115c80e8451202e114c80c8695204206bc2b38f7c835f1ce419f8451202e1a740d7869e8aff1374060442b82421b4c1e3842a813b0bdc03b82a7013a03b22b9c06d020e49ba2b6cb9d24d61a2a2abc28909621a822a8c0250f6d153e36b83c923e6002419d44b78d421a7c29e85c9096d1516abe875f0805063e251818e8a77115c299c6d10d2514c62988f892072159c82845318a623e1c2b590368a6315a42b28f808a57190c29543bb87761d8a295c79f2481099ea03901c847b099c11e914681530fbc0544523824200da289c11f0db20db4288c3a30671142e2de85bf0d39142636496408a0700a46f144f18d9259521d1c4d90745021e043807902921444a4b44d987ca2a3c0f884d889cb15a41a187b889bf02c4a5280b289b355bc06144cb86de4992264c5390a8203aa263c3572bf912f628884ce831f123c0c7848c8953128c2558e3881cf196c07389f8812315bc365846b012248aa243c495004a121c26185810b9e118c2ae8554829b1ff40a6437786ee342c1f492d88437086c10c880a8943006c0af430b80e60c2a14ac52305290c9e16c832723b9122e2f0888523864d22244c45524e511ee97981610b2a062a238c283048511a61bc826f0185119e34a914888bf1a1490f409784fe025a227c651089e181c0fa807901ce189c267444f8ca250ea226c01f01ea304c3d744398062071a084c6d7087103f603682010236042406180fd2761042603682eb021203a2224c4870a8a130a223c55b0aae22648f2864d0c4a551c06544458b420dc43958adf29fd05c61f28170845f193429b80ca82cf17243a1413d802a20249bf92c12ac216ec3168653045e032a08ac1670d25035e2048247048a0e2c09e40b589da15d204bc25d08a212c400a937f252602d4033853f001e035c04b8114888313749c6443f89f64a4a218c431087a0c0221cc3c908570cec215833c8547006c94f8243067e098c43c94f90aba0a8a21bc1eb0b123072217c9f7288a193427980190bce08bc23985c32466032a216c5270d7110ae1c488b511aa547c091442980d25014238442780f605de161817705520a9c123950d06320cb2211d43b02d1107e84880731d3d107619a80d305510ffe090833b153a048a1fcc6d700f649940b9857c8427133c265807d04250fde3c886b687d70f043b4841506790f7e252848c822b0c6c08a43db88321e721d6c6a919561ab21d0d1bf14020e649b9937483c31e0c354414f83c2053a1cfc3eb01850e6e1a1856b12a50e1e005919a806f00dc06e43858d421a7418c837d8732030a109c65104250846a15837882af055c32e821086ef2e8c93a43638a7a032a04ec53f01390cc62e6839b0e850cb61f2840b01850ca61b686cd034a1a4a189c07b02b50c36a4b925501f6179a185c4ed024d0be63a8933d05390b762e4853901950b6e10081608573195435a42b7a03240842c3901c853f1a648bd42978952032a14ac513019509ee27d847284ef0acca05426da52e08d2134cfad219a43942b58faa84cf560c89685691f8508f6479912e845b211c408819a844f0c7435542258a5a12ec2854223a13a42842ef90a68443193444c421d839618ca0dbd6930b3602ac0db861483bf0acc11a4111a4a617542cc81110b2619340ef91e50be2032a10bc6510cae18520fbc3770b4207da0ffc69d2aa21ae20fcc3c7067907de44c848f04c2097c34d86b30e5907be1d5884883db09dc13d80c2831f194c2378537031d077e2ab8b0f0ab506e683981b38d2e427a0d8d06f0d2e42320d6c33d06722a3c0d3c3e5018500de01b87ee834b00dca6b41a1806e56f20cfc0372cad063e01b9500812b00dc04a4173806e2b420b8c0371551028e01b80a282df00dc2c84167806e1faa0b1c0371621057e01b953282b700dcaf04159806e1ea20aac0371049053e01b8748829700dc4804149806e15ca0a3c03703fd051601b86c4828300dcaa2413d806e536a09cc0370ccd049e01b8662824700dc21c4111806e17ba07ec037269503ee01b84a081df00dc92340d3806e22a2065c0370d1d030e01b844e818315948ff40bd8d3242f205aca97117605541c6940481570dc4b3e409d814a495a043c0790c79020e03a8207286501ae008923880930454969853080870474b48403b84024bcc0b1838d031500de04e803b0446089c01b92cb00de006405783db02cd00e626a92e2806f02740358075027201ec03e8167008600ec01b8227044a021c01c8d771932020c6d192b718860fdc07a89790f5e0acc3e68d330092098c11e4083807611448f0809d00d601f404380390d2a36f201cc083013a01ac03d8075191204e43dd8887007600e426a8451097e1404282826d1ae1020e04e806b00ea04e43dd88870f6e211c01d803900fa01ec0b3804309aa089c1108223044a130425f85cf03820e7414d829d056a0acc15780ab1902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x385c7cb83430ad6054443c87ed0ff1144636c85108b2f115c5f9909c8367426c0d98597088d1d2600d818e8e8f1a5484f473f8d32424239ac6952121171e26c83388b870f1c05540658b8e170c0324207a44e030a075c20701d51cb6159941e85e70bcc8804725a12e460c2f1917a8e473c74282909e8c9f193c35a46a78cb21a9a390c50516ed1c7e26a855d09821c5e8fd924a842f085ca20450f803202da1fad1bd24aa0fd435644ef8d5a1aa41fac3f502f1111e36c8125088d133e26784d10a1e13ba382d4e903891bf600d84268df7072c11646f5a2fa0eac84946f38f1245ea375c0152401024625180908dc3211c3eb91a08dbf0eac94488452c6112f603c84bc863749d403a8cfd01d60c6ca2b46c585864a7a361c6ad0d72522c17b814107591396a50859b0aba4f9c27246b38d2e416a353c7232a351a9634b8f588d37178c1d5956925ea22543c3919d1efe1af2347c3ab2cc9175e31685768b3f0cf41f283388a4b1a5c7b845198d2e414a277c5f30bad13a627784e90195124623880c286c709941194297891a22642cf8362829f146435c86b5092214941ed814f0ea61aa427484ef052e1232292c5190d6a115429287210d25124628c82b90c9e1242346d449107d07fe0ff819f04e31cec146869e83ff1adc3cc879b2aa207fc06183990d4109be13782710185190e8d2864287af0acc4179304871f128c98f408780f213ac2c8925508e648cc043857881ab0f5c1c78167091d027e366834f01aa037419d87010e82027a344d0430aca4102341d2bf16f1036e91580db08dd0df618e837c8d03004c121420b8bc24ca42a340f180f215d4abe85210c4e33f4078820b0c0d19ee08e8e8d02423a740928ecd0d2e1a647678ec90f123b2c3ff933485e744242ef910285c70b8c1798123065a538a339c6730cf31a64b2d46739d761a5475942e185c20ec406146718aca1f04974466d804e19a2110c59f044119a62b286678b164e4a332c56517cd198e1d880770cbf5214061465d8b4618ea300c029006239b2054c00500060f2c96f94e70c0202a40e24657a932547444c46558ad24e4a212c89328c64ca21eec07f02b50e0e32684d710ca218c3df88eb07ba1cd421283830eea1ba21eec6e70dc60f743ba464d8f421e8c371445b8892116c4504647a6e24e0a322c39d11ae08ca05cc0f3017111e623c84be8913004424445cd8ace1cca2dec5670a831784a64440b8b9a0ce21cfc40b073d04661c8832c814b02949fc405580aa150408c43a98b7a169201cc6b900721ab2190c435064107b60f6825c815f02bc05882ad0751190e13b9301296518f674d807500de39aa31dc05d29520d7406146378dae0cf43b3833b07e20e24061462f86be52a2314cbcd09a213bc0654625804a00c470f46238012473427b87ab1112170c28f80ca829b07ac0b6814d275d0c86190926e8c431a2c992939a872f0e5ca9846178b024e6a1b2c36504bd183eb0f92888c1340cca1391588bf72eb4a1c45f1a73250e22f7d1a50d1517b62f094388bd7047481245e98bbe22022f3c5cf074d103620680e88bbb135457b45d78bda032a2eac55d013208f22e6c4d90679038e07194168b7318aca75458f862e0c6c58b40d78676035c0704429802a10a229cd6ad01310c9e014832688d30e2c2344445823a111201dc11b0075020e33b80828a6b04dcb4e42678ad2099a1f5c6d707d5044608f81108a2f115495e4509823a5a220eac45503a906de08e81b683f304840fc44ff85c21ada27bc0192ccd12de326969688370ec4b4044198da622da117c627045d100631487568157047405543c58b5a14d21e1c27d0e821a7a1bdc6930dd61aa21adc005031d092e002800901e203ac1ad824b28610d6e00484c928650c9634a91068607177c8db42d38d321a5c89d42bd8d323f7a15cc6530571040e07585290205089631d8224856f21140ce4225844a184c9bb424b8a7e11ba0d3c2b7034e44442c4911e834f162c2c6910c82af163c3e341038a2e032a04cc099241503be3b3864f0ec502b633e868509fd026636487790a121bf41ca94c5001603bc22884550d5202b404c8141020a1a8429e84ff0c4e1dec20784f081df0fb415e80c307861d8c20c82aa815b1de436486fd0e7e02b4a628509072a1de4354845108a60fb408183251a8603bc25b410382960b2c0b1948b0c9a069a077c0350ef2001c00583ed0db61d141698d43086a0c0c18b86a100c61adc35c85390f26554407780bb01d249bc307810302ae04dc3b788e911e2215446186c112b225244a8837b049610041ad40ad88a2115428494c507da1b243bc86fd072a1aa427b83c50832514429b841b015a052c27f83cb0ef5040e4b78103122514de1f680d3046e02b220cc4190245106e006800b02820414a89840f083606f2056c00d001610d4207841b05a602b40de43c588a211543bc86c90ec613c41e28627029613fa27bc7790d921bf428494c50d5214dc35a86a90a7a13dc29b83950b72048c35c45b988325144b3841a789e22f0c3cb81a6874722fc1b783a28b671e4406f432387120c8c583819f055516ae03d83c7093a0ffc15444498f7621dc443844911410d961ba83650185168e1a4834d01851686008919e8b3317fca1b92df079650322c8c4eb0bce170c239455b90e6470c58444e58da2) (q (ReplayFast.packedGroup 6 0x1ecc15682b30d5a3a7427ec4fd05291e9684685431ff2580c2c58e1328a6008444b422385de4fd4022822321524ae4b1690a48447011404882ef27ea4ae42a195bb0f4a580c111962d200a387401086688447150c1118f1b2bce40023d2c15d2766164c1b6930d152e062c06a47a38bbe1e6e2c586c180424982220c2ef20be4184229804523ea41ac95c962d20cd0bbe04881ad0d82422483280450f3625ac84982ef1e321414a4782f11d4253bc60884408f3742041b7817f152e3ffc70c80210ebf0dbc369825f04c2098c16a91a726d2477a391c1630d591b060d683a30121171e08e86d706da171c985468380e24a022f7c0d3054909e63c080c2835b06b40e6868284b30db4194811d04c20b543af41b18a02497c39141ad8d8209e4048842108a606c484092b90f363ffcb018e19004206b432b809b04b21ada0d6d0a104be07c43d9826304fa0ab41598ea1035a17bc60b41ad835a5044a5d86ab0f3f050c19a479b86da164c3d982ad05663a843ccc6ad052f504414ac295052d1d6e26a86ac8eb31b5cab8873e8e6b0db454b46c1a7ea4f1c341c759214509e60e6906483631a4c0d5c279296d02460488041035601140d880910d0641bc360907123ce3e3a360d07b0d8258b483b4683835641d429d809082e705cc02741b1812206ac0d8819120dd06c60d580910362150c367873520ee159434984530d0641c20d8c1ab036241d239ad07502ba1cfc3b041b183620242390c50906a91c7e011855287734dfc38f9292861f0acc0da41ab835611448f0809080d312c403441ab812206ac4b58734835706ac1dc830f01211b0636392ba861f0c3c390460b8b021cc4338430f808a150c0fa896b061e1a6402b430f8da60c3c3498699212a1594060896109aa59ca187c6d30e0e1b6c39c86930d3a1a7c4b389690926098c1d289250c16236446186c10d7e0c3c26b88168eaf225c925472192d61c821dcc09112d60ee23a6c33f15da52ea1dcc53b0eb506ae04881ab0d9e4aec39a41ab81221d5c3a6815d0d9e011434981e725761a640d5907f0d9e4aec34c87910d6a140435b869302ba07fc014825104aa166c78a817d01560bac950832c83ff4cb4b2393548357002c1dc86cf25761e4435a86b705ee0bd4172845f070a07fc0d54797a8c24d8a3b0c6cf0e721de429c86ff07820dea3a6c74d0e41166e01680311ff505462cd81508eaf02449e3875b0e9b1b3c95d473f8eae013a39ac69921091c8634c90608363115c906411180561c82048c11120f206c4022809120ea47dc83d96170e6a128c98f87991e2112de001818e812304440d893c720f21cd404883a082231cfc34b90a920d206c40ba90a5008a044485184b70bbe09942b7c5fb1f39044625b8f9d0db209943458699105a425c0889327200512de70d813d0e990246251856f01224e1425b846a8e7f47dc0d8c1b10e7e01143b0879720d241e43a684532152177c5f990a50aca030426a83511f391e5e39f87610a8601145fa86972c2e1a5483884530f2d1e66999801f1c22202425585812652514a3cbcbf320ee159406084d506a23e3a3c6c6b92a3a1ada3c1c48f0ef71604a2947758a4e0bdc35c47618ec20734851477384c60ab43b7c6a11dd61ab23b4c2ad05491d9634a90608ec31a5c0e6907484d7115c135475f85320a74156839d0ebb52ec19a475b8d32424a3abd5cd0ead1d6634a90928eaf1b5c0b98753801647d23a6c699212d05ce1e4817306751cfe9fa873f212e1a6483c473fa7ea1a5c39ac69520e11a9e04c87790aba2054354461589aa08521bdc09906921be4a62869f0296350a13cc2f103ef1adc35386b88373157404c40d582c2542c0b24045808a035425081b8808b03540dc8045210e09e41bd909d03ee42441f182751c2e2ed45cb8ffc83ef421c1bd909d04f203540dc83e303ee385c7fe80210c290dee0dc908704f2035413a885884f303540dc8045213e1a5484883e304ea385c9908f172c323e5a0d9d41902825a520bfcbb502fe05f40558279023103560d9804120c60dec84f81b30e6a06e484e804526ea128c2c08f970c42098c12f80d50d450dee84f873503664e14251937508a21a74285837b09f20a520d9d0870e7e06ca32ed2110cb91cfe0dc80450e170574371c6d306de102a0d9d09f20c61cfc0d98e170e6a06e430ec27f27e106ce022909d0aca187484f81b32122156c41688cf04620ab435686ab09aa1daca39870b0dc51cfe84f86952572424230ed09f0372098c30e873e81371a8404d869e8e7f1a8434f809b04bd1876131873f0c3a385a3a3c5a32d4d18760dc93211e2e1a8430e84ab0056424239fc26303724c8478b801f0c3b1a84249869f0d2a4244229861d06f519961ce80aa80d30054034818301b5198e0a383bd0cc506e683981b912d61cfa30ad4dd0089165e19f855d0e010f4e43c87f30fda21c44498b08842f099401195fe8367125433241518c2a0f4c1b896930a0e085a022c04502a20dbc0d94045808a1d1c848451186ae5072223c6d126dd06ce84d81250a2205460228b612121011684d938702a2421c36c81111ffa3e5c09e8e17008a427c34b9073088e16049ef851082a3426c36c81111ffa4e1c0d99073088e1604288835702a2418c1f18e1726ba3e5a0a8c51106ae111c2c086d902223ff42cb86db10c2) (ReplayFast.packedGroup 6 0x2202254d33526625004254462fa90206e40488547119247dc8944547919217842b394c909aa137423b93f50c5d11de01891eb1102226c43a854708ee118a317c6d70a863afc1a891392ba214e416882cb0782168c31780c291b352040dc88c90d2e1a648a195b52269232e46588c911ae47dc7e148d78bc2150c9fa8fc5006247ac0d6889b1f9a4b5c3b08fca91973f1c464c07702e5231634c8fdc91870ab45fc437b8d3239fa0dcd48103720dec090809091834f0427d88c09143454c76588a11c8d23062569486917f483489d424f84ee093ca5948bd84a60944346c68d03a122ee0118dea916f1a647a8405180a220b2459c453278e48348c348aba78e45c2454c69922e1014643991c308ca118c2a480510a95229e34c9134914b07a4b2c40518c72184c2d8852f00a11e3e04c91388bf31a648a9445f8d323f42218cbc30f1e57421c1c4db07050e169f184be86f752040dc80910796499496f83f90dae0924349837b08be0dac1d383f723de17e4218955107092286037885a88bf4fd4080845e86f71b5c1bd8779082a1d8a44fc5ff0b324b7c93283cb2b2e0e243c083548df31be404c48978f2257a2080c1010135224620884150d6d222e21e83549113468c8d3877390ea1dca0dcd5cd037121ee7ef92bd1fc11f7626e89dc832b00a40ca41b9a78e06e20cac2d90fba477c0ca888090f31a648aa47938d2e39522eed2930bba4dfa3a1c6971cb9154e26a939083731a640dc445f8dae1a4c35b86b90f26117caa887430d3914962f08ba48373154c0dc8f5f08a61a4c36785248aa752040dc855327ea227436b887926de455243cc8650dae44dc16c802900021eec60091df10d6221c156839d00720cf4080876e90cb4fd48b84861a58217749c441b98372154ca40889d27ea21747a282490dae2184011802d1bce3c0c12a82510d2e47d47b1879106e202ac35b894507820a2c18048618fbe201242ed3f51eb9216e22992808fe32dfc2ae847309aa20120b9c6d702e506e62a9948127ea47dc0dc473fac8e30020dcc0290e4e4704000886b0f6e20b40dc889d0fe244a439f92d704c644e411882ad29891fc601487bb110e178436b84c10fbf591c996473fa2524b5c350913909261f7a0dcc029000221ac3db8835105a454c39f913505b206e424986a104c608cc3f882568373310423181b922e5154e8fb855290af1a5c8c3485389464cc22eec55d0bb91a9636485388aa7154c35293f522a91a962a988531ea2114c90686a490a7154ca4093f510a5215634b916a90a700a439391c122a62dfc2ae809922ae17b47e8484f8d2e3b72424c6971ed521161a18b84809f0d5c02742238f76088a2a9d3f51089126e2a9849a908b520442280290c023d747af8ef109ba16f2422d481000221ac422884f10a23b4c8b8958b09ba21248bc48518bc2159c768846523d213543259172909f3f6c2f08fdc909306e49e64845908a00a43008f5d1ebe3bc440dc4dd103521163dd8887108a21244278f5d2cde39b2427c7b7108e0b645f6884d83a23b4a424cfdb2cde39fa422c7272382211454a86d7031a3b4c8b891372b160f2429c9178908b1b5c0c68fdb1f8a3f7496b83c90a723f7a420c4af09ed03ee00c80fb09ed02a603e8121015120fe1fc9128907b0fe481347dd80520b643ee40a988aa02a4007483b829e421204ec521013a15d241cc14f217920de0148dde904b053c793482389aa1c6a410cf09257a3c2a109c493055a4cec9b140e381c6084a3f8c33f0fe1188e01180291bc9140e0118502897b13b425e8622903f0054957481d8046379a40bc01909da1eac4ae80fb08dd151622a8544902b01e42b29660901700b48194803805a5792400c0231c891ff634b91588ff71de41aa47f98d2e45fa3f8c3572951085672a917f042a06d23f7c69722f515162a286928fd70ab4153c07705ee0a9a3f3c35f06711da63b482308fcb0acc14d8235073a0cfca5747dfa8fe02623e8c12305551f1e03b91a88f4b0acc996476586da52da3a1c74327b60e5419c46a78006056a048c6a701211b061318af48adf0d6c37141b1a52a1b8a0d6c58724c102463d28091008a1f1c0d687d1036241a484b90a9214a177c2b78bf7200515be1b6825f04c615ba0d8c045036202443b286c106da097c131869500ae3e542fd9094873f0e7c35547d182ea06c2360c7d10d2a162c04b80570d8238523eac6951f291f4634a8ffa8f970d0cabf47c98b16514a3e3c1b10f8305d41d047bf8d2a38523dcc69521291e968fb81b183621a9e04884418da655c437142ef805617a2111c8872cdd06c6177822303621a5484641b183620242173c2e7274506c634a80450362110470d827f26421a8478e849300561122220c025092a112212cc14b2699088e1778543012201142208223210a1a9c0fa805704b20bc42d68f1529de1ae470a8501003e220212cd07f2132015c84b87a51e2a1ee484a85652496225444d919d279609647fd47b9a12e150c1948bf30b523fec2c589648f4b1e94a81836d1ff51a9e048815d212e171c7fd858b274a1a9c84a87b90cd2009c78a47b9a42218ec7fd90970f4a173ca8193210c6e0d741f282068f4b5794010932104fe3852111c2ef0a860244022822327ea5a843d2861d1c2616b478987a9803e4cca3d2d07d27ea423c3d2859306da))) (q (ReplayFast.packedGroup 6 0x12d604884b38a02126e2f2888088ef2c141aa41f983f216ac208849c888b0eac381409381260a6a1c3cdd3237639121b1c4c900a10c6e1e68090842f01d437541d3855a0e7421841b9824a04748204033ab9a00ca06cc11d2b3d00ce06c8033140606e20e1c6971f1500ce06c889f23ee00ca028c201063500ce028803301b21a6410b93f51ca1014601980510d32036410b93f51c89014634c803300a20d8c06c93f503720e1c2b38075031a4b7c93281c3067e1c7c0e9802d1c0e0dc43c94387842e37ea1b1c03301b24fd471d8217842e4b7a028c03301b252049fa92df067e06343a28e4f1fb636946d083630ace0142158c8bd049f1edc416824e80671a6401941c385660f2c26e8444806700cc06c81b9070e0ac40dc80d901fa4b7c19f847700d616840e184b3208111de9fa8ed2856306e406c80fd25be0cfc158847700d616840e184b3206511de9fa8ec8856306e406c80fd25be0cfc0c684770ace12d40e9802d056201ac0e1826304664a3c41684930fea2f6430d42b1a7ea3a3a0e9c7bb0e4e468c9e688750fe60ac426d84d708c604cc09a85b703a6206424d44b581fa4b7c19f84b500d616840e184b3204d12d69fa8ebe88ef06e406c80fd25be0cfc23b806b0b42070c7c184b384c600b48d34477a7ea39fa07ed26525be0e241b480fd01a50e1e1c384772b7e455223bc08101a60f2c03a84dd09660acc222c477088a173c3eb93fb038912ce89b880720550e1e1c3808101a612cc01695bf206512ce96f833f254e4fd441f43878102034c96f833f09ba0e1c2b3926d29820acc9fa883c870f0e1c01695bf1f050e1e26e92a7262e3f12019c0d90372520434c80328387041c008926525be0e241e5807526c62dcc25a84b30402342c1c381c313fd034e1e592df00ea0804ab283ef13fd00ce96f9265006a151c06988a12b7e499401992df07120cfc0c6874522e2369476885670022041c26f8b7304c6014411944dfa4ca4b7c1c4836901f9034eadf833f22a645c489a8567056649b413684d50926224435680d30d4103668fb80d8888b211c41687e481b31a6406c4279820e2f2430d424d8f6e211c29c8099073a157414d8615279907fe3dd8888836b02643bc855d0fc21aa206cd3f5278e093426f80d90372455472881b501b2394489b91f50dae008c0dc8249265a1c7c3dd81ff055a0cfc43a85010ede52a4aaa966a849b06e4adf824d01b24f1c8aa424d837223240dc95bf2902024426f80d903724f1c13c802d226e41047ee824d00da041c00884450fdd093676985d509ba0acc12691a125aa08c22eaced3109a137415986e084f34f1c3dd8875110e44dc36b932d055a00e43b786ab05fe0bac14682788aef1eec44384dd279e59ba26fd48101b222ac34b88b2836b01dc17b9477036912a62c38589207511163c886d702fa02ac1b883c1076a1ca458b873b02460fda10ac501112a1354109d19d03b9082e28084d503b9036634c80d883bb1ae498e86ac81b3084ca408091041603640ee86d7042907762f086d727ea077401695e5110214049b791ef22b107762ee903281b3084c10581dd01b108569fa936f1c8a3f44011821483bb520404885e10dae4fd49b7869722b202ac8f783f7073a077210ac7bb100a226c26a85ed0d521de48ab42138416520434c93f523ee454a105c0d9088a1a64a4080910426082c2ea93f50bc2159ca6484d50d2e0a442a18351042a1d8472996450369082ea4080910426178423b8291037212a42b394c90d2e135426f8577095620242c0820a89531b5c0dc93f51f0639fc01684a884271a64a4082130c5a159c9fa903f1c9e5304b2381b48c5b4fd47ed4213837252042a395bf0372520481f802d0f76084c44d887510a22a522a3d5bf1fb51116a40809101b206e422286990bc20a442a385d50ace532434b84d527ea150c1a8821502fa0cfc3b0871f1ca517569fa8dfb004606d4b2388048a8f178423b82910a8e159ca6484d50d2e137c9fa857689bf01b4008810714fe529c26f80b10c6225822bbc5431dae0d443b08ed48a8f534c2f084771cfe01b4008810714fe116414885430d2e3f840558761073a0ed42bd8b59015e548c4b044a9a65a56244024477acde21f444388270f7a1f92222d481088a1a6438f833f0d2e05f49fa9174888b1a6436b948108ee393c222874288ef520404881b908ee12a44b585a1109d12a6a4081b9012211dc22c854301763f6c7688567020e29fc254857b121e4b1c4b144a9a9020a442a186970ec245d2109c5670f761edc9e68875105a135423182131a6111deadf84590dae150c7ed856715260cfc1a1917301321de437f85c50aee18b435440d98a8e225c34c94810372024406c88c9095217848139129005a579422888be81b323242f0854308b203642ea847681b3116446485e10a860364479857b299213549fa8fc506a21e3a06cc8c90bc2150c46b85672992135426e962311921b5c9fa86db0f1e3afc71d853901b201b400889f4912f52040dc88c927ea229a317c02329b9151e0dc94810122232c2a388d8884b109454a4547837252040488547112e2324254862e912f232436b94810122178401891eb035a226ca1c88eb11de0dc40208897225d23be89891bb1d8923ae2f091eb113650e401881ad0dae150c21c839d015614e48a648e98046) (q (ReplayFast.packedGroup 6 0x2fe41a182ad0dc925ee89682b30f6625e6080878c92ef0e7419a429792ea1c442f78977052e177c4bc814f274a25ec986811d06da0dcc9d982d504be1ecc0618263055a25f419a839d07660a74b0f809092fb0cfc119882d110a1d6c260497b852e177cb24861d0f5238124bcc61d0f5238e214bc14f0c3a44ac8b08e47003e053c9d293d90e1e024414b8121206a06942c5915f272615a47e949778e2245bc899861d1c9a007c9d293d9029e25dc14bc36d0b261ecc15686ad052e017a4bbd03d2bca4f2c2c596a1113604847ec81a5273645b2388c4a326ea142c9d0832907411c26388870917bd1c3e1d585e30f6e4984472870e92eb17bc592897385e252dc32b86b692e30484978496f82421b8a4b4c11d068b0db41a245ef8dae520419b95cd0b8e4fd49b7915322aa40cc8ac80272796162c44d88d301221a4c1e5926500160d5c0a9454fab9a484417883c92b4217bc2a7496589d60eb61d682b68d37140434d493fa1de24fc80849638b1255a21e1c3c301352576159823e92b3120c24294f692a7141422dc02b0f76116caad495189aa06ea4a4c01909f659cc23942ef8a0a0bba0fbc2e903ee07c2068c0d1098524fe2c494f6927b01f41fa467f95f2030a10fc39d0cfd04462c49539043e044249dd3b304fd11fe39391c10bbe514c23f8880927314142f449378d2a3dd249ac47f24c124c69b68c408ceb1a547b845c19cc212548b244bb8a0a4be2211c5e523890d1613080d5072e062c33a85c108450ade0fb826083834f6402f40cd8b9e007c00087cf0f5e474c07a8345019a12ec0f4808d03920702064d4ef05aa46c494480c9056d24be2ef930683131c9c0c4949291f7523c73648c188a223ea372d6150dc91eae280834488d74dd49c285810a0211aa13fc14b0d59026e13f809b152d09ee00c827a878748241e1814b29891b963db91a7119e098c37285718e621a7a257c01900de4f0427d88c1095e15c423944ed96b21cca07dc0090f5613b407d84d0925b53bc703492b804e00846f349078bca229217ccb1310b10b9e2f282f8840f08040de41b7920e57342e393212a061b8c90882e7040e06dc3c083ed0d55089e32e8779044d249e2fd8fc48aa7001446d85e10aa5052636480990ef203bc0a447dd87ae1f72491c68920650eee3c083ba924311fc8e84907920e540c0068d56923f1794ae584d50e351dee1b79319251207bc423878723861decb47491da69a130248dc88511bd1c6e002800907562bac38d819a8a73552c92d8aea85f314e417c4919a09e40c469d8e98922f432c8048e2121a21e8c86949158d2a459a33bced9227a411c33b8e5692271374a2549118a6a53da487c5df24c124361eb8e8e921722548ce931a890322148e187b709024be2483c6e3120d242634a9186920f540c17e878c920b1a54829463b8d2a46520d2cbf30c760692480c1070022018a452c2b30df519de01086428c770d9c1ae8145828a1d1a303c63b0d41147e0a086ac80f3181c03c86770a3e50ca1d2d30d06da097c1d280d482a7162c0a988a52bc90886110862a86b30d64a1342ed80f60f1c090836d261a097c176841c906f240441b47fb87e21fea029c12100a5240e2f2966f2a0e4712480c01f00463c821a2c01f068923fe7d08567215918ae315860291ef1c9c00091c110d615242c0848f09262e6245fc8bf19f915f621988f688ef01ec1e3857d153a11da47ec5e5174923ee00c921291ef110c1af853e84974dfc12548f38d9a07e243bc67d0cea180a243c7bb10ee221c43a848691e30eac3dd92fe91df1a64856453f8b4627ba117c53f045e4922049c5e1004a1c9c2a88805101e211c04948eb8d2a439a186c031181d021e0028009010e0c3246cc3ab06a5235e1e387b49197232c3da465f833e197a267c4e9099d232e27989f7058e100620086b091933ebc87790691d5623242f181c6919343bc1d590688ec30d843b04509a33a4a2223dc12102fa0dc4100850908f522fea18924891670dc497940b181e602c244bc7bb112d22ae2ef855d27d21302450c01f08d5227e00f864288d71eec9c9888708d5225e44d888709464dd49c285810a021524235c4bf0aba135423548918046589a444c56508b9129e2ef87a880a3129c028405f80be1ab2428c2c70d591f6e21084531dc24af47714295852a1ab20cbc2b90d0102e626a87b1101a47e40f595f9032e12ec0e480b9019d03463ed80d0909f159c22e484d8bbe59ba41fc5671f811e0e9948782907b0acc14d48198bbe137439793ed289503962ef80e4900f1084859831321811b1619f86c48fcb01b4313862b13e913f60a584fd0d5d1f862b580a68faf072c09747938756071a3c7c5e5075647123b0c34906711a0635c83db0d690a0614086808e870b548d8472f89ba46bcb3746e1aa560834209872e8dbf0b0ca4693d900bd1b6630e8e088c77059c34f46378756477a316c35508660f3a30ac6971cd1175616a85e50dbd16de26e93b683db030c17481ec8b570cfcabf458f824a1b642bb4547802e00da29cc50125f1139e26e95ca844b14b411242078716081a1fac4eb07e9136e1f5863686430c6419044d7887a163a06bc6d301ad0b8617682e0829b007c0a641b7a42218ea0a8c1b702a1046618c8118806708a401943518ad20d4210cc21925311326a5b865709cd) (ReplayFast.packedGroup 6 0x13b622a8bf31f1112ee1b6817f06e607c429f9196893b16249e5889b23e21a54a3e86d30d9a576c2a44467a06205fc8a8441f9c861cd48184419a05a05fc8a643d797e6415a071cbf32299031ea40814f022205740638f6507ba3d140718f0306da0dcc0f8825f0a7e098c7b082ed1e2a01f49ce814f105e1a2c77840e3829e0f747a2815d03ca3d842b284191e2a01f49ce87bb12560f5c07144198756552c44a889b233a1eec41e892b01c7122473640c7a902044420c8467029e057406380e3083e007c24e836d04c2097c3d982d504c60acc25d807d273a20bc3de823384660a7419f8976897738542448e9e893b05747fd8e0700fa1224486939c883f12e42fe807d0c86107a071c14f02ba038c00f849d06da0dcc0f887b30a7e0acc72984891da912760a7845517e6410a0b5d04706524602071c14f08aa1eec5f9849d00fa13b2063c467029e057437184bb0aca031c3aa80e32305031e0c6816b0756178caa59219112a031c284416ba08e0db4130825f01aa098c0b58a831fc5038e2b2818d029e1c3c2fe93cd2726411c26a858106e6038c97b44bb82ba053c37184bb0ae34114194917e8977053c22a84bb17e6136600f90430e6a394a25dc70f0cfd119e0ae802708ce10743478027029e11545f984bb0cda17f403e909689774f2c44d814f22fe2d64a11449d97e64252233c14f02ba115433f866d0dc6460a20cd481029e04440ae841907ba409c1b6837303e2097c29f8263029e44e489e846720fe01f49ce882f0d163f12233c5e3124d10660ae86e3029e119c89d91830626106484b4467829e0f7422a866d17e644e220ec6d3072f0dbc24e42ed8aca0eac485954a85c30db412f930d00fe5a6c176841d01aa0e5c1704419804e1d542b38fe082b7483c26c94a88223056c088846709763d548ae89150da605fc1b78b25066e40dc8969169088a02440908419067a0cfc1ce856e8977119c088815b09763d4c34a8f5902fe3c040178589066e243c7ad44bb88ce04440ad84bb0ae214942634571964a0cdc0bf9163206a44ac34784c792de02420d5c3ab035512ee0ad802b08ce044425d869522c224e48b744bbab9a153c36b802b0d2a458489887df2ab5119e088815b08ce1e2448a44678222056c233869508823d6224ec4c701c1119e220811102b600ac22a8bf30d2a3f5c8b587bb0ad20d0c46891a70dce098c2b841118082056c08891f70cea00ac24e845117e6119c34a919112923b8c1598bf91fd9127659282f1052e127404886750eca153c59289052796221c48484bb0c75044602081108bdf048420c84c7867a0cbe19f84c68223056c19785ef08a204444ce936f17e61b5c4a486951ed63de473a85df05662fdc9cf8f0a8223056c19785ef08a200ac360936f17e61b5c34a89490ef6149408880912be611445f9936f0dae25240fb867706da0dcc9d987b30dca030a33bc6771d2d1dee76e82b30ef64e7c826477ba31e1a3cae986768ebb4e940d24111a796556c44d84d502211b062f791f70d2a450c17791508bdf47dc40b896526dd131e1ce84c68adf00ac26343ad86ae509a197cb2502b60bc43b28297093a024434a832f1ed621a4785432f85e22fec416936f296e568419782630ed10ade5f991968357162c78f415b82b606ac7a880411ebe0adc7a291f71eca0eb47ae85df1ec6025c6f3879b1e060db43d982ad05661ab427d8e6c875b205c73682b3075a4e7c78143ad812e24ac32142b79ebe47dc7b28f6305e21d9424e8f031e2a162cab4889b0f76025c495429780fe0eb20d5c15b029e06ac7aa8f53052e0cdc59286e31eb63d0c09085df0ef63c4a14bc15b029e06ac7a98f551eb24fd47ad85df0c3a37943cd8f0106da0ca412f8f5704c617ec77741ab8ade1c420adc5ef052e056c8aa8041012e394400f845122fa06ac89b936f17e60adc16a8637212604849788ed3056604043d941ab83564dba0adc2970bde056c0bf8b250082456c81991290d1e25bc84244c7a3be469c16a86c082b70a5c2f7815b22b2456c263811d06da0ca41b993b30eca4e9454b91290186391400f870f0f664214372c2ad09f30ecc3ae44c7a2b240cc2c593a5098e25fc9e59085113604840d2915727363f42263c313296e131c842415b82b604741b683290eca102c12f82630dca227c3d982ad0d5a52ec35584f90f3d227e89e91352272177c49346e5902e259233fcbf3230119de3968277254e0e7416a833f0f1a0cd21d6c2f126de24a415583bd065e07c433f415b812e227c0ad82910cee062409092f10dca3a3c81f82b3125e13541d6936e8dcb009c3218dd31da21e8c76b41898122016c34783ab0dca381c00f81888cef1e6433b897100b5056e04b893d02b644ec89a90270f4638ea0adc0970626056c048805b00061b944ba8e07003e1fc249ed13d2306411c72b831300b61e6a44fc09708a20f7440b8bf3130219dc49e889e82a7009c0a9489f92f6381c44f8e8e92f7009c4bf897a930344ec81391390b16009c9c985691f8925fe2f180272bca1a3c89d497d88a22fcc1fa497b8c863a7a4bac0270fe11e668c195e7208d1b968ba95e7207d0a5e4b58975052e1c4489685ef0dca0db419485930f6625ec15687991d991b962f782970e2245a430e8e49003e25d4896814f22ba4e9481b8445012204840d291651faa)))) (q (q (ReplayFast.packedGroup 6 0x114c0ae832f2c5a03941eb82b786da4c3412f82d5056d0cbe0ae905b06da4c3425d825f05aa156c15bc263046506d60ae8027083a4f2c44d81b52306177c54a8fe0836b4f2c43a889b08a6592458482b6831304440ae86e30222026c06480e30312171c9fa904483131d140ae80272796226c468818927ea06d46d5917f0aca4ba49e685850b060e0a0c4c36f065d038e064809b0222057406380e303121b8c0ae839708ce40bc89d836d06e607c429f962d08310e5e3b2904520b6523c40c8e968313057437180e303124544b24913a8313009c39391c1078a0c4c04881f503d6178496b8943056e59240b5cbf322fd038e2a783370b8e40bc89d802708a61c9c00091c110d62c2407140c9813604440ae80c7019206241cb856d08a61b8c8c7904d06da102c3d986cd056605ac76e856505da0244035963f1cb90e5e1d286d3004e05741cb83a5804e45d4b079474831305740c485c70dc641320c4c6d702ba009c9e5889b10ea23441d2818902d50e960ae856518824ba432684650a9651d42c285830a5e184c6d088630f4a101a0c4c6e3165e45d20b5c6e32315032604d811102ba031c064816b074a2c943b2818920990e9637191428313009c0ae8b2505e20c4c8ba826101220d9c32b966529ba13fc1ce8747231505ae064918f164a4512064c3370a9e450a04dc6950a6204440ae80c70136163420f83a509f203240c4836d06e607c412f82610f6614fc13182d5055a08cc43991c302d615943ad846482d705ac2ef8a951fbd062682385df031213662b280c109aa177ca8b854b0a02084c44a418982ba1d7482140c98b1a13e40ae809101920db41b981f104be098429f826305aa08cc8e187b725ae1362064c09100b61c1c3cc81890e1e0eac06444f982ba40fc8bb836d06e607c43d9853f055a45cc9d982ed018613e404843a58222031c298809b0b1a057432183a50eba044406385310136163420f8643074a057434785650ebe0db4986825f05aa098c3bd475f8222026c06385310b1a107c32183a50ebe1a3a482c9791147228c356475f8aca114c0ae94752c5a007c707806b12311a3e69d815d0d1e0db4986825f0f660b5413182ad0ebe159c3bdcb0b046720b442382328ebf0a5474146d9a8ea589caec468f88a6416474a85df00d61ea470643a588a6057404885e126621ea424991c917e60e94ace4643883e04440638531013616340ae86430eba1b6400f868f0ab620b4423875f06da4c3412f82d504c608ca3afc4531c123e1403592171d210a56a08859305291b66aea94748c87107c08880c70a62026c2c6815d0122190c00f875f0d1e1b34205836d0db11d7e2ad882d108e1b641b6930d04be0b5413192890d163faa347c61d1cb5190ea3a870f0ace3faa20fc111018e14c404d858d02ba107c8139135227a0db41b981f10bbe097c29f8263124e44e220fc111018e14c404d858d02ba190c34780910eba1d7c00f841f08a640b48a78e4110323254761475f82225374b13914e8d1f114caa6801f083e2fcc347441fac5a107a347c61d1c81190e08880c70a62026c2c6815d20520db41b981f104be14fc13191410aca3f1c586868a8b1b009c2c5858d2bca4e4c2b38fdb0bbe3f8a2c6c58b004e114c2c686692bca4e4c2b3864301221a3cb248bf31fe51a3e2c58027272605743ae95d48c871a3c2f08fea8b1b114c013858d2c9219a45f9914e8b1b162c01393930ace3f1a04dc5310222031c36b85c70b1a4fd4813809b0c861a2696f833f03fd190e32180908137171c00f8e0702ba484436b870708160d740f6805d069a026a321d03f16fe0934344458d8a6204440ae802727ea163493283cb25be0d5c19f8643254e19a40a9800b00de2fcc76a4643804e057433481532272002c905458d8b8e1c1c08880c727ea16a42c5815d2422024410681eb128247d2298c6950222031c1788765062602442c6825d207e24b400f8b7f0ace3e0a12ec7650a9e0bc4383815d08b209741308657277a098c1b384ff01860ec41528747055a08c4417853128e116362c593392bf915b681f817f22e9031e063856d0b1a11047b8458d829e1a547af456d818e04442c686430ef61d7c2b684412c1a414c244836d243a3b8a2b6d481052211545f9878912f2398c8c8825f04c615b47f6475f88aa1d7c2208bf301351d7e2c6864300561d7c22a8111018e1dec5f988219cc646441848fec8ef71a54321c58d029e031ca40917d0ef64104013864302421edca3e9093108e56ca3bdc14f06da1ecc15682b32c963b4a321c14f018e1634013877b0912190c769477b829e031c08884551ca22fcc8bc867786123f722c6c14f018e044422c877b0cee3bcc08e8fc92ae21e2495286cd065645242d4858d228e08f42bd8bd08cef031c41083dd0ced227e19b854f2291208606386950ef7053c1ee91368dcb41040bf917a8d83171c820432fa41e0cbca5446778dc6452224ed14912d644da063c45502220574063849d0cee1a5436086e506da05fc12f8263152e37bc2b68ef88dcb1b8c78546c182ba20841b6817f06e607c429f8f748cff3c341948f768cef00bca23869508aa1e24284466d86da0dcc3b281f10a7e3d2a31dcf0d0eca3d3a284cbf31ee9127606381110d2a4f7424e44ed80fa17f224ec49d02ba479c276836d02fe0dcc0f8853f1fe1) (q (ReplayFast.packedGroup 6 0x26c38880e321b641a40ad90e10a0a47dc877893f06da1d9413087432189056e071809b0e22436c01591f7052e431440b88c881c71c440718695012e026c8fb8e2321ba43549d585df2bce04041948fa716f64362071c0e3022347dc03e897c81c71c4404d809701c625a408040e388a247d4388809b026e14d42d4811101225a7c0fa81eb17260f14071411188a247d4388809b052e038e34a80e282031a5480540e3a0c242f40d590dc819340343d48e00818f053c06395e72b9a5a7a063c58b0122579cafe969f06ae056a05cd0d121de41a417690ea8137073404d80b901923c1c0bf8f710d2a02e404d80c91e0e05fc1b6811d018e3d9c0888f5f27ea4c3412f840b05aa098c36694b704ba3d22064c09b017203247b980e3005e1a547b88b251e920a4cac686e281c702e404d8f5f12d602e404d8f5f08a603240638f6702223dc4071812106263d2469d8e7117e601ac12680211bd5038e04d80b901923d7c06381372d4a06d47b38881004218746f540c9813602e49fa8f5f066e19d205cc09b018e032408080b901c608cc0bf904920aa23f40d84233a30e414cb06836d0eca097c130914904c60b543d98233055a22144a886ac81c702e4080809b01c502e608080c90136031c05c82b705d20dbc2638331a6324d12174c0c70136040405c811101920adc282802b232a126c04883132292051454b8e63092a4e3426a88a2828b0c4c090836706ba1e344bc82e902890ade0159189230e2c9489f8293270e1b8a149c36f263218da05cc101019200ac04d80c702221b5c19b889f2b9a461c05c8689012102e6282802b268a1e949aa932d05263b8c15680b882031a54064c09b018e032408082b722f645c48be86e50da60dbc0138b25226e11142f79092856f040404d80c9018e04440f782b712d6414c1b68765229234ec3d9832f1dc50ade4b5802703de114c8ca82b72292111469d80911dc604845f9806b10410ade8ca84c9062612d20f7c96b230d040604d80c927ea0cdc8bd40e38b8e0cdc82940c98136044438380c901c6040482081b906da1d941b981f104be098489b853f04c60b54119917910e63f742b594c3120906860f783310e1104062298bf30222031c04d80c901c6040438382b7072e04741b6930d04be0b5413183a503420976119825d279106861b6825f04c607c41b9930d023a11648a393b301863f2411e83b306860cd494881a107e23dea1d2c61d12d10e5e088809b0e0e40ac30e89051c161354a07432f855a0a5215bc09b018e04443b28313291e41440488e932b163e1a080d17120920db43b2913f0f660ab415982951db5038e064809b018e0444071810122fa0adc89b8445212604843ae870722f225e454b86771ca10ade8be82f10626024402d93cb0e06221c1ce966f055601c4769410181c6009c064809b018e0444080809102421d74126c111049a0c4c383931704bb1354482424d81360c4c229811117e6451c18981ff06863f22080c453004e04dc38393cb110e4c5c26a84dd020209345f98904849b221c383914b25f206d62808899057254ba080c4c9291e140497c8ee481c7009c06487070136031c088917101c644fc0808091270e1d7489f8453230a06d43d982b31db601ac72c83091fc906d6383897882034624383863705aa1e3413040e392e645c2064c09b01924fd436040c98222573401386d708161a2408880c70136219406495cd0a9e009c36b870727964cb444382ad049a040401c40c98a9e4fd489b409b8222057437180c90136044434a91e71df1032604d811102ba031c06480e3036a09747b28f030bbe0db40f8837304be14fc1318f610bf63bc212ec111018e026c06480e3036a0974229815d065e58b407282b717e63c22197c15d0cfe3c342ad82b684bb04440ae86e3018e026c06480e3036a09747858f7906da102c366962d1ee90976064809b01c618ec08880c7036a057412e962d0cda3bfa0dacf5d1e0a4c341788f4706da1ecc15682b3052a39ba071c0c901364fd42e38f028193026c088815d018e06d437180e301923d8c7bc822788a658b428440c981920444063809b036a038c2c582271eca1f24a25821529ed084e26a85010425089e2298bf301920444063809b036a05740718d3b08a6162c1138091065e19a4b1680211cee01ac6f8432f88a6057436c8e73004201ac6f64227a662124c3b8954281c705743718f5d1ed6114c0718bf31ed1038e334802101c506d604d8337036a4fd47b141b5819206d404d811127ea0cdc0ae832f1ec219741139342865f159433487dd12560f0c73641b58136031c42e40e38c3a37a2064c11102ba1b8c064809b0222038c0da8f631e9a3de440c948f1ce906d608880c70136032407181891e8a3d3c2ef861d0f36378a0c4c58b06260244997929b0a02137426488fa81c7026c2a793f51e89032604d811102ba031c7a38f5d0dc63dac2c5854f1eda0bc418995a1296e4ef4048826306ce195cab484ff1126030c41383b10ed1026e08880c912a6032408880e301360574369836f067a0e74070833f0add026e064809b018e04448f38fe881c7044438580c90136031c8a1854f01c61d9482640e3a31e11d409b85890b520f14189809103ea4bf2064c11102ba1b8c088809b0192038c0c481b5065e460c2b885df018213541a88fe0865f) (ReplayFast.packedGroup 6 0x4af4870417f88a6051401496270d2e4af4877415ba6de43220a2c23301be0514a40817f21aa43643a280290f4e1eec467889b032243242b2854b02b607c20c8c0df028a05fc0c8423381be05fc85e8145046643620c8c1912cb908ce16c80291f4e566c8ef869711360e7486d85e7287107c63dd88751136152c2ec8549188211942d886971a7a0e0a0bfd3f5028b037c0a2817f21b243742ef81f1219215940538ea70182492ca8b84d5112a14048ce81dd0d5a0b1c85e41f1828a037c0bf90dd0bbe43640d08e231f4e07b6a00889b287106862ef83b882ff051401480c702fe09a43ab81ed08a60684863804d0d2507b687690d31d5a13745f241b58bbe069601493328343434c014873f279905fe0bf8144831352d4370417f8052589c3dd937521da3ec444d8616828b037c34b817f08a605120bfd0d50f12436a0a2c14f23c2438206fc0c700ba301c02e869901be05140c492ed02fd062606f81450d320174af890b0828b1a6406f805d2172051428285df0986220c8e08189215a2a547d041898d2a1b6caf1936e828b017434c80df0136145c85840ef820203ba06fc0c700ba301c34c805d01be05120bfc50508b642b20adc5cf0bc20c6c1d340df80ba026c0c880de828b42b49ee90b48223006403884fb0f6a0b1c239850f0d5e18c41f4878481bf031c02e80df028a301c3c4869911de044485c90b10aca054e2829516828b010406f41398da607e2088c6992169040628e869f0d42172416e84e92c6618a2077cd730c9e1a02072c51d1ae5038e275967307ea000c23940df80ba026a06ac6b90d6e1474a90879c809b1ed416396370099031e02e853b0842026cb2e90ae81371a6485b405d80ba026c02080e28173177c97a409b860a017604d805d0172031c7978f2b08420442063c0b900ba026c06380df256203241b680e521ce435c0a7930d27ea0dcc3b281f105aa43a4860853f01de419406a969f03ea0682077c37306da07c498693b327b2030c1d983350246017e0a7829500bd039604d805d018e037c28980c881bf031c05c805d0136092401381cd21ae053c86f80df2182201c2a784c920ca12cc87440df813601740e680c721ae114c0a780df23ea419486f844521d1037e0e6805d0136031c86b93f5039a017404d80c721ae009c07286cd01360174872814f21be43347d58b7108da037c26a8ea904be09840f886ad04fa0bec16880c281cb048420580df81720512063c1cd013602e402e88ea8173017404d80b907463caa05cc17f00ba026c05c80c70193403c210900a818f02e402e809b164a031c86084212179031e05c805d013625bc1d1833706de1c1c86b90e920ca053c0f785d504c102e602e809b01724ac437140b980ba026c05c896f097202441b78330817311d4369896f018e1bc4ab880b8818f0e8c86f405d8882017205cc36f0da6167c19e8b25066e05fc06f83cf0e525a3c17d85bf0b4a194c35d405d8136017479780b90d2a026c9fa8f268173026c02e8f2f0d2a017404d8f311e4a02e478780c91df63cbc41280c71e52062479140c982ba026c2e3876506da3cc4791840b05da1b3479640b98136017479786950136017479780b906263c8c7938453018e47d479840c7813620947948f270b1653dca2580e50a02135442381dc8173026c02e8f2f0d2a026c02e8f2502ba3bec1b9836d03e214fc79693091e623c9c412962d1e51017604d805d0172434406390e108aa2fcc9ee90ea818f43444a980b9a1b6114c0a790e1018e02e480891f52c9243ba05cd0d102ba0dcc2e3876506da43140f8853f0171031e86d814f21c2434406390112796592444d887521de2c2459790ea818f053c870815d26120dcc1b690ef03e214fcb1690ea80bb1a542a181b50136017406380c9026e03bc8649603122d03be06480ef0202435471187a321b90406013858b272619a42b38fa9024259249d281a521d903be064802701de435436e90dc81df04dc2a196028193032486990cb2192177c30e87a91c41032606480ef2016380480684a7202503be1b6812106e607c429f80ef21aa437486c85df0aca029c9f28ea709aa24ea077c12106da0dcc0f893b30b264f6406183b3066a0fb41f884fd00bd03262a18100818f150c02e81b50136024406380ef0192434c80490cb219242ec9d6860e8193026c2a181b500ba031cb4f813902a60324805415382ba0d1209cc09b0a86031c080ca9706da580c80540ef8eca0bc48098101201a402409c807110323a22063c09b036a0174b4f95e680bb026c02e85c7018e4fd480540c7ab9a49941ab83cb0ea6054a02ed5cd2422171c36b81b501c6026c048820d018e102c1ae81ed087a0ed402e865d09b60fc41f7857b1f5a173c077854b0c0a224c33e886b0b4e2c8c99f858b2742339c80440c78122171c063900d201658e470040c78122031c2c5815a836b1a54a40814f01c6026c86e8233036a1cd480541b5804e06d2119c09b01c6053c864815d2902437471193ab036a402c1b682e106e607c441c853f21b20bb42769060836b053c86484550a6a3e6c830807d0bfa06c65f990d882b7388c0a68fa681c7026c0718f2f0e22044634a8f2681c7026c38880e311d6435a071c7110136038c86d815b02420444870850523ee43bc2ef891120220db41b981f10a7e43ac2f88fae82b7))) (q (ReplayFast.packedGroup 6 0x1a5c8f08e84846f08dc9f98406846f08dc2b3845d1dcd08de2b384530d2e58b422e8215a3c23ba2028c05704be01a4028869712d63f5a028c0510d2e25ac8b540518d2e01444b5916e80a315a42ef849b0eae545c0f688951136140440693f3005a114c3118dd107ea1e3c24680511c25015e1e2825f00d2015c10a82371fb64f747f3423780d2097c02b825d04be01a402b82152baa05740e6857b0d320ba411b802d07e20954128903f05120dc45d342378da62dc43dd84d510ea5364356849303ce1a8411b80d6842b01a412f85f900af117c02b82bd042a1a647f142158aca177c053837a80af159c02b821523023b9c018812a842b159c238875700623b5202bc56727ba1a5c10a8ed92306137409580a728e6530401480570b02411c4598f64842b159c24d9517042a06a222fc51308bd14be26a812c8a27144c34c91568a2715a434c915b09361d5c289889504a6517c07f45138ad2177c3ab81ed0062391212fc3c504bd12a6090806a84bf097c0e68069095245948c28ee109ba4fccae18e608953073412f845309521a5c8f091868953073412f84530952144c34b852e8a274fcc0e6869708a6144c011846d0a2b478477144a984be01a40e6835988a61a5c8f09166866f45a484496a10f25097e1e2825e850b0d1c142425f839a22a403481cd04be0cdc7f7425f839a23140e6806906b2097c07f82ad2bae0cfc0e6869922aa3b4c2b584dd014e11944378871233a22c43e2829a86b301a40e6835922ca45e401885c10b6e3b821acc1cd0d3245547698e51068b13740118b70850f0d1c1438244866f45f48b491931dca00c42364069839a006c34c8069066e00dc1a29137226a531ca88802d0fe10d1600d835b006d0cde03483370d321d2489a43378a2a0cdc0348699068a155c71d43459f8a44f42769138866f01a40e686990e9244da034c17500d10336016859b0df63a3a034c1cd06b201a400d818f019a0d6429886990036114472783f122e63f6c0e681ed0f6e016c42392751eba477433282e8819b0d6406681cd00d1034644a8883066d03361ac85310d321d240668fe31bf6177c0688bab1cfd0346011801b08a209243f88f9524ea3bc416c80f501a214041a240cd975604dc00d84510952395c76c9181004607b43db8057108e49d47b282d926d60332254c01b08a214d4729856909361d5c44a802904a6467494484a886b30d6428ac01b039a145229ac0230a1113e6011802d1c1d0d6634c853100360d647ed917722e640fc2b4802d0f76226ca11954b0aae45d493f8e4f0b56035a1acc5570d3214c4a1684f908a20d647f18f830bbe579434986d31fc10d6600d84510a12411c1ac91e1230513e67298e5709f237ea25ed0410dea12f228ac4a30a2a036c2dd93748a631a640e6801b08a21a5c0c791e122f514be8f08fec8a274784731450f9ca225ac7314509a8021d5c44388aa89ff1d5402244fd9a8652ea173c3ab233a210c47082e689f315a43ab44ed8bbe07b2274d50f2a2611ca11dc23b0506533c06144e58aba2d92140c0c302820a02264c06d23510efe1df833c898f15ac37444bd805a507a25dd1c5242a34921aec35d204912d603a80e904022dca259c28910b112a67038e1524ea379a253c4eb0b2211cc2bc877f23790d1635c948b068a110c180422f8a4215d4abe822f117d126e2ef943886c7000c2108527263e36bc1b180832a59124636481e6824f13ac093447189ba06a2233c71702590d8e1008453263e149c1b140ad815a175a22dc5670ead00e601c917088533f3c4268fc6883301f420c84d2883f1484340441d9fe621347f344198bee1a02205c029004637c2203c8190bbe4cccb1680231bb10dce0188372876f01ec15f83b687eb500470243f18062008c72743df89aa1dac35743d7a33e140c3dd43c5859e52ecab543c38756179461c43b98bbe029a181c4dd0605082e096820b09850e96011812a874700a445d43978d2e053c8b0437380523d7a1b7c4a90a990d760ae902a868b05042388300866f236ca2a8d24866300a40118dee853f01a414f43298282124218dc0231cad0c4e018802d2ae50bb635c86590d6d09f6014827c85d31a648d542e18f120b4a16ec7891ec50ade3c48ed6853f0a242588428852f1a5c7bc42938d2e0a7a13ec031103909e634b8ac080d30a24034426997ae4ab204dc2490d2e026c86d42618d32435212fc69922f1097634c9172849b1a6489c42338d2e1a648c142078236081a117c685045d07c603689f481f712f407d41d38d8e1d820dbc0110fc906468598145836e017208fc11f09c9037e0088278818f031c02e8f2101be3cac2108abe81bf01740638f21157e4fd42298475018e3cc406f8f25104a3ca4b168bf31e59037e0638f3108ea017479088251e5204f441b9626818f031c0a280df21ae0174859896b2b8d05fe8f083a0828b037c02e814502fe4fd4857417f80ba051406f90af08a62fcc0a790b12172177c7d090b50ad250e42f8889311361404435817f07be123467390ac82ff4d7c70f414581be00a40a2817f03e2074c0c890bc83a7520486a82d90052566c8ef8c01110e074a0f8d0dd03e2079486a41f19f4e1b342ef959b11362a540ad4191a90243543dd889b013215745bf854b20c2173c1e68bc282ff114c0a2920b028a05fc0a784530d2e) (q (ReplayFast.packedGroup 6 0xc2c12f80cd00720364028807308aa29fc13c85670d2e1a64399959b05b909e601c80510616093206cc0510072033418580d904bf0574126c789047b1a5c34c915881b300e402880d9019908ee8f08c0881b3005c06c830b00e61e2434b869922fe17f48ac405180a2079401c423786ee19f401d422f806200a4778405180a2004c01c8289050e1e24303421f806200b48234215806200a47b240518072053c028803903db1e2460441318062008c6fd405380620c6a028c0cd00a2006c001803908aa07348f0805300f209f43dd86990b9a1ff203cc22f2afa15d40788627089e01e2029c0d70f76226c02985cf09a2135434c8be30ff9014e54a943906de455a028c05100721e241194051819a00e4028811d0242057406b8053048e0ab409887bb16ce226c5ff8f93107634848454131839a021a029c03900a6014206bc0312859014e195947c80a3014401c8247055a300406b929d04f1014601c87891812014401c8789067e0364029824900021fb434b86990ce6456484b958722fd014601c80cd067e1e2412481cd00a21a5c34c86730e4a425c5c2917e81b34a7413e40cd8072053c01c8069839a015e34b86990de5014600d80528073073401c805100ae44fc0ae80d900d10226014875480d300e402b80690d324fcc89a40698072015c0288e3d2282073489f86990c5e44d202bc0510072015c044815d006e005c00980691cfa37dc16f842880d3015c028808902ba00dc0098017007201a42b380cd1d8e0e9472140cd8ace057406e834f2d4e10241ce8037002e1b340e68a5d0ed62d94b3680ad02821ac2044c0572a3200e40e68057069e3b04044855d0e02593a044c03900ae014426e81cd074a38fc009803729824a9202bc0510072022406680571f963f3c167812a80af0334028808900720734034823d0262453c34c8057227904c6598924b1136005c0ae83d7059e0934095c5df0eb60302066c069039a00e4044823d00a203348a78ec709ba15fc09594c10bc200c401480232062420c89e8f4f1c86114c03a8013235103362ef924b112a210cb3786970d323b144b58ebe811300e40e68051228e022476082cf01fe451c7e48e3f00461d6c5b84089839a3f2434c913727e60d1471f4051807201a48998051225607348968089024217ac83e88690ffe4cd48944089869e073489685df006e5a9c009839d1c72500444d88e706f6492a028c1cd225a08f47e1912b225e126c44d85df2a2e07b48f585011c725584894403980d207340288039019a02247f2815d01b300dc0038bf2811301a40288039019a07340448017006e057406c9188811301a40288039019a0d3c366821502ba159c01b80dd2d4e004c1ab839d0812087cb4a8263071608ec04480231cbe0d4c11b40898ace1ebc3938001283e20cc3f991c110d60ad4157869904ae412c16b8be308c6152c2a484e309c2022424985810c7216c40988135091e0e046d288668477004c76f8dd5004608ec27f421f80a201a401c80cd02ba0d3cb53839d006e004c156941f00460af41f84215842a5a54131821e846f08ec022421f839a462406c800501ba0d5c1a796a7073a0c9c7b380131cb2008c8ef869905aa10b48b84215839a462406c80131cb2008c002834f043e5a9a06cc34f006e091c9c3825f01b103368b186cd03ce0d3c01b8523048e4fbc12f8044807301441a78069045200e4066821502ba00dc06e96a7002e004c1ab839d046e5a54131832706c600c4011944d1b9a37746ff949f12250d8e0ae80dd07160d3cb538409006e005c36683631d0e1374402823b1f3d0d8e0ae83f5006d08de0ae834f2d4e0e7401b8013055a0a6c8ce87b1004600b46ff834f02ba5a9c1ce82ad0536211c44280dd081200dc00b85df2cde08dc73c4215819a07347f795190d9a073474084dd03ce0d3c01b8247246e0ab41e140cd9fb207347ea80cd002637e401183f4819b0d3c01b8523048e516c12f8f92807301441a786cd019a00e40ae803701ba5a9c00b8013073a102410a802306c65a541c583a31bb613742de823b1c390e8e2b381a907be29721b1c21502ba03741a796a708120e7401b80130ace0ab414d88472386492c27c82378afa050210ac15d006e005c003856707ea1a5c095821480730144a8c80cd00a200e411b845f000a0d3cb53839d0026073401183a31bae3994481896b06c6386222fc1cd006e047411b802d24f2415494a83ab120508de36d8697262e13743ed403980a2073411b8005002600e420ec031285d00e61a796a7073a07343d8941f23be210c15682d50d3200e211bc34f039a00dc2918247023a0ab434c84bc819b014403482372a320332203c0311015033695c80cd0026101c1fa869922b5101e018880087eb177c1a780052d4e0e743d8875711c20dee2ae95b90e9d03361a781cd006e148c123811d0cf65a84156869922b64214066879284bf0ab4b004237846e4ae4028423780d2073443c4051878a014202bc56708a61a5cb1693f300ae008ca008b710e4e226c43a88d10fe64e6ca6c904b09320e0c31c81ec80af4784734405180a2015c22982370d2e47848c5423784be014411b805727e618bc15ec69708a609768f08e5c846f014402b806912d60e5a028c05704be014411b825d1d063fcc20e88871226566c2c08daf1ded09762b2845308ba) (ReplayFast.packedGroup 6 0x3f601982fe80a71a5c07e81cd006604340148023005a09540ff815d00a646048bf8f611ca6410c2ef81b714fe09661b8895680a70574129825100521a5c019805304b2084c34886d314fe3d8a12cc56500724b5c974924b0122160410a821f116608ca109c8951126467441386450539014e2b280532496177ca8b8895042603020ffc02d0d2e00cc148824b083a0dcc8bd904100da041c36981b186e20e1a086c697006604340d883b5230106c63dd887511361edc46792e9188215942d8924b0dee4f346d885d9070504363d8869701fa0734019824b22fa45ec369932d055a50440ff82e7067e1aac84994cf0f0903f634b80fd0da60ac476b40fd80660a4401c824901fa00b412882530d1a1804339810d1d1d03f60e68033049e0df476a8ed91da215943ab40d381ae29fc189409b807202d434c81cd21ae026c22a81b10072026c40a80c6813700e486a825902ba031c1cf90d901a6026c18d857d0132052c2ae95d109aa2bdc07e9060813700e406990d5073e436412c815d201600b404d832703a60ddc7d340d3807243541cf90d904b2031c75384dd074602642ae8af701a641821d1c4dd02ba00e4124900b005a088c40285cf20c24b7c1e5926507d60d241d38378873f096436b8039073e026c1b8817d0f22141c394833f0c150e7e01c82590e8a402c34b802d0aca00e46968fa70f6e1eec37b94c1119e226c2ec83830b064e6a12cc0390746402c86e839f21b20e9475383c30046388c0ae857d0d9a031c083806d21ba05741488fa7070e06a41b48258878700e486e845b1f4d0e9601c84711f4d0e8e01c90dd005a0ed21cfc5df09b10df612587a51da50dde5f184d5073d0dbe1d5895a86c7211c41682b3265620f2187c371041109de131824da6c61c64698416b8d9a0dc4055847b0b3e0e8a05ac16b049a05ac01c80b5018e0c3c34c8276866f51f436680e284ef0b64014869704ee10bc15b430f8d321a5c16e416b816a05ac2fc8039018e00cc45b80290d32456c0e683b522a90bfe19f94bb055a19820b5c0b50d320c140b5804105d109e60208c0882d700e406382ff061e1a5c00c80290066566c443936f0da609e40b58232861f114434b96630d261b4c76b42ff8072031c0198f5d1eca3d7c17f8e6d0032068429a8de685ff00e406380331eca3d740d0830f1bcd0b5e45e87a482d722ac3ab40b5816a00cc0b583770242047417f82d700ae1a648ad90852066178c401878922b10b5e0b5811d06ee02d417f8407024200ccb5083370d32456c6c48fd1210a454c1d580f70d2e47443ab926111e2477c29685630ac20b5c2954337ad4245548b4915d1faa0cdc605908901ee2bfc3d88ecd09aa211c406871a85ff021c0908033001a1a6402d824b05fe0d8caca880323c245d21b1c11d000a1fc401980d70342087a17fc12100720242125c1210066016c08e91711fba4104849917d114a00b43dd87b70f623b4c4438847101a247a05ac16b06ee00e41b180b505fd02be05781c9033608b440782ad1106247205ac121001a0014a408693016a55f429086cd2d161df4328824a85ff00e4002869921ae4354ae690dd0a6a0684711416b86ee05ac1b7823d06fa1a64019829100720e940be80f105d60bfc2d1810c874b101c1278b2b1d910df61be823c8413167c19e816925e608241e7437d8da61a648aa803322a60a441d283c302fa0dc4055859f06fa0e8c1c9818a87871a648aa9153080e00cc8ad83b58bd21eec3db8501110e211c29781dc874b1b4c019915b0bbe0a4476482b3074a05f41b880ab0b3e0e741be8c39107a0e4c26a884712361b0a1d2cec9080e093a1c3c387067906de0fa81b701d6180a1d1c06d07450e1e2cf83868747041c1c3436f82d60dba1cfc14b2ba10e1e1cf837d03020e1a1cfc2ff08190e1e1e780c305d64d420c5c18b15be1654395437d91720b6c1e7416b86ee01041be816b052602d42288a7f003202040198699070e1a5c8c1853522e90e0634986cd232105ae0b5867903b600cc03c80d7049d05ae019829302d6085c34c805b07023f6c2ee8f94870300cc01c82490ce6024445285dd22ed05ae14984510d32302434b80331caa460c8ba82650bbe17ec0b5437d8072010404d437b8bc206b2086c17d015604341f2862c821b05f4055820107ca1c82081c0cb021a040a1bbc53b060a08f2064c039006200b4064436f80720d8e34c90c8868f0d0c38f42e585ca0e7a075c06f020e14a4075429f8512575c258829f072a1a8a072c5f301c90d16a5d929e814b12c414480ff252602949cb40a380da2fc2028c34f01460144a588003001200da051c6d7069e1de437f80992a324b9c35283c1076a028c05695d106fa12444f440a3ad320e64051432b823a0d1201cc0390dae079c1954345868e1f9a195c03923ea0a1c006934f06520f043ca8c15241d0a06142934f05020c9e1e0836b241d06762f0819c86370f041b488ec861717845c2403980720b8636682df8d26079c0068036807300e415ec2c30d5a52ec35582472972000c20d42b58ad21d52157c05b1da645e48b887e11fb909e68bd804122a9097e1e384028477177c2bf40d98586004c142824706960a041de82f50ba1033634284ad01b5014600d8087006d00e60288039029e0b82028c03903ca00e40a7803908aa08ec01c8051019a))))) (q (q (q (ReplayFast.packedGroup 6 0x37d20cbc72f08fa088a0cad2bd224906268878099222505e65fd8f3a82d70c9487f41579bea0d4471941519f6e0d4488741438d2a443a09bd113021b1a5489340fd803e1bda069d61d1e8101a634c86d303f200cc01c809122ee4dbc8a9853b22e2016c0698ed11fb6159c54a80692992224c24984d5104e02247ae82a70f2e0ab49c18e4e81a71b4c9b791531fb6211403495a522e502f6029801d0d321e2489a405380a600cc3698039097202f40fc809100821a6408685430bc207d40a180fd04aa0944129815102b60574069831305ee253a07ec6d303f212e42a181f5026e05745bf8b5903a603f209bc5e10da607e43838d8d1b124744402926116fe190429685af0c3222b40ab888f026e14347e880bb03d615a40c4915712864af20a1c6d303f212e4019854303ea00e404885e10d3201040a1802d04aa0944129815102b63a3c40d8f8282871b4c0fc84b90a8607d42f091d1100a1ec49308b7f0a5a20342d786410c32086c0a182230ace39fa0adc0ab06e205f45e281191751054601484071ea20dc417b8bc4828736343e188c70d261afc4b3410d89721b4c05e81f900a600cc0a1810d0d3200b412a81b902a207d402d841d20820964341415188ae0544069410d8d3212e401c86d303f2024429d810c82871a6402980bd008212e436981f90066050c0ad802d04aa05ac13581f500b6410412c92bc82d700b425c80390da607e40488033055e12e40a88e8f2086562c7c1415b897214ec02d82231da5050e29d91548257072c499410d806645f407b810b89aa214207ec7b528ba0ec40cf40bd80a600cc369801d008202f434c9129227a177c07e8ebf0d26042cad1849300d23f12085d13d0bbe44e409595250aca0b4426a96730d5205e44b040fd89ba06a47e240bd8da6007434c93c5226d014e369801d0072031c02980bd05ee00e406386b90a42098205ed47d217d014e0298039018e007407e92e1017903f625c85430072031c369810d03f20a9c17b8077080602440f983e723e60e7487186b90a02217c441880f033a07a407e80e9021609c406140fd91d203f2086c039217a3a94018810d218e177c111936f21750436752879126de42ec11193dd0b9e13c486140fd8072373c71184391be5014e00e80530072031c0e690c121be032617b873680a700e406380530a764b8486040bd807202f2029c0390da612e4064805301fa04942bb869902b503f625c80c7218207e417b936f00ee41948f990cd21c6088a064c039006203240a890d680a714ec754401d82d61a5c00e803300a6114c148814f032e0654011810d028605744b581b11ed60b645f9897901fa08e419a41b182ba00cc229829103620b6432382ad17e61a4c4bc94110d5603f43cf41b1804600cc1da8f788287014c00e816b021a06540118197029e1a5c019842108a60a444b58f71230e465416c8647055a0e0434986db0d5a25e43559411052a52ec26a814320a60cd42228b71246d04360ca8197029e1a5c0d8896b036a04347b541b5829e00cc0da810d85b2099401180330e3e1edc8ef833f106a0e7412b8357066a0d6c08641b580463d647bc80190a1106c634b842112d60ebc8b34195832e053c34b803308a600e40ca896b03622024ab084a90b021404048932f1ed6463cacd820e8363053c1988e5d00660ed47344195832e053c34b842108a600e44b58e631ee2461cab084a90a0206540484197829e1a5c01982b1032e25ac76e8e75036a3ba20cbc42108a614520b5c053003a00cc04d410da2c2589c8b740afab0a0d8a036c107002201b42f283ab015d026e2298daf0a4e026a05ac01108a612a42648416803b014c0a780b50d2e00e40638453003a04340ae8a7f0072031c229931f092605ac0cb91e11f5d065e2b39401142d05ae22991e11c4d043601c842108a6043200ec0b508a6108434b816b0072031cadf8039018e36bc2c0931f092611642108453003a07ec0488197004649849fa90e2832f373c71285e10e5d05ae01c810da3c2439a05ac039016a065c086802302d62cbc0d890cb2c4e434a0d8c039071e031a0cbd5bf018d05ae01c80c71b5e16041c78fa5219e5004343410d818e0e3c71040b5818e10841c790cc813747840cb40698ace2df2029c09b0d3202d4029806903ca04340398b5902d6566c399416b96b201cc34b87770a420b72086c2b10d2e0ada034c06900a50166092805680a702d404d80330d320a4402986cd00b20ba4086917102ba05ac0ff8029005a0fc47ae903f020e01b40d841ff821a45c47ed856700a6057436687df279905ae1588ed0821b14ec1744059816a1a6404d810d0d2e07fc0ae854300a61b3436d80330522092c016825504a2094c109805918123f8c098822f1f0621ec0db85df04b101660ae85430ace2a549258059042a087c0b5823284970574019932d055a092c1da8fe284971d6c5f141ff80a60574366824903fe0b5c33941ff8d9a07fc016825504a2094c45e8e8f0d2605f40558371128a04644a641ff8066093c1da8ed8821b02d434c809b00a61b340868697039a092c0ff917b0e721a74249826da65a591c9db410d8d32026c0e682b11da5014e02982e90da6073434b80330d2645c48b9856522ee11642bd8fdb06860e6c3a694bb105a20ac15687f51162099c11f826d02661b9c2e985db0cd5) (q (ReplayFast.packedGroup 6 0x4fc348806300ce0214063804308a6032c8868fb70ace577c1c2951709aa444c96f83cb153a03842e7888102a206e4ae8831b0295038600684db1786222a065c063027e019c042895308ae04fc34881f900c6019c04280c701960cfc87b800d00562fbc8d387732659032e0318457027e019c0428691001a114c00883390676533c204895304b605f41b080c3021e0a2c5b940678086577c34881f9003a018c229832b0d2207e400e845308aa229c014801d00c60bfc34881f908ae114c34c91370bd244f2031c0630886010c0838011051612d2031c0430016041c0748205001a1a44008806306762a7406181d707da028a031c0430016041c0748205235a196c9a8869108ae114c00883cb0766068c06181f102c61adc0c283fd0c360d8439e83a90e55010e34881f908ae04fc006800b08aa00440b3804308862a7418083cb01d606dc033806303e206fc0b1820101ce061435a890107b614dc1c580e080c71a440b3813f03f2110c18080eb153a002c0ec806280cf1a440b3813f03f2110c18080eb020e2a7400580110166488431a80638346040c0c2890102325aaa021c69102ce07e409f801100860c0406183b303ae0ffc05140438d22059c16a81f9027e003400580110632043c18b806300ce02cc9108b1d0b96135429e86352aa6032c355820305d60ae40b4804325b608441ce81b284b717d488f41f788a607da0d9c45108a611540d981f7803a0b4a0d9c08504ae43ec225829d0a0a211c16890fe82cf1044192413f87c6051209ac453007249f47184027804e00b4042411581ba09d41b381b28173017413a80b900ba045409a82c906c904d612180050dc502e602e80b9059a0c44a5d8240822b04d405c805d022a07dc34f86a12a4e059c0a08311018504d605c82fb04b60dd43c640b985620172042ceed010a3cd418f8f3b0ace0e0479c81351e22178469280b902de47249ee849326523cda09ac0851e6a063409f80851e6a0e0479c831f1e76159c9ee8f3708ba39ac31e81348173021405c8f34810b021418984511e6e1a5495e8f3e810b0214189c16f07023ce4189835107050e061c3838100823cfa1c3c31f1e763cd40a78f3723ce3bb2189d293062613ac79c4313863e3cec18981a11e810c4e228920b241a0c4c0b74085a7ea021479f84a3070e0e0479c4387863e3cec7a085df0f050e0e6f0821b1e720c7c79d8eed062615a418f8f3b08a248343ab8f4086273cfc189839f06a3128c18f8f3b1dda15a4228848d0a02545c8fa8f40827f02e40b74135863e3cec7768567027e2c2c09a413f863e3cec77685672c6904d6467882d063e3cec0ae8453001e3bb42b38017018e1d1409f84d5241605bcb148343249a0d443fb93bb026a17841f0413f863e56dc79d40b9870e1b3418f8f3b0e724ae479b83831e7204fc0558371073a1cac39485810f0e02e43c88f40827f0e6c95c8f370e720c7c79d8efd027e23321cfc14f1e710e6e18f8f3b0ace3bb21c3cf3f25720c4a1c1c6950a2e3cfa1c0c14f06250df613a860686571a647a2416f82de0cac02e8f3d159e0ddc063816f00ba3cf40198f77084204f47b788911bd90dde7b4832782de0c9c195c01b0072057c79e4327828a3cf40a78ace82df0ddc79e816f003a3d2a0b7c3271ec20ddc79e86971eea05bc19596371ce50dde1bb832b1ce50dde02e8331802e057a195cf57064e3d842108f6f0ee211740a78f68864f3d5c1938f6f126e1a6479e805d06565aa4784432b865637b45ca8ef686570f8c02e432788ae1a542998f74864b04841df431f88423cdc29d884a863b4db45ce43138d2a3cda17fc0390066031a17ac55d01325a32172d0ff0eea3cd216dc7752ca50a3e1cc828e858b4434a92910e851b1b5c18d832b0281086e012821a83ff01d40ff831f26a1095e88c86952215046e08d82da83ff33f4a949350833f184479b418185f64faa0b0c433023a05820b2c1ff033d05861af818102ca54240b0419f85520aac162819e81df01fc077827105ca22d4a79825681df01fc06a82e5051a03ba172c2f500fe197c16282e511a9095e35b840f0cbe0a3434f873b04ad0bb6006840306661a4a04ac6d5012a287c2ac40958daa15649df8a2101290b76ae6817285b316b402e42d78af616a4b4681a712bd0b46439876e856f0d0c95342af84ea0aba158c1150d9e045413a86c9055f1a7ca938606852f050407f40ed80ea03b2134c2752d32114434986a10d3e549c377816684c3051485542598d5652e4356425785da1c32127c24f0eea008c12495bf03f9093e014896b052d07f671b801d1c8503e695c80f90d2e01047fa40f983fa008c07c814f231a128c210846b232503e607c81fd8946093c09e84211cca399c2b48343029e397c12b81fd0c29095e251824f027a108473284b709f22dfc70e93c11bb64a9c8d18e43055a359a129c019240d03e6251824f04ca094c07c862084a7108409e84a3049e3fbc8c983471cc9093e01c931f018d092e3ba80c68473147403e85f709a5086e00f8f3684270ab429c420f80724324019915a83ff0ec41de865e83e700e485e8033227903c617b84030a8a1484abe80f128cd02761348015013906e60158027203106d657e84d0836310f418e8b168307445c89288191d71037e33e94a7020e00440c184d5162e0ab406f419d804a) (ReplayFast.packedGroup 6 0x19c5d292e10109048e0709105019e019c210911d02ba17840918eb900e205ccb46962b2249048e26e872f27da4ee2087c4d527a1038618280e11c6611440678067223a1784087910f004a06b408cd1e12245043e067806710a64472070c0cf00ce0c1488e810f019e019c2f0801508a2038404287c717ee407a087c861221d038601580cf00ce14148e882ef20ee0fe489240df81be14ec89140df8842050a067c14f221e1e24059c6952245019e033806380c602cc8584063819e442c03180df2201033e03191011f72128c9ba8581019e05d488b85690c424e6c1318893111a1a8a067cfb908a20d0c5f9911680c702cc858960701c2018c88b8fb90686033c08783d31c5d043e0319117016642c40708fb9068612ac40485810c4219c4073c2630cdd033e06792b9222d033e80d80b3019e42c4b148eb5105e0cbc92640cf816642c4b1483430fee20bcac3924d242e01141568d6d21e902ce05980df019d02ce059910081bf1a5406f40b380ce3ee407393f31c5e02cc7dc406780ce4452083d36f0dda1a72033c42100ce442a031c0632572442a081c053192903ae2b3948280cf14ec03340e7a3ce442a070c0632215037e02091188167108488a85672946021400f87bb272621d42c080b308c5033e3a4910a81971dd404240b7869e575a059c493092a123c88540b18da60dac19240a3a7960212033c6952231016e0298a7e8023004400780539662010a027c45708a2114c16b4043827e114c0058043009e02c4051806700a6041c065926f06f202f4006869105c6051c19d4053803a1154048845300161a64029840908220dac15582d280a7114c22b82ff08aa016c0fa820d06f2250c059845308aa014c81f40b388a611540f580531eb9019e02786990086028c0338691001a0cf41ce8339067e02c4027801d08aa024422b8453226e42f489a9027016600b408c40678d22003419e859f001600441de80668167114c22a81f3226a409c3818f44814702c4027804308ae114422984550866028c059834907260e2417f820d0af607d434c805b128624944ab89610276248a051c43b088610cc02784550086024422b800d0d22114c19c833b06c20e2c05180c705fe07d41e782c7016e033c34c8f8c819f25544a3822b129502de22b8453052502c6021800d0d2202c40b0835f01660ce2058c00d0d22002c058833d06760da405b87d1055102de05880ab03ee013a058c0430162013c00e845305a6114c05e40b1801600441de83b100cf030c08782bb162d013e22a8043012204fc22884530022019c06f80c7010a013c0b080b1016e4404885802b00021fb434a911902fa0cfc7dc91a70ace04cc13192a9290502de22a80430122019c06f813f010a004402781610162114422985e1016e2e9487f40b78162178409f84530016004429280cf09aa3edc2b380e1016e0ab40a582c7063643cc29c911281c30fa42dc967b12c1033e2f0813f08a64ff49f240b188ae04fc2298455221a4454282802b174a1eecb0b8887078212fc26a827e809f02141ce845708a6002c22a887f035e06e40f5804f221a44542828b8d23b61ebc44381c923a612fc06784d50161013e22a8453001a115c1ce81af0372013c16a81eb01ce442c2c484371282446c1fb85a8809f0384073910b0b1210dc8ef95fd2236013c87a40e78bc257e2070d10d268a445206fc06701be110c21e84350086002c0a5810700222c5a06fc00d0d22037c19c80a381460e341c5890081471024008923d01860f9c05140df820e002c1f280b3065a103406140b387260e4448040678086115c09f800d0d22004419e833b0712019c0c880b3010a041c06580df01860fb41f780a281bf115c09f80b3010a1a44006833d020e032c229910d08a2440c19d83890016037c0d78573064200bc091824c81bf10f40838457027e11448818691001a0cf4005801101bd02ce22b813f08aa4454229910d0a0a00ac006869106760cfc22b813f001611540088bef174a468c44385cf2c2e0ab425f84db09aa043c0594067801a1a4419d833f067a11540218091027e002c00880670bc203840d780eb0206039c04280270c66201441191a281cf0e2408380cb01ce15ca065c00b0195046640295892345040e09f80e1035e1154021809110d2019a075c13f01c206bc22a80430122019c2288453215e0c342c488ff1651038622a80430122019c09f84530156038485b90ae81c31a44006833d06d2178419d838908ae04fc22884530016115407090ff064643cc075911303ea0dba075c14b0d4a1d6c16240e788a2115c09f845321fe1154171812321e634c403684d522261a9416240e18d22003419e836901560cec1c4813f08a2038488394f50a02141404291ad0246161c9a6929a81c31a44006833d06d202ac19d813f001600449ee85250d2a448c042834d0e8e041c06fc0df0362135c07485b51201019e22a804301220034348833b067a04fc22990b100ce02ac12b4067827e1154229910b07120d5c00581af0b1257f4042810700ce032e208841301d1019e2298455027e442c0d7802f08a2440419f8573024609dc8d3404380ce115422b813f00861144880845322164454031d1e71f71010e0318457027e019c042845108a6010c87f85050056440c34882ef110244242e792df07962a74070404388ae))) (q (ReplayFast.packedGroup 6 0x157421780670bc2152c44a84510db647d4889811105ce43ca081c11700ce052c08190fe829717843dd889b152a3eda08bc1cd221a10bc87f84f300e606342a185fd221e115490581e10369040e00c842f0fe2019a07ec12100de216c210845317e60714b46810310d6075c04280fd27aa38c207ec1d70242114c2108bf3038a5a340818871238221bc421919d10d621d4037885b029e019c07e806b009e052c7e0852f022d075e027809a838b01bc1294103829e019c07e845317e604840278103013602120a5c893029e019c24d80012212528c0694117905e0484037885b084201ac0a78067009e045c0a5849b01a61eea0a5cfc10bbe052646f81dc822f01ac7dd86ad078a0ab4926819082071084037885b017612bc035810322063eeca6c811708c9040e210806f10b602ec257806b029e019c0818fc101a644246208be3022f124c26a86ad0d3a1a841e282cb051d040e2ef854b0bbe22548ce8843041503f6090806f10b6235c027842108a643f487b8e291f66177c5f9806b093615a4449886b020603f4042410391ae108487b8fb300d615a4090931f25e2124c23190f081db053c4448066818b162c32a40ada3ce39ea054ce451fa218248aa408f8a02023c14c80f3018a0b540768084812b052427a864a80c3007ca82404f8dae4dbc04a92df24ca0e24054804f0ff6018435583ed06aa192c056809880c349941e586d725be0e2402787fb0ec610540a2806106f2040c96f92650712052c03786d709be53140f3811680c34b7c93283890296013c36b8791298a0eec1aa404f83ae4b9c01c809525be49941c4833f0152013c05884cb00ce071403582f50b9e050401c851f0d5613543b584c127ca07ac881404f82424d3c96f926507121b5c0279211028209bc0ec404f80c24b9c01c86d7009d07ae43e8883115e4704a1c93bb1f690186090934f25be49941c480a90dae0c6c14680c300c20c640ecc1e70485018628f80610d71075e090934f25be49941c4801703ae076418d832883b304149738121269e00e436b926508d24844027c04f0d25075e00b8121269e4b7c932838901620ca20e2d2df24ca0e2436b83cb02422f0c3b383eb0efe1e041aa81bf25b2005c19441bf879604843a981c4812b1b5c1e581210b3217fc04a87668373137405fc56702ba150c0df806b058a173c2ef8465222621bc43a87d310861fdc41780bf010a01d496f83cb067e1c1205fc4bf16e202fc30881b902063acc04782ad07aa43cc90b80ff215d06fe2b381bf215e11940d4886f2226210c96f83cb067e49b41568430837f05742a392e71d6611c488941b78b42009c98b41b381ae00bc9be41af80ce007489a417b8d964dba083c06709ba056475b409f9f76027c1ce83c902c244847dd9103156a240c71880ef00cd027e20180852ab600ac0338ad72835023680e8fbb0396041c71880210fae064c3d8941b067e15743e982ad011a03d4042817b0322091c94f8005013e5a320bdc2ad067e0d0c159806b21ee05eca7187410cc5041e7dd81af0322041c229813d2ac2440c0d980270a36019cac581a28367114c5b881a397e601aa083cfbb035e0644886802f28360acc87b81a309624dfc2ae91e9020e01aa0d1d10d005e3eec8818b71034601ac033851703631a5488f41af81fe4fcc156910d005e506a0c9c16d17c24eba097c33f1f7655fc2ae812f0fae3adc0c9834f2d19064e0108fbb0f5e1f3439387f30f62210c15192e5239a0ab416084d500ce43dc2608193283d06b6b0b84c083474434aad87eb0109061603390750bca06148868ba5054e02120c2c7b5073a41d403382a7010a1c0c0c1c295203905a626e91a1284a139a0b3c2ad1ad9058e46e817c82c311d42fa8041223d050e0a281910e5a3ada08cceb71d6258b475e40e1829e019c7d980e1109e43c2070c13d1c52128c247848d0b0214044508f3281bf0e74afd40cfa7ba01aa05ec0bd05a501ae05990f900d638cc06f9105019e019c070910f08a6108488e91f5224a026c042801f0769038605990f9004a1a5424a8ab50f6e448c26a88470a76077488e85010891037e9b780df00ce053c887869501c61b3c89140dfa6de01ac71980df221e108488e86d7224a589c00f838f0109037e2288695023101ae03580cf00cd01ae03580df223901ae25c80e10286443c229813d220a05740c1806b29a641da0a1c0e1224a177c1778bf7010a407c08e805b1d72065c0d0910481c31b5c9b7910527ea0384887413b860e0fec1e8837e82470bbc042411f80a61a0a070d1e71f7902ce06780b320ee0fe403d83c701c2443c210811f203e048c0428d0b0442081a091c0e1221e02cc83b83f9224a108488e80cf00ce177c090807b024644148928421223a019c2ef87a90306216c71941238842447409e87a91c65047e0678067023e009c070910f08424474059907707f2589c892411f81c2443c210911d016641dc1fc9125019e019c2ef845303f6047c99980211c6600540c19104823f02cc46b907681c302cc83b86950272448a059c0e1220a033c03380b3203e048c887802f10d244742c78eb9027622742f291248167048c88780e1220a033c03381431d7202cc88e85e1032d02ce0709105019e019c0a18eb909ba048c887811f0165050e08e8123221e033c033807102e644942f2813b819e) (q (ReplayFast.packedGroup 6 0xb4024804b001a001400482dd23c21fc434b918f056a462a036c065009200348f0802d000a1fc4ae0406580ca00140c781ec80cb019400691e1029e1a643fc4065809603ec01c802d0092078408e800d0ad247840a7809d018e47a4339404980ca01240908005031e3e44af592c91a4209cc70d80970d3257ba032c049024200348f090a4809304840028049031e1ee2024c06d009604840928005001212c49bf829f019a036c048884100ca03c4024406d811a0484002806d031e1efa046c121000a063c3ea406d80420312025c00503b202d40eb804b21e60484836811d202a023400691f5068243f2025c0b503ae048402590710d2a41e40978121016a075c0259071011a04747fb85890206573483d9453289609cc26a92931c21012e00691f50206075c09081250096021cb0b404b820604940438189022e040c05a808d03ae047403380950396012c0c9806d1d15064e04681d700ce045c2c4869b29ed012e08b81d7023a408c0258ebc8313045c081808d03ae0474092808700ce0624434902283130eac0c9819a812b049409081f503ae045c05a808d023a57d404a8fc10b121b4c19983ab0b522faa08bc103016a02340eb81251f6e57348898117010e019a08bc5e1007e3acc3c78907101a203c06890ae812b4dbc081406d812a01b42928efc812b00140d987f0809702342c4810303ae019c025808d03ae019c2f08103001a4ee446985dd09aa2254406919d0129040e05a808d02ba075c08e812120de405c87f85890206062403340b5811a05740eb800d06b6045c090808d02ba075c1ad906f1f6a02d475881cb21e2049400285e3075622941a990ad2d1a0d3c975822c8327203440788951106154a05ac193027a064c046815d03ae0474090800d21e241bc80b91f523c202d48849107035602120c9c1d702920484046815d03ae0d6c83790f1023a405c71580210f76221c9938847275e203c00685e1123e1e6c884920d220d050e1ad9016825f1e2403340958e3647d40fe404b80420014004816d0f5e20143e684d508de11cc249855d009653940c9408d83c2075c0928f91223e0774b028fbb023a40740978191012a38c40f98eb703960acc0a183ab2242023426a81eb17f2192c035408d824a581408e808c8287064475b82b3028620f40f5932283e7078409281d703ba3e4488f812f012a38c421f81e1024a075c0ee8f91223e04bc04a8e311f76064408e901d220607c488e968d0e3a000401395bf0be907c63669570812b04947dd81912c0a047480e809503e6440c184806b0d9a4aec0f841f380421eec44393af101e4c9c423808704f6019c2ae891f0f964484976806a812b0644993882d00423eec75b81430396485c1ce83ab032601ac890809505e904be09296051f76047480e800503e638c40978021048e0914ab587af055a098c75b87cd16ce506c0e594f9224213540c9849308de0bd20f9c125223e4fcc0f8c695221907ae26a8009004e00bc88692c122061374a9f806683c300140ec41dd83ae049400290f703b3057c0a241d783ae00140c7801d0179075e0eb801d024a0574006869723c245220ebc11d024a00741ae802d024241f489680bd029e5534895419fa57a441a0c4c5e102f74cbc241926082c743fc0b181038d2a040a0b1d0ff00ce058c292808482c7019c87f816322121b5c2a195710d2a441c0bd82f517b6405a0bdc6d706e205f43c8859f0e520e5437c835482c71d140b190f105ce2254ab489630b02161c80b9107023a1b4c1874163a15a178434a9107054e0ab45fb848b202e20b40b14149829e019a0a3d4d300cd045e8fa910882030404081c789220d040634a814f21fd039e890856722110286b39923b0d3a1a841cc80a081ab44349fe80bf221611545f9910d01aa43cc9fe80bf22161154349815d01021b5c3c4911301ce42bc159853920e201f411c8419083e04044bc82630b3a0e7427e833481cf01ac07388151e6e17f43bb861105120402073d113000601f4b09821320e102fe1dc80be81ab039c8868759222603541dc806b221601fc07780f11c5a086c2fe40e7a7fa443206ad10d22260ee4885851700fe03bc06a80f11c5a0b5479b87ab0eed02fe26e911301ce21f443584650aba06242b280be81cf013c83888db017f4f1c886403f822e43fc25c80991f6e41c42b3804f017e444c26a924b112a4674421803f221e00440a490f2807f045c87f84b91f6e159c04c9071009e444c925889310d61fb4a6c80e7215e00fc3ab40e790d6536424988af0ace0d0c2fd80e70dcd00feab582cf067e04cc01f80ff1c5902660c6811721fe3edc2b38b2d022e43fc04c90708023045c87f815d00e251743da88d720e2040c0088e2d043600840a3857d2031026603393fd020602040ae80991a4a444c44a9517233a0b9c28090f303ae01c40088e2c813302040279071020605ec905809908aa014c2ae80671c5a17846928af7112a13548ce884311be075a0bdc103022e43fc035856502f6019c57b84d5022e43fc081806b02f6019c2f085651a4a225442184c30a0246740ae808103ae38b40298683033d075e10d82db033f0774879417b82ba122440a819e822f13ec5d590af02f64434217811700cd06d6838804f222505ee0bd93c71291045e0ba806b022e41c4027814b82a2177c889411784f6) (ReplayFast.packedGroup 6 0x3441ee80a1085606c2077c14f2219028613580a081cb0c5403f840105510286002807f02aa1084a3e86d101de039426780a10d02142c2aa84c509dd03eea40811681a30f740a7845517e601ac068854311961e2433993dd01a90346080800500fe05cc19b406d80da058c83740c5a57a033a05ac06d21fd02ce22a819e812b3acc06a90fe80bb017417f80b3012a019a059c00500ba0bfc04280c7029e443401581090dae1e9487b409580ba0bfc04280c709721b5c04a90f707920fe483a811f00d6562c7dd4095800a0d8c44281bb015e4432049c085278e11440278695241a447c2929078811b0014140402f81a200060468001217200bc3a49112805f000485c808d01f6019c2ab8e372242006c22880b5005e0094042902324ea1fc483d4001800a023422880fb00ce000488980b5010a03a475e8fc10126005495690fd05660312049cfc1011a03ec0338001222602d404280e91d7a38dc2a88025105a02cc04990fc80033f040468095010a000409e8e36812b0e3c046d1211f82442404691e72225023688491211f82159c07d8067011a0252094c0050911043626e8873110a1edc23c951481cf444c210808d01cd034e28b806a811b10848908129011a053c0338b7f01fa41ea046c0050842448404680d3021a12240a3907a811b108404691208253108441f9120824b062c0c3411785c20af2069c11701a5026e9fa809a82430e5c11e411f809e1a9208ec0230435045e17f840a821f0bfc10a410d80a612a203ac075040d010e01c8042820700e403340f3800a047a076c005153503ae05d80c681cf444c89080ed1d79027614486a081270acc002941f073a468c90b833f2d4e01aa045d5d70512557c3494001800a007c07d80670002024c8894001800243f405980e6800302ec04e911301ce00040458ebd021e04a2073c01f0842448488480e711ed027600280fb00ce007c049c0b50a0a442404984872241024e24a80ea8117001404e84210002021409e8e370166128c9e8809321fa1354033812909ee3af2000c0850006006400a801b1d7a38dc06990b91f82001400087cf01ea02cc9c290fd0a020acc396844d01160e740f481c9039606f483d40939c6e4484049808501a602d48e893152225024e89080e91d7a024c7e040e9800a46ea049c5e1016643f4074888710be14049c29113005e0094049902306f60e74055912681d3072c05990fd05661f6440987bd0f76022c0cc81d1004a03cc0f482d5222612dc07440c5800a12e410b929320f6585c26a9415234102d6282802b26aa13549498e37018a02d485c40c5816643f434a9127018a448401790231f8214142288103257a01aa081c103010a043475e86db1291043601582b6820700141a184b923763af40ef83f3105a0e7444284c30b9e342c062961681a3108488980c58d2a14ec893402f818a38dc2c4802f27024dfa062c2732a7211447e08569018902d601280b526aa1354b3992e4816b114495e810c8167034488980b3224203ec03380b510a641ea068c0b3224202d483d80fb00ce034471b802502060dec893410381a238dc01280b501f602ccb0b912108a206545bd8fc081f7033423a8789026d034600280d1103e019a068c005002a11449568085027a444c015929309aa556205ac139026e02d403380b3224204f471b87c1099a408c0108896816b02d4066c14f222503160ca810c816b1a5409c91268167108488984470219028e00288c0813b4bc483d409588ba3af2046d4a31f81021e3ba80c7010e053c36f4087800a031c2298071250501b60a78065a1e2108403280672206178417983f920dd01960338421220611d417287a91c5610848818fb508a601945f980b280cb20c42f840638f523d0a02cc145215d012e027906e805b435c01c910c804f203440780d0801b00e41254009818e03c485e4005805a001408e8125001a478401380090a31009e013802d0066001408e800d23c21aca004c02d000a047400691e1038600348f0802d000a002434b95f28013009c02580092ae20ccc15482ad0d9a00b4002811d001a47842f182670d2e415a016c00503c2012c08e8125001a0024ae4960b005a406416e91e105da408c0d38efd00563e6a016c11d000a0784092960b02ba050a013c05900da012a002c027005a0014092814f00ad009e016804b004e0034024cbf31195009e0f08125000a3eec02c8191005a01240068eb7010e440c013924317e64472013c04b03c20bb401340598c1a012a016c1e1024a001401680391f760124025812100120b7417681592c2e021410e8eb6805b00140f0804b024a00240168fbb032255c417686cd0666009c88e88c3055100b6016800500960494006800923c255c417686cd0666031c15482ad0d2e3fb45fc9190809300140f08121024a41d401c8091000a053c092812103c2016483a400583e200140ae804900c63e4442a406382ba001402480631f2248a2031c15d000a0124090800d0ad247840168697047a42345bf8396809300140ae81e102420494b46906f1f22441ca1191c102021a5403190ff29a64ebc7154005809201940f0804b01660234002818f0ad20784590809522221e2403187f10bba0084716409583c2012ca11889b05da028a046c1e1000a063c7db886900ce1e243d6406d85da031a032c06d00ca)))) (q (q (ReplayFast.packedGroup 6 0x38d434a86991f7e11d405a91e701b20046258869d039a00549bf84b10b8a036c97686ed005e51f40084113839a1a540a283e30542398c6fe91e704d2392a088c6d70d9a00bc11d806a820f0cfc1ce80a081eb04e48b740f18d2e114ca6e87bb266a2fcc8c5400d801a000a062c4550189039603293dd01a7034c0334047808e0bfa06cc23d02d5033e498806a81870734a4080d700f209f2060c1291d6502fe5f980ce817711fc03340b9885e019a05ac1cd04b502b634c8697225225ac89840938126027e036814481273ecc34c86971f8a25ac7e640878c7e19243a8406d80da02e2040c4950eb64e3203dc11d0f7501b617e93ea80d3000c34c803921aa000c03482e880930054078400380f6000c024861f05e252dc036824702e20a92036c00305e24ef4024861f057e01b203dc6a7000501b606180490302000a024c2d9000500460d080668007004436682df00221b340fc8087010201ec001804900ce0a4403680910bc214940428047005e1204472840305ee0e743a887870d7a14042f495370339021e00886cd03f2020403d80030092019c148806d01221784292808500b6065c056408182ea004203dc1cd00f6073488181cd0092020475b807105ba00bc04382c70309021e47980108103073400886cd0006012403384dd013e07e483a401180220734040807b2205020600881cd1f76020475b807105ba0b1c3da83b104b1020600881cd01020644035804900ce562c26e907502ce08fa040c01100d6000c0e6804900ce0204881810702b23adc049808710de118423e87b08127004c7dd8c0508d9021e00881cd0102440c02481070006019c42181bb010a01dc0bb4081839a004403dc1610005004603d801100d60204063905d08060a9c1ce80c700ee021c85681370006189402480670bc20b1c75181c71f41021e02480670bc215fc0c4408180d60204043800327ba0364715408780060094040807b00d607340248067010e5a345bf408780064f7483740818006012403382c3068a0a9c049407b810e01ec22880110102006cb3b40818092019c0408003018e055450182f7054e00bc0ff85df17ee401a03dc07b00d6000c9ee8fb480f701240438081002201ac00181cd27ba01ec856804f084e0bcc00380e516f501ee00193dd0ad201ec06382a702aa0bdc0ff8b21200d01ee228807b00060124033801b01ca1bdc2e785df016a00ba043c011010e02fc06080bb1d6103068f38002817f01ac04385690022000c0248067017e0b041ea802f054e054c04240bf818e06241534087802201ac0438fb5014639ea05dc6fd009e04447514087810e13540c486ac810f1594001804900ce030423285df10de00bc42181bb010d004611480030092019c008809100cb1784032817a810f280c042401187f2000c00880250092019c01785df126a000c024806700d600bc00880250bbe08a48e8809105de021415382ad04ce000c34a82291f7e1b4c23b4065890a2482008c04900ce00bc0358003024601dc11480030522004420183c700da1a54228813723c238d2008c2290006012403385650e26097c04840038092019c0088003010e02fc048829101760194065d557257201aa05fc01108a60734024806705220fe401780bb00ca02fc26e88d717e6046403540bf8092019c00185df0022114c06081a28177004402ec45317e625ac1d040038022073402e80bf09aa25ac001907511e60e82001c0cb031a07349608e3101463adc02480bb01ea063c00182dd1f764664b0b81f5039626a424f8112817f017400880bf096e0b7205fc1cd00ba028c75b8011017e02140a1813d1c61050e0248067039a007c98787b102ce210c0d640bf8eea004202ec0110eea0734008808703220124033829100ca052c229805d09ba02fc5f98eb70792591c163961703ea5a342bd8bbe817f0734024806709ba02fa02ec1cd010a01240338011010e064414880650296114c98b801f1c62050c75b805d2c2e029c5f9968c82970a440248065039a3eec0a588f302ce08fc035414b839a012403384dd11ae3ada05fc7b51d6d021e00882290e92021a05ac3cd076e13a495a400f88a2003a04cc01b006d00461488011016a11445f9809880233edc04c81cd221a0124033856700223acc26e81b90a8241c204cc1cd221a0124033829100d6026475980bf016a062c26a81510dfa013c0a590ae82a30a440248067039a443403580991d6602fc05a818b09aa41c42f08fb702a22e1436290ae83170734886806b031615a47db418b8092019c0e6910d0316119c017418b839a4434024806715ee013c838400f8036003a05fc565017d02660e6910d0092019c04c9071007e013c2ef802e8133019c2f0809883130b1c1618ea281cb00ac012808500ee0394007801b1c55001600281c4830f00140db40af800a02ba09ac00502690456002811482e700141364163800a08220aec00503a505560028216828f00143d24143800a1a0a09bc0050dd5047e002859e81bb001406e4117800a076a084c0052d4d00de002803681f700148cf40f1800a4aba077c005253903960028b0080b7001402d40d1800a52ba007c005001d0286002833a809303441ee845501f602840c880ef20ea012475b814f01e244340428bf3013e00ac0358fbb09aa0d0c0e780e481df03441ee80a101de) (q (ReplayFast.packedGroup 6 0x794015402d8006002402480c2805700ac18a8003001600242e7804116f61fe2015c4eb0011002e0e680030fde0104004c00b0da607e4004871500e21ed4a2e82c72c6e05940f383b105ee078c1388b028017073400587ef0005002e00480710016000c34b803500d200ac16e8c092306042c0d4402b839a002c0018039006a01a4004813901221784a2e82d500861d140fa802b01e6014a015c00304921bdc5f68b59005600b2029c25504a2056c06b4043800600e401a800b00d204e4048800900e2010c5ac8b7f004603cc16e8e568087000c00482c7006a01a401c800b027202442f092bd0086014c3ad88da80a7220c44391c10f762a540984035ac9a0022016c56716b24af46044009801600b40048003008e3b6412486731cfe1b4c2b381f91d3e178c044954b1cda225420182f711c20e743f486b68013000c01c800900d2137401a807700a63e9c60480331fc608ec2ef8fdf2b4a1cba029c069000600e40d485bd17c6024416e82330b86087a01ac4dd006a06a40878be2806b0bfc7f1822f0605002622a8bf3039a000c03f80c900720a4400484b916b21ccc41787bb00520944117868b06ed00b601681cd22e2073402b8002805b07340018249005a00cc8be8ed3001600e425c84dd0d2e3f748bd8139012205a448180f7055a0e74a7183728017014c76481cd1fa2000c10780392192455411e8139210a178c005884522a6115401a4053839a3f44001820f22aa016c7a88029047a022c09c8e45210a014c2f18b7b0069016e02d808b1c89002e0e684b9000600e48648033031a07d410791550bbe022c722823d0da61a4c0018fd1031a002c0218ec9233204aa045c1cd22aa000c10780392192008c132808b0972177c11e8fd10da607e404885fb16fe1c7c2cb91568117000c01c90c922a6115401a83471fa102061ce833f01a101e60a2801b01dd01969259455025900d6008823d257a455a015c5df007200441118e7f0e2a010c3dd87391136492c2ae87012cbe1a7a012c0c70eea149c9c290ba802b073400190f701c23aba008c011002a520419b4011802a027c34c845108ea47d4017801123c202d2008c011013e009434c80ba802b073404f8011006a1a640018695002a00ac7df8fb506e202ac0be86d3023e0194a0487390a2e05743948067024a16cc08d8859010a4914282808080cb027c34a86991f7e05f419f80111f6a12541b8806501ba0be47d04065839a004424a8699013e3eec01280ce8057073400a8011013e1a64012802b2206019418e806a80cb073434c809f08ea02d40be833f01560e743698371000643dc00880350e72037439596690322165405988591d6e4914391402b839a0054008809f0d32009423a91e701b20dc40be833f005616049c9968d10b2037413191a7215900ae0e6817d067e1b4c1b8809f0d32000c283872b02c61cc439c808500d65a345f7878a802b073404f8699002a00ac0e68015013e1a64008847500ca02d488186d30f12073424a800321ee00940338ab524b213741318eb7020a05cc0c84065839a005404f869900222e542c4810100ce01945fb935d20de4cdc1794015839a0054008809f0d32009434a8cad19623efc7dd8fb51efa125457486d30abe51f4033844917ee089455a4015839a004404f86990d2a00547df8fbb1f6a3df45cb895301a500560e6809f0d320054015d01723ce407200ac1cd0022027c34c8475002a02d48818bef092a21d492c8b9d04c621640354015839a00440b6809f0d32009423a8b950b1203640a6906f16422fdc9ad806b06ae145c93282f28023073434c80030226005487b8fb31c52479c00890f0802b07340898699002a00ac6fa8e3123ce38ac228920d005e022c046807900ce256405d4079839a38c4abe80790b9e2fdc701408d839a1a646fa84751c62479c7158451241a00bc04286110f1202ea045c1cd02261a640158df51c62479c7158451002a4834017842f00ce03a404285052a2e157413d402b802a00ac02991e08057073434c8113011635846ae808d010a005475b802b22064a4c05284d50322046444281bb025d00ae0e684590d32044c0458eb71ac235740468085005600540bc87bb023221d4063809d0966124cb4684628117044c34c808d010a00ac00a808b23ce02c47e080c5017502ce1ec81de8163044c04591e70d320054059804f1f1d022e0e686990226023404280b10116019c177806500960002045c6990226023405884551a9e352c0428bfb02523ac40458119215902c60898699002a1144906802f034204ba046c1cd0d32023408980b11f6a036c7dd8cb1195a00549ee806b09663e8428b8119021a019a059c69901c902c60e680111f7502360e6811301b6005434c80b1011a440c228811702aa155c906806720ea0644483802e811b07340898699002a02c46b08d5d01b602cc033810d108e233c08c8191011a03fcaeb809d096600bc156833f092601ac14d872f0e96131a08cc847105a52cc0ef883d02760742059c1cd08aa03bc2ba8013257a13540c8895d00d502c606d86950d32479c00880b101de55f400985cf016642b403582b304cd02c634c801100ce019483780db0232004c14380b1052d046634c806700ca41bc856804f0da6051c4ac802e81b7073402d86991cf63adc8f380111d61005608986950d32) (ReplayFast.packedGroup 6 0x23ccafb4023800603c4022402180120734001869701e607bc0e680030d2e114cb1785148037006c0e6800300221a5c287401b8006011c00886970012114c00d802112d658447344021a3c237f200dc0110012053c008800908a6000c34b825c80331dd4004400d802a00b400180470032004400484530042006c34b800d04ca1dd477c8f6b1ef22fcc2ef85fb02dd006e001803901d60994016801b012235b415682310f4e20b200dc003004200b400c80110012008c0784019802200240a78021039a0124001801904ca006c41686971fda1a2c8c8401b839a000c42b81cd10e6000c02480110012114c34b8fed232215ac3498465009a137428a401980220034004401580160054012801b003200bc0638fa301de03ec2b390bf08ba3a92017c45308ea0054012801b007200bc7d9803700d6053c033961123ea039a017c15f002b006c22c8011001200bc01c8017002a50749f58411029e50f40a081c0805f00440048019004f026c0634025839a0064860803921ee04540e68019218200e402190f68037073400d8019218200e487b84a12259006e0088009029e0094013801b005e43c430e8e38805f0064130813d094238a2013c019004a098408184a12255006e012802700660064130801b005d00ce008800908a647d48994027804a004400485df004e43c4add8062804f00643a48260804b004400480190072009200cc019004e00d200cc033003200f2019c033045205140568004806708a40a28005007e00a40088009006603e434b8451007a589c0a791e1228500fe0088009027a08a40a28005006603e401e814f071e3d1c2819626807b08a40a28005039a004434b849c805f00440c78008804f08a40a2869900090086008801f92d6002200cc229028a001400c801f12d6573a00fc229028a00144538019812608a40a280050d320024b088229028a001434b86990012114c01991e122a10016005814f005e05d40358459004200142b4803c800b00840338229004e00fc9e084fb0032001407d84a5012202145bf801f02ad00fe010802700d6019c0298e7b262a17c201ec55d00a63ed413d8e7a805f4ae4035806700420104017803d0042019c020802f00d658b47da403d8bbe0d0c2b4849b0bf62dec01f889326521fb42558133007a38aa01dc1cd007621dc11b40538042000c070814f00ce0acc2298021004e2fcc03582670afe114c5f9817f1f69009e03382290bc2177c01380908043002c0a481cd0042440c028c01100ba0022010c02100d60126366801100574aec0044021839a00440048fbb000643dc020802f004208a40248eb7097203f404882e72c8e20a49264021839a000c87b845900923adc008802b1f7600249e486cd004220b4035901d27b24934156805e805707340248eb70022002401582ad030600860e69317030e0084718402b802200249e4802a8093004400480af039a137415986cd00d608fc7dd4041a7ea002a01fc567084900d60a78008805b053c005402b905a211c11a81070535009e027802e80170044004c1cd004e00b40a2800921fe002c06a8034801305d40e68027028a00b48868059005600bc0058035001243cc0358fb705660fcc1a182670ad249343a587e280570734013802d00b205140058035001243cc159910d25da01ac7db83f30686099c2b486d7073a173c06880ed06aa0fbc54981bf20e1002e005801d0056002e0e6800b004e051401f400b839a00b4013800b028a38b40338073221a010487f8fb7165601ec2e64041804e051401680b8806b00b47594027804e014c73f81cd00a600e40138eb307c6374c2208ed71da60104a0e83ad1d1d009e03681cd004e00d401c8067221a13747db85bd037241c2013c03900b63edc0e6803900b6012487f809900d6006c228910d006a019c02881fb20e21784013878f06164714040802e80a3073401c805b00ca38b487f8451221a00d4033811d00ae0142032c03900b6155c87f405b839a1284220813f0082144405440578f76226c443806480a7073401a80390662019c01fd10d007e177c2f081b480a347d401740498072002403690f2806b07940e68039006a4434a3e86d3055d00d60e6803900da00d403e81d5024e025201ac0350972002c01c90711c2a425422090971f2a15a40208ffb0042199a020c36d283900d60e680350072010408a910c8083073401a803900120264a8c811521e643fc7598fb70ace236402880cc806b12e40058039006a01ac729844122fe09d40209321003e0c9a01ac1cd007200d4021910c806b12e40058035009200e40368e2d00a6520406640538aca178c47a83ab2a961bdc24c8497140e486444a801f00421e843b6919d11c24a2404384050431012601c800921e6010ea0c844106f900d625c800b006a394c8ab803900d601e4193801f088245fc020c1cd22f2002489c870f2902460201ac1cd006a455400d84a701c500d601a8041039a006c2534041806a00e415890fe806b075400480e322523f44764856911b2456a005c13f005a002c87f8067039a04fc06a80c0805b0074015c0090179002e0048097035e13ac94940098006002413c800908a22fcc015802d00121144001804700161a5c03491e10342460a016c0090056000c023845100d247840018697001608cc72a84ed22fd00ae00480a3005a))) (q (ReplayFast.packedGroup 5 0x73401c80032a3255ac7da806b069607540338017059e543488185e10be21404a4583288007000c009801b039a000c01c800b00ce3ac41ce8019112a224c14288430fda007417984c30a02522c14b4003839a000c01c800b00ce3ac4003839d00322254449889b2382210c3f6801d22120bcc1d584c320de14040e68e2b26be4ebc04290171a1601d4041862a803b073401c804f05ea034483791d91f6900660e68039073a0064035800b00ce440c7da849b0bda012c8844007800e006e0e680390016019c881803700d6006c88482f3003a225424d8fb4803b07340019103233a210c470829b025a1d3c15683de8037073401c800b00ce3ac4881804f05ea41bc00d8fb4800f073401c8fb50016019c7589103000e013c17a906f0037178425d4007839a000c01c8fb5000e38ac0338eb122064424179801b108e239414e874f05aa1dac00e889511364704406884326be4ebc21184c3010a405c9bc906e803b00e424d924b09ca01aa00dc1cd2212440c7da8e2b00ce3ac440891c326ae4c9c2119453010a405c83785810075002e01c81008003005400581cd007201040004019869e0422005c015001600b4081400b839a00e40058019003639ec00880092a325a34b15401ba3ce584400440198bbe00e411d83b92cde01ac2ae888302220d3c5b288e301be0282005c1cd007212e43a280190af65a3400581f52c2e029c9f28eb7059e591c5df400b839a00e400c968d00d63eec00d833f003a3adc00581cd00de00e447c81352afe407200ec00309ba029c232838510de21c4280919d11621ba43a596088037073401c8fbb2ad63adc26e8465070a0044436886f00121f343e9919d039a000c28080391d6e006c156808e8037073401c93f31c623adc123824104c60a0c246805509264964030901d2492021200cc1cd0072546475b84dd016e38c43668ab5005500560e6800d028a42b400a802d00ce013c85c81911f4223fc8f3962b001100560a2800d215a006400a80668033051482e81cd03220514065800a802b053c0e684550322051405f8008801b0074001c00d002a000c01c8047001601443ba814f00321a5c00d8091027223cc07a81211eb23f5c8b585df00522dea00dc1cd0016053c00a8003008e003402896a300321a5c3ba896b024206947ac4019839a0144006801500160d64001400d802a00340e68003008e006c01880290012006434b801f0eea093c1138f70803f000c018801e8033000c00d8031001200a4016801912d6212200cc003003600c400c401b805a006c00880090042008c4b580f30006011cb1780030d2e3a14b088ee8804725ac00180230d2e) (q (ReplayFast.packedGroup 1 0x22000c01500da073400a80390002440c001801703aa0b3cab58067067e54640358fb52d1a001c837804f00de442424d8467112613543f6896c800f) (ReplayFast.packedGroup 0 0x6809f000a004400480270002003c0008011096e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42077 : (runProg 6 (evenMask 217) (s42077,get4 s42077 0) p42077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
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
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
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
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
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
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  intro h2 h5 h9 h50 h51 h57 h67 h74 h89 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u119 (R u118 (R u116 Z2867 116) 118) 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s42077 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3433,Z7304,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z761,Z4863,Z761,Z761⟩,⟨(R u32 Z1577 32),Z5797,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2341,Z6765,Z2341,Z2341⟩⟩,⟨⟨Z247,Z3665,Z7427,Z247⟩,⟨Z1027,Z4984,Z1027,Z1027⟩,⟨Z1783,Z6114,Z1783,Z1783⟩,⟨(R u112 Z2479 112),(R Z6910 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z377,Z3886,Z7589,Z377⟩,⟨Z1195,Z5128,Z1195,Z1195⟩,⟨Z1977,Z6302,Z1977,Z1977⟩,⟨(R Z2996 u114 114),Z7058,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z599,Z4741,Z7795,Z599⟩,⟨(R u32 Z1425 32),Z5275,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,Z6485,Z2189,Z2189⟩,⟨(R u118 Z3193 118),(R Z7178 u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,Z7330,(R u1 Z90 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4903,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1629 32),Z5907,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),Z6796,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z287,Z3715,Z7471,Z287⟩,⟨Z1076,Z5023,Z1076,Z1076⟩,⟨Z1846,Z6166,Z1846,Z1846⟩,⟨(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),Z6939,(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4080,Z7617,(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1244 96),Z5167,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2019 119),Z6352,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3037,Z7082,Z3037,Z3037⟩⟩,⟨⟨Z646,Z4759,Z646,Z646⟩,⟨Z1475,Z5322,Z1475,Z1475⟩,⟨Z2235,Z6569,Z2235,Z2235⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7202 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z158,Z3519,Z7363,Z158⟩,⟨(R (R Z931 u81 81) u114 114),Z4922,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1651 96),Z5996,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),Z6826,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z308,Z3828,Z7505,Z308⟩,⟨Z1127,Z5063,Z1127,Z1127⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6198 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R (R Z2862 u52 52) u54 54) u55 55),Z6975,(R (R (R Z2862 u52 52) u54 54) u55 55),(R (R (R Z2862 u52 52) u54 54) u55 55)⟩⟩,⟨⟨Z521,Z4232,Z7664,Z521⟩,⟨Z1324,Z5211,Z1324,Z1324⟩,⟨(R u112 Z2074 112),Z6398,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u116 Z3093 116),Z7106,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z667,Z4778,Z667,Z667⟩,⟨(R u89 Z1505 89),Z5494,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2275 112),Z6641,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3335,(R Z7226 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z187,Z3616,Z7402,Z187⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4952,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6053,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z6866,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z340,Z3869,Z7544,Z340⟩,⟨Z1175,Z5093,Z1175,Z1175⟩,⟨Z1937,Z6254,Z1937,Z1937⟩,⟨Z2965,Z7019,Z2965,Z2965⟩⟩,⟨⟨(R Z559 u67 67),Z4656,Z7746,(R Z559 u67 67)⟩,⟨(R u89 Z1390 89),Z5242,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2140,Z6423,Z2140,Z2140⟩,⟨(R Z3152 u117 117),Z7142,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z719 u74 74),Z4812,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1534 32),Z5712,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z6735,Z2313,Z2313⟩,⟨Z3392,(R Z7263 u74 74),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3439,Z7310,(R u65 Z28 65)⟩,⟨Z767,Z4868,Z767,Z767⟩,⟨(R u96 Z1599 96),Z5842,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2345,Z6771,Z2345,Z2345⟩⟩,⟨⟨Z267,Z3672,Z7446,Z267⟩,⟨(R u116 Z1031 116),Z5004,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1796,Z6122,Z1796,Z1796⟩,⟨(R u112 Z2483 112),Z6918,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z382,Z3992,Z7596,Z382⟩,⟨(R u32 Z1209 32),Z5141,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1999,Z6314,Z1999,Z1999⟩,⟨(R u51 Z3004 51),Z7065,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z614 u74 74),Z4745,Z7802,(R Z614 u74 74)⟩,⟨(R u96 Z1440 96),Z5280,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2204,Z6533,Z2204,Z2204⟩,⟨Z3223,(R Z7185 u74 74),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,Z7335,(R u1 Z100 1)⟩,⟨Z883,Z4907,Z883,Z883⟩,⟨(R u32 Z1634 32),Z5951,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2377 112),Z6806,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z291,Z3739,Z7488,Z291⟩,⟨(R (R Z1093 u81 81) u117 117),Z5036,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u116 Z1852 116),(R Z6178 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),Z6952,(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120)⟩⟩,⟨⟨Z472,Z4148,Z7643,Z472⟩,⟨(R u89 Z1287 89),(R Z5183 u120 120),(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u119 Z2023 119),Z6362,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z3047 u115 115),Z7087,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z651,Z4763,Z651,Z651⟩,⟨Z1482,Z5358,Z1482,Z1482⟩,⟨Z2239,Z6574,Z2239,Z2239⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7207 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3525,Z7370,(R Z162 u2 2)⟩,⟨Z936,Z4927,Z936,Z936⟩,⟨(R u96 Z1655 96),Z6022,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2411 48),Z6841,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z318,Z3832,Z7522,Z318⟩,⟨(R u118 Z1134 118),Z5067,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1906,(R Z6206 u74 74),Z1906,Z1906⟩,⟨(R u113 Z2924 113),Z6992,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z531,(R Z4300 u120 120),Z7671,Z531⟩,⟨(R u89 Z1337 89),Z5215,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6404,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3109,Z7111,Z3109,Z3109⟩⟩,⟨⟨Z671,Z4785,Z671,Z671⟩,⟨(R u89 Z1510 89),Z5603,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2285 112),Z6650,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3341,(R Z7231 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3620,Z7409,(R Z191 u67 67)⟩,⟨Z1010,Z4958,Z1010,Z1010⟩,⟨Z1756,Z6065,Z1756,Z1756⟩,⟨(R u48 Z2464 48),Z6883,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3873,Z7551,(R Z347 u67 67)⟩,⟨(R u119 Z1181 119),Z5097,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u118 Z1953 118),Z6261,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7036,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z564 u67 67),Z4700,Z7753,(R Z564 u67 67)⟩,⟨(R u89 Z1398 89),Z5258,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2146,Z6453,Z2146,Z2146⟩,⟨(R Z3157 u117 117),Z7149,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z724,Z4828,Z724,Z724⟩,⟨(R u96 Z1548 96),Z5733,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,Z6740,Z2318,Z2318⟩,⟨Z3397,(R Z7270 u74 74),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3447,Z7318,(R u65 Z62 65)⟩,⟨Z773,Z4875,Z773,Z773⟩,⟨(R u96 Z1603 96),Z5867,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),Z6780,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3686,Z7453,(R (R Z272 u2 2) u5 5)⟩,⟨Z1042,Z5010,Z1042,Z1042⟩,⟨(R (R Z1817 u67 67) u115 115),Z6133,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2518 113),Z6924,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z392,Z4032,Z7603,Z392⟩,⟨(R u32 Z1218 32),Z5146,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,Z6322,Z2007,Z2007⟩,⟨(R u51 Z3017 51),Z7069,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z622,Z4751,Z7830,Z622⟩,⟨(R u96 Z1450 96),Z5293,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2223,Z6537,Z2223,Z2223⟩,⟨(R u119 Z3248 119),(R Z7190 u74 74),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,Z7342,(R u1 Z104 1)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4912,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z5966,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z6811,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z295,Z3760,Z7493,Z295⟩,⟨Z1100,Z5049,Z1100,Z1100⟩,⟨(R u116 Z1860 116),(R Z6183 u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R u118 (R Z2786 u114 114) 118) u120 120),Z6961,(R (R u118 (R Z2786 u114 114) 118) u120 120),(R (R u118 (R Z2786 u114 114) 118) u120 120)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4168,Z7650,(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1296 89),Z5192,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u48 Z2047 48),Z6368,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3052,Z7094,Z3052,Z3052⟩⟩,⟨⟨Z656,Z4769,Z656,Z656⟩,⟨(R u89 Z1497 89),Z5422,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2247 48),Z6597,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3321,(R Z7214 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z178,Z3542,Z7380,Z178⟩,⟨(R u51 Z946 51),Z4931,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6034 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2431 112),Z6849,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z323 u5 5),Z3849,Z7529,(R Z323 u5 5)⟩,⟨(R u118 Z1141 118),Z5071,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1922 u117 117),Z6234,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u113 Z2933 113),Z7001,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z536 u9 9),(R Z4408 u120 120),Z7687,(R Z536 u9 9)⟩,⟨Z1348,Z5222,Z1348,Z1348⟩,⟨Z2115,Z6412,Z2115,Z2115⟩,⟨(R (R Z3131 u53 53) u57 57),Z7128,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z694,Z4801,Z694,Z694⟩,⟨(R u32 Z1520 32),Z5632,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2300,Z6721,Z2300,Z2300⟩,⟨Z3373,(R Z7248 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3637,Z7414,(R u65 Z226 65)⟩,⟨Z1017,Z4963,Z1017,Z1017⟩,⟨(R Z1762 u114 114),Z6076,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2471 48),Z6894,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z352 u67 67),Z3877,Z7568,(R Z352 u67 67)⟩,⟨(R u119 Z1187 119),Z5107,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1959,Z6282,Z1959,Z1959⟩,⟨Z2978,(R Z7044 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z569,Z4732,Z7769,Z569⟩,⟨(R u89 Z1402 89),Z5263,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2176,Z6458,Z2176,Z2176⟩,⟨(R Z3180 u54 54),Z7156,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z738,Z4840,Z738,Z738⟩,⟨(R u96 Z1558 96),Z5745,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,Z6747,Z2328,Z2328⟩,⟨Z3415,(R Z7290 u74 74),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3454,Z7323,(R u65 Z68 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4884,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1607 96),Z5875,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),Z6786,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z281,Z3704,Z7460,Z281⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5016,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1833,Z6138,Z1833,Z1833⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6931,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z405,Z4060,Z7610,Z405⟩,⟨(R u96 Z1232 96),Z5157,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2015 119),Z6345,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3029,Z7075,Z3029,Z3029⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4755,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1457 96),Z5305,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2230,Z6557,Z2230,Z2230⟩,⟨(R u119 Z3254 119),(R Z7195 u74 74),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z147,Z3510,Z7359,Z147⟩,⟨Z921,Z4918,Z921,Z921⟩,⟨(R u96 Z1647 96),Z5980,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z6819,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z299,Z3764,Z7500,Z299⟩,⟨(R Z1119 u54 54),Z5058,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1871,(R Z6188 u74 74),Z1871,Z1871⟩,⟨(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),Z6968,(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120)⟩⟩,⟨⟨Z517,Z4212,Z7657,Z517⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5198,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u112 Z2061 112),Z6389,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u116 Z3080 116),Z7099,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z663,Z4774,Z663,Z663⟩,⟨Z1501,Z5473,Z1501,Z1501⟩,⟨(R u48 Z2261 48),Z6617,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3326,(R Z7219 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z182,Z3595,Z7396,Z182⟩,⟨Z967,Z4935,Z967,Z967⟩,⟨Z1712,Z6042,Z1712,Z1712⟩,⟨(R u112 Z2435 112),Z6856,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z330,Z3862,Z7536,Z330⟩,⟨Z1160,Z5078,Z1160,Z1160⟩,⟨Z1928,Z6244,Z1928,Z1928⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7008,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z548,(R Z4500 u120 120),Z7739,Z548⟩,⟨Z1380,Z5230,Z1380,Z1380⟩,⟨Z2134,Z6417,Z2134,Z2134⟩,⟨Z3143,Z7135,Z3143,Z3143⟩⟩,⟨⟨Z706,Z4806,Z706,Z706⟩,⟨(R u32 Z1530 32),Z5662,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2306,Z6728,Z2306,Z2306⟩,⟨Z3380,(R Z7256 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3654,Z7421,(R u65 Z233 65)⟩,⟨(R u116 Z1022 116),Z4972,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1772,(R Z6102 u74 74),Z1772,Z1772⟩,⟨(R u112 Z2475 112),(R Z6901 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z357,Z3881,Z7575,Z357⟩,⟨Z1191,Z5117,Z1191,Z1191⟩,⟨(R u118 Z1967 118),Z6294,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2988,(R Z7051 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z586,Z4736,Z7779,Z586⟩,⟨Z1411,Z5267,Z1411,Z1411⟩,⟨(R Z2185 u74 74),Z6465,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u118 Z3189 118),Z7172,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z742,Z4858,Z742,Z742⟩,⟨(R u32 Z1573 32),Z5751,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2337,(R Z6754 u74 74),Z2337,Z2337⟩,⟨Z3422,Z7297,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3434,Z7305,(R u65 Z20 65)⟩,⟨Z763,Z4865,Z763,Z763⟩,⟨(R u32 Z1578 32),Z5799,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2342,Z6766,Z2342,Z2342⟩⟩,⟨⟨Z261,Z3666,Z7433,Z261⟩,⟨(R u116 Z1028 116),Z4992,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u51 Z1784 51),Z6118,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2480 112),(R Z6914 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z378,Z3976,Z7590,Z378⟩,⟨Z1201,Z5133,Z1201,Z1201⟩,⟨Z1981,Z6309,Z1981,Z1981⟩,⟨(R Z2997 u114 114),Z7059,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z600,Z4742,Z7796,Z600⟩,⟨(R u32 Z1426 32),Z5277,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2193,Z6486,Z2193,Z2193⟩,⟨(R u118 Z3201 118),(R Z7179 u74 74),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,Z7331,(R u1 Z91 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4904,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1630 32),Z5915,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2364 48),Z6797,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z288,Z3716,Z7472,Z288⟩,⟨Z1082,Z5024,Z1082,Z1082⟩,⟨(R u116 Z1847 116),(R Z6170 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6946,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4100,Z7630,(R u65 Z450 65)⟩,⟨(R u89 Z1281 89),Z5172,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u119 Z2020 119),Z6354,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3038,Z7083,Z3038,Z3038⟩⟩,⟨⟨Z647,Z4760,Z647,Z647⟩,⟨Z1476,Z5342,Z1476,Z1476⟩,⟨Z2236,Z6570,Z2236,Z2236⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7203 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3521,Z7367,Z159⟩,⟨(R (R Z932 u81 81) u114 114),Z4923,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),Z5998,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),Z6828,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z309,Z3829,Z7509,Z309⟩,⟨(R u118 Z1128 118),Z5064,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6201 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2865 u52 52) u55 55),Z6979,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z522,Z4236,Z7665,Z522⟩,⟨Z1327,Z5212,Z1327,Z1327⟩,⟨Z2083,Z6400,Z2083,Z2083⟩,⟨Z3101,Z7108,Z3101,Z3101⟩⟩,⟨⟨Z668,Z4779,Z668,Z668⟩,⟨Z1507,Z5511,Z1507,Z1507⟩,⟨(R u112 Z2279 112),Z6642,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3337,(R Z7228 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3617,Z7403,(R Z188 u67 67)⟩,⟨Z989,Z4953,Z989,Z989⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6054,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),Z6867,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z341,Z3870,Z7545,Z341⟩,⟨Z1177,Z5094,Z1177,Z1177⟩,⟨Z1942,Z6257,Z1942,Z1942⟩,⟨(R (R Z2967 u50 50) u57 57),Z7020,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z560 u67 67),(R Z4660 u120 120),Z7747,(R Z560 u67 67)⟩,⟨Z1394,Z5247,Z1394,Z1394⟩,⟨Z2143,Z6438,Z2143,Z2143⟩,⟨(R Z3153 u117 117),Z7143,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z720 u74 74),Z4816,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1535 32),Z5718,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z6736,Z2314,Z2314⟩,⟨Z3393,(R Z7264 u74 74),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3441,Z7311,(R u65 Z30 65)⟩,⟨Z768,Z4869,Z768,Z768⟩,⟨(R u96 Z1600 96),(R Z5864 u120 120),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2346,Z6772,Z2346,Z2346⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3675,Z7450,(R (R Z268 u2 2) u5 5)⟩,⟨(R u116 Z1034 116),Z5005,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1812 u115 115),Z6129,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2484 112),Z6919,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z385,Z3996,Z7597,Z385⟩,⟨(R u32 Z1212 32),Z5143,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2001 u55 55),Z6316,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u51 Z3007 51),Z7066,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z617 u74 74),Z4746,Z7815,(R Z617 u74 74)⟩,⟨(R u96 Z1444 96),Z5286,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2205,Z6534,Z2205,Z2205⟩,⟨Z3234,(R Z7186 u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,Z7336,(R u1 Z101 1)⟩,⟨Z894,Z4908,Z894,Z894⟩,⟨(R u32 Z1637 32),Z5954,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2378 112),Z6808,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z292,Z3756,Z7489,Z292⟩,⟨(R (R Z1094 u81 81) u117 117),Z5037,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u116 Z1854 116),(R Z6180 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),Z6957,(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120)⟩⟩,⟨⟨Z475,Z4152,Z7644,Z475⟩,⟨(R u89 Z1290 89),Z5184,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2025,Z6364,Z2025,Z2025⟩,⟨(R Z3049 u115 115),Z7088,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z652,Z4765,Z652,Z652⟩,⟨Z1486,Z5363,Z1486,Z1486⟩,⟨Z2240,Z6593,Z2240,Z2240⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7208 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3528,Z7374,(R Z163 u2 2)⟩,⟨Z941,Z4928,Z941,Z941⟩,⟨(R u96 Z1656 96),Z6026,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2428 112),Z6846,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z320,Z3842,Z7523,Z320⟩,⟨(R u118 Z1137 118),Z5068,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1918 u117 117),(R Z6221 u74 74),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u113 Z2927 113),Z6993,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z533 u9 9),Z4352,Z7672,(R Z533 u9 9)⟩,⟨(R u89 Z1338 89),Z5216,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6409,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3115,Z7115,Z3115,Z3115⟩⟩,⟨⟨Z676,Z4790,Z676,Z676⟩,⟨(R u89 Z1511 89),Z5607,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2286 112),Z6710,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3351,(R Z7235 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3632,Z7410,(R Z192 u67 67)⟩,⟨(R Z1014 u52 52),Z4959,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1759 u114 114),Z6066,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2465 48),Z6888,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z348 u67 67),Z3874,Z7564,(R Z348 u67 67)⟩,⟨(R u119 Z1184 119),Z5101,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u118 Z1956 118),Z6262,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2973,(R Z7039 u74 74),Z2973,Z2973⟩⟩,⟨⟨Z565,Z4704,Z7766,Z565⟩,⟨(R u89 Z1399 89),Z5259,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2156,Z6454,Z2156,Z2156⟩,⟨Z3158,Z7150,Z3158,Z3158⟩⟩,⟨⟨Z735,Z4831,Z735,Z735⟩,⟨(R u96 Z1549 96),Z5738,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2319,Z6741,Z2319,Z2319⟩,⟨Z3399,(R Z7271 u74 74),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3449,Z7319,(R u65 Z64 65)⟩,⟨Z774,Z4876,Z774,Z774⟩,⟨(R u96 Z1604 96),Z5868,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z6783,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z275,Z3697,Z7454,Z275⟩,⟨Z1044,Z5013,Z1044,Z1044⟩,⟨Z1818,Z6134,Z1818,Z1818⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z6925,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩⟩,⟨⟨Z401,Z4044,Z7604,Z401⟩,⟨(R u32 Z1219 32),Z5147,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2009 119),Z6324,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u51 Z3019 51),Z7072,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z628,Z4752,Z7831,Z628⟩,⟨(R u96 Z1451 96),Z5298,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2224,Z6538,Z2224,Z2224⟩,⟨(R u119 Z3251 119),(R Z7192 u74 74),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z113,Z3500,Z7353,Z113⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4913,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z5970,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z6815,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z296,Z3761,Z7494,Z296⟩,⟨Z1101,Z5050,Z1101,Z1101⟩,⟨(R u116 Z1863 116),(R Z6184 u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u119 Z2833 119),Z6962,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4172,Z7651,(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1299 89),Z5193,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u48 Z2048 48),Z6370,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3075,Z7095,Z3075,Z3075⟩⟩,⟨⟨Z658,Z4770,Z658,Z658⟩,⟨(R u89 Z1498 89),Z5424,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2249 48),Z6598,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3322,(R Z7215 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z179,Z3564,Z7381,Z179⟩,⟨(R u51 Z955 51),Z4932,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6037,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2432 112),Z6853,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3854,Z7530,(R Z326 u5 5)⟩,⟨Z1142,Z5072,Z1142,Z1142⟩,⟨(R Z1923 u117 117),Z6237,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7002,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z538 u9 9),Z4444,Z7733,(R Z538 u9 9)⟩,⟨Z1351,Z5225,Z1351,Z1351⟩,⟨Z2121,Z6413,Z2121,Z2121⟩,⟨Z3132,Z7129,Z3132,Z3132⟩⟩,⟨⟨Z695,Z4803,Z695,Z695⟩,⟨(R u32 Z1521 32),Z5638,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2301,Z6722,Z2301,Z2301⟩,⟨Z3375,(R Z7249 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3639,Z7415,(R u65 Z227 65)⟩,⟨Z1018,Z4968,Z1018,Z1018⟩,⟨(R Z1763 u114 114),Z6090,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2472 112),Z6898,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z353,Z3878,Z7569,Z353⟩,⟨Z1188,Z5108,Z1188,Z1188⟩,⟨(R u118 Z1960 118),Z6286,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2979,(R Z7045 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z573,Z4733,Z7773,Z573⟩,⟨Z1403,(R Z5264 u120 120),Z1403,Z1403⟩,⟨Z2179,Z6460,Z2179,Z2179⟩,⟨Z3181,Z7157,Z3181,Z3181⟩⟩,⟨⟨Z739,Z4849,Z739,Z739⟩,⟨(R u96 Z1559 96),Z5746,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,(R Z6750 u74 74),Z2332,Z2332⟩,⟨Z3417,(R Z7291 u74 74),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3455,Z7324,(R u65 Z71 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4889,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1608 96),Z5879,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),Z6791,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z282,Z3706,Z7461,Z282⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5019,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1843 u52 52),Z6142,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2674 116),Z6933,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u65 Z443 65),Z4064,Z7611,(R u65 Z443 65)⟩,⟨(R u96 Z1235 96),Z5158,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2016,Z6346,Z2016,Z2016⟩,⟨Z3031,Z7079,Z3031,Z3031⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4756,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1458 96),Z5306,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2231,Z6558,Z2231,Z2231⟩,⟨(R u119 Z3255 119),(R Z7199 u74 74),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z148,Z3514,Z7360,Z148⟩,⟨Z923,Z4919,Z923,Z923⟩,⟨(R u96 Z1648 96),Z5982,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z6820,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z300,Z3823,Z7502,Z300⟩,⟨Z1124,Z5059,Z1124,Z1124⟩,⟨Z1873,(R Z6193 u74 74),Z1873,Z1873⟩,⟨(R (R u119 (R Z2838 u115 115) 119) u120 120),Z6969,(R (R u119 (R Z2838 u115 115) 119) u120 120),(R (R u119 (R Z2838 u115 115) 119) u120 120)⟩⟩,⟨⟨Z518,Z4216,Z7658,Z518⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5201,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u112 Z2065 112),Z6390,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u116 Z3087 116),Z7100,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z664,Z4775,Z664,Z664⟩,⟨Z1502,Z5474,Z1502,Z1502⟩,⟨(R u112 Z2269 112),Z6618,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3327,(R Z7220 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z184,Z3613,Z7397,Z184⟩,⟨(R (R Z984 u81 81) u115 115),Z4941,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1723,Z6046,Z1723,Z1723⟩,⟨(R u112 Z2436 112),Z6860,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z334,Z3863,Z7537,Z334⟩,⟨Z1162,Z5083,Z1162,Z1162⟩,⟨Z1929,Z6245,Z1929,Z1929⟩,⟨Z2946,Z7009,Z2946,Z2946⟩⟩,⟨⟨Z550,Z4536,Z7740,Z550⟩,⟨(R Z1381 u25 25),Z5236,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2135,Z6418,Z2135,Z2135⟩,⟨Z3144,Z7136,Z3144,Z3144⟩⟩,⟨⟨Z707,Z4807,Z707,Z707⟩,⟨(R u32 Z1531 32),Z5687,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2307,Z6730,Z2307,Z2307⟩,⟨Z3384,(R Z7257 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3658,Z7422,(R u65 Z237 65)⟩,⟨Z1023,Z4974,Z1023,Z1023⟩,⟨(R u51 Z1773 51),Z6106,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2476 112),(R Z6904 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z360,Z3883,Z7576,Z360⟩,⟨(R u119 Z1192 119),Z5120,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u118 Z1969 118),Z6298,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2991,Z7054,Z2991,Z2991⟩⟩,⟨⟨Z588,Z4737,Z7780,Z588⟩,⟨(R u32 Z1418 32),Z5270,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2186 u74 74),Z6466,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3190,(R Z7173 u74 74),Z3190,Z3190⟩⟩,⟨⟨Z747,Z4859,Z747,Z747⟩,⟨(R u32 Z1574 32),Z5752,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2338,(R Z6755 u74 74),Z2338,Z2338⟩,⟨Z3424,Z7298,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3436,Z7306,(R u65 Z21 65)⟩,⟨Z764,Z4866,Z764,Z764⟩,⟨(R u32 Z1580 32),Z5838,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2343,Z6769,Z2343,Z2343⟩⟩,⟨⟨Z262,Z3668,Z7444,Z262⟩,⟨Z1029,Z5002,Z1029,Z1029⟩,⟨(R u51 Z1785 51),Z6120,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2481 112),(R Z6915 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z379,Z3980,Z7594,Z379⟩,⟨(R u32 Z1203 32),Z5138,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1990,Z6310,Z1990,Z1990⟩,⟨(R Z2998 u114 114),Z7060,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z611,Z4743,Z7800,Z611⟩,⟨(R u32 Z1430 32),Z5278,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2202,Z6489,Z2202,Z2202⟩,⟨Z3207,(R Z7180 u74 74),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,Z7333,(R u1 Z92 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4905,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1632 32),Z5919,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),Z6798,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z289,Z3733,Z7486,Z289⟩,⟨(R (R Z1090 u81 81) u117 117),Z5030,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1848,(R Z6174 u74 74),Z1848,Z1848⟩,⟨(R (R u116 (R Z2679 u115 115) 116) u120 120),Z6947,(R (R u116 (R Z2679 u115 115) 116) u120 120),(R (R u116 (R Z2679 u115 115) 116) u120 120)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4104,Z7631,(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1283 89),Z5173,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2021,Z6356,Z2021,Z2021⟩,⟨Z3044,Z7085,Z3044,Z3044⟩⟩,⟨⟨Z648,Z4761,Z648,Z648⟩,⟨Z1480,Z5353,Z1480,Z1480⟩,⟨Z2237,Z6571,Z2237,Z2237⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7205 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3522,Z7368,Z160⟩,⟨(R (R Z933 u81 81) u114 114),Z4924,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z6002,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),Z6839,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z310,Z3830,Z7510,Z310⟩,⟨(R u118 Z1130 118),Z5065,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1899,(R Z6202 u74 74),Z1899,Z1899⟩,⟨(R (R Z2866 u52 52) u54 54),Z6980,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z529,Z4268,Z7666,Z529⟩,⟨(R Z1330 u25 25),Z5213,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2084,Z6401,Z2084,Z2084⟩,⟨Z3105,Z7109,Z3105,Z3105⟩⟩,⟨⟨Z669,Z4782,Z669,Z669⟩,⟨Z1508,Z5527,Z1508,Z1508⟩,⟨(R u112 Z2280 112),Z6646,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3339,(R Z7229 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3618,Z7404,(R Z189 u67 67)⟩,⟨Z992,Z4956,Z992,Z992⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6061,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2460 48),Z6868,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z342,Z3871,Z7549,Z342⟩,⟨(R u119 Z1178 119),Z5095,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R Z1945 u54 54),Z6258,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7021,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4676,Z7751,(R Z562 u67 67)⟩,⟨Z1395,Z5248,Z1395,Z1395⟩,⟨Z2144,Z6442,Z2144,Z2144⟩,⟨(R Z3155 u117 117),Z7144,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z721,Z4817,Z721,Z721⟩,⟨(R u96 Z1546 96),Z5720,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z6738,Z2315,Z2315⟩,⟨Z3394,(R Z7265 u74 74),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3445,Z7312,(R u65 Z32 65)⟩,⟨Z771,Z4870,Z771,Z771⟩,⟨(R u96 Z1601 96),(R Z5865 u120 120),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2347,Z6776,Z2347,Z2347⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3677,Z7451,(R (R Z269 u2 2) u5 5)⟩,⟨(R u116 Z1035 116),Z5006,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6130,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2485 112),Z6922,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z386,Z4008,Z7598,Z386⟩,⟨(R u32 Z1215 32),(R Z5144 u120 120),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2002 u55 55),Z6317,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u51 Z3008 51),Z7067,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z618,Z4748,Z7816,Z618⟩,⟨(R u96 Z1445 96),Z5287,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2209,Z6535,Z2209,Z2209⟩,⟨(R Z3235 u55 55),(R Z7187 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,Z7340,(R u1 Z102 1)⟩,⟨(R (R Z904 u2 2) u17 17),Z4910,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1639 32),Z5958,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2385 112),Z6809,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z293,Z3758,Z7491,Z293⟩,⟨Z1095,Z5042,Z1095,Z1095⟩,⟨(R u116 Z1856 116),(R Z6181 u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),Z6958,(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120)⟩⟩,⟨⟨Z478,Z4156,Z7645,Z478⟩,⟨(R u89 Z1292 89),Z5185,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u48 Z2032 48),Z6365,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3050 u115 115),Z7092,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z653,Z4767,Z653,Z653⟩,⟨(R Z1489 u25 25),Z5368,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2241,Z6594,Z2241,Z2241⟩,⟨Z3317,(R Z7212 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3530,Z7375,(R Z164 u2 2)⟩,⟨Z942,Z4929,Z942,Z942⟩,⟨(R u96 Z1657 96),Z6029,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2429 112),Z6847,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z321 u5 5),Z3847,Z7524,(R Z321 u5 5)⟩,⟨(R u118 Z1139 118),(R Z5069 u120 120),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1919,(R Z6226 u74 74),Z1919,Z1919⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6994,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z534 u9 9),Z4376,Z7685,(R Z534 u9 9)⟩,⟨(R u89 Z1340 89),Z5217,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6410,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3121,Z7116,Z3121,Z3121⟩⟩,⟨⟨Z679,Z4794,Z679,Z679⟩,⟨Z1512,Z5610,Z1512,Z1512⟩,⟨(R u112 Z2287 112),(R Z6714 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3352,(R Z7236 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3633,Z7411,(R u65 Z221 65)⟩,⟨(R Z1015 u52 52),Z4960,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1760,Z6070,Z1760,Z1760⟩,⟨(R u48 Z2467 48),Z6892,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z349 u67 67),Z3875,Z7565,(R Z349 u67 67)⟩,⟨Z1185,Z5105,Z1185,Z1185⟩,⟨Z1957,Z6265,Z1957,Z1957⟩,⟨Z2975,(R Z7040 u74 74),Z2975,Z2975⟩⟩,⟨⟨Z567,Z4708,Z7767,Z567⟩,⟨(R u89 Z1400 89),Z5261,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2159,Z6456,Z2159,Z2159⟩,⟨Z3164,Z7151,Z3164,Z3164⟩⟩,⟨⟨Z736,Z4833,Z736,Z736⟩,⟨(R u96 Z1556 96),(R Z5743 u120 120),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,Z6745,Z2326,Z2326⟩,⟨Z3412,(R Z7276 u74 74),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3451,Z7320,(R u65 Z65 65)⟩,⟨Z775,Z4877,Z775,Z775⟩,⟨(R u96 Z1605 96),(R Z5871 u120 120),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),Z6784,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z276,Z3701,Z7458,Z276⟩,⟨(R (R Z1063 u5 5) u17 17),Z5014,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1822,Z6136,Z1822,Z1822⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6929,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z403,Z4052,Z7605,Z403⟩,⟨(R u32 Z1221 32),Z5148,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2010,Z6338,Z2010,Z2010⟩,⟨Z3026,Z7073,Z3026,Z3026⟩⟩,⟨⟨Z634,Z4753,Z7832,Z634⟩,⟨(R u96 Z1452 96),(R Z5303 u120 120),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2225,Z6541,Z2225,Z2225⟩,⟨(R u119 Z3252 119),(R Z7193 u74 74),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z141,Z3505,Z7354,Z141⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4915,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z5974,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z6816,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z297,Z3762,Z7498,Z297⟩,⟨Z1103,Z5056,Z1103,Z1103⟩,⟨(R u116 Z1864 116),(R Z6185 u74 74),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),Z6963,(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4196,Z7652,(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5194,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u48 Z2050 48),Z6373,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3077 u52 52),Z7097,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z659,Z4771,Z659,Z659⟩,⟨(R u89 Z1499 89),Z5459,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2255 48),Z6601,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3323,(R Z7217 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z180,Z3572,Z7382,Z180⟩,⟨(R u51 Z956 51),(R Z4933 u120 120),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6038,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2433 112),Z6854,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z328,Z3860,Z7531,Z328⟩,⟨Z1148,Z5073,Z1148,Z1148⟩,⟨Z1924,Z6238,Z1924,Z1924⟩,⟨(R u113 Z2936 113),Z7006,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z541,Z4452,Z7734,Z541⟩,⟨(R Z1359 u74 74),Z5226,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2131,Z6414,Z2131,Z2131⟩,⟨Z3138,Z7130,Z3138,Z3138⟩⟩,⟨⟨Z697,Z4804,Z697,Z697⟩,⟨(R u32 Z1522 32),Z5656,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2302,Z6723,Z2302,Z2302⟩,⟨Z3376,(R Z7250 u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3641,Z7416,(R u65 Z231 65)⟩,⟨(R u116 Z1019 116),Z4969,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1765,Z6094,Z1765,Z1765⟩,⟨(R u112 Z2473 112),Z6899,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z354,Z3879,Z7570,Z354⟩,⟨(R u119 Z1189 119),Z5110,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u118 Z1962 118),Z6289,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2984,(R Z7046 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z579,Z4734,Z7774,Z579⟩,⟨Z1404,Z5265,Z1404,Z1404⟩,⟨Z2183,Z6461,Z2183,Z2183⟩,⟨(R Z3182 u54 54),Z7170,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z740,Z4854,Z740,Z740⟩,⟨(R u96 Z1560 96),(R Z5748 u120 120),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,(R Z6751 u74 74),Z2333,Z2333⟩,⟨Z3418,(R Z7292 u74 74),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3456,Z7325,(R Z87 u74 74)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4896,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1627 32),(R Z5887 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2361 48),Z6792,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z283,Z3708,Z7465,Z283⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5020,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1844 u52 52),Z6158,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),Z6936,(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4068,Z7615,(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1238 96),Z5160,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2017 119),Z6349,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3032,Z7080,Z3032,Z3032⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4757,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1466,Z5312,Z1466,Z1466⟩,⟨Z2232,Z6562,Z2232,Z2232⟩,⟨Z3260,(R Z7200 u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z149,Z3515,Z7361,Z149⟩,⟨Z926,Z4920,Z926,Z926⟩,⟨(R u96 Z1649 96),Z5990,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),Z6821,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z305,Z3826,Z7503,Z305⟩,⟨(R u118 Z1125 118),Z5060,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6194 u74 74),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6970,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z519,Z4220,Z7659,Z519⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5203,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u112 Z2067 112),Z6393,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3088,Z7104,Z3088,Z3088⟩⟩,⟨⟨Z665,Z4776,Z665,Z665⟩,⟨(R u89 Z1503 89),Z5482,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2273 112),Z6622,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3328,(R Z7224 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z185,Z3614,Z7398,Z185⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4942,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6048,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z6861,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z335,Z3866,Z7538,Z335⟩,⟨Z1165,Z5088,Z1165,Z1165⟩,⟨Z1931,Z6246,Z1931,Z1931⟩,⟨Z2959,Z7014,Z2959,Z2959⟩⟩,⟨⟨Z551,Z4596,Z7741,Z551⟩,⟨(R u89 Z1388 89),Z5237,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2136,Z6421,Z2136,Z2136⟩,⟨Z3147,Z7137,Z3147,Z3147⟩⟩,⟨⟨Z717,Z4808,Z717,Z717⟩,⟨(R u32 Z1532 32),Z5693,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,(R Z6731 u74 74),Z2311,Z2311⟩,⟨Z3385,(R Z7258 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3661,Z7424,(R u65 Z238 65)⟩,⟨(R u116 Z1024 116),Z4980,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u51 Z1775 51),Z6110,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2477 112),(R Z6905 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z366,Z3884,Z7577,Z366⟩,⟨(R u119 Z1193 119),Z5122,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u118 Z1970 118),Z6300,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2993 u114 114),Z7055,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z590,Z4738,Z7781,Z590⟩,⟨(R u32 Z1419 32),Z5271,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2187 u74 74),Z6481,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3191,(R Z7175 u74 74),Z3191,Z3191⟩⟩,⟨⟨Z748,Z4861,Z748,Z748⟩,⟨(R u32 Z1575 32),Z5774,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2339,(R Z6762 u74 74),Z2339,Z2339⟩,⟨Z3427,Z7299,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3437,Z7307,(R u65 Z23 65)⟩,⟨Z765,Z4867,Z765,Z765⟩,⟨(R u32 Z1582 32),Z5840,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2344,Z6770,Z2344,Z2344⟩⟩,⟨⟨Z263,Z3670,Z7445,Z263⟩,⟨(R u116 Z1030 116),Z5003,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1787 u33 33),Z6121,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2482 112),(R Z6916 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z380,Z3984,Z7595,Z380⟩,⟨(R u32 Z1206 32),Z5139,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1992,Z6313,Z1992,Z1992⟩,⟨Z2999,Z7061,Z2999,Z2999⟩⟩,⟨⟨(R Z612 u74 74),Z4744,Z7801,(R Z612 u74 74)⟩,⟨(R u32 Z1432 32),Z5279,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2203,Z6490,Z2203,Z2203⟩,⟨Z3211,(R Z7181 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3488,Z7334,(R u1 Z99 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4906,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1633 32),Z5923,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),Z6804,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z290,Z3735,Z7487,Z290⟩,⟨(R (R Z1091 u81 81) u117 117),Z5031,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u116 Z1850 116),(R Z6177 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u118 Z2780 118),Z6950,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z471,Z4124,Z7632,Z471⟩,⟨(R u89 Z1284 89),Z5178,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u119 Z2022 119),Z6361,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z3046 u115 115),Z7086,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z650,Z4762,Z650,Z650⟩,⟨Z1481,Z5356,Z1481,Z1481⟩,⟨Z2238,Z6573,Z2238,Z2238⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7206 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3524,Z7369,Z161⟩,⟨(R (R Z934 u81 81) u114 114),Z4926,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z6018,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),Z6840,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z317,Z3831,Z7511,Z317⟩,⟨(R u118 Z1131 118),Z5066,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1901,(R Z6205 u74 74),Z1901,Z1901⟩,⟨(R u113 Z2921 113),Z6981,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z530,Z4296,Z7670,Z530⟩,⟨(R u89 Z1335 89),Z5214,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6402,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3108,Z7110,Z3108,Z3108⟩⟩,⟨⟨Z670,Z4784,Z670,Z670⟩,⟨(R u89 Z1509 89),Z5561,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2281 112),Z6649,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3340,(R Z7230 u74 74),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3619,Z7408,(R Z190 u67 67)⟩,⟨Z1001,Z4957,Z1001,Z1001⟩,⟨Z1749,Z6062,Z1749,Z1749⟩,⟨(R u48 Z2461 48),Z6882,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z346,Z3872,Z7550,Z346⟩,⟨Z1180,Z5096,Z1180,Z1180⟩,⟨(R Z1948 u54 54),Z6260,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7035,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),(R Z4696 u120 120),Z7752,(R Z563 u67 67)⟩,⟨(R u89 Z1397 89),Z5253,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2145,Z6444,Z2145,Z2145⟩,⟨(R Z3156 u117 117),Z7145,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z723 u74 74),Z4821,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1547 96),Z5732,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2316,Z6739,Z2316,Z2316⟩,⟨Z3395,(R Z7269 u74 74),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3446,Z7313,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z772,Z4873,Z772,Z772⟩,⟨(R u96 Z1602 96),Z5866,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2348,Z6778,Z2348,Z2348⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3684,Z7452,(R (R Z270 u2 2) u5 5)⟩,⟨Z1036,Z5007,Z1036,Z1036⟩,⟨(R (R Z1815 u67 67) u115 115),Z6132,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2487 112),Z6923,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z391,Z4024,Z7602,Z391⟩,⟨(R u32 Z1216 32),Z5145,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2006 119),Z6318,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u51 Z3016 51),Z7068,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z621,Z4749,Z7817,Z621⟩,⟨(R u96 Z1446 96),Z5292,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2214,Z6536,Z2214,Z2214⟩,⟨(R Z3236 u55 55),(R Z7189 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3496,Z7341,(R u1 Z103 1)⟩,⟨(R (R Z905 u17 17) u50 50),Z4911,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),(R Z5962 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z6810,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z294,Z3759,Z7492,Z294⟩,⟨Z1098,(R Z5047 u120 120),Z1098,Z1098⟩,⟨(R u116 Z1858 116),(R Z6182 u74 74),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6959,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4160,Z7649,(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1293 89),Z5186,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2041 48),Z6366,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3051 u115 115),Z7093,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z654,Z4768,Z654,Z654⟩,⟨Z1490,Z5375,Z1490,Z1490⟩,⟨(R u48 Z2243 48),Z6596,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3319,(R Z7213 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3540,Z7376,(R Z165 u2 2)⟩,⟨(R u51 Z943 51),Z4930,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1658 96),Z6030,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2430 112),Z6848,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z322 u5 5),Z3848,Z7528,(R Z322 u5 5)⟩,⟨(R u118 Z1140 118),Z5070,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1920 u117 117),(R Z6230 u74 74),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u113 Z2930 113),Z6999,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z535 u9 9),Z4404,Z7686,(R Z535 u9 9)⟩,⟨(R u89 Z1342 89),Z5220,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2110,Z6411,Z2110,Z2110⟩,⟨(R (R Z3130 u53 53) u57 57),Z7117,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z693,Z4799,Z693,Z693⟩,⟨Z1516,Z5618,Z1516,Z1516⟩,⟨Z2295,Z6717,Z2295,Z2295⟩,⟨Z3372,(R Z7237 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3635,Z7413,(R u65 Z225 65)⟩,⟨Z1016,Z4961,Z1016,Z1016⟩,⟨(R Z1761 u114 114),Z6074,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2469 48),Z6893,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3876,Z7566,(R Z351 u67 67)⟩,⟨Z1186,Z5106,Z1186,Z1186⟩,⟨(R u118 Z1958 118),Z6266,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2976,(R Z7043 u74 74),Z2976,Z2976⟩⟩,⟨⟨Z568,(R Z4716 u120 120),Z7768,Z568⟩,⟨(R u89 Z1401 89),Z5262,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2170,Z6457,Z2170,Z2170⟩,⟨(R Z3179 u54 54),Z7155,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z737,Z4839,Z737,Z737⟩,⟨(R u96 Z1557 96),Z5744,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,Z6746,Z2327,Z2327⟩,⟨Z3413,(R Z7277 u74 74),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3452,Z7322,(R u65 Z67 65)⟩,⟨Z777,Z4878,Z777,Z777⟩,⟨(R u96 Z1606 96),Z5872,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),Z6785,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z277,Z3703,Z7459,Z277⟩,⟨(R (R Z1064 u17 17) u53 53),Z5015,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1831,Z6137,Z1831,Z1831⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6930,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z404,Z4056,Z7609,Z404⟩,⟨(R u96 Z1229 96),Z5152,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2013 119),Z6342,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3028,Z7074,Z3028,Z3028⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4754,Z7852,(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1456 96),Z5304,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2229,Z6542,Z2229,Z2229⟩,⟨Z3253,(R Z7194 u74 74),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z146,Z3509,Z7355,Z146⟩,⟨Z920,Z4916,Z920,Z920⟩,⟨(R u96 Z1646 96),Z5978,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),Z6817,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z298,Z3763,Z7499,Z298⟩,⟨(R Z1117 u54 54),Z5057,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1866,(R Z6186 u74 74),Z1866,Z1866⟩,⟨(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),Z6964,(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120)⟩⟩,⟨⟨Z512,Z4200,Z7653,Z512⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5197,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2058 112),Z6374,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3078 u52 52),Z7098,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z660,Z4773,Z660,Z660⟩,⟨Z1500,Z5464,Z1500,Z1500⟩,⟨(R u48 Z2260 48),Z6602,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3325,(R Z7218 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z181,Z3589,Z7395,Z181⟩,⟨(R Z957 u17 17),Z4934,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6041,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2434 112),Z6855,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z329,Z3861,Z7532,Z329⟩,⟨Z1159,Z5077,Z1159,Z1159⟩,⟨Z1925,Z6242,Z1925,Z1925⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7007,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z544,Z4496,Z7738,Z544⟩,⟨Z1360,Z5228,Z1360,Z1360⟩,⟨Z2133,Z6416,Z2133,Z2133⟩,⟨Z3141,Z7134,Z3141,Z3141⟩⟩,⟨⟨Z705,Z4805,Z705,Z705⟩,⟨(R u32 Z1523 32),Z5658,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2305,Z6724,Z2305,Z2305⟩,⟨Z3378,(R Z7255 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3651,Z7420,(R u65 Z232 65)⟩,⟨Z1021,Z4970,Z1021,Z1021⟩,⟨Z1770,Z6098,Z1770,Z1770⟩,⟨(R u112 Z2474 112),Z6900,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z356,Z3880,Z7571,Z356⟩,⟨(R u119 Z1190 119),Z5116,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u118 Z1966 118),Z6290,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2985,(R Z7050 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z580,Z4735,Z7775,Z580⟩,⟨Z1406,Z5266,Z1406,Z1406⟩,⟨(R Z2184 u74 74),Z6462,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3184 u54 54),Z7171,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z741,Z4857,Z741,Z741⟩,⟨(R u96 Z1561 96),Z5750,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2336,(R Z6752 u74 74),Z2336,Z2336⟩,⟨Z3420,Z7294,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3460,Z7329,(R u1 Z89 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4897,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1628 32),Z5895,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),Z6793,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z284,Z3710,Z7466,Z284⟩,⟨Z1070,Z5022,Z1070,Z1070⟩,⟨Z1845,Z6162,Z1845,Z1845⟩,⟨(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),Z6937,(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4072,Z7616,(R u65 Z447 65)⟩,⟨(R u96 Z1241 96),Z5166,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2018,Z6350,Z2018,Z2018⟩,⟨Z3035,Z7081,Z3035,Z3035⟩⟩,⟨⟨Z645,Z4758,Z645,Z645⟩,⟨Z1474,Z5318,Z1474,Z1474⟩,⟨Z2233,Z6566,Z2233,Z2233⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7201 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z150,Z3517,Z7362,Z150⟩,⟨(R Z930 u81 81),Z4921,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1650 96),Z5994,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z6822,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z307,Z3827,Z7504,Z307⟩,⟨Z1126,Z5062,Z1126,Z1126⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6197 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R (R Z2861 u52 52) u54 54) u55 55),Z6973,(R (R (R Z2861 u52 52) u54 54) u55 55),(R (R (R Z2861 u52 52) u54 54) u55 55)⟩⟩,⟨⟨Z520,Z4228,Z7660,Z520⟩,⟨Z1307,Z5208,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z6394,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z3092 116),Z7105,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z666,Z4777,Z666,Z666⟩,⟨(R u89 Z1504 89),Z5489,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2274 112),Z6626,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3333,(R Z7225 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z186,Z3615,Z7401,Z186⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4947,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6050,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2456 48),Z6862,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z336,Z3868,Z7539,Z336⟩,⟨(R Z1173 u55 55),Z5092,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1933,Z6253,Z1933,Z1933⟩,⟨Z2962,Z7015,Z2962,Z2962⟩⟩,⟨⟨Z557,Z4652,Z7745,Z557⟩,⟨(R u89 Z1389 89),Z5240,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2138,Z6422,Z2138,Z2138⟩,⟨Z3150,Z7138,Z3150,Z3150⟩⟩,⟨⟨(R Z718 u74 74),Z4810,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1533 32),Z5699,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,Z6734,Z2312,Z2312⟩,⟨Z3386,(R Z7262 u74 74),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3663,Z7425,(R u65 Z239 65)⟩,⟨(R u116 Z1025 116),Z4981,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u51 Z1782 51),Z6113,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2478 112),(R Z6908 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z374,Z3885,Z7588,Z374⟩,⟨(R u119 Z1194 119),Z5127,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1972,Z6301,Z1972,Z1972⟩,⟨(R Z2994 u114 114),Z7056,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z591,Z4740,Z7794,Z591⟩,⟨(R u32 Z1424 32),Z5272,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2188 u74 74),Z6482,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u118 Z3192 118),(R Z7176 u74 74),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z749,Z4862,Z749,Z749⟩,⟨(R u32 Z1576 32),Z5796,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2340,(R Z6763 u74 74),Z2340,Z2340⟩,⟨Z3432,Z7300,Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42077 ok42077)
