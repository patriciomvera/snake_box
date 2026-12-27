import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s43457 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3473689) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715651726) (lf 8855401009271242670104) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 7896161326730020814902) (lf 1679437) (lf 1679437)) (node (lf 2023657) (lf 1163400) (lf 2023657) (lf 2023657))) (node (node (lf 46732801187861) (lf 3342661) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 8855274910680699322396) (lf 1499191) (lf 1499191)) (node (lf 1522266157846528083) (lf 9372062995410194464846) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13503521126143666798638) (lf 1044950569250865164) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 6862900449933387776138) (lf 3457393) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7010609527555859234970) (lf 7896044219945569435678) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577716439) (lf 137449758998540) (lf 16577716439) (lf 16577716439)) (node (lf 140204310192311) (lf 137449289236506) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 128105521160357) (lf 7600815242275805528080) (lf 128105521160357) (lf 128105521160357)) (node (lf 1564833) (lf 9298239969427482083368) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 13557047370) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345000124) (lf 130855440597066) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13624500363) (lf 3440927) (lf 13624500363) (lf 13624500363)) (node (lf 16174686383) (lf 7822131141761518780444) (lf 16174686383) (lf 16174686383)) (node (lf 130306960629957) (lf 9298077849736501100602) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712016041) (lf 15838806124) (lf 16712016041) (lf 16712016041))) (node (node (lf 954862087519248530) (lf 3391821) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120639543) (lf 9298086840443081441308) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158341) (lf 9372026973210245202010) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129722695729) (lf 16509943926) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 846764701413228692) (lf 3473785) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685107381) (lf 7896161313535881281566) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 141304022548602) (lf 14564384921) (lf 14564384921)) (node (lf 136905641238745) (lf 9003056027753991962650) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1342130966965354539) (lf 8043699229632225706000) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1459212463857270853) (lf 8855355984270085161004) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087583) (lf 16375881844) (lf 6376087583) (lf 6376087583)) (node (lf 140204578824383) (lf 134156257230956) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 113810124955787) (lf 3260715) (lf 113810124955787) (lf 113810124955787)) (node (lf 102266662445202) (lf 9371702679952213475356) (lf 102266662445202) (lf 102266662445202)) (node (lf 131405666967695) (lf 9372062984415078187066) (lf 131405666967695) (lf 131405666967695)) (node (lf 7181262891) (lf 765696601867108364) (lf 7181262891) (lf 7181262891))) (node (node (lf 1253401) (lf 3424599) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 9372080982320913285148) (lf 16711622809) (lf 16711622809)) (node (lf 134705007206611) (lf 141297177395220) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867061) (lf 93468420816916) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14966579343) (lf 3383707) (lf 14966579343) (lf 14966579343)) (node (lf 4228309039) (lf 9372080983420424912926) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694859) (lf 10805788698) (lf 67626072694859) (lf 67626072694859)) (node (lf 67627146502203) (lf 9224434976534976888868) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 33538124898317) (lf 7379400274593406222360) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436416069) (lf 8855274920576303972398) (lf 5436416069) (lf 5436416069)) (node (lf 14966972575) (lf 1157562555134066738) (lf 14966972575) (lf 14966972575)) (node (lf 2105585) (lf 9002920928561263624234) (lf 2105585) (lf 2105585)))) (node (node (node (lf 936845490254913678) (lf 3522871) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 99517816152213) (lf 7379508363183486566428) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 9298086866831360507980) (lf 5436448785) (lf 5436448785)) (node (lf 139104396091565) (lf 13153894412) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 50031738740763) (lf 3309923) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648939) (lf 9371729702649489375262) (lf 103916399648939) (lf 103916399648939)) (node (lf 9003002017000365523092) (lf 90170758299660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 9002920916466635718676) (lf 2023543) (lf 2023543))) (node (node (lf 160531650773029) (lf 6198808649475800924176) (lf 160531650773029) (lf 160531650773029)) (node (lf 516157) (lf 8855337967672552390696) (lf 516157) (lf 516157)) (node (lf 138003676356763) (lf 1157560354500165658) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727731888189) (lf 129754318340146) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1062952877965025450) (lf 8855256894083166552088) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 58829174317131) (lf 9371765743541136310324) (lf 58829174317131) (lf 58829174317131)) (node (lf 1827033) (lf 1157559260223012968) (lf 1827033) (lf 1827033)) (lf 3293453)))) (node (node (node (node (lf 110512261177481) (lf 3244315) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719401) (lf 9372026936926361485336) (lf 3288719401) (lf 3288719401)) (node (lf 42336231399437) (lf 9371909859828724056118) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 10335879194) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1243039680132513813) (lf 3293511) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1396180759832100919) (lf 7600959364060951412764) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 120410953392339) (lf 9371909876321398472788) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194287) (lf 10335928346) (lf 16175194287) (lf 16175194287))) (node (node (lf 8043618172539877081226) (lf 3178869) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224218816401005428890) (lf 9297996769550045495326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973401673) (lf 1319054) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393833) (lf 8707628899397204787226) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 828759099802157192) (lf 9371720687753653223440) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1548449) (lf 8855220876281263800364) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 14093918290) (lf 16980353243) (lf 16980353243)) (node (lf 69827243729007) (lf 127557442535506) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 42334217707533) (lf 3178789) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653521) (lf 9150296715071022415900) (lf 11879653521) (lf 11879653521)) (node (lf 1062970472097464516) (lf 7896161328929044070458) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132506789159081) (lf 16778330234) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14429659283) (lf 3162451) (lf 14429659283) (lf 14429659283)) (node (lf 3825541145) (lf 9150539909450900865052) (lf 3825541145) (lf 3825541145)) (node (lf 48933972254741) (lf 9372081028500401651824) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107241) (lf 1044928581568626730) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990895282853224596) (lf 3219847) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12685058221) (lf 9371900839435329765406) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 882794047583322132) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 93469494558756) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102815948431499) (lf 7896161305839299887120) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111747322053) (lf 9298086849239174463532) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 16778535034) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099734106302) (lf 135255903092846) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 927828394321764490) (lf 3457325) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64324987412517) (lf 8043555121041219354652) (lf 64324987412517) (lf 64324987412517)) (node (lf 131406606491791) (lf 8855365006862502707272) (lf 131406606491791) (lf 131406606491791)) (node (lf 68726792478797) (lf 1044919782924828684) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10268876937) (lf 3318163) (lf 10268876937) (lf 10268876937)) (node (lf 33539064487963) (lf 7600815249972386922526) (lf 33539064487963) (lf 33539064487963)) (node (lf 134704470319253) (lf 141300398620740) (lf 134704470319253) (lf 134704470319253)) (node (lf 1675407239156768820) (lf 115458653700116) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1318945) (lf 3506559) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 9297942731852075089960) (lf 8523341871) (lf 8523341871)) (node (lf 104576584816600607743361050) (lf 1157522971104264218) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13946306040904549089338) (lf 111062083518506) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 90673421238059478307651596) (lf 8855139800492854706200) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035269) (lf 8855337970971087274030) (lf 128107132035269) (lf 128107132035269)) (node (lf 778329) (lf 1126007669787672644) (lf 778329) (lf 778329)) (node (lf 3285391) (lf 9224434979833511772202) (lf 3285391) (lf 3285391)))) (node (node (node (lf 12013707411) (lf 3375425) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 6863008536317934354460) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448525) (lf 8855419052257054507084) (lf 14027448525) (lf 14027448525)) (node (lf 138554573168812) (lf 15838576652) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 1270064576834289691) (lf 3260777) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 138001394393259) (lf 6863008537417445982238) (lf 138001394393259) (lf 138001394393259)) (node (lf 7986683991) (lf 1056780) (lf 7986683991) (lf 7986683991)) (node (lf 1684415537923154006) (lf 7748371185964799000602) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 98967590600869) (lf 7822122127965194256400) (lf 98967590600869) (lf 98967590600869)) (node (lf 499769) (lf 7822347321140702724136) (lf 499769) (lf 499769)) (node (lf 138003407790235) (lf 17248321572) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658419772) (lf 137450899849266) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 61026184060971) (lf 7600959361861928157208) (lf 61026184060971) (lf 61026184060971)) (node (lf 1486246156383649867) (lf 8855392017465150701620) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1810649) (lf 1157559260491448428) (lf 1810649) (lf 1810649)) (lf 3440913)))) (node (node (node (node (lf 109962438246537) (lf 3375389) (lf 109962438246537) (lf 109962438246537)) (node (lf 3288702993) (lf 6346391615862070296604) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947084) (lf 9372062982216054931510) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621361844068098120) (lf 882795696045457444) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 117110136283283) (lf 3490121) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292339) (lf 8855337961075482624028) (lf 12819292339) (lf 12819292339)) (node (lf 119861130461395) (lf 9298140915524447191126) (lf 119861130461395) (lf 119861130461395)) (node (lf 17114718415) (lf 11946541106) (lf 17114718415) (lf 17114718415))) (node (node (lf 51129237069845) (lf 3211639) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124061) (lf 8043681222930297585694) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 141300801323082) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950943288) (lf 8560090975604278968346) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1044936280432255112) (lf 9371765723749927010320) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 2105529) (lf 9371765739143089799212) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 15570313320) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186634747966) (lf 135254024044626) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1207006484530069517) (lf 3326245) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 32439284441139) (lf 6715371533333206204444) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028331806795) (lf 8043744288718243676218) (lf 61028331806795) (lf 61028331806795)) (node (lf 8255283307) (lf 127552879132684) (lf 8255283307) (lf 8255283307))) (node (node (lf 12282224787) (lf 3293523) (lf 12282224787) (lf 12282224787)) (node (lf 12416639145) (lf 9371909845535072895004) (lf 12416639145) (lf 12416639145)) (node (lf 102762974726248130400632852) (lf 88520619204628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 1125997772907954226) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1288081172622204954) (lf 3375485) (lf 1288081172622204954) (lf 1288081172622204954)) (node (lf 16980091053) (lf 9371909846634584522782) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 1044923634168954900) (lf 1794139) (lf 1794139)) (node (lf 69827377979483) (lf 115459727441956) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102266125508746) (lf 9298122862643030704144) (lf 102266125508746) (lf 102266125508746)) (node (lf 14228717765) (lf 9372026947921477763116) (lf 14228717765) (lf 14228717765)) (node (lf 14967070935) (lf 1157552658992398378) (lf 14967070935) (lf 14967070935)) (node (lf 2105473) (lf 137455463252086) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1187857) (lf 3195187) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 7379481341585722294300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978771065200782) (lf 9298113886230101524552) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 68727060930605) (lf 11006148620) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14563877001) (lf 3473761) (lf 14563877001) (lf 14563877001)) (node (lf 67624193450027) (lf 8855193846986918133790) (lf 67624193450027) (lf 67624193450027)) (node (lf 134705007206597) (lf 130852689346670) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028021) (lf 134150351650836) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 270353) (lf 6420151563962208682000) (lf 270353) (lf 270353)) (node (lf 12819325087) (lf 7822239234749645635624) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139083) (lf 1157540563290570778) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578660539) (lf 130853293113386) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 103915460059301) (lf 9297870665461944008728) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595131529) (lf 8855392014166615818286) (lf 128106595131529) (lf 128106595131529)) (node (lf 761937) (lf 1157559258209747018) (lf 761937) (lf 761937)) (node (lf 3449251) (lf 9002920942854914785348) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1728659) (lf 3506497) (lf 1728659) (lf 1728659)) (node (lf 134702859460757) (lf 8855256896282189807644) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432137) (lf 9372062994310682837068) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 16778215436) (lf 1957999) (lf 1957999))) (node (node (lf 120407060603027) (lf 3244397) (lf 120407060603027) (lf 120407060603027)) (node (lf 138001528610995) (lf 8043600158137004769310) (lf 138001528610995) (lf 138001528610995)) (node (lf 7986733143) (lf 107762944606220) (lf 7986733143) (lf 7986733143)) (node (lf 17114800375) (lf 107762474844186) (lf 17114800375) (lf 17114800375))) (node (node (lf 1384489) (lf 9297861653864642740240) (lf 1384489) (lf 1384489)) (node (lf 466993) (lf 9371873823335123632168) (lf 466993) (lf 466993)) (node (lf 9224371956933029609626) (lf 17248370730) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 129755526299716) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 131403519221931) (lf 9298059816646293913624) (lf 131403519221931) (lf 131403519221931)) (node (lf 113813212455051) (lf 9372080995515052818484) (lf 113813212455051) (lf 113813212455051)) (node (lf 1777873) (lf 1157562559160598638) (lf 1777873) (lf 1777873)) (lf 3178773)))) (node (node (node (node (lf 11476787339) (lf 3490077) (lf 11476787339) (lf 11476787339)) (node (lf 7583703057) (lf 6862900449926877265948) (lf 7583703057) (lf 7583703057)) (node (lf 121509793849541) (lf 8855337977568157040698) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712081641) (lf 13154451524) (lf 16712081641) (lf 16712081641))) (node (node (lf 117110136348821) (lf 3244363) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974287311026) (lf 7822347314543632957468) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1744981) (lf 9372026971011221946454) (lf 1744981) (lf 1744981)) (node (lf 1144046262788145326) (lf 15570419816) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 85837127663781805736280076) (lf 3375481) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 7896134291938117009438) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 141303083024492) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554793) (lf 8707773014585280905242) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 58827831877675) (lf 7822320286348798918672) (lf 58827831877675) (lf 58827831877675)) (node (lf 9445588753034933305504) (lf 9297996777246626889772) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 15972810785) (lf 1826911) (lf 1826911)) (node (lf 140204578889967) (lf 134155988795496) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 113809185431691) (lf 3522857) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816619602099) (lf 7822176177757792567324) (lf 102816619602099) (lf 102816619602099)) (node (lf 61029271330891) (lf 9298140900131284402234) (lf 61029271330891) (lf 61029271330891)) (node (lf 7449960523) (lf 9932275724) (lf 7449960523) (lf 7449960523))) (node (node (lf 117658348617874) (lf 3424597) (lf 117658348617874) (lf 117658348617874)) (node (lf 12416622745) (lf 9371927859933582409756) (lf 12416622745) (lf 12416622745)) (node (lf 119311307530437) (lf 137449759055994) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445818464106941382832) (lf 8559982885914686996500) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10671579279) (lf 3473789) (lf 10671579279) (lf 10671579279)) (node (lf 4228341815) (lf 9371927861033094037534) (lf 4228341815) (lf 4228341815)) (node (lf 52232909905995) (lf 1157559254585868308) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727731871803) (lf 134151425392676) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 59926672416811) (lf 9372062961325334003728) (lf 59926672416811) (lf 59926672416811)) (node (lf 712777) (lf 8855256906177794457646) (lf 712777) (lf 712777)) (node (lf 14967038159) (lf 1157540564901183538) (lf 14967038159) (lf 14967038159)) (node (lf 1056881) (lf 8707746001783609655338) (lf 1056881) (lf 1056881)))) (node (node (node (lf 10035389090458612408332) (lf 3391797) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 134702591025331) (lf 8855220867485170778140) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965263) (lf 9372026963314640552008) (lf 7583965263) (lf 7583965263)) (node (lf 13429788193594314407980) (lf 1044925280483049484) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1269787) (lf 3162467) (lf 1269787) (lf 1269787)) (node (lf 67623924949019) (lf 8043555122140730982430) (lf 67623924949019) (lf 67623924949019)) (node (lf 9003002018649834406084) (lf 137449759113338) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 138555110105268) (lf 7453286327881157722132) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1319057) (lf 7822104113566684741648) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 7822257249148155150376) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356819) (lf 1157554856941944858) (lf 138003676356819) (lf 138003676356819)) (node (lf 138555311210682) (lf 107764085456946) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 130304812884133) (lf 7895981166252251250712) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874766045320) (lf 9371927869829187059758) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1056849) (lf 1157555960211685458) (lf 1056849) (lf 1056849)) (lf 3383707))) (node (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 7527109337371195686940) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027399313) (lf 9150548944137946316878) (lf 14027399313) (lf 14027399313)) (node (lf 62129856700463) (lf 1125993373518610444) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 102815008776331) (lf 3285391) (lf 102815008776331) (lf 102815008776331)) (node (lf 102816351084699) (lf 7379535385880762466334) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577667287) (lf 141303082745868) (lf 16577667287) (lf 16577667287)) (node (lf 16712130743) (lf 129752707727386) (lf 16712130743) (lf 16712130743))) (node (node (lf 10920940896786848227364) (lf 7379409277394614468624) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 96718788214909369626001440) (lf 9371900844932887904296) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869853) (lf 13153894433) (lf 6241869853) (lf 6241869853)) (node (lf 139105067180221) (lf 137452107808836) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 131403384971407) (lf 8855364980474223640600) (lf 131403384971407) (lf 131403384971407)) (node (lf 981897982156300426) (lf 9371864823832450269238) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1712289) (lf 1114124) (lf 1712289) (lf 1712289)) (lf 3326229))))) (node (node (node (node (node (lf 1196170) (lf 3490073) (lf 1196170) (lf 1196170)) (node (lf 1071961176731410574) (lf 9298122867041077215256) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 44535388921925) (lf 8855392018564662329398) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023663) (lf 137448484044922) (lf 2023663) (lf 2023663))) (node (node (lf 1243022086335823893) (lf 3211591) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 65424767508531) (lf 9150422815860589019164) (lf 65424767508531) (lf 65424767508531)) (node (lf 185823237144659) (lf 9372081009808703979598) (lf 185823237144659) (lf 185823237144659)) (node (lf 13503584176538449985582) (lf 1098993765584617484) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 8043492070650799079562) (lf 3482023) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224227824150620029098) (lf 8043618172535514284062) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1108007568621101266) (lf 141304022384652) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16577650871) (lf 6567806586843004485658) (lf 16577650871) (lf 16577650871))) (node (node (lf 128104447385737) (lf 7822176171160722800656) (lf 128104447385737) (lf 128104447385737)) (node (lf 2105535) (lf 9372026945722454507560) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 17248632906) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513899808129212) (lf 134153975529546) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 909820593553129611) (lf 3473695) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11879686313) (lf 7895918118056491204636) (lf 11879686313) (lf 11879686313)) (node (lf 990906280989769924) (lf 8043708259921224646714) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15638012073) (lf 15973023854) (lf 15638012073) (lf 15638012073))) (node (node (lf 954862087519273109) (lf 3457357) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3825639465) (lf 7896161312436369653788) (lf 3825639465) (lf 3825639465)) (node (lf 46734814781461) (lf 9372063002007264231514) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225898279995991998988336) (lf 16778379386) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 990879889489084564) (lf 3506553) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12685107373) (lf 8043735266125826129950) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 10805739540) (lf 14564368585) (lf 14564368585)) (node (lf 136905641107641) (lf 8781713113267584204826) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1342130966965370923) (lf 9371864802941729341456) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 178125984563269) (lf 9371864818334892130348) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376054863) (lf 17248977012) (lf 6376054863) (lf 6376054863)) (node (lf 140204578693311) (lf 135255768875116) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 113811198697611) (lf 3309867) (lf 113811198697611) (lf 113811198697611)) (node (lf 102266796662930) (lf 6862963500321660567580) (lf 102266796662930) (lf 102266796662930)) (node (lf 131406606491851) (lf 9372080998813587701818) (lf 131406606491851) (lf 131406606491851)) (node (lf 109412288176133265261412394) (lf 801725399422943244) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10330573028833030774804) (lf 3359067) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 9150418326558640242840) (lf 6420223629252828135454) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 121510330785941) (lf 1319048) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528305913909) (lf 97866467393556) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14966841503) (lf 3408255) (lf 14966841503) (lf 14966841503)) (node (lf 4228309023) (lf 6715398561528040243240) (lf 4228309023) (lf 4228309023)) (node (lf 50033349713947) (lf 10335821850) (lf 50033349713947) (lf 50033349713947)) (node (lf 13946306041455445885018) (lf 9224443983734231646244) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 59927477723179) (lf 7822122132363240767512) (lf 59927477723179) (lf 59927477723179)) (node (lf 5973286981) (lf 9297996778346138517550) (lf 5973286981) (lf 5973286981)) (node (lf 17114587295) (lf 1157552660737228868) (lf 17114587295) (lf 17114587295)) (node (lf 3187075) (lf 8707908131370195288106) (lf 3187075) (lf 3187075)))) (node (node (node (lf 936845490254913672) (lf 3359035) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 134702322573477) (lf 7822230220953321111580) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965257) (lf 8855392030659290234956) (lf 7583965257) (lf 7583965257)) (node (lf 132507057627309) (lf 13556596748) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1270046982769180699) (lf 3342691) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 103916399648923) (lf 6862999530218191224862) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003002018649834291348) (lf 141298250317836) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69827109511255) (lf 9003083046053221351444) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 160532187643941) (lf 6862891436130552741904) (lf 160532187643941) (lf 160532187643941)) (node (lf 516153) (lf 9298059825442386935848) (lf 516153) (lf 516153)) (node (lf 138003407855819) (lf 1157562553523453978) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 130853829984306) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1062952877763674276) (lf 9371765728147973521432) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 58829979623499) (lf 8043618184630142189620) (lf 58829979623499) (lf 58829979623499)) (node (lf 1827025) (lf 1126027460996972648) (lf 1827025) (lf 1827025)) (lf 3326221)))) (node (node (node (node (lf 110512261243017) (lf 3277083) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719377) (lf 9372062965723380514840) (lf 3288719377) (lf 3288719377)) (node (lf 59929625469003) (lf 9371927874227233570870) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528037642281) (lf 882790198487318554) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 86321931657363) (lf 3375433) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639155) (lf 7822320292945868685340) (lf 12416639155) (lf 12416639155)) (node (lf 118211795902611) (lf 9298239993616737894484) (lf 118211795902611) (lf 118211795902611)) (node (lf 140203907735759) (lf 765696608578125850) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1286173) (lf 3277173) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 9371783745845017919518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120901719) (lf 1163393) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295513) (lf 8781415875692177211418) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1044936280432255140) (lf 7379481334988652527632) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 2105533) (lf 9297942734051098345516) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 17248698450) (lf 14832853149) (lf 14832853149)) (node (lf 69827243728959) (lf 129756465823826) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 42334217805837) (lf 3227941) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686377) (lf 9297870667660967264284) (lf 16174686377) (lf 16174686377)) (node (lf 1062970472298815684) (lf 8043735281518988918842) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 136904835670185) (lf 1163276) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12282224793) (lf 3195219) (lf 12282224793) (lf 12282224793)) (node (lf 8120639529) (lf 9371900838335818137628) (lf 8120639529) (lf 8120639529)) (node (lf 64327672045637) (lf 9372081032898448162936) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107217) (lf 1062942980078141482) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302559) (lf 3244411) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 8043744273325080887326) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 1157536164841340948) (lf 14564270233) (lf 14564270233)) (node (lf 9445854496202495295672) (lf 97867541135396) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102816082649227) (lf 8855391997673941401616) (lf 102816082649227) (lf 102816082649227)) (node (lf 116561924391109) (lf 7896161321232462676012) (lf 116561924391109) (lf 116561924391109)) (node (lf 6375989279) (lf 17249026170) (lf 6375989279) (lf 6375989279)) (node (lf 9445881521099733975230) (lf 137454926381166) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 927837190414786698) (lf 3506477) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 64324987412501) (lf 9297933718055750565916) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071978771065200842) (lf 9298086864632337252424) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 68726792478765) (lf 1098962979258581004) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12416393365) (lf 3375457) (lf 12416393365) (lf 12416393365)) (node (lf 67624059232283) (lf 7822176178857304195102) (lf 67624059232283) (lf 67624059232283)) (node (lf 134704738771141) (lf 115459526557778) (lf 134704738771141) (lf 134704738771141)) (node (lf 1675405039931916340) (lf 127553281785876) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 270367) (lf 3539327) (lf 270367) (lf 270367)) (node (lf 8523341855) (lf 9371729708147047514152) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439179) (lf 882794047985975322) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140443) (lf 115460130095146) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 90673421238059478307602444) (lf 6862900447727854010392) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455598217) (lf 9298059828740921819182) (lf 114912455598217) (lf 114912455598217)) (node (lf 778321) (lf 1157540566511796298) (lf 778321) (lf 778321)) (node (lf 3318163) (lf 9224281861844227407922) (lf 3318163) (lf 3318163)))) (node (node (node (lf 14161191059) (lf 3408193) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 7822239228152575868956) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027448521) (lf 9150566957436944203852) (lf 14027448521) (lf 14027448521)) (node (lf 131957301805228) (lf 15972810764) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 87421711769739) (lf 3309929) (lf 87421711769739) (lf 87421711769739)) (node (lf 138001394393243) (lf 7379517371482252951582) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376054867) (lf 2105356) (lf 6376054867) (lf 6376054867)) (node (lf 1684415537923153974) (lf 8781388854094412939290) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 11544101029) (lf 7895909104260166680592) (lf 11544101029) (lf 11544101029)) (node (lf 499761) (lf 7896134297435675148328) (lf 499761) (lf 499761)) (node (lf 9224371956933029675210) (lf 1157552658589745188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 111063828348996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 61027123585067) (lf 7822320290746845429784) (lf 61027123585067) (lf 61027123585067)) (node (lf 1486246157188956235) (lf 9150539922645040398388) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1810641) (lf 1126029660020228204) (lf 1810641) (lf 1810641)) (lf 3457297)))) (node (node (node (node (lf 109962438312073) (lf 3391773) (lf 109962438312073) (lf 109962438312073)) (node (lf 7583703085) (lf 6420178592157042720796) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939109294114897932) (lf 9372080996614564446262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621361844068098088) (lf 1044925282631090212) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 99516339658901) (lf 3539273) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505322675) (lf 9298059818845317169180) (lf 135802505322675) (lf 135802505322675)) (node (lf 117661972979858) (lf 9371927891819419615318) (lf 117661972979858) (lf 117661972979858)) (node (lf 17114718383) (lf 13154500676) (lf 17114718383) (lf 17114718383))) (node (node (lf 33537051025421) (lf 3252619) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107771) (lf 8855337962174994251806) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 115459526606930) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950812216) (lf 8707664928194223816730) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8560118009301034107016) (lf 7527109330774125920272) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1450145) (lf 7527109346167288709164) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 17248878696) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634616894) (lf 137453047332946) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1207006484530167821) (lf 3424553) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 168228903354419) (lf 6862945485923151052828) (lf 168228903354419) (lf 168228903354419)) (node (lf 7449747535) (lf 9371909862027747311674) (lf 7449747535) (lf 7449747535)) (node (lf 7315742795) (lf 134149948997644) (lf 7315742795) (lf 7315742795))) (node (node (lf 14429708435) (lf 3342675) (lf 14429708435) (lf 14429708435)) (node (lf 12416639129) (lf 8855419025868775440412) (lf 12416639129) (lf 12416639129)) (node (lf 102762974708232082422267924) (lf 141303082745889) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057660081) (lf 1062960572264185930) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960982613844549658) (lf 3391869) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 16980091037) (lf 8855419026968287068190) (lf 16980091037) (lf 16980091037)) (node (lf 51133398278219) (lf 1157552657516003348) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827377979451) (lf 127554355527716) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102266259726474) (lf 9371909838938003128336) (lf 102266259726474) (lf 102266259726474)) (node (lf 14228750533) (lf 9372080991117006307372) (lf 14228750533) (lf 14228750533)) (node (lf 14967070927) (lf 1157554858015686698) (lf 14967070927) (lf 14967070927)) (node (lf 1056895) (lf 8707664936990316838954) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1225023081257508876) (lf 3277107) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 93091568025198314593222676) (lf 7822203199355556839452) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 9150548940839411433544) (lf 1712209) (lf 1712209)) (node (lf 62129722466349) (lf 801730896981164044) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 101715094446217) (lf 3490145) (lf 101715094446217) (lf 101715094446217)) (node (lf 67624193450011) (lf 9297915704756752678942) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510330671253) (lf 134151224230004) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641074869) (lf 135249863294996) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1319071) (lf 6715299469142098378768) (lf 1319071) (lf 1319071)) (node (lf 17114325179) (lf 8855256902879259574312) (lf 17114325179) (lf 17114325179)) (node (lf 121510733373595) (lf 1044923634571608090) (lf 121510733373595) (lf 121510733373595)) (node (lf 139654890217690) (lf 134151828045866) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 130303739125925) (lf 6641584554839210524696) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 9371900848231422787630) (lf 128107132035209) (lf 128107132035209)) (node (lf 1056861) (lf 1157562556744679498) (lf 1056861) (lf 1056861)) (lf 3482023))) (node (node (node (lf 12013756563) (lf 3522881) (lf 12013756563) (lf 12013756563)) (node (lf 134702322458773) (lf 9297978754052024352796) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948557) (lf 9372081008709192351820) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574827) (lf 801734195516096524) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 102814874558603) (lf 3309933) (lf 102814874558603) (lf 102814874558603)) (node (lf 105015911211163) (lf 8855256897381701435422) (lf 105015911211163) (lf 105015911211163)) (node (lf 12618104422856315822162) (lf 141300398063628) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204444672215) (lf 111061009776666) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 57727649128485) (lf 9371648630159615164432) (lf 57727649128485) (lf 57727649128485)) (node (lf 1056825) (lf 7896161319033439420456) (lf 1056825) (lf 1056825)) (node (lf 6241869909) (lf 11945787425) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245789) (lf 130855037943876) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 131403519221903) (lf 9371864807339775852568) (lf 131403519221903) (lf 131403519221903)) (node (lf 120410282221707) (lf 8043618185729653817398) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105561) (lf 1157562559563251828) (lf 2105561) (lf 2105561)) (lf 3227925)))) (node (node (node (node (lf 13624270987) (lf 3522845) (lf 13624270987) (lf 13624270987)) (node (lf 11879702701) (lf 7379409283991684235292) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871749) (lf 9371846811632964010042) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145161) (lf 13557104714) (lf 16175145161) (lf 16175145161))) (node (node (lf 810733705035423890) (lf 3260747) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825655861) (lf 7896134290838605381660) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369477) (lf 9298276023513268551766) (lf 48933972369477) (lf 48933972369477)) (node (lf 1974385) (lf 15838855276) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663781805736230924) (lf 3408249) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 8043708244528061857822) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 141303217242222) (lf 14564384981) (lf 14564384981)) (node (lf 136905775554777) (lf 9224281848650087874586) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 58827831894059) (lf 7896107262643771342864) (lf 58827831894059) (lf 58827831894059)) (node (lf 1613893) (lf 9371783753541599313964) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 15973228654) (lf 6376087639) (lf 6376087639)) (node (lf 140204578889951) (lf 135255500439656) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 113810124972175) (lf 3162411) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816485367955) (lf 7895963154052764991516) (lf 102816485367955) (lf 102816485367955)) (node (lf 12322920488879407095882) (lf 9371927876426256826426) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 7449960491) (lf 801722100888010764) (lf 7449960491) (lf 7449960491))) (node (node (lf 117659959230610) (lf 3473749) (lf 117659959230610) (lf 117659959230610)) (node (lf 16711622837) (lf 9298239962830412316700) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771155) (lf 10805641228) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445818463007429755056) (lf 9002704743684521541652) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12819095707) (lf 3506557) (lf 12819095707) (lf 12819095707)) (node (lf 4228341807) (lf 9298239963929923944478) (lf 4228341807) (lf 4228341807)) (node (lf 67626341195859) (lf 1157560354097512468) (lf 67626341195859) (lf 67626341195859)) (node (lf 69827243630683) (lf 135250937036836) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 33538124898341) (lf 9372080975723843518480) (lf 33538124898341) (lf 33538124898341)) (node (lf 712783) (lf 9297978763947629002798) (lf 712783) (lf 712783)) (node (lf 17114587351) (lf 1044932980890206258) (lf 17114587351) (lf 17114587351)) (node (lf 2105599) (lf 8781532978078582079530) (lf 2105599) (lf 2105599)))) (node (node (node (lf 97316511015049) (lf 3424565) (lf 97316511015049) (lf 97316511015049)) (node (lf 103915996995749) (lf 9297942725255005323292) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436465169) (lf 9372081006510169096264) (lf 5436465169) (lf 5436465169)) (node (lf 13429734148749316948012) (lf 1098968476816801804) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 32437673631771) (lf 3195235) (lf 32437673631771) (lf 32437673631771)) (node (lf 67623924883483) (lf 9297933719155262193694) (lf 67623924883483) (lf 67623924883483)) (node (lf 8117540287063797563540) (lf 17248141324) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136355885252788) (lf 8707664924895688933396) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1351717) (lf 7895891089861657165840) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 8043618178033072422952) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066907) (lf 1071945232335880218) (lf 122610245066907) (lf 122610245066907)) (node (lf 139654822838458) (lf 111062620389426) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 846773498580123812) (lf 7379481339386699038744) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8560262142083443753096) (lf 9298239972726016966702) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 663585) (lf 1157559258746617938) (lf 663585) (lf 663585)) (lf 3178765))) (node (node (node (lf 29139004497941) (lf 3227973) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 7600896313666168111132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16174948497) (lf 9298122896727891165262) (lf 16174948497) (lf 16174948497)) (node (lf 69826438094895) (lf 945853783786012684) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 120407194820747) (lf 3375473) (lf 120407194820747) (lf 120407194820747)) (node (lf 138001260109995) (lf 7527109338470707314718) (lf 138001260109995) (lf 138001260109995)) (node (lf 135804653068499) (lf 141303216979980) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775308983) (lf 130852219371546) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 97318121808009) (lf 7895918111459421437968) (lf 97318121808009) (lf 97318121808009)) (node (lf 1564861) (lf 8855401018067335692328) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 17248583748) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527069) (lf 115462277578826) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 131404458745999) (lf 7896161310237346398232) (lf 131404458745999) (lf 131404458745999)) (node (lf 113263389532298) (lf 7822347328837284118582) (lf 113263389532298) (lf 113263389532298)) (node (lf 9445732885817342951584) (lf 93467615510540) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375385))))) (node (node (node (node (node (lf 92919001391241) (lf 3522841) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450033) (lf 9371909843336049639448) (lf 1450033) (lf 1450033)) (node (lf 59928820162635) (lf 9298113876334496874550) (lf 59928820162635) (lf 59928820162635)) (node (lf 16510730472) (lf 9933226004) (lf 16510730472) (lf 16510730472))) (node (node (lf 1243039678521868309) (lf 3227975) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 65425170161715) (lf 9297996768450533867548) (lf 65425170161715) (lf 65425170161715)) (node (lf 185823505580115) (lf 8855401042256591503444) (lf 185823505580115) (lf 185823505580115)) (node (lf 17114734831) (lf 9933275156) (lf 17114734831) (lf 17114734831))) (node (node (lf 8043618172539944263826) (lf 3506545) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 9224227824150620029082) (lf 8855274911780210950174) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 141297580097562) (lf 1777753) (lf 1777753)) (node (lf 1144050661371592886) (lf 7453250302382673575962) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 128104984289417) (lf 7895963147455695224848) (lf 128104984289417) (lf 128104984289417)) (node (lf 1548473) (lf 9372080988917983051816) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 14093533217) (lf 14832853205) (lf 14832853205)) (node (lf 9445872510601273245884) (lf 135253487173706) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 24740957921293) (lf 3490079) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 8043492070646436053020) (lf 11879686289) (lf 11879686289)) (node (lf 1062963875027697860) (lf 9298086856935755857978) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905372803273) (lf 16375677044) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10671562899) (lf 3490125) (lf 10671562899) (lf 10671562899)) (node (lf 3825639449) (lf 8043735265026314502172) (lf 3825639449) (lf 3825639449)) (node (lf 64327135158293) (lf 9372081016405773746266) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279995991730552880) (lf 882798994982993962) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 8117414157133615939732) (lf 3539321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107357) (lf 8855392005370522796062) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 17248190484) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360920) (lf 9224434971037418749978) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 102816082665643) (lf 7822347307946563190800) (lf 102816082665643) (lf 102816082665643)) (node (lf 178126521434181) (lf 7822347323339725979692) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523604055) (lf 16510099574) (lf 8523604055) (lf 8523604055)) (node (lf 140203773386943) (lf 137454792163436) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 113811198828687) (lf 3326251) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 7527046286976412385308) (lf 1482805) (lf 1482805)) (node (lf 122609439694991) (lf 9371864833728054919240) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941613) (lf 909811792090447884) (lf 1941613) (lf 1941613))) (node (node (lf 1261056277933719577) (lf 3162463) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1531963) (lf 6862945487022662680606) (lf 1531963) (lf 1531963)) (node (lf 134704470319301) (lf 2105480) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 107762072190996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 122608365592719) (lf 3441023) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341879) (lf 7379481348182792060968) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694811) (lf 17248239642) (lf 67626072694811) (lf 67626072694811)) (node (lf 13946306041455445884986) (lf 97867943788586) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 59926403964941) (lf 7895909108658213191704) (lf 59926403964941) (lf 59926403964941)) (node (lf 7047028805) (lf 9371783754641110941742) (lf 7047028805) (lf 7047028805)) (node (lf 9371950412022486253726) (lf 1157554859760517188) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3219847) (lf 8781695107665167712298) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1220755) (lf 3391803) (lf 1220755) (lf 1220755)) (node (lf 134702322573461) (lf 7896017197248293535772) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436416017) (lf 9371900864724097204300) (lf 5436416017) (lf 5436416017)) (node (lf 139104127393965) (lf 14093533196) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1270064574955225115) (lf 3178857) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 138001394393267) (lf 7822230222052832739358) (lf 138001394393267) (lf 138001394393267)) (node (lf 1761367) (lf 270348) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 90170288537626) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 160532187676709) (lf 7379400270195359711248) (lf 160532187676709) (lf 160532187676709)) (node (lf 516145) (lf 9371846801737359360040) (lf 516145) (lf 516145)) (node (lf 120410684874907) (lf 11006148641) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 134152364916786) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1062952877965025444) (lf 7379535382582227583000) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 58829979639883) (lf 9371864822732938641460) (lf 58829979639883) (lf 58829979639883)) (node (lf 2105567) (lf 1157562558757945448) (lf 2105567) (lf 2105567)) (lf 3375377)))) (node (node (node (node (lf 92369178460297) (lf 3293467) (lf 92369178460297) (lf 92369178460297)) (node (lf 7583703087) (lf 9372080980121890029592) (lf 7583703087) (lf 7583703087)) (node (lf 59928551710733) (lf 9298239977124063477814) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129453998121) (lf 1044919785072951322) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 99516071190675) (lf 3424585) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669491) (lf 7896107269240841109532) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410819158163) (lf 9372026969911710318676) (lf 120410819158163) (lf 120410819158163)) (node (lf 140203907735727) (lf 11007016996) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 15944730714125) (lf 3309941) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124085) (lf 7822320294045380313118) (lf 4094124085) (lf 4094124085)) (node (lf 5973401625) (lf 2105486) (lf 5973401625) (lf 5973401625)) (node (lf 66528440295481) (lf 9002776804577094483994) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1044931881915941000) (lf 8855220860888101011472) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1515697) (lf 9371729710346070769708) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 15570108449) (lf 14832804045) (lf 14832804045)) (node (lf 69826975227999) (lf 130855977467986) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1206988891270283277) (lf 3260709) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16174686353) (lf 9371657643955939688476) (lf 16174686353) (lf 16174686353)) (node (lf 1695823) (lf 8855392020763685584954) (lf 1695823) (lf 1695823)) (node (lf 1117024664621220008) (lf 97866064740364) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 14429708441) (lf 3227987) (lf 14429708441) (lf 14429708441)) (node (lf 8120639513) (lf 8855401011470265925660) (lf 8120639513) (lf 8120639513)) (node (lf 64327135043605) (lf 10805583884) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107185) (lf 909824990793777202) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 52231030431771) (lf 3277179) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091061) (lf 8855401012569777553438) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 945837291111456788) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 107763145932836) (lf 2056315) (lf 2056315))) (node (node (lf 102266259734699) (lf 9298113855443775946768) (lf 102266259734699) (lf 102266259734699)) (node (lf 116561924391109) (lf 9298122878036193493036) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523603999) (lf 1157522972178006058) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099197104318) (lf 135256305746036) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 927837191354318991) (lf 3359023) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64324987297813) (lf 9371720694350722990108) (lf 64324987297813) (lf 64324987297813)) (node (lf 999913480378728590) (lf 7896161336625625464904) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 59930564993069) (lf 1107970178647539724) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14563877013) (lf 3408225) (lf 14563877013) (lf 14563877013)) (node (lf 34638576115755) (lf 7895963155152276619294) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311307415701) (lf 141302814539880) (lf 119311307415701) (lf 119311307415701)) (node (lf 1675407238955171892) (lf 129752305074196) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 270365) (lf 5756068777307456864272) (lf 270365) (lf 270365)) (node (lf 12819325111) (lf 7822230227550390878248) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139091) (lf 1157536165243994138) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140411) (lf 127554758180906) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 97318390292645) (lf 7822131139562495524888) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906181) (lf 9298077843139431333934) (lf 128107668906181) (lf 128107668906181)) (node (lf 778273) (lf 1157552661139882058) (lf 778273) (lf 778273)) (node (lf 3350935) (lf 9224434984231558283314) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1269907) (lf 3440961) (lf 1269907) (lf 1269907)) (node (lf 103915996881045) (lf 7896026204447548293148) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948559) (lf 9298140910026889052236) (lf 16174948559) (lf 16174948559)) (node (lf 138554371571884) (lf 16375513100) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 102815008792731) (lf 3359083) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 7600878300367170224158) (lf 105015911276715) (lf 105015911276715)) (node (lf 65427317907539) (lf 141298653020172) (lf 65427317907539) (lf 65427317907539)) (node (lf 1684412239320891446) (lf 93468823470106) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 12080971941) (lf 8043483056850111528976) (lf 12080971941) (lf 12080971941)) (node (lf 499745) (lf 8855364989270316662824) (lf 499745) (lf 499745)) (node (lf 8191345281055680184474) (lf 1157554857613033508) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 115461874925636) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1360147564766560303) (lf 7896107267041817853976) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 1486246157188972619) (lf 9372026952319524274228) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 2105565) (lf 1157562559026380908) (lf 2105565) (lf 2105565)) (lf 3490065)))) (node (node (node (node (lf 900812294652559497) (lf 3440925) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288670225) (lf 6641539521041959993372) (lf 3288670225) (lf 3288670225)) (node (lf 114912724082885) (lf 7896107285733515526202) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621357445551554600) (lf 11409621034) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 117108525703317) (lf 3162443) (lf 117108525703317) (lf 117108525703317)) (node (lf 16577388723) (lf 8043699236229295472668) (lf 16577388723) (lf 16577388723)) (node (lf 119860996235410) (lf 9150666042126304673878) (lf 119860996235410) (lf 119860996235410)) (node (lf 16040714415) (lf 13557153866) (lf 16040714415) (lf 16040714415))) (node (node (lf 51129237069837) (lf 3277175) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094074925) (lf 9298059819944828796958) (lf 4094074925) (lf 4094074925)) (node (lf 8120901705) (lf 127554154512488) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445145505848) (lf 9002812833374113513498) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1400875) (lf 8043618164838932889616) (lf 1400875) (lf 1400875)) (node (lf 2105521) (lf 7600896322462261133356) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 15839010924) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186097745982) (lf 129757942218856) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 87420906365067) (lf 3457321) (lf 87420906365067) (lf 87420906365067)) (node (lf 168229171789875) (lf 7379454319987958022172) (lf 168229171789875) (lf 168229171789875)) (node (lf 6375989323) (lf 8855419042361449857082) (lf 6375989323) (lf 6375989323)) (node (lf 7315742763) (lf 693635708220506124) (lf 7315742763) (lf 7315742763))) (node (node (lf 14429905055) (lf 3375445) (lf 14429905055) (lf 14429905055)) (node (lf 16711622839) (lf 9150566931048665137180) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726246480931749908) (lf 141303619682337) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445818464107210014928) (lf 84672327663636) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10551960982613844549658) (lf 3416479) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 9298010295745849426076) (lf 9150566932148176764958) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 51133398278171) (lf 1062938032678469652) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732002907) (lf 129753378816036) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1417261) (lf 9298239956233342550032) (lf 1417261) (lf 1417261)) (node (lf 5839118409) (lf 7379517380278345973806) (lf 5839118409) (lf 5839118409)) (node (lf 17114587355) (lf 1157555957527330858) (lf 17114587355) (lf 17114587355)) (node (lf 1056893) (lf 9002812842170206535722) (lf 1056893) (lf 1056893)))) (node (node (node (lf 10035389090458612408332) (lf 3309875) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 101716973740197) (lf 7895990175650529263644) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465229) (lf 9298122893429356281928) (lf 5436465229) (lf 5436465229)) (node (lf 68726792233005) (lf 882795691481792524) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119309428007049) (lf 3514795) (lf 119309428007049) (lf 119309428007049)) (node (lf 32439015923739) (lf 6862963501421172195358) (lf 32439015923739) (lf 32439015923739)) (node (lf 134705007206549) (lf 141303619846260) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664330421) (lf 137448886583316) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1319069) (lf 7379382255796850196496) (lf 1319069) (lf 1319069)) (node (lf 12819292335) (lf 9297978760649094119464) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139035) (lf 1157552657918656538) (lf 138003542139035) (lf 138003542139035)) (node (lf 139654890217658) (lf 135251339690026) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 130304812884139) (lf 8855193843688383250456) (lf 130304812884139) (lf 130304812884139)) (node (lf 1044953874766045380) (lf 9298122879135705120814) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 729169) (lf 1157552661676752978) (lf 729169) (lf 729169)) (lf 3514795))) (node (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 9371765730346996776988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432081) (lf 7896161339924160348238) (lf 14027432081) (lf 14027432081)) (node (lf 69826572574799) (lf 882798990016725004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 120407060603019) (lf 3211631) (lf 120407060603019) (lf 120407060603019)) (node (lf 138001528610987) (lf 9297978755151535980574) (lf 138001528610987) (lf 138001528610987)) (node (lf 135804250415315) (lf 141300800765964) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672183) (lf 115459056353306) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 57728185999397) (lf 6198817656675055681552) (lf 57728185999397) (lf 57728185999397)) (node (lf 401441) (lf 8855392010868080934952) (lf 401441) (lf 401441)) (node (lf 6241869901) (lf 11946696754) (lf 6241869901) (lf 6241869901)) (node (lf 139105067245757) (lf 134153572876356) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 105015105904783) (lf 7822347312344609701912) (lf 105015105904783) (lf 105015105904783)) (node (lf 120410416439435) (lf 9371783759039157452854) (lf 120410416439435) (lf 120410416439435)) (node (lf 1777825) (lf 1126035157578367094) (lf 1777825) (lf 1777825)) (lf 3277077)))) (node (node (node (node (lf 11476885643) (lf 3359007) (lf 11476885643) (lf 11476885643)) (node (lf 11879702697) (lf 7526983236581629083676) (lf 11879702697) (lf 11879702697)) (node (lf 130306960629963) (lf 8043699252721969889338) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175145129) (lf 14093975634) (lf 16175145129) (lf 16175145129))) (node (node (lf 954848893111279762) (lf 3293515) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3825655849) (lf 8043708243428550230044) (lf 3825655849) (lf 3825655849)) (node (lf 64327403610195) (lf 9372062999808240975958) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129856946281) (lf 15973073006) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 103914386186389) (lf 3424633) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107757) (lf 9298086841542593069086) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 141303619895412) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554745) (lf 8560235090792355086362) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1342104577880981547) (lf 8855337954478412857360) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 46734412161093) (lf 7600977387255553949740) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 15972966510) (lf 6376087631) (lf 6376087631)) (node (lf 140204578889919) (lf 137454523727976) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 113811198713999) (lf 3195179) (lf 113811198713999) (lf 113811198713999)) (node (lf 102266796671155) (lf 8043537106642709839900) (lf 102266796671155) (lf 102266796671155)) (node (lf 131405666967755) (lf 9298239979323086733370) (lf 131405666967755) (lf 131405666967755)) (node (lf 8255266891) (lf 1098959680723648524) (lf 8255266891) (lf 8255266891))) (node (node (lf 117659959279768) (lf 3490133) (lf 117659959279768) (lf 117659959279768)) (node (lf 12416524441) (lf 9372026939125384740892) (lf 12416524441) (lf 12416524441)) (node (lf 119311307530389) (lf 17248092172) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 90169885884436) (lf 2007157) (lf 2007157))) (node (node (lf 14966579355) (lf 3539325) (lf 14966579355) (lf 14966579355)) (node (lf 4228341791) (lf 9372026940224896368670) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195851) (lf 1125988427461771284) (lf 67626341195851) (lf 67626341195851)) (node (lf 69827243630651) (lf 137449960325156) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 24741897609229) (lf 5829873772398985314328) (lf 24741897609229) (lf 24741897609229)) (node (lf 179226167328840) (lf 9371765740242601426990) (lf 179226167328840) (lf 179226167328840)) (node (lf 14967038111) (lf 1157552659529269298) (lf 14967038111) (lf 14967038111)) (node (lf 2105597) (lf 8560199070791429079082) (lf 2105597) (lf 2105597)))) (node (node (node (lf 114910844559497) (lf 3359031) (lf 114910844559497) (lf 114910844559497)) (node (lf 103915996995733) (lf 9371729701549977747484) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436448841) (lf 8043708269816829296716) (lf 5436448841) (lf 5436448841)) (node (lf 13429788191944845393964) (lf 11408850956) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 50029859676187) (lf 3228003) (lf 50029859676187) (lf 50029859676187)) (node (lf 94905178124558541550665770) (lf 6862972508620426952734) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003002018649834406036) (lf 141297176444940) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 138554908508340) (lf 9224173758960495902740) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 29140078370853) (lf 9297843639466133225488) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 7600959370658021179432) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356811) (lf 1157555956453589018) (lf 138003676356811) (lf 138003676356811)) (node (lf 2072701) (lf 115460666966066) (lf 2072701) (lf 2072701))) (node (node (lf 8707709976289488486564) (lf 8855220865286147522584) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 9372026949020989390894) (lf 1663051) (lf 1663051)) (node (lf 106390194915959185433296928) (lf 1157560358258262098) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244301))) (node (node (node (lf 46731190542357) (lf 3260741) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 7822257242551085383708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 9298239990318203011150) (lf 1728595) (lf 1728595)) (node (lf 13503584177088541573198) (lf 1098976173398310924) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 120409073901723) (lf 3408241) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001260109979) (lf 7600896314765679738910) (lf 138001260109979) (lf 138001260109979)) (node (lf 14967038163) (lf 134151224066060) (lf 14967038163) (lf 14967038163)) (node (lf 17114783959) (lf 134150754304026) (lf 17114783959) (lf 17114783959))) (node (node (lf 128104984289445) (lf 8043492064049366286352) (lf 128104984289445) (lf 128104984289445)) (node (lf 1564857) (lf 9298122875837170237480) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 13556596769) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131228) (lf 127556905664586) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 855780697969082510) (lf 8855392002071987912728) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 119860459298954) (lf 8855364996966898057270) (lf 119860459298954) (lf 119860459298954)) (node (lf 2900074) (lf 107761266884620) (lf 2900074) (lf 2900074)) (lf 3408153))))) (node (node (node (node (node (lf 110511187435657) (lf 3162395) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719405) (lf 9298239960631389061144) (lf 3288719405) (lf 3288719405)) (node (lf 59928551710789) (lf 9371900852629469298742) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 738675010411200538) (lf 1908841) (lf 1908841))) (node (node (lf 1243039680132481045) (lf 3260743) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1396149973103861810) (lf 9371783744745506291740) (lf 1396149973103861810) (lf 1396149973103861810)) (node (lf 185823505596499) (lf 9298122900026426048596) (lf 185823505596499) (lf 185823505596499)) (node (lf 16175194319) (lf 1098959682469265428) (lf 16175194319) (lf 16175194319))) (node (node (lf 8043618172539944263818) (lf 3539313) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9224227824150619963546) (lf 9150422816960100646942) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973401685) (lf 1163297) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 8560054946807259938842) (lf 2039929) (lf 2039929))) (node (node (lf 128105521160329) (lf 9297915697060171284496) (lf 128105521160329) (lf 128105521160329)) (node (lf 1548465) (lf 6862972516317008347180) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 14094180434) (lf 14832853197) (lf 14832853197)) (node (lf 2089087) (lf 137452510462026) (lf 2089087) (lf 2089087)))) (node (node (node (lf 42333143965709) (lf 3522847) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686381) (lf 8855148809891132719132) (lf 16174686381) (lf 16174686381)) (node (lf 1062970472298815690) (lf 9371873833230728282170) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 136905372803241) (lf 16509894774) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12282175635) (lf 3359055) (lf 12282175635) (lf 12282175635)) (node (lf 8120639541) (lf 8855392004271011168284) (lf 8120639541) (lf 8120639541)) (node (lf 64327403610181) (lf 9372063014101892137072) (lf 64327403610181) (lf 64327403610181)) (node (lf 111225898279994892218925104) (lf 909820592747266090) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 990895282853224602) (lf 3187075) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091067) (lf 9298113863140357341214) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 801729254290505748) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812229816) (lf 9224443978236673507354) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 96218878664843) (lf 9298086833846011674640) (lf 96218878664843) (lf 96218878664843)) (node (lf 178126521466949) (lf 8855364991469339918380) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376054815) (lf 17248993398) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099734106334) (lf 134156391448686) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 783713206245908618) (lf 3391789) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 29140480991253) (lf 7895981168451274506268) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532717199) (lf 7822347338732888768584) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930667) (lf 945840589646282764) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10330573028833030774804) (lf 3293535) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 33539064487979) (lf 7379454321087469649950) (lf 33539064487979) (lf 33539064487979)) (node (lf 117112149942421) (lf 107762945163332) (lf 117112149942421) (lf 117112149942421)) (node (lf 1675407239156768852) (lf 111060607123476) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 8191210140627843104910) (lf 3473791) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228243487) (lf 7822203205952626606120) (lf 4228243487) (lf 4228243487)) (node (lf 67626072629275) (lf 1157518573057687578) (lf 67626072629275) (lf 67626072629275)) (node (lf 13946297033705294348346) (lf 107763548586026) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 59926403915789) (lf 8043483061248158040088) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532535098593321028) (lf 7822320302841473335342) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 778333) (lf 1157559257807093828) (lf 778333) (lf 778333)) (node (lf 3252619) (lf 9003056036550084984874) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 8043591149838238384156) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965201) (lf 9150548943038434689100) (lf 7583965201) (lf 7583965201)) (node (lf 138554573168844) (lf 15570108428) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 1270064576834273307) (lf 3211625) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 103916399583387) (lf 8043591150937750011934) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401683) (lf 1318924) (lf 5973401683) (lf 5973401683)) (node (lf 69826975031351) (lf 7453223280784909303834) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413531813) (lf 7600761199080276983824) (lf 99517413531813) (lf 99517413531813)) (node (lf 516129) (lf 9371864816135868874792) (lf 516129) (lf 516129)) (node (lf 138003407855771) (lf 11006910500) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419804) (lf 135251876560946) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1433647) (lf 8043618169236979400728) (lf 1433647) (lf 1433647)) (node (lf 1486237360290627659) (lf 8855364995867386429492) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1826977) (lf 1157555961956515948) (lf 1826977) (lf 1826977)) (lf 3408145)))) (node (node (node (node (lf 109961364504713) (lf 3326235) (lf 109961364504713) (lf 109961364504713)) (node (lf 3288703017) (lf 6198817663272125448220) (lf 3288703017) (lf 3288703017)) (node (lf 59928551661581) (lf 9372026953419035902006) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500509225) (lf 11006967844) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516339626131) (lf 3457353) (lf 99516339626131) (lf 99516339626131)) (node (lf 16577405111) (lf 8043681221830785957916) (lf 16577405111) (lf 16577405111)) (node (lf 120410953375891) (lf 9372081013107238862932) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507191861423) (lf 11409670186) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 33537051025429) (lf 3342709) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124077) (lf 7896107270340352737310) (lf 4094124077) (lf 4094124077)) (node (lf 5973385289) (lf 141300398669892) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950943320) (lf 7231925402294775332890) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1044936279962452104) (lf 9297978747454954586128) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1515681) (lf 9297978762848117375020) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 15570575464) (lf 16980353237) (lf 16980353237)) (node (lf 69826975227967) (lf 134154512400466) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1207006483456327693) (lf 3309861) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1466419) (lf 6641584557038233780252) (lf 1466419) (lf 1466419)) (node (lf 5436465227) (lf 9371900854828492554298) (lf 5436465227) (lf 5436465227)) (node (lf 7449976939) (lf 115458251046924) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429905049) (lf 3277139) (lf 14429905049) (lf 14429905049)) (node (lf 12416639157) (lf 9298122869240100470812) (lf 12416639157) (lf 12416639157)) (node (lf 102762089264516544363790356) (lf 10805690497) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 1071954577379409970) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1288063580436160538) (lf 3309947) (lf 1288063580436160538) (lf 1288063580436160538)) (node (lf 12684992669) (lf 9298122870339612098590) (lf 12684992669) (lf 12684992669)) (node (lf 9150562459341049888920) (lf 1157540562887917588) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827377979499) (lf 111061680865316) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 95669055742090) (lf 9371900831738748370960) (lf 95669055742090) (lf 95669055742090)) (node (lf 13691846853) (lf 9298140892434703007788) (lf 13691846853) (lf 13691846853)) (node (lf 105785658223678075989245982) (lf 1157536166317735978) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 9445881518900173848766) (lf 137455329034356) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 927837191354310794) (lf 3162419) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 93091568025198314593337380) (lf 6862972507520915324956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781650092566125297806) (lf 8855392028460266979400) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930637) (lf 1125984577425457164) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12416393353) (lf 3440993) (lf 12416393353) (lf 12416393353)) (node (lf 34638576050203) (lf 8043537107742221467678) (lf 34638576050203) (lf 34638576050203)) (node (lf 134704738771093) (lf 141303082975340) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104933028053) (lf 130851816718356) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 270361) (lf 6198790635077291409424) (lf 270361) (lf 270361)) (node (lf 12819325103) (lf 7379517376979811090472) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439131) (lf 945840589646340122) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067032763) (lf 129753781469226) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 130304007577771) (lf 8043492068447412797464) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502109321) (lf 7896161322331974303790) (lf 119310502109321) (lf 119310502109321)) (node (lf 761945) (lf 1157554860163170378) (lf 761945) (lf 761945)) (node (lf 3416479) (lf 9224443991430813040690) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1466515) (lf 3473729) (lf 1466515) (lf 1466515)) (node (lf 134702859460773) (lf 8043600157037493141532) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448465) (lf 9372026965513663807564) (lf 14027448465) (lf 14027448465)) (node (lf 1135039063399170220) (lf 16509747212) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 102814874558611) (lf 3178861) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 7822239229252087496734) (lf 105015911276699) (lf 105015911276699)) (node (lf 7986667603) (lf 141299189956620) (lf 7986667603) (lf 7986667603)) (node (lf 1684415537855774774) (lf 97866870046746) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 12081004709) (lf 8855139796094808195088) (lf 12081004709) (lf 12081004709)) (node (lf 1056829) (lf 9298086847040151207976) (lf 1056829) (lf 1056829)) (node (lf 9224371956933029675162) (lf 11409825834) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 127556503011396) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 97318524510351) (lf 8855337958876459368472) (lf 97318524510351) (lf 97318524510351)) (node (lf 120410416455883) (lf 9372062981116543303732) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810593) (lf 1126030759531855982) (lf 1810593) (lf 1810593)) (lf 3522833)))) (node (node (node (node (lf 10403045515) (lf 3473693) (lf 10403045515) (lf 10403045515)) (node (lf 7583703081) (lf 6715326497336932417564) (lf 7583703081) (lf 7583703081)) (node (lf 130306155323595) (lf 8043681238323460374586) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621361843598065704) (lf 11946491954) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 117110136316053) (lf 3195211) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577454263) (lf 9371864809538799108124) (lf 16577454263) (lf 16577454263)) (node (lf 119861130453138) (lf 9298239994716249522262) (lf 119861130453138) (lf 119861130453138)) (node (lf 140203773255855) (lf 14094024786) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 85837127663781805736280084) (lf 3309943) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 8043699237328807100446) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 141302814589032) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955257345633878072) (lf 8560172040397571784730) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 32438747504683) (lf 7600959357463881646096) (lf 32438747504683) (lf 32438747504683)) (node (lf 2105505) (lf 8043618180232095678508) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 17248911468) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711701987074490430) (lf 130857453863016) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 96216999387275) (lf 3506473) (lf 96216999387275) (lf 96216999387275)) (node (lf 168229171806259) (lf 7600815248872875294748) (lf 168229171806259) (lf 168229171806259)) (node (lf 7449731147) (lf 9150566947541339553850) (lf 7449731147) (lf 7449731147)) (node (lf 8255299691) (lf 738671705165299724) (lf 8255299691) (lf 8255299691))) (node (node (lf 100066162573458) (lf 3391829) (lf 100066162573458) (lf 100066162573458)) (node (lf 12416622761) (lf 9298140883638609985564) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400518164) (lf 134151224172660) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445818464107209818288) (lf 6567734525950431543316) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1288081174635479071) (lf 3441021) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1564735) (lf 9298140884738121613342) (lf 1564735) (lf 1564735)) (node (lf 67626206978123) (lf 1071945231933227028) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732002875) (lf 130852890460196) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 26941055131685) (lf 9372026932528314974224) (lf 26941055131685) (lf 26941055131685)) (node (lf 647241) (lf 7822239238048180518958) (lf 647241) (lf 647241)) (node (lf 14967070879) (lf 1157562554597195818) (lf 14967070879) (lf 14967070879)) (node (lf 1056889) (lf 7453367404769078444074) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1225023082331373585) (lf 3326259) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 101716973740181) (lf 8043564128240474112028) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465225) (lf 9298239987019668127816) (lf 5436465225) (lf 5436465225)) (node (lf 13429788193594314408012) (lf 945846087204503564) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 7969822190145161560200) (lf 3539297) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 67623924949035) (lf 7527046288075924013086) (lf 67623924949035) (lf 67623924949035)) (node (lf 134704470204565) (lf 135250735857782) (lf 134704470204565) (lf 134704470204565)) (node (lf 138555110105300) (lf 9002776801278559600660) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 1319065) (lf 7600743184681767469072) (lf 1319065) (lf 1319065)) (node (lf 12819292319) (lf 9371765736944066543656) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 1062938033081122842) (lf 122610245066955) (lf 122610245066955)) (node (lf 1144052860663316666) (lf 137450362978346) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 130304007577765) (lf 9297915701458217795608) (lf 130304007577765) (lf 130304007577765)) (node (lf 972891882211803272) (lf 8855419035764380090414) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1056857) (lf 1157554860700041298) (lf 1056857) (lf 1056857)) (lf 3547567))) (node (node (node (lf 14161436819) (lf 3178821) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 7379535384781250838556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 8855392031758801862734) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574767) (lf 1044928579017981964) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120409073885339) (lf 3244399) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001528610971) (lf 9371765731446508404766) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384979) (lf 141302814277644) (lf 14564384979) (lf 14564384979)) (node (lf 16712130775) (lf 127553684439066) (lf 16712130775) (lf 16712130775))) (node (node (lf 1333122668064800809) (lf 6862900443329807499280) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 1056817) (lf 9298113868637915480104) (lf 1056817) (lf 1056817)) (node (lf 8389369947) (lf 17248436274) (lf 8389369947) (lf 8389369947)) (node (lf 139105067180253) (lf 135253084520516) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 131404458746027) (lf 7896134288639582126104) (lf 131404458746027) (lf 131404458746027)) (node (lf 119860593524939) (lf 9371846809433940754486) (lf 119860593524939) (lf 119860593524939)) (node (lf 2105553) (lf 90169080578060) (lf 2105553) (lf 2105553)) (lf 3293461)))) (node (node (node (node (lf 13624369291) (lf 3408159) (lf 13624369291) (lf 13624369291)) (node (lf 11879702673) (lf 7600770212876601507868) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323589) (lf 8855355991966666555450) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712016073) (lf 15570370664) (lf 16712016073) (lf 16712016073))) (node (node (lf 954862087250813074) (lf 3342667) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825655833) (lf 8855364982673246896156) (lf 3825655833) (lf 3825655833)) (node (lf 51132995625029) (lf 9372081014206750490710) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856913489) (lf 16375726196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121506572230805) (lf 3449251) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107741) (lf 9371873817837565493278) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 141303754113142) (lf 16711885015) (lf 16711885015)) (node (lf 136905775325369) (lf 8707908122574102265882) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1342130966160048171) (lf 9298059812248247402512) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1459212463857270853) (lf 8043699245025388494892) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 17248927854) (lf 8523604059) (lf 8523604059)) (node (lf 140204578824415) (lf 130857722298476) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 96217938911371) (lf 3244331) (lf 96217938911371) (lf 96217938911371)) (node (lf 100067639189650) (lf 9297915703657241051164) (lf 100067639189650) (lf 100067639189650)) (node (lf 114912858300559) (lf 9372026955618059157562) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255266859) (lf 10334978060) (lf 8255266859) (lf 8255266859))) (node (node (lf 117659959279762) (lf 3539285) (lf 117659959279762) (lf 117659959279762)) (node (lf 16711622825) (lf 9372062967922403770396) (lf 16711622825) (lf 16711622825)) (node (lf 121510330785989) (lf 17248141448) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 9002749779680795328532) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12819095695) (lf 3359103) (lf 12819095695) (lf 12819095695)) (node (lf 8523341883) (lf 9372062969021915398174) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195803) (lf 10335035418) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243499579) (lf 8781713118765142343716) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 59926403964965) (lf 6862891440528599253016) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 8043618181331607306286) (lf 1646665) (lf 1646665)) (node (lf 17114587343) (lf 1157560356110778418) (lf 17114587343) (lf 17114587343)) (node (lf 2105593) (lf 8707773023381373927466) (lf 2105593) (lf 2105593)))) (node (node (node (lf 936836693155233928) (lf 3424567) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134702859460787) (lf 6862999529118679597084) (lf 134702859460787) (lf 134702859460787)) (node (lf 7583965261) (lf 8855365009061525962828) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091597) (lf 11945787404) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 50031738724379) (lf 3260771) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 8043564129339985739806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9002984002601856041108) (lf 141297579147276) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135043461982617780) (lf 7453367392674450538516) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1315079681447624741) (lf 5829873768000938803216) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 17114325151) (lf 7896107275837910876200) (lf 17114325151) (lf 17114325151)) (node (lf 122610245001371) (lf 1157559254988521498) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727732084845) (lf 127555295051826) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1062946280693907620) (lf 9297942723055982067736) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 50033081294923) (lf 9372080992216517935150) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827037) (lf 1157554862176436328) (lf 1827037) (lf 1827037)) (lf 3260685))) (node (node (node (lf 46732801155093) (lf 3293509) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 8043618171436002656284) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 50033618231379) (lf 9372026966613175435342) (lf 50033618231379) (lf 50033618231379)) (node (lf 13503584177088541573166) (lf 1125997771565187084) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 120409073868947) (lf 3441009) (lf 120409073868947) (lf 120409073868947)) (node (lf 138001260044443) (lf 7822257243650597011486) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577650899) (lf 141303619682316) (lf 16577650899) (lf 16577650899)) (node (lf 17114783927) (lf 135250265948186) (lf 17114783927) (lf 17114783927))) (node (node (lf 101716168319113) (lf 7379454313390888255504) (lf 101716168319113) (lf 101716168319113)) (node (lf 1564849) (lf 9371909852132142661672) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 13557309514) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131196) (lf 129755928952906) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1071961176731410602) (lf 9298113859841822457880) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 119860593516682) (lf 9298086854736732602422) (lf 119860593516682) (lf 119860593516682)) (node (lf 1958121) (lf 127552476479500) (lf 1958121) (lf 1958121)) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p43457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x304c3e08c0f0c162d5c1c8866921762f84894c6c11b453f4e7e987bb0f82303c3df8c110c162d5c03b8243047e448e3e087bd0cd2000c0d490bc9fa71eec3e08c0f0f7e30443048bf70c162d5c30386450f7a304c3d883950722448c894822f0cd2199c7e983a9180e1afc2bd8af70326056c0b38be106320a9c127876f10b6444e48f893695ef1ef43dd8c130f7e304460386bf0f82303c3048bf70c162d5c0058af7222642f404f8d1c9fa71eec3e08c0f0f7e30443048bf70c0e3f4a402c7d7100944a689187bb0f82303c3df8c110c122fdc3058b570c8a1ef460987b10bda0e5c1c8838b0cd2199c85d8be10d820c64894839b0752301c288857b0ede24dc3e888b9096e01e4040912b825229d2894c7bb0f7e30443de8c1317c21b046ed87c1181e18245fb860b16ae181c2fb85f30bda13646e383db180e128c0058d39224f028c888809ea2471eec3e08c0f0f7e30443048bf70c0e17dc2f9912307a944960b3818aa2471f043de86670f76303c3df8c110c122fdc1d486d69a7734ec3848d32a24309cc36c511f81be1ce46b1511d8746446e2fe88772233249c46c51178f7a1f041ca838b222b076c3344db39b6633e40de8d6c9abf1f043de86689a3b1eec1c585ed072e04a453a8cff1a7204346af8003002e347257bd113221e444c1cb8af721da2fd600c800295ef357c67f87bb0bda0e2c1cb812714ea043469c91130bee0e5457b80b701b603245fa80631a3a264400c8025008e06945c8511399fe1eec8888a7500da357c08680651a7144462f68397071604a40338126977b06945de510f803a000a886c2fd00e6090a885c6390bf9442600b8108a20f0bf408051059fca22b2805c4092015440e0cf90fb907e1f1c46e90faa20301d487fc017000543f61268164a1f719042fe50f98f821ef433350f78f7616fc2fd50f58b1603d409350f386a203e40a350f18c4e1caa525d0f106260c3c52550f194860c7454250ef8f6e142c2cd85dca1a3434408d50ed870617940a340ef81e603bc00150eb8bba1e4c86488ca811f0cac0aa808f01e20492874c85904a5439e249856ca1cb086c0f041078a461372082c1070002041286cc46b0b66437c86c85fb07de33ce29183b28d771f0423b86ba99e333c46798398a1c70ea42c68422a1c31f0435d50df8b0a161c1d950dd90d60de286dc69d0d014366235844ca197432c1bc50d782ce064a86ac7d711ad434e3e8891ca1a31774409893511992d0e5ab8349168543362b990cc908f24d442350cd8b364332867c1550b2a049a866c50708fe177425788cd11a724d445b48a58faa234c2ee4413863a15fc32a81cb0826212c46a88a4909321244818938a19721a4864c941127d431e49a8858a18b14a439450c381d2430645688099226202285fc62b0e5533866718ce1073142f6111832902ce076a85dc167065209da85cc32904460e6285bcd231a4a0e6285ac5930f0942ce6b78d71073142c67ac82d51e8d42be40590ad91f22102855c261013542a61f490a7a00e0682852d0791159428e406892f919224ba850c31f21351e5e3d985a50f2d218e4a08862a13f0bec0d9509d8f661e5a84dc7b50b060de408d886b213324d440950978f721a9484ac3791202240c43750938f6a1ee432c5091898e1252847c8ad211b244c49548a79282229a845c8b10d9a1f2c48648ef924e23ba844d00707d5421e3e188ef0cad421646d85fc8e7b1f043de87bb190619dc63e47378bda179403b80730add1cd63de87bb0e6a1cdc39e874119491cd63de87bb210a30ec39a8c42a10b1cec3978c38911323244445083898e4206064809ca0ff1f043de83ed07ce18cc20086671b65211609580e88f9b1f34422507d8c820fb480381a2a0f7220c49488aaa0f3244c44c50778c5e405a83ac83f02c21f1c415507389424152418c7cd106141c620083a6a0df1f0c4148164a0db0594818883aa0d71214834c3a720cf3fdc454504f8f821ef482750658122000a831c10d01ce022440387f1924e1fc2830c10d01cd417e33d867717f9417624c824520b1416e36086bf20b308d48228484a0af23244585053a0a617f282ac5fd090a414e46f905191f222ba827c1d30cd141360328002a097106c333504987e6000a823c487046e411645888c910a9405e2fe9017046d410e0388492a0831034811503f8f821efc2fb85f307ae18b281ec10d011140ee26286d6a073237c2fe502580d6409281bc249206b40ac819c165109e40c64938828a05f40ac816d0170bf9407e3df87bd07220e2c36c901f04e940ae1248234a053201c813c9270fb5409626380a0a04718cc80150219fb2226280fc7bf0f7a132436b501d8496406e2fe9019846a405e46f901591f2214a809cfdd034140462009002a01f1efc3de82630db1403680083ec9feb17f421b88e1200a0fb27f9c7c10f7a3fd47f9500b87d640267fc83a2a00f210c802c8c91139400e1f590019fc622627ffcfe9112d3ff62038ffb87d60e9c7fcc8951fef249c43b4ff58f821ef4329865517b53fce5c5864f17113fc603780029fdf071c2068fed821a00ca7f5c8db1fd324a44414fe7907e06827edc5fd1fb6068a7f2c913107d3f8e3e38fe191ba17f27efc1c5081a2e7a7eec5fd1fb720fc7ecc91311b93f5e3348d969fab118c10b860d0d493f4e2fb85f307a9) (q (ReplayFast.packedGroup 6 0x10ac89b84d70f761f0460787bf182226445fb86091a661ef4609815f1bbe193c5fc8651172217dc2f68397072a0e2c0f08cf7084e04a40108a75021a33546aa513793220ec43de87bb1826301c3e08c0f13222fdc0af85f70bda44dc327839d1b89451e33c8de6a22f17cc2fb83d699ab01b40014cb38f7e1ef436b4af78bee17cc1ec499182be1eec3df8c110f82303c3de8c130bee17cc1ca83911966181c3058b571322333c1ed81930ca2193c5c88bf902ce0ea45f086df0d8233524c8c7bb0f82303c3df8c111966182c5ab800913222bdc5fc87bb0f82303c3de8c130c9e057c2f68397072a0e2c67c8027005229d45c89111024e443c0f04af78f761f0460787bf182232cc3058b57001226440af85f70bda0e5c1c5842b084e0ea488b8af71722009453a9111228b049c8a1c01f00052bde3dd87c1181e1efc608860b16ae057c3de83950716079457b81670dbd445e3de87bb18261efc6088c070d7e057c3e08c0f072a0e2c67c8cff0ca21b7c8a08b90a09f01643f487d10ffe0312659c15f0f761f0460787bd182617dc2f68cb30c9e2fe48a19117209e10aa8a1c7bb0f82303c3de8c130ca22e440af87bf18220e541c582ab054e2d5c5f0914182ce079288bc7bb0f7e304460387bd18261afc88b86d719a9445e3dd87bf1822301c28887bd18261afc3d8871712421f4c41a87c1181e32cc3278bf90ca22e440af85f70bda0e541c59117085607941e8815b1bc205e436f816716ad32ce0af87bb0f7e30443e08c0f0f7a304c3d88ccf1bbe0f4488b914111fe1f4448e91431966301c35f85110e2d32ce3dd87bf1822057c66791431bbe0f443e08c0f222e450447f87d1106632cc28c89e3001605dc5ab514385560ab45ab800b13c532ce0af8ccf1bbe0f443dd87c1181e445c8a088ff0fa224743ff8cb30f7e30443de8c130f6217cc2f687170d7a1b042718be1018a025c4f1514182be1eec3e08c0f0f6217dc2f686a708be44de2158bf8a22f085c10c8b5700122642827c15f0f761f0460787bd18260ea45fc864f199e0f446ef4dcb8432119c02c415f8f761efc60887c10f7a17cc2f6866702be372c28885150a32301c5fb89e30752136426d80970db13f4e10c86a69b97057c3e087bd0cce19143dd87bf1822304c3d885f30bda179482780791fa61af435f86c1180e2f8426c80970132106c4f18a75029e160c18f91170f9e204c49981170eda03642b68c0b0a8a151c6e551178f761efc60882ad029e1ff40614fd39fa619143dd87bf18221f0460787bd18261ec42fb8397072a445c53a8583063e407c3b7837105560ab44998b5713c61f3c47e86a708c6119c5fb89910016018a88bd04f00f23f4c32287bb0f7e30443d891170e2e246c49187cf0faa24cc401913713c644fe0a780c6a27b086423386a6a26f1ef43dd8c130f6202540498c0717c215ec895c3190edd445e15682a713c6024c5f0504f82be1eec2f68397071640fc8958fd30c8a1eec3df8c110f82303c3de8c130f6217cc1cb83910b060c7c3b7901f12660dc415582ad0f9e2d5c4f188fd01ae1a9c005846317ed40fe3dd87bf18221ef460985f30bda1af435f84dd180d407e18f85830e2e1dbc48d8c09926a24ca0afc7c10f7a3f4c32287bb0f7e30446078c130f6217b41cb838b02be2d5c1558217207e01e48278c090e2e246c48e87cf0fa224cc47f86a70ba21dbc18f912a981344dc0ad903f00f21f043de86670cd21eec3df8c110be617b428585110a2a30246038bf709160ea42718003203e090c0d49116a26f413c3dd87c1181e057c5ab82170f7e30441558fd30c8a1ec489f91410e2d413e81f807902be1f043de8669036a199c7e987bb0f7e304460985f30bda0e441c586bd0d7e1b046038be109c609e413f841b075201dc121904f0c5a0b146d88dcd0c82404a81fc7bb0f7e30440af8b57055611f43de8fd318261ec489e8c07226e450c8a28cc1199a131c81f51458f761f0460782170f7e30441558fd30c8a1ec40bc8833106a1f443e988ff10021a9c2ed846308ce031c5fb8991000e278a8a1c7b10f7a1eec60987bf18223f4c23e815f16ae0aac89e91370f82303c10b86452283175435388ff0fa220cc0bc513f8f761f0460782170f7e30441558fd312421f4c41a8178a27b1afc288857b0e2e12c4469891aa26f057c3e087bd0cce100433481b51fa61eec3df8c111826301c89b8d330992131c6f08dc30d8244ee89883a6a26f1eec60387bf182210043de8c130f8218b41df83a9226e091436091398db2368a89bd1331af544d62fe906f11b144ce1cf913191022ef6418816482bf1f043de8667080219a40da87bf02e22ef436b86d90932131412281671ad2057c41787cb10fe0e9c6bd512f905e448e464887e977b1eec3df8c1122462fdc28a87c1181e118c3de866918260e441c5912f17c242ec0b3807704fe090c03c8da30d7e301c04b89e30f7a1eec3df8c11055a053c3e0866902ce3f4c3228c0f0f62031c3ff87d111fe1a9c1068bbd222d44be3dd87bf18221ef48948c12a247188c3dd87c10f7a19a4333912f1fa61efc6088c13072237843608be1217601dc8918242a25f1efc3de85f70be61b5c1d4862307a93f4e3dd87bf18221f0460787bd0bee17cc303860917ee3f4c33386d7225b0ea41ea4fd39fa61eec3df8c110f7a) (ReplayFast.packedGroup 6 0x179446588cd119e1f643e787d1103a204c45b89330ffe12dc257876d0d8a11f43968bef0ad6328c39c85450a8214ec62081171a9a2afc0768093167e282c099836301851f6e3df87bb07160c7c1898abf188203bc867436d893243e420d839b080215ec03c87bf0f7a1ec435f8511096e22dc45c87cf0fa2233449b876f0ece0db418f831d0dae1ec46e88cff0c7a35ec1f487c3912a1f0c3ed80329af710bc21a85dc93c7031c4f1811a9adb2144667c929122106260c48cb297470b6480b47cb890641141194189974617dc2f9818907aa180466484c910ee1f043de85f30bca0e441c185030532023c6d387cb0cce365a622c0c900ca02ea3e5c7c10f7e1eec622418990ee2e8c0c490f902be132424c8273012e02440098171048a26445f28dc51bae35b40b18829105e1f0c3e588a910fe304624183d787720e920c4c8770f821ef40c4888f0cce17cc2fb83d71822333a0c4c5f30bee0f5c3e087bf0f7a18b4890818898231f043de87bb18b6193c62c4be58f821ef43dd8be5182232a2666c02103c133263df87bd04ca1b62662d12f074931c63078b8296cb182c5b240958f7e1ef404a80930dbd31be3048ccc988b31143278ca70dca3262622c7bf0f7a1eec65586e5193d30463298bb297cb1f043dd8be498171f043df862d0f76329c5c18c590c1e33325f2c64f0caa2ec20c4c395072206225d1c4d719652e46360831904a21c5c42c893512352d9e1e883ae95ef0e9c897816290ef21dc87c87c10f7631bc3de8c7307160e540f28ba30ca2365a54bc7d70fdd27ce1de8feb0bf91f1e3e38fe6934701dc001487782b61efc3dd8c710f7a31cc3e08c6f0bee17cc2f68397071621dc30386090c1631145b388d913462e440a88c0b02ce2f9418c8af702522a5c1ec82a7001627cc28c807b018e094c86387fc95ef1efc3dd8c71054e1ef463983190f8231bc3058b670c12311403c825310b21f3c3fe8af7001627cc28c80c695ef181c57b4c0b97221eec3df8c710f8231bc43b8609188a182c5b388d9134643e43de8c730bda0e5c1c58ba30ca233e46f48025152e04a45fcc27302dd2e463dd87bf18e21f0463788770c1231143058b6711b2268c87c87bd18e617b41cb838b0d821afc5f28c6502ce2e8c4498a97013204a246cc5f7072e0e54004806290ef43e43df87bb18e21ef463987c118de17b41cb838b17f22f94664887702ce30445d18a970ca204a46f480990d7e319243bccc917221eec5fc8be521f21efc63887bd18e61f0463785f30bda18b41df86011bca1afc632887709c60f44662487784c235dc6cb86bf0c8e17f446c88df0f861f2443b839f1af6369c2638c0b1b1537966d18cc997221eec5fc8be502b61efc63887c10bda0e5c1c586bd04e604a454b8c1116ce18b415587bb071617b41cb8129152e053466489a30f821eec6378467042e05e44198ddf8fa234763f4805699931f043dd8c6f042e1efc63887b10bee0e5c1ca8063000e05e44f988350a321f4c490871698231eec5fc8be5172243e43de8c730f8231bc2fb8397072a059c0c18ba300c6224c4d14bf98f7e1ef412286d90f7e1eec63887bd225231ca5c8c38b21f20e543dd87c118de1ef46398ddf0ca22e8c0f086470f7e31c45c88de10d821d7c5fc8de49817214c45782330dca120a5fcc7bd0f761d5416282fb0bfa40646de4b91a1f21eec3e08c6f0f7a31cc6ef86470f7e403c6de86d90dae091424c8b911baa13146e18bf7a2360e9a5f0c8d90bf92e463de87bb0bfa237c3e48853115e08d424282c50e721d546f24b578bfa40841f449e3902624d43fe49018fa624024c8c5f7072e0e541c580031322059c0088061003207824c8c39507160792449c651004a33e2447ccc9078a3332109c717078e2484481888e82bf1efc3de86d8811f1f043df87bd0f761ec42f985ed1826303c608899117ee118c28a8609226e023c60589e3029e0ab40af8b910426194435388ff0fa21ffc44680c716ae0f1a0afc7bb0f82303c3df8c1113222fdc304815f0f7a304c1ca838b1a3a1b045f0889317f2193c6ef81e5207f1f043df81670c592d5e1cd807909c5224e3dd87bf18221ef46098d1d0d822f8460589e3055a1f04607899117ee182428a846302be17dc2f68395071610ac0f2839b02b6059c1e38b571126085c0bc88398fae20e268ec7bb0f7e304460589e3055a023c3e08c0f13222fdc304851508c6057c3de8c130f6217dc2f68de90e2e193c4908bf90fa6223c1e3839b0855302e89b87bb0f82303c3df8c1113222fdc304851502be1ef460987b1072a0e2c605903f1a3a01e404b8be106320a9c38b891b03ca1f3c0ad90e89a3b023c81f91370be617b426e80711a3940fe605808f226e057c3dd87bf18221ef4609839507220e2c3608be1012e40fc13c80771fe2090c0d481e09817023c89b87bb0f82303c3df8c1113222fdc304815f0f7a304c2f9839707220e2c5c886511bbe37a43608be1012e09fc06b8a75830605aa047d1370f761f0460787bf182226445fb860908c61ef460987b10bda0e5c1c586bd0db245245c882130ca20c7435388fd0f9e24cc3b785830aee29d46058099024a023c07a8002a29345243df87bd0f82264436c862d02be0e541c59140a2931eec3e08c0f0f7e30444c88bf70c12057c3de8c130bee17b46ef864f17f2))) (q (ReplayFast.packedGroup 6 0xcf45ee8c3f047206ac18080d90261029e435814d0f7a1eec3e08ca9063e1ec448d87bf194e142c0768379119a0e443dd87bf0f82329c28587b1071620540018ff1014e09e435e8712902b1eec3df87c1194e142c3de8ca90b0605343d885f70bca205459e85a7068e17745ee846108b621dc63f804307e2113240ac7c10f7617941cb80ab011e0ce41a08c3f17ba00fc87940ed8f821eec1c8838b06e20854108820b17062ec45ee8167217a069c0768ff104e903b63dd87bf0f82329c3d880a5019203b438b40a98f761f040af8bed123621ac3de8ca9063e05343df8ca70f6217dc1cb8395015a02a40578b3d011e0a841a18379102a0294064809700c632344db8511042a084438b8b83176203b630380ec902b1eec3e0815f17da207c0a687bf194e17cc1cb839101ae205466e89b7000a216c3168d3319ee04340974cdd8f821eec10a821104162e0c5d88bdd217a069c00148158f821eec003800b136e08545c1415f903e1ff43dd87c1029a1efc65390211412057c2e4850b193202b40578b3d011e0d0c09b415f8f761f043df8ca70ffa408450482a70f7a32a4360891b0fce05343d885f3072e0e44389871702be01e404080d7191a029c001881510b626dc6e28cdd00b137163e087bb08c2119443b8c590752328a66ec7c10f7608545c1800b18b21194029485b800a001c3ed48158f761f043df8ca70ffa4084504815f054e1ef465486c10f62246c389881f029a04340c98c99015a02bc59e808f068604ba0c9c81f0f761f040a687bf194e1b9404780ab167a169c09840a78f761efc3e080a7194d057e3dd87bf0f82329c15387bd19521b043d8891b0e2e1ff48108a09048a23340c9815f1a71029e05480a719321b9404747d18f761f0443b83af004e001c4db419399ba181c3dd87bf0f82329c15387bd19521b04122831f0b06053408587b10bee17b42f28397072a0e44064806500c626dc0138877207631643ed8465032617740ad80a10006094c651885b098e1f4440a8937022e1dac06c853f1b8940ee2fb85f307b60ea40504cdd99ba032465e5021854e053428c807b018540660a7858300f62cfa7f5c0db187d34ee69d8d389fcf240c41a49e3829e278a7e9c7bf0f7a40ea6f4c379018a21b46f2c91f0ffd377643683789baf0b6461f4dc58e5a15bc6504da387220e2c13b806904fd35ee39c8ca09ac30ea42714d51829e031c02c8cb58ffe247c3f448bd991a02645f647d58faa22f2052c7bd0f761f0465487bf194e1afc3608c8d012e2fb2045c7c10f761ef465487bf194e1ec4052808b0152029c037807100da2cf455e8c99011e1c1428586e505420d0c6b08ddd1b7e037406d905b0e26249414488618fae218242ec94110b9022e2f683970716022c036812499471f043dd85f70bda0e5c1c5842307e6006c00f8ca1024e43b455e8b3d01ba341264ec2ad0e26031c4918c8191aa200a638c20d0d4d2fbe00d800296cb019c87f4b3f863e046a55fc06b0925282e360912a812b025435f84990f7e1ef436b8da28fb71f043dd87db0c1231c23edc7c10f762d9462c40ed872a0e4486b409581da02543ed49b9895e232a3edd0f9093217dc2f6842300ca17b41cb838b228a02721b6c7ff123e233a04ac7bf0f7603b487c836d157e02543628bef011a000c2fb85ed0846007c4dc801b1a091f4e3e987ea812b1efc3dd90f901da0db455f831f012a15ec24c80790f6217dc2f6876f12761f5440c811708461f6c0468003137303643df87bb072e0fcc00d8ca321da037459f47db80ca02821b6c5f70bda0e5c1c5808b0006108c00f8126812b1efc3dd814d029e2afc5058095012632d43628bee81db12643df87bb0bee0e5c1ca83b106da03b40a78151141626e4003806281db1efc3dd836d09320ec407685c90baa141c2898c9d1416320406c87bb0f7e1f0465387b10bee17cc1cb8395019202bc056806307b2023c59f89b90c0e0d0c3ed4c818f760db43df80ed0a0e32740328513141617542e487c1194e12641d890f9083615ec3d885f70be617b42f28397072a0e2c0938abf063e32042b685710e5a1db449987cf11fa420c03183d91372181c7e94c818f7e1eec65187bb0f7e1f0465387b10bee17cc1cb8395019202bc056806307b2023c59f89b90c0e0d0c06e87db84321a9c09987d991f612be4a0881c81db1efc3dd836d0f82329c87c841b073615ec3d885f70be617b42f287db01da12bc62087d90bba11642338c811372112c22680390076000c59f860300ce01ac888856d0a062afc6518c9d01b611fc6a847d9a1f20e6c20d836d0fb617b41cb838b0b961f640938dc48fb31efc3dd85f70bca019c3ec8ca31af62cfc2d58c8121fe11326bdc06701f6000a3ecc7bf0f7617dc2f2859d0b42320459f844d0082000a257c39b21f2106c1b680790fb603b42bd87bf0f761ec42f685e50fb22afc6bd85dd1b8a036408b881510321f443ea88b9127612bc3b6847d0e5a14ec2b58ca29b8b15ec03c87bf0f761ec42f685e51b8a328c2b6857108fa1cb4257876d1ba3444c45c4dc5893201e43df87bb0f6243342d08c9d167e02b4032809c9af71efc3dd87c1194e1ef42fb85ed0bca0e2c1c1845908ce32044dc844d0072000c033806b00d20c142b687528fb317b41cb838b01de049a076c57b00f21efc3dd87b10bda) (q (ReplayFast.packedGroup 6 0x7945d885ed0bee064c21380a50f9e24cc3de8ca9063e160c3df8ca70f62282c3b78db317da1af40108da30005064e05387c10f760e541c5887721f207945d88be5015300ac67c40a78f7a1f0405380a90ccd04c661f85711af502a63e087bb0f7a32a43df8ca7063e02943e789330b061ec405386450ede1afc64686bd14162fb405485f30bda0ea4651906509c5029e05480a7014a1f3c45b87bd0f761f0465485830f7e329c2fb85ed072a0e2c098842b084e0e6c1d48c8d0d7e144425b807d1412022c0058003199a05aa098c0a9014e02943e785f30bda21dc09881930f8a094c03884d90312136a3e2c193014a1f3c05380a9026221dc40987bd0f761f04654831f0b0605342f985ed072a0e441c58383023633c467c8079080e2f9426d8cf503c2142e038824f8042000a0c9c0a50f9e029c054813110ee1f043dd87bd19521efc65385f30bda0e541c8838b049e1af43608bed032601e426e827900ee094c67c875f17ca000c68181e103521d52129c7c10f7617dc1cb83950716009c015825283271eec3e087bd19521efc653824f0d822fb435e80a701520f4405287cf026221dc4098583029a17dc1cb839507162cfc0c9802700560244129c9b7176201845fa81e0849f029c05483d1014a1f3c09888771266204c3de87bb0f8232a418f8583029a1efc65387b10bee17b42f28397072a0e2c3b5876f0e5a2f940f08253004e10343e889b71412146403088d9049e00640b68117193a000c06c86e1012234ec69584c50ade0ff2129c72d0f7a1eec3e08ca9063e160c0a6838b0706046467f80d9201e0c146eb8cee849f1ef43dd87c1195221dc18f80a50f9e24cc2c187b10ede1dac31884990bee0e5c1ca810d004e10344db80610032000c2fe88db11be1f143e488f5115e093c1fd83fd085a111c298848d0cfa12146ec424f80da3532098c87712661ef43dd87c119520c7c2c187bf194e1ec41ca838b191a1afc288876f17ca078412783b30261093e45b88130b06053459f840f096d04c63e087bb072a0e441c5838300fa28240458007000626dc010802719ea101c67840a9814a1f3c49988b70f7a1eec3e08ca9063e160c3df8ca70f6217dc2f68c590a2a02a464686bf0ede19141d8842b10ee0e745f28dc7096e1b7c0b3825281db19142fb85ed072a0e2c00e801f03c2109c5f288768153056c05287cf126621643de87bb0f8232a418f85830f7e329c3d88395071602a412980ed17da1b041538a0b00f61dac12786451412022c001850b002e007409881e11761142e117872d0f7a1eec3e08ca90bda17941c58383060a30fc39c82d905ae32846a380210ae1094e05387c10f761efc65385f7072e0e543ed862d19ee04340088d5500c206ae00b8cd481db02a403c80a50f9e24cc3de87bb0f8232a418f85830f6217dc2f6838b0706059c5d8813103561af4807876b0ede1cb43228be510ee03b42158003098a094c0d8806d0609094e39687bd0f761f0465485ed0bca0e2c1c18303187e1ce4650806d0add06ae2f985ed07220e2c271827909ba0ebc03b815f81da000a098c7bb0f8217dc1cb839500c226dc0128cea81db1ef43e085f70bda006c33484268153029c0ad80a50f9e216440987bd0f761f04654831f0b0605343df8ca70bee0e5c1ca838b07062cfc08b80d901da2fb405489b700c204c435e815f0306064c13080910006006401a83011fd62cf20c9c7bf0f7617cc2f68391071609e426e8d3b09fe0a54382415f8f821efc00987db0c5a025c6994131814e17dc1ca83970f761f043de8ca90b06053405287cf10262cfc3df8ca7063e21640ad80ed17da02a44db806112661ec43b78645026240fc0b389910fb6024469941318f7a1eec3e08ca9063e02943e789330b061ec43b786450f7e329c42c815b01da2fb42fb85ed17ca21dc213801b0006024469240a98f821eec028802501522ec2076c6c1054e094a054c1670021029e05287cf10261ef43dd87c11952160c0a687bf194e17dc1cb839500c626dc07686bd0d822fb40988b3f004a2ec40b38c0b0f761f0405287cf0152029c64641318f821eec0548c8d0bee0e541cb8063136e17cc2f680790262057c27140ed8f821eec05287cf0152323449988130f7a32a418f85830f621dac3b7864501da029c098415f875221dc0138cbc82631eec3e08397072217cc03c80d7141201ec5f685f7072a018c4db8c0b197a059c0128bb081db1cb43dd87c10bee0e541cb8063136e1ef4654831f0b0605342f685e5167e045c01380d910ee10ac66084d7098e15bc6ed8545194102a63dd87c10bee0e541cb8063136e24cc45b88130f7a32a418f8583029a1efc65387b10bda1afc288876f0c8a02a459f84b7004e0e6c215887681531f043dd85f3072e0e4403c807d01ae2822053c7bb0f8217dc1ca839700c626dc88b83a910ee009c67540a58f761f040a687bf194e1ff40528a090a320ab406240a592361eec3df87c1194e1ec42fb8397072a02a464c850b014a26dc031885b019200140038b830c5a0aac67b8d330e2a04340c940a58f761efc3e08ca70152326440f814d014a0d8c150808f01562cf42d38136814b246c3dd87c102be2fb43df8ca70152326428580ed10d6207c3de8ca9063e05343d8838b07060de4053808d014a1c4c372808f01562cf400185a7068e) (ReplayFast.packedGroup 6 0x31c40188d5120a1a8c0768ac1117a009c5d98c7302ce0ea45f89127191e1b0c69c40ed872e17b41c59111024e03b400144ed81161eec3de87bf195606243048c5b0c162e1400489bb08ce002c5068519055a053c0d383db018e377c3ff43db800a1ef43dd83970bda0e441c58079025209fc560807b17e106a646a87ed00ad069e04587bd0f76085c10c8b85001226ea0c4cd170bfe04ce2fb85e5072a0e0c22882030f7a1eec641808b17be19e43dd87c10d32346a055c90500b323543f640058156181c0c486bd0f7a1eec3df8cab0f620e5c2f6838b02522b040a68005141a0ab428c89b6800b1ef43dd838b031217b41cb8129158205340558133000a0f4430387bf195617dc2f98395000e002c4dd8b850dae0aac26d8071000601640128027176631cc87187db0042403c0ed40598116119c10c87b10bee17b41ca838b00b21fb446a8837120a05e489e815b0c8a07942158130814b1fb446a883702ed00161c58189072202ac09987c10f7e18b40c187bd0db209d42ff87bb01160e5c2fb85ed0bca0e541c18129158202945068ff1000a26ec1ed81db0042006400e81a9034e112c0a38c4310262f7c64187cf0cf235721edc7bd0f7617dc2f68bb31abe00940988cf919c6109c0df802119d902961c58189072202ac09987c10f7e18b40c187bd0db209d465987bb18b61af4655808b0f620e5c2fb85f30bda0e5406082ad001e084c030839b09b601dc0018019003642f421180a5176504ce3de87bb0f7e32ac35e8397072206242f980d7141a0ab405586070f62146438b892311aa200c3de87bb0f7e32ac5068519055a03160a780c481570e2c0c485ed072e04a43dd87bd0bee17cc055813307b6223c62d413381561eec3de87bf1956022c2fb85f3026618241ea8c5a82671ef43dd87bf195604cc28c82ad14122b02099c0ab0bee17cc1ea81890f761ef4055897317e22b0435e87bf1956022c3d88c5b08c6182428a813300e213b45c2821705561c5c48e8921123e240c47f88350d4e05e432289911766071c67b44ed8f761ef45068bf1000a000c4dd881f0f7a1eec00e8cf7217a00945d941338f7a1eec2f985ed09b6246c64740ab8f761ef4560814d03121af43df8cab01161ec41cd8fd30e22316c23186090a2a34cc6ea8a4d04260f1c1b1837105420aac156888b112222346098b85141a250446a891f000a207449187e9137602bc055870f00b2327c5a0810d09da04ca526c08b0f7a1eec3df8c6f195526262a18ca48e231eec3de8ac10bee17cc1ec87bd0f761efc655871105560ab45c2800b14191c467e981890d7a1ef43dd87bf1956022c3d88711141a1464526860b170a00244dd821908ce29743898ab918e60ea4647807d131234ba55cc14d004e413a52ec08b08ce08643de87bb0f7e32ac28c814d123a248c48f88d50fd2200c02c80c7004e01f463983a9191d29363de87bb0f7e32ac3888a0d0a3228260a686bd0f6226de38b892311aa200c06247119fa6053435e87bd0f761efc655808b0f62001c00589bb170a0864233860b1baa2624388891d0dae247c1d487e918e6009c02c49898f7a1eec2f985e50dc213bc2818c9e8427118c3048515042525ce3df87bd1267091436c491b9a66370c2518dd491bf135c1d84189999206243de87bf0bee17b465984d70846237c3edc7bd0f760e5c2f685e507160e0c010801b07e6007c1808147024e310c3ab87db1581237e36c90650dad23662c18b3f10d61dba098c7c10f7a04c443b48bd81161ef43dd8651004a2b0245bc583063e1dbc08b886b9276206646a881890b7216455c8a8701c228b242cc7cf1616037461d482781161ef43dd8ac115722a1c39c864f1bd9207e67b8d55021a34ca40ac3a9085519be337881505b20b6c6d648159b6e0b546e048138f7a1eec2f685e50eaa15c23ebc7d7104d1f6e3dd87cf0cdf351c6b182d71a9103be3e087bd10ee19bc5f280ee8fa3425435347cf81be036c59c42538f76094c52e47c99b5635146b887350f8b0b6c0d042538f7a1eec5ef8bd9223e2f120afc0df1ac503be3dd8395071633e40f08095812a25cc0158988812b009c0148a4c81170e2c2f683970f761f040458abd025203bc0c4812722221ef465485f7000603b400f8ca3084e135c04a8c8c81df0e2c2f683970f761f040458abd02be049c88887bd1952000c07790f5187e328439c87571be5064e09380172222000a0afc38b0bda0e5c3dd87c101162af409487bd19521efc65386bf0d8222f2098c66f17ca33e2053cd4d081a337a052c38b072a076c3e087bd10ee19bc5f28db281171ef43dd87c119520c7c2c1814d0f7e329c3d8839507220e2c05287cf102624cc053808b0c8a282c3b7876d17da1af46d1827f00f2045c06c815f1762076c001872d0f7a1eec3e08ca90bda179401081a90261057e3de87bb0f8232a42c1814d014a1f3c4098391014e1ec43df8ca71266022c3228a0b17da0e2c18f876f0d7a09fc03c8b3f1b46064c2fb8397072a06d401289b702be0182045c193014e1f043dd85f70bda0e541c8838b070607942138bb104a61f1467081bf19da0084001814d0f7a1eec3e08ca9063e160c05287cf1026046c03c80a707220e2c045806f141209d480c8bec8f8b094c3dd87c107160e5405381e51762071c6b442538f761f041c58395014e)))) (q (q (ReplayFast.packedGroup 6 0xfe3dd808b17ca451c5c64037957217b41c58397002e049c3e087bd0cd217dc1ee8427123620dc2f28383060e15c45d788771372282444782530cf600dc01f89a0911f1f043de86690bee0f742f6842710ee23fc44749b990ee1f046348c1d18ba19d44dc4baf87ba17b42f2857107160e5c09387c10f7625cc05382db0a8e308c61a8a7f18762e5c33a802b19f52ae600b87c10f7a19a448d88370c821eec34c81e7006e00fc4d087550ea633ac6cb82c50a62103484481a293430f742f6838b072e049c27685f7084e1ef42f28383060e15c455c8ad7173a2684398873f184126863e087bd18d22a54636889313412e765c9873f173d2b5e1ee85ed0bca15c42fb84271a06358c6f68fdf038a2e4c0708ad695730f742f685e50ae20e2c1cb81270f821ef44b98ab9014e0b6c2a38b3f986a29fc61c88931329029e0538d58957319048814991972e1ccc5d749739a0610346f647c992e606d448d88370c821f043de87bb072a0e2c0f08667080226443e487550ea60b14298891da11206823e4c91b036a20dc320891d07ba17b400b85e50ae20e2c48d8383060e0e5c09387c10f7a0e540f08667080225cc0da883714ba227446488430f9129761ee85ed0bca15c432083eb07d22824129c253149b19ec33c808a84a71f0412986751782296439f815e941335742a38df08f930e2c48d8383060e1f224dccd5d05b637c24c8c91b106e190468d8991136f10dc1f44991923620dc4c4c641200125ce0da891b106e19043e087bb0d3224760f3910292370064686488f9a061f043de85f70bda19a42138ded081a223a47fc73118c122f62a3863d2005223e43b87c10f7a317c446c675173a1944630488b8bee17942268834906f0e541c8838b070642ca41ac7c10f760e541c181fd0d31031e0a6807d0552031a40fc7b9042e1834353481d844a0182409c5b50f5d200e2dd85028fff034c04f47ef8522090c1a880b68fdb11c42c385fa8d4b1ee435247eb88f201823edc20d0d451f3e36a858f0f011ec63de82bb0da21c9a094c15502511c460d290e48e1f08940f04515873209540ed448d80ee125a245c31f0ed90f6e2e1835f0c021eba1b6c5df0bc6109a0d4c51d0b7211ac2fd41a78bba26e409b4193829a0c4406f81168313053418d8025023504c603584c9092903b61568519018717741b680c28103016c0bd8010800b0e2c1c885ed0be60e5c3dd87bd000a03b40c481310032064c27181a7191e04a40408ac083271eec3de81a9141a03240c941a981da04c400c81a9209a069e07681310032069c00141a9831200143de87bb072e17cc2f6838b07b5064e0c480050f7a1eec3df8cab072e17dc2f985ed072a0e2c03189bb02a206a450682ad0a32064c48f87ff01860f6e03c84e3091506a62f980ed072e04c400c8391209a035a0c9c7bb0f7a17dc1ca839700c626ec04584670432054468e41318bda17dc0c48131084603b400d87bd0f760e2c1c1800322222b04036819300d20c0462187550cdd064e0c480050f7a1eec2f985ed07220e2c2718c8f034e02060408bf11fe209e2098c0ed0f7a1eec1cb85ed072a0e2c63990f903c22ecc098802b03262b020c4c0ed0f7a1eec04587c10f7e1ec41cb85f70bda0e541c581890c0e0f6c00b80190036049c560814d091a018c4dd821908ce13b4322913d03522412276c5f70bda0e541c581e1084e03ba246c3d10c5a0ebc0c19115084d0f6e001806507b6069e00287bd0f761efc6558391071634e40d38c8f0d862fc4037827887b706243de87bb072e17cc2f68391071601e41ed83d101ae28340d3848b991e01f40948ac0834f00142f985ed034d0f6e00285f30bda0ec40d3c07109b9062600287bd0f761efc655808b072e17dc2f985ed07220e2c0c483db191e144424586090c16316c5c283d90012002c0d38003137628340a8846700ae0ab43f589031002031c03c807f00fa2fc4560827900e60492245c18909164134699448b8f761ef41ed8c8f0f7e32ac0028de10d862fc40c48391071601e42528279134637521edc3db09160624001448b89160194699448b800a37843de87bb0be617b41c8838b00f2137403b851487b7062400287bd0f761efc655808b0bee17cc2f686090c16316c5c283d9075200240d3800b18e6000c4dd8a0d08be0544156851900ae1fbc3f588751206235c40080c700f21374245848d193e32942ba90ee831303b43de87bb0f7e32ac04583970bee17cc2f6838b002e00640938ac1029a0624304860b18b62e141ec8009034e002c4dd8a0d08ce0ab428c80570fd6240c40080c700fa01ec1ed8c8f17e20ea40b380ee83131ef43dd85ed01da0e2c1cb8017024e2b0400c8001072a13b467b8db1103e1c3c26380a104c235ac0ed81888e1f03b400d8dcd002e35543de87bb0bda17946ea856d131113b66de80ed0f7a1eec1c58383002e0064276451584f236f41258bf089db0c046aa8db105aa310a0c4c1bd176504ce155817881db32fc3de87bb0f7e32ac04581890c12182c62d8b85034e002c0048a0d1376053c156851908ce413c3dd87bd01161efc65581890c12316c3058b85001226ec0058a0d0bee17cc30383d5034e0e5c2f6838b09da04cc33880ed00f204a4560802500f62ecc0b38bf081db022c23387bd0f761efc6558a0d0a320ab40a780050f62) (q (ReplayFast.packedGroup 6 0x15a4225819b1a1900e60028d0d0f761ef43aa87530a6202a46cf863b058a1f046d3819d1b06158c6c584ef090e22bc47c8841034206d43348038833b18ec7fa40a98f761ef43a985310eaa0b143e08da70152158c2238d8b0d3213bc0f38487115e23e442081a3033a18d40da8fd681531eec3de87550ea614c41628d830c8217f432087c10f76238446e88c91226227441f83ed034610b40f38698800b001441b408f8e92423c243408b80da04e405f4005812a023c002838b07060c1c01dc2950dc900160548dab072a0e0c0ff838b060e00dc3de87bb0bda1794337800517862f143988bbf0f9215ba002c66f1b5618fc0028281202e35da002c08f015219bc1cb8dab07160e0c183803b0f821efc3de87bb0bda17943828d9f000a19dc61e8731186a15bc247844e800b181c3df87bb0bee17cc0458c41000a1a743048d971836106c1ea46e580de090a1cbc08f0c02364a047c0a90076023c6d586e507160e0c18380370f760e5c2f68da71b3e35143c482db000a0fbc61d85451b1601dc24b84950486090405a9065024a216a372c03707fe1cdc001408f870602a41c58307006e1efc3dd85f30bca0e4414c866f1b56369c6cf87891882023c3728c330a061f260388002800b022c00287c10f7a199c43b864f1b2d02a641b8603007600dc686844707fe14c405485651b56369c6c5863f0e7b13bc341d053090d02a622387c10f761a640f38dab1a8a18fc05444ed8c7e3f6a01dc03b106d08063c48682812b01b4227403b8076025468685f70bca112c1c18037072a07fc0cdc139009d057e49488f4812b360c04a81e71116180c3208dab09da057c87d81a282bf1ef43dd85f30bca0b1416b819b0402057c6df8db90a0613bc6488733192513b62f685e50ad6080603a844e81df238c2fe40959b061f043dd8699085a0e2c1c18641012a03bc100830300e6113e01b80028403113c1008d96889f1f043de86670cd21004129c1b5014d080632087c10f7a17f447088dd1192244c44e883f07d2068432a8653187903be32080ef03371cfc39c800482bf00dc0398139021103be4c483ec812b1f043de900107d210043338972807700ec41b85ed0bca15c41c58383060e02546e98d4d0e6a02a616d8fda812b36ac32080a91fb500ee2f685e50ae20e2c1c1830703ce00ec6db8daf1a8e1cd42a380951b6a293483f8899122623746da910b1b5d02563e087bb0d3210b4800907e8077079c1c58383060e1f043de803b1b06190404a86670802433c8008a5c812b00ec2f685e50ae20e2c1c183070bee02546d580a902be293422580ee82bf1f043de8de714122e5c61a8651187103be3de87bb1846309c3988c2481530b6c6a2409587160e540f040418c822d5a01dc1e70f821eec34c842d111617b42f2857107160e0c18387bd0076199c3348401036a025405380411ba5029e32090a8812b1f043de888b03ce1eec34c803b0cce1004216819b0bfa2384464889d07d2374c16d8d4c807717b41c58397024e17942b88383060e1f043de85f7072a0784213803b012a065c05380a90e6203bc61e8c210ca6373a054c7c114fe30d460e8653015103be3de887f0e623082053cd03038a37b204ac5f70bda109c2f285710f7a02545cb8b99172621fc3988dd2812b17dc2f6842707160e5c09385e50ae20254053844f05b6374a04acb9d173e057c522403b8bee17b4213838b072e049c2f2857107060c1c3dd84ed10ee209c01d8859014d010e31a901280831cd4809403999d607146cb4037806e00e410080370072246c41b87c10f7a1eec1cb85f70bda0e541c583831a22007c1f883f500c2336c0938d050cce1d4c0f08d191a420c1c07781c505b626443988b98807310b448d83dd012a005c01c80410086246c41b86410f821ef43dd82530cd21cf43aa875319d6365c1628531081a071448e473d87ba17b41c58397024e13b42fb84270f821ef42f28383060e15c439e87c9106a21fc4c98a79183e224c610487f87ba029c2a38972906b1f043de8b3e8f931cf42fb83dd0bda109c3de8197089e2f343998ad68e7b0f742f685e50ae21ef439e80a712e6151c4c8473d87ba17b42f285710bee109c5ce8ad6889f0f7405382db12e5094e48d88370c821f043de839507160784333840116ad02562fb85e51116113a01bc037012a080600d8d82812b00dc48d88370f821ef43dd83970bee17b41ca838b070620d41008d1b1a22007c0308cdb024e094c3348d19038a025439e875307e603bc4468ba08e7b34143dd838b0706348418382db170e2e6c33d8b94812b1f043dd80951fe619ec33b8ba684a7007c682839721da17b41c58127123620dc31d87c10f7a1eec1ca8383036a0784333841b08020fcc68787531a420c1c16d885b03421e244218d1f1192180443f8d17007f0f141d14037923620dc3e087bd0f7617dc2f683dd0c821f243348d0d002e109c55c80370eaa1d4c1628531007e21dc1f5889d1192210c0d081a304a619ec33b8c5e84a733ec0e28de6807f17b41c58397024e1f043de8669123620dc129803f03ce10dc83e403f8f821ef43348253123620dc01f888f0e7a41f47f9867519f200ac52c473d8f8219ec33b873d153e1954054488f8f821ef43348be51b2d00fe32087c10342210c464889d07da00fc33a867b1711094e67d840d1bcd) (ReplayFast.packedGroup 6 0x3ccc4d08f5f170e2e3477b84ef14152e3617e8b8980e609025c3c26304c23e6476584a5167f17f456bc4ef1573415c24149a189de268477b8a0ba0a623e24d0cf951416414c2778483090e14e44d04a5d9ffe0fa24d0cd911b1a1cb48428fe12072405c6678fe5202a0a1414181a1046a06e40e189a1113a1ba44a587949417414c5054a4d877a0fa4522c3bf08020eba505c4ef090e14c4162888f1d3128268348482937310341f449a1848a126438386c30db63e624a0c54305aa0fb411b891590ae227a46dc8db122a3d8484285fd199e415c27788f91df20bf4886828111ed245646d872d037e245414085fd1fc22f8482b8fe511ae40c40cf81a1212613bc47c8941137244d41a0829b134126e66b9910d1a7d268618682df10c622bc0b9816092833d7c8868ef6922b06fc84285fd1fc2333c82b8fe5122a068249ac245226924a62a183ec924f09140b2491f82ca242e122824091f3150c24348db91f23f847f288db1216244c0cf490b97c240c47f08fe512160684489c1bd1cd1242e118819702c9242635189039202232a47cc8db037e3f845f08fe52062068411881648a2b0ca428a48f1829a43420cec01f033903b60a780ec91b3053446c48ed8f6a2e42473c7b5203d1eee0a6909a84271edc10943db8f760f6a45bc14d116d23960a690a08723007c1c840c78a26031a3edc7b90fb51fbe03787ee89171ed424548d58f6e282a464c7b918e11efe3df90f091230adc85c48758f7e42fa38bc7b70e2d1c563db87148233053408c4117829a045a08dc14d02351e4e3d987928f2b1ecc3ca47918f661e42029c15100a51c4e3db87128ed31ed43b4405582a20152353c7b90d4d1dae3da876a8edf1ed43b747678f6a1d9a3b6c7b50ed91a8e3dc86a2903721d440d486791aa2242412c8d51049215e4338856901f219c40747f990ce1fe23f1c8670fc521be464886e901b232440647f791921fda3f0c8c90fc1228e48188a29183247c46048b9923e22e242fc91f10bd228649a88a090cb24d443246439282190a461c9411185238647c890a901723e440547f591f21fd246bc91311e11f7648987dc91a324a447348cf924e2422466c92711c9190e47686428bfb23842fe45dd91ae1772465c8d10bb9231e46785dc918b23342ee4871919617722d7c8c50b5d21be46385ae86f321c41bc481f90de0de209ac14b026904be0a5812e80af054402b4137829604da409c463103d1f3e3dd88128f7b1ef43e749938f7e431240ec15910391fae0ac87ea8e230c8c388499182a2372a0c9c579032526263dc913c92e7055487a493f82a643ca497c47121c524b63de90b48f830adc85d406382b2018a02fc15900bd04960aa812480c30564030412382aa048a090c1550241049e0aa81268d731f0435c46b78f821ada35ac7c10d6924ae32083ea923b1ee47ea40d782ae035a3c2c7bd0f091cae3df872a8f5f1eec3d747298f7e1ca2393c7bf0e4d1c963df8724828f054c0a347ad8f761eb23d5c7bb0f551ea63dd87a88f4f1eec3d347838f7a1e0a3c0c7bd0f011dfe3de877e8efb1ef43be491b865e433a488c02107fd21b60bb837910da20ce48f883291bb1d743ac487386f2177486a88729163135c1d9483f9e623cac79a85fd11c223744648913116220fc48d89110345246e6b28d6711b60a14141891b0372070c434c37910d221364a0884d03d9246e2fe88dd122620fc47088c911620684488c2c505aa3b9474684ef034a223a46dc5fd11c2232445888db1252244480b8915858a23fe27788f78dde121c3c388f58a621d6a471c7870a6214e43ad8795058a24fc0d08941038622be4348378913b0de443a887290a742b4429489982720122449c6ef0f0e1d6a447c06d027244220cdc01703352236277888b8a82220e1f6887fa14a121a43bc5fd1fb223da42cc4072045080631b8200906f23ec4a0884c906b00dc0b048298a620fb20cec19d07fd17b62a1900c8bcb1d24497889c889f006402743958e121bb21c8c56507fd0e0e47c8914816723e449640b185f2090a054c1bf0341025631c8ff4806f17f488c8828800b001401b87bd0f7602543aa875305f60bfc68683830006180c6cf8d770a621efc3dd85ed0bca01c42b68d8b01621c1427280b3090e02a44578d9711f20e2e317903881630b1414080b1015241dc6cb4383889e1eec3de875505f60bfc6bb8da70ea614c416287bf072a0e441c58383106a158c6c584ef090e22c4464806510aa42dc11a8245049644e241ac5ed0bca01c42b641a58a62121a054c0370f821ef4333866907de0694027409581520252413c91311ed1cde31b87890be51cd631e854707d917ce3a483979fc624aa04ac095006e33541cb86010c061f043df87bb0bda17941c58383060a15bc2f982810e0a13946d58d931b3e35dc6c58d450a8a0b642438c35186e30ec45586090cea24a444183bc8cdf151434145f78c5e03ba2f9c38b07060c142f285ed0ade36ac39a8d771746351204acd0d0be617941c88383053202541cb8503011617cc2f285030f7617b42b78d9f1b4e36ac6c58d450f1213bc2a28c92872f00dc3e4419d81fa013a04ac3831a1a001401b838b03f206cc04a8304800b20dc00280a980de113a01cc1bd034100161ca83830072180c0ff87bb0f7a00143aa8753006e17dc2f2838b0602))) (q (ReplayFast.packedGroup 6 0xb5480e4405880a1b12649c3eb123f14c424a8499074d1b167f08fe520f2235c5ca8e50898701ac2618494880b1cb40df8405080e3f842fe8be120f2235c891903107d6197432d83a3074e05940b0857306321b1465948db89ca125a202c03708c6236c68f8607037e065466e8d791fc242147f2907911ae333c0d0819f19260b1419d84051a1e247c24b875b0eb213943c3875d0dd21bbc32c82a1050208341219097058e3d6248fc195037e3f847f281a11a1e0b142b38ef1123e42c2687c0751a2d33760df85ff1a1e3f847f290790342346c66e4d1f8bfe3e3268ec0710929346668c875499bb12542988cdd1255343e26384c51a1d346e03a80771df60b547b148ff8a9a15642fd48db9fc23f9446b907911b62e547308fe111ae3f9483c8c9308020ebc1df8fe111ae3f9483c8c9308022e545f088cf210a234468183b3093223fc7334cfb80e2125a46dc4631eda118c67d81bf1fc23f940cf81e703420b145f088cf210a234446b90791f12361c6c58e1d192610041d783b3077e0f2c1e7849911b63e3c26885fb0f3e1d6c3aa85b31a331d7434c869b0cb1345e03b90b11de134461bd87ae9a1f3e9c87e8ece9a1b23bc5f04d0585aa3d7a681c4c5076533fe77a82d51eb933ee2318f8c99f310dc6604cf7880e103472a4cf588e61ada677c46d0d6d32ae7f09079136d32863ae865898371a7430a4baf894a120a41bc247202a08d229cc543183512761e883b088c720dc2318f2d080e17f47f090051fca2eba231c8371942118c0df8fe11fca068416285fd20ae401421b84ef11f232aa231c1bf0c8a367424e8d991ee6181c2038cef0a72067c2318be08a73101c421883b2246401481888ef074e0e8c29c83e899df101c0df81a1014e210c41d9123200a40c447783a7074614e61f581610cb6126c24f8457123a14e44814ced874600c45d1c7e31101118e19d90311fee23bc0b281610746196c18682a30412118c84b467f8d3a42142fe8fe102be40147f288d70cfe0fac0d186570f0e14c41628ba2906f328441b8f37086e17f480283e9081a39425d7c3e907d610b429885431d1a2ebc772478f83d61e3c33f4837837e1b8427785fd1fc240147f288d7192606840cf833b0c0a33b4303883699db42147f48401157212641d58ceb877e338241bccdd07d2196c217820d0d4a07b641b81ec99c70efc1de4ce1886e0ef266fc3e90cf2196a66ec40d1cd5324e0df8c9299b720941bc4ccd885a066a664c42d0256013a47ac92b058a23d2655ccc107da3bc42988caa9983101c5ab4cbf8a3e1c9a65ec2c5111d32ce48e876b181223f2655c88f1d2532862ff8ca0994f14c46384ca58192004a651c249046532863388c9d8c8a127264cc3bf09320ec2649cc710a620faa648c1bf02c931fe37686e90f660d145d8879498e704fc027492d865a24b2638c1a10cba0b1446e4c6fa0ae40142a1892b090a31b62008499076531860da8c6118d305c40b54c618802194c1d783bf0c29317e20083b3075e12641df88da98bb1c243654ab9957217f262dd07b0905316600b8139008d310e172824098833f8481c8fe5202a21a261fc4070a86400a61dc2eb187530f63ad87590f421dd41cc4c3b85ee0e62619c26d02dd309e16281a0984b233c4274c21848a08d260fc40709460e9a60dc3ed1817429447c4bed8a8623e4852892a97cb06845efc16512170b144854bd9841a37725e6d057105d2f163f0884297870cc43c24bc1848e26825d3c4a504961f2a5ccc7730eb129362518a08934340cc119453390f6235c32e449d93421274277853314163be2434c2d5173d20fe3849085199e1bb2299c533200224ac29883e9085a3f847f28baf1d3514ce20090850bfa3fa482b8483090e12641ef83bd077e0f141d58f70893b268441f8869093a17f482b84ef11f23bbc299848291c70c8c0f045338bfa415c47c8fe111ae421466784990a663bf438484a50dda3ad414086a180d2098411f453384c61b743ae8b871c7d127643485fd20ae40148428ccf1fd21cb427788f90906121c69f8d430a7214cc3508efd0e12127425086ed0dd23bc41428795174e2932350c5fd20ae21a427788f9210a333c24184870a7214cc24c8d431a7e40e480a8fe111ae3f948028b9907d210bc35088e30e0e1c2c38686d70db617743ae82450cba08cc0e182851139238e39686ed0dd20a1414188e28d431a840dc865a976322944a44ba7929210bc45248f78eba1a6c32b486989de3f847f285fd200a4214667886911ee24ac1f48531085a2ebc7488ba7221a1c2414086ec975f066c44781e7058a068a5d3ce911d3e2e861318b8c91ef17f482b8ba090d313bc81c90151fc23f942fe9057200a2e841f4842d11ee08dc11a81a103460a1414183150372079c0cd8d0b1a0e21a247bc5fd200a0fa482b84870a623f8446b9085199e0b1416382cd111e23da5d1c75d0ead23de24385330a7214c42178d0b1a0e1d643ad88f70eba1e1c14186570dd21a8438588729743120c24c8b98973f08d40d08b9d848a2e6e0da816e973310042068407076639825cac1c5081a2e1c0d0892b0eba0b14298875897271c2425286ca9723101c1d34b87838a103432e48ff9cda236e38486c70c9e184241fc5fd20ae421466788db08fa20fc47f8ee509de23e247fc2fd221a0a0447f49a191b6) (q (ReplayFast.packedGroup 6 0x39942fe8c6f1c7d0b1e7f085fd1112235c83c8fe5033e337c200840d075e0efc73284ef19c1070e7f088d720f23f9400b81c3038a38aa0e1c19f19be103471541b991ea3f8484288d1104e235c83c880904260b1c6ae840b036a06e40e281c302d605c4036867d1d021a7463086130cfe1e3c32b83e907d61edc386870b032e15dc21c843110e6052c0a680e31a9d19f67f090790cfa26da205cd5d00020b1c47a8be1119e421446885fd0fee3f8446b90791fca084c39690930342067c0f581e919be1004206840b07660ebc24c83bf00da19f4740869d1836317c308865902e21c34189876b02da24f41229065113a05340448d2c8cfb10041d783bf0766126484288d10bfa415c7f0882718de120c24283df0cfa01bc7884d5d858e23d484288d10bfa084c0018d5d036a07140b7816b02e235ac6c58c6f1d0239ec34e861304c61c247414d8b9c8636c4131869d0c261c247254d6b81b2005c6d88e2d0d3a184c5d087091c6535761098003058e23d47f08be1119e421446888d720f23f942fe819f19be10346b58d8b18de3a0473d8c5f1aba098c7414d8b9c8636c46ae8c5f04c6392a163c8f51fc240e480a882720f2084c16381b502de0914688c235032e3442163c21311ea1cb46c58fe111ae41e47f2819f19be10041d783bf0766126420581e903420b341639093207240544348be1119e42144688b3f1e3a353c34e8c5f0c221964386876b1b67302486e4d8b9b1633526cec499167d19f634e86110dc619f26c5c8f51b3a084c7f08fe52072405443481c51b1636c671880171c91367647a82131fc23f9481c901510d217f482b88d720f2067c66f8401081a0ecc24c8d6b1ad2391a6b5c8f51fc2235c83c8fe5033e337c2fe9057081a005c6b58e2e9b1740e480a908511a206d4630816f0cfe09140cb82348d031a040cf4c93880e324a5cac4990a62125247ac8f51fc23f9483c88d7172a39aa6b1c62b0db5329e0e2901297db3f847f2907911ae2e5247bc351060123d62ff88f717da329c7f08fe503460b147f090791fca235c5ca9085199e17f489188f51cc2101c1f585310eb61d643c3875d0cae01c424b849509ca12643748609073d34162b38075092d31c6349875a91ef2fb447b8ca698d306d46344b9b9736068247bcfe120f23f9446b8b950bfa448c0f388f5042619140ca8d631cc2101c66083eb085a14c447b8c710f4206d40b5816f056e362c6828077092a12641e2839e9ac73f8483c8fe511ae2e540f381951ac639842038cc107d610b42988c7111ee06d43d0816f04de362c1808dab1a39362e8808e2a9ac701dc6c54d1984460782682cd050eb20c841804d05865a341469048f78d3223dc3a94d05898609e2653cfe11fca41e446b8b951ccd23d668c82131a0a3f848428ca71fca41e44688693033e068c63088f49a0b346410986450dc234147f08ca71fca1a4c0cf81a3036a0b1464e816e9a0b36c46ce8263048a34146b181a29a0b3d7c4209015046a3a648808d049b6313141d8816d0db60afc4c94d63858a34142b3875a9a33079c653c64504263f8483c8fe51ac6235c5ca8be1119e421446886e1194e06d40b5816f02e2368c12286991b3a399c73687091b4e19443094ca78c8a084c7f090791fca358c46b8b950dc206841628d191cce329c73684c51b3a1b743a58d1c994f2f84467908511a23f8446b8fe518be329c8114d9d898a09a41d88d1d13261d2c36b4d738652086c1cc4c9d8eb61d542c48d2097db35cc5f68d9d042632747f08fe5033e06d40b581831c4536be38486169b5b14c44954dab8daa1d626d3c7090d91368e35d822b075e367e23990e09b3b17fc64e4d998a0602e26cbc4a11da1364e20684071cc1364612d8c4297db2fb46b9cd1f1ae5360e11386b697db079c6b98d8317d936360c1816c97db13bc74e8d8d1ee6101c6608bed085a066c77d4d8d89de06ac77d8bed08022d9c7114d8b84c635726c1c5ff1ae535ee6608e609af3032404f4d77856205b26b9cc9d1fc23f9483c88d7172a39926b8c1b504c205ba6b5c401076612646b4c4ef0905358e216869107d20fb4200853107661d6c3a982c5064e163c0d08785036a1b540b74d5fa1961e526aec16f048206d46134d59856e06426aac263047d3536056804c8d771aec115822702d535260c08d4784d205b26a2c4990a62121269dcc6f1a67210c42a88689a4b07140184cf7853202da202c40107650a8638386d6842710147f09079136e0a841098cf69a2310dc340c3e90ca61a02150c4051fc241e44db82a100e210342008405042637dc5b38e59086e0a842028fe120f20fb42988495098a12fc41386710c8a1b8434e867d0f0e3494688446380ee090a150c213080a118c21b8fe120f20fa42068e56842734cc03884051a663f8483c81bf11ae3f940cf8cdf080e06841629085199e17f444488270ce21914370843707da14c424a84970eb61d6427287870b761ebc2c78ce10cfa1ba4377837b05421e1435e82129a23125424b87590eb612fc26287850b76344269cce0905aa385a682cd051ded33fe037806d19fd34ce2028fe120f206fc46b8fe5033e337c20684631cc934be3ac875506b21f3a695c75b1a4b1d4c19387849a430cb43c24d1b856a1c9a68bc07704811f1e3e3882a9a1f068466ec853046932ce3ae86c68d8b) (ReplayFast.packedGroup 6 0x54c02451a7848e40ce8198234a34b091c11a51a38c46062a8d0c7190db1467e3af8d0ca14f24ac32090a69023045c09a84af102146766f28ddc86c30d841b189e2a3370c7c3b54cbb82b2055c0b88015197546661728754807b11bc01e519784c205b2214c17f0612074421481b0a32b15142435193802e04e4447806d232304042c5812883c7003400984791039077e0ef838703c533b62048ceca31f0abc0b6518d8026003428e8479061526de31c89b6a317086423386a4a3130ab428c80c5196b32d402b51878a3a140a8c2c347026d460e158821d032146061568712a2ff01dc8c0824306a2051c27e917ea30301dc1ab80b5028e45fe2db8496a2fb1514242517b83b2075c1845179894245de2419175a0ce0e928b9c3590b761c043d747bd865a1ef28b8c44707f545be3fc8880a2db0d7c2e181469d5f1e0c36e4ead9d5e10dc756516b88da42b40d781cd03a643828b4c1d30cd5459e30186010d69455e2c99156807b087c01e8060a2cb074c21551638b6a1d443d5516186ba0d4c6fb515f8a5214941d8515d86aa0d346fb515b86ba34b28acc021223205bc0b581b1064244aa8abd07b0f06455619381b0a2a73a442238f62a2a300848a590f8a29f16c4185851d0a360ec28a6c1a90b720ec428d830aa2970ecc1fe83af0a4616cc2c2846b061545260368eeea1d716c487551478d3a196a8a2c409074544f60e9866c8cff16f433f51399b821daa89bc541090944a60d881af02d605bc88c8321225144c60608082a25f0bfc3ac512b9c5e06bc894c34f043a0c22893c5950251448681e8eeea23f1644094511982de0adc0b5511782fe05aa88ac4852033406462e511382fe05b2888c80f113d442e23b86b8a2131634185510382d60ca40b650fb83a20e1c1bd81ad0362006410150f980420fea214c32102dd109621485eb084943d6195816e9a5b16fc69650f3878a0e92878c4ef0a7143be2b18496a1db06cc19181aea1d714743f650e9884619aa871c1d505d206c286cc5870845435e15890d0a1ab06cc0d790d184460c8c18450cd895a0e92865c485218b1fe445950bf9a82043469150ab82aa055c03490aaa177419c24250b982b2055c00650b5865a197c3de83b2a16319a4335832d0b261e02856c46d0d1e088435c50a98cda19a4850c4730d71426e28d90998b720c2a6dec63f1b79425e2b183fc9d03098c11e405f80c6017c10f8e80a12b006c1fe50938df2346a848c6fb1a35423e28f8728a11301c427f849290eb0afc43a429b86720a6c86e41198b06302484c88470eda046416d81c8854f0a9c3608712a10706cc0d78323044a079283fc635033d41f620d83faa0f70cc43328782a0ef14b416080d6a0eb14b42908704969b186c870493f8b7a24fa517c1c51a4a2f140cf49d393a62d3403e8a2e9ae7158c1fe8001092930f62c3858d092900160028d729877001461e48ff800a23fa448c00518751fb600287ec835300140d44515800a14522fdc00521b10e660028890861700142fd4309800a0e6213ec30906f60c2a13dc27d070a09ea832c4ef07791ad635c86b50442416e0e781aea09f10b41fd50459bb61b2281fcfd3166d40ee0e39134a05b037454244ed85ae13b2810d1231219407e36684852033415c4864bcd979a121280bc2d7203531a630a8c690cb5403e0da81ae9fff129482a4ff58b5a0d2c8754ff386961e527f5c5ad069621ca60dd08511a2306a5d3c28109ca2e9a7f1ca95162e036c60e4ad984f205ba0dcc63303712b560e280a69423284456c80df15a93f7e17f81b09fb71f4c40b4fd982e2185a7ebd08d1fca068432a874683470b6c0d14fd5862621ca44cc01711313f4e61c80db156d3c7603590909e2323bc44a4e83a062058a740c019035d39ee2a184849cb312841d24e578c1a058272ac8d70cb5391e00d804e9c671e240474e31803e15941fe4b0b8e622c2a717c021036137de01081b29be718cc5ab4df18c6632aa6f6c8d1210927ce24c83a48dc71b8c4f94de78dc21e4a6f0c4c704f1377e3c486e89a1b343432e4ddb919e2f82411c7d310453766126816290ef06f487e420190ee08026ebc2811945375638486e89ba718dc2fe4dcfa2620e8a6e6c0b31081372e16287549b8f128455c4dc588122d5a6e1d075034123b615388ec9b8330244624dbfa2360e926dec2d7202d36e62a084869b6f15043414db58dd60e0c81c4db1a05a08ca6c5c01d05fe06ca3edc2f903651d8610687db11f6241448390c9113a22943b087949af7421446886169ad724044a34d5d8a621d4a41ac1bd1069353e1e2911c9a5b1a5c3d74d11856a1ca267fc21f00c1337e0a888cb118e1f4c6f2805706e244fa630c06100be08a40094c5f8246049c195809e904f17a42f085270a42439a3c7c5910e1b0c94093470b8b0a15c2022c02103660fec022867e8d030cbc0f0467f86b6051a33ec00b057a035a309c69d1a1a196a21cc56700ea1252218c7090c25102e7f08fe520f2209c34042c780de09020dcc1b911ea10dc7f0907907d210346bd41c38b7e112a0dcc21311ea06e40e182c7036a07140b58183081639942fe8c6f1c11102e1638073036a05ac0c1816f048a40e480a8fe1104e41e46888e16858f17f482b8fe111ae41e47f281a1033e337c20083b3093235a467f41c391ea000c0e182c7038a))))) (q (q (q (ReplayFast.packedGroup 6 0x179c1c08693151f1bfc3d747c18eb21eb2347c5f907261a3435b41dd854e036c164815902a625f4029814902aa0e242fc85ef07260774105821915be2ccc35b88dd0ce21a3c3468b111636216c3ad84650b521e0c3ca8c311761077615380db059205640a9897d0622273c02985f5029222746ee8379127a379402c88c716221f0457381dd166a21d435e86d11862295e3b58b3683bb0a9c06d81530f822b9c4e7815912fa052416483111bba37941bc8059118e2c4446e8b33115e218c44e893d071217bc0ee87850daa0b7459147c182920a9c06d82c9062237746f289cf00f644fa16ec07d227d0776153831101b6014c0a9815507120e4c6188b3709161dac36086510d7a2b9c50887c102ce08bc0ee819505b923762fc83930c524382463c4650f2344fc288c10d00a90b260a987b90f6e2ccc9098b34854f273c0ac8153029205541c485ef02ae28944b6833d054e2adc3c282c90da21b3c53380a3154a0c34152807f0a2632c43b18a3d24262acc10c85108ec70854288d19d227d0b262f7838902aa0a9c55b878502a6289419e89cf0bf20e4c55a851121c22acc3b1830f061a0b245248a670f2228f43058dbb04c607923c8c389072645023b1c15502b225b42338219055a1edc0a4837900b205540ac805712d91c063ad87828a2317bc1c487830eb613662f383810c0247c2153c15302aa289419e89cf0626231c55a82ad0a3223743da815502b225b40a98a2500a6179c0a485f907260e046f582a70f56216c2d684d90c0e438455982190d3a357a26cc15302aa28942d687b502b225b40a484d915660864233889d10e624943b1871689b3054c0aa8a250b5a1ed40ac896d029217e41c986b70ce21e544a289491296434c44e871704161d8c52b88a50d1e116c54e42a78f6a05540ac896d00a6054c0a485f90dc20a9c303871512322494864889d0422082c10c8a4914ae2acc6c1868d0ce21e4442d42a78dc2014c6f587b502aa05644b685f502a605242fc85ef072643846f18ab30d3a0864304860b0c9e194444e8a8f147a3f8c524894b124a1e443898511054e216c35e8aa514ce1f041d484d900ee090c380848c918f0c4c3da875d02a60554512833d02b225b44e780530bea0e3c0a485f90726231c3ab885b1bd6486c87087290e56378c55986e10d7a1a7410c87911286252c604889d0ed60a942bd8a67243f1b4c552521b80a637ac0aa815324362acc32786511fc6292490eccd90bf217bc90e83d1085548760ac83890726055c00a818303c9486e0ac81572426189400a8cd8918f1d742f38381118e1d643d548c782a6055c37a86f30179014e2f383810e5a014c460c7ab0c061eb2279c8c7118213ca90cc15902a625dc10c8b049507054c0aa8b0701ba2a0a816c15302aa40b290bc15902a625dc233845b160a1a2c57e49bf82a605540ab89bf01ba272a90ac991021a44fa907cab501b62cd2618c0db0b062cda4e7c15302aa055c4e780db138d014e2f783890e5a1e0c0ac8153029205542fc839302ae216c3d99209240e2c0c4ca8c3914fe279c2d68583241e30c410c8215186a2d6c87086270c5230dc60b851908ca232c66f87d3021a014a618c15514fe17bc1c4872d0f0630e42c1831f02a62c0c2d6834b02ae279c0ac89950f6605242fc839318620de444e894b213a1b8490a8c3521c2485c61b8625182e119428b8872a42f055453f85ef07121cb43c18c390b061cbc0a98b030b5a055c4f38159132a1ecc0a48519114a119422d86e2a42b052444e890702ae279c0ac89950bea0e3c233918b10e6181c28c8729186d30c60a98b030b5a0d2c0ab89e702b226543d985f5071e0524154829f055a0a945ad8bf3186e2f8c9098c3508ce485439491ef0dc21bec615909d1862141c5d852158c0e18ac3528c17120a145c45252138bf20e4c31390e0a41f054c0aa920f10b5484602b87d3103d483e2f783890e5a1e0c90492070f1219c42fc83930d6e30d46ca869d1b1e18046d2520d853e482e66d8136a413054c0aa873f0e6640fa903c15302aa1cc4816d02d161134b62b189111a5a1d6a902c4ef175d480e31c82d90a8e1cd43c485e494bb10dc1d883b3077e100452e8ce0a4030d743498202a3ff086c0f251fd8b160492171c07305c609028fdc2e1048200040d851f9837a05828fbc14d02a2052c4af8007143547d60a681510059144628886bf0e2547ce2c58126a3e317fc3d751ef85761b4c3954063844a018a8f6c4cb09a20c2a8f5c41b07f902a631a80a8a3d307e40d9464b8c961b328f3c32904e9479640e846f08f61a628f1c3310436076a8f0c3fd08d20ffa8efc7710eb147762c38426a14f071420690a688db1a1c23686b8a16b19ac85a866ca3b7131c1d951d981be08d22e1c5c30f55475e2508c5ca3ab18ec2fe51d384c61b728e8c1f503de0c228e7c073239b09041578242a397091c8e4c165238f08d40da82c503610fd61f783f52295435e1a6816f21ae05b28e2c1b30eb607d40fc87aea13711a461e8497213612528e1c4b9076147062518484a37f18bc5f051bd85e20a4c23151bb837a40f40b291b98fea20b28dbd07d0b660ff28dac7710eb21d541ae86930f9d46ce1468259047946c617a91610eb5441e0399106a35f0b1482c51ad84c605b28d5c2c50469184e31786129c6718dc71951a982b2) (q (ReplayFast.packedGroup 6 0x2c145a68af8814b04cc4df80a51506146415684d902a605541538a190af205644bb8053029217e41c9871310b6167c45285dd12921eec35b86710f2a0d943c847bb826626fc0528a830a3205240a98155054e28642bc84d90e26216c2cf88328e2704cc4df80a51506146415684d902a605541538a190af205644bb81490bf20e4c38985dd12321adc3dd49198bf20e4c55b8153054e136409989bf014a2a0c28c8155143215e40a4871310671774156815912ee1eee90c8791900a2a5c3c847138266054c153859b0b3a2c0457e87018d22179c1c0868f8dfa1eba16ec6010f5d029626c8153054e04cc0aa8701014a0b742cd859f1602144442d44d982a60a9c0aa85f907261ee43d98b0510b6136487040a582a60a9c0aa8a19026626fc2fa838f0a26143428b8aff16022be4288885b0d1e486438980a50e521cac8f786fb0d9e2b8c574902d063201ec15283450f750296347921902a61c040ac89770c0e18ac56282a9014a015240ac83302ed1c4e0a9815912ee055450c85f90bde009c40a8afa8d1f17e41c9868e8e03054c0ac89770bf20e4c2338465160a2be4347c62521c10b76099815302aa0a9c50c8579029222942ee893b100a04cc0a98155054e28642bc89bf00a617d41c782dd0d7a194639586010e4d0b760a9815514320e242f7919b16121e1436786d115fe2b8c15282dc854f0e242f782a70e021a3c0aa813301ba14d454082a700a640b43ab8deb1bde1944327869d148629e490e8de28d1f05640aa813301ba258c29a8a8108ce08640a982a710b61ecc34785a1137e014c2fa838f02920e242f786710f2a251c4a489010d4a181c3ad8783205a15dc452851915061cac35e8943181225240a481550aee1dac45283190a26297c3698a7c8a6b17e41c98b1a854f055409980dd0bf20e4c29a82a7150114d6099815302ae32bc3898535166a2a0a29ac15902aa03744b18a4f08ce1ee42d089bf0292146429a8cb110e114d60aa85f502b2054c1c485f90bde15dc2b98535150a29f43c285ff0d22013468a8d130c1213141ea8a768e2704cc06e8155195e293c2d089bf0bce0e242f783810f5e1eb45d886e1150614643898577150a1e1435e9181123232c62579184995f1a3c09985a101ba26fc2f38155071217bc1c086930f5e1eb43708bb1150614643898577150a1e1435e9181123212bc09b4713826626fc28c82ad02b2055406e896308ce1ee42d08149071217bc45289230e261af43c287589763054c0ab8b358dea144405e468f82b2055409980dd12c626fc0a9836506960d1c1a1885b149e29a434786f515022a0c0bcc467231104ce09985f9072605e461a8b1b8d6e2ade2ff90e094af16b47f94179826605e461b8159132a0864233815713ce05648c4899491bb2374233821910e60de408a80591321237610c88dc81db086428c82ad063e03b446ec12d06f20164640921481db160c23385190bba2a5c4c8810d01d905e646e813302ae279c0aa8a7f02b226540a98b0300a617d41c78149071217bc55b817905520a7c1528b5b17e62f8c90986f5186a216c23385ad14ae1e1439388751fa61b8460b85830a2e3fd252bc15713ce055453f81531606052435e86d30da230ac7e9857d0a2644e246ec13302a605542fc83930f721ecc61a885b054f1a1435b417982662b3c55b82a702ae279c0aa8a7f02b226540a98b0300a617d41c78149071217bc1c9837921ba377464088c7181220cc60b8a5716b6031c61588dd0f0a1cac7e986070c4a160c2458179186a056c32881e5172d295e0998acf156e0a9c0298a56959f054c581815506960d0c42d86f517e52ade0aa813314fe054c58183890bde0c5c18f8be317623f4a52bc15713ce055453f8159132a054c58185f502920de486e8c811812231c60b887511ba30ac28982dc918f320402c8517118d237635e86cf1fa6160c3b542a782b2265410a821916b6484c61a413380a605640a9814902aa273c15380db062225f409985c90bae173c289850d0a2e14645918b2b16222cd4164851110b61bcc3b1889d042a086456788dd16651d8e2fa815305520a945678ae70da621d2379c5f5071e054c4a5893d0f261b8439386bd0d9e295a288c5f50bce0e3c1c086f3156d0b260a9815506720cfc57881dd8dea216a099c153054e036c0ac897d0622273c029838f029205541c481dd159e085415482c910b62c6c59987b908ce144419c8af10dea2cd430587631aa2015403c807b0fd22b9c86988330e2e04cc35e815b04fd1d8e154821502a605541c48393004a0434508913f03ca20040ad8fe702651446154821506f21d8c02c8510963705640a9897d029217e41c986b70d161a3c58d804d15be116c19d8caf24210b264e782a902b2054c06d897d042a0c440a485f907261ecc19f8763113a0de4086894b00b201542e584670f2a2ccc33886b683bb054c15380db02b225f44e78053029205541c485ef059207741b1829f055a0a945788b3515ce484c59984670dea216c3c686e10df62cac2d28793129222946188bb18da21e123c6c15302aa036c37a885b02b225f423383110bea0e3c0a487b10e52346c6188b370eae181c35e8df50ed624e449d8901114a1e348c546f58bea179c1c783810dea2ade8f8872883bb0a9c06d815302aa077419d8339067e2b7c578885b156b) (ReplayFast.packedGroup 6 0x181c35c811b062e2e5c0128cfc86c3160c3b7411b82ae279c0968ae90a321edc03d811302b226540a98b030266014c322814902aa08441058b97177e046c331868d1762307442d85830ede11842d68dc083971edc32288e70e2e30e44928661113a08445cb412d81da01ec0898159132a055c09980530c8a17d41c78149159e04b465b872b0c0e1f4461a87bf0c4a0054669412d82662b3c076807b022605644ca815713ce054c58180530c8a05240aa91df0f76216c3d9812d186a086446e889d0b9e144c49e8c2b0ede1b3c61c412d82a60554099805323be1eec68a885a81db01ec0898159132a055c4f38153160604cc0298645029205541b9829f055a0a945348ae917c61bd442d85ad01da1b443698bb11856160c289807d0ede236449d8025004e22945cb8fe308ce198c61a40ed82ae279c1568ae9053e29a42fa909280f7055c4f385f50d7a01ec14f82ad14d2424c574407b80a60e242f786bd01da30e43c08159132a16045cb80250422044c0ab89e702a62c0c09986450bea179c1c7814907020d8403c811100fa01ec6158be309c6137413f827917e601dc0ad846315d2125c3ad81cb0f6e146438188470f5e437433886930d0a04b41a3890917ad0d860ac89950b022e5c108811302ae279c099814906c2175c2e7851903122ba440c8acf06f10d860ac89950b022e5c012821102ae279c1b085d11aa10d860ac899502ae279c2c08b97004a044c4f140ed82b226542c08b97004a08440ab89e70b0603b45748519055a104c03c836111c9104e0768ae90d7e30ac3608be302ae279c156841302b226542c08b97004a084435e81130266014c32285f5071e0e242f7827f09c6056c1d481cb182e231c42540ed8d7a05644ca8581172e08440768c350f6a044c0ab89e7026617d41c781490e562b3c3df862516b6305c15488c706f1104e35e8159132a16045cb821101da30d401285f5071e30742098ae90e561efc3128cbb16b5104e0ac899508c216045cb802504221af4089815713ce054c58181330bea0e3c1c485ef0d821afc28c82ad17c630ac478807904fe138c0ad839b082523c62c187b511ca04b447845818d7a044c0ac899502ae279c02985f5071e0e2408d8bb10b060c5c1b8821504322d6c61a87bf0cc62ba460e86c10a32009c5f1816704fe01e44f1431782b22654029811b176203b461a8663183a009c67340ed8b061ed40898159132a055c4f38153160604cc02986450bea0e3c0a4815501da119c574872b159e181c4c48905120e240402c889d1a260a7c5ad8a6910ea1bd460b885b0a2e16b4465411b822605644ca815713ce014c3308665186a307410c8467004e160418b8817023601e403e8c2b132201ec5f149918bde17d426e84e302b226540ab89e717e60da68c48ae8862f05644ca87d31321044e099805306d20dac18d8113062e043c18f8b9717c630e43308c3502b22654233815713ce014c32285f500aa354402c85130a3224146158ae90d4e181c8f74c378ede11846e047d18432119c3e84b3382aa05644b68a7f0266014c1088219149219845594ae38cbe481a481c46712062622450c461004e23144508410954b054c0aa813300a6477c552807f01ba15e44df86bd02ae1b3c36880a315fe2b8c289807d054a334203fc133154a26fc02991df0d7a19140a9815502ae30dc42d8b330d9e1b440518a7d14be15cc28982a500fe334669e8545096222fc402913e9667054c0aa8a19069616840ac89630bea0e3c0ab902d240e15dc3b389311272432448087930f2a1b8433887290c0e26246688a80954b014c8ef86bd026619142fa838f02b2054c0aa815701be03844af8c3710b61cfc2cf833f154a28ac1898769126224e486489010f261e5437086710e52181c4c48cd1144d2a960a9815702aa26f436786d10146288450a807f1a7909460a981550266014c8ef8c3710b6289419e89cf0d7a0524165920905b21b3c3688aa514ce0a9403f90dd218e0942559c15302aa2acc06d8b3299af054c0aa81330bce0e043d58cd710b534566588cd69a270aa402a81131139335e2fa838f0e5205640ab80530d5233463138625002a336466b878919a132c62fc83930e3232be30186b8986f179c1c086f10f552ba60998ae9186d2fce1c785f507123784246909108c52ec6099815302aa40fa5a6c1d303592ba60a98155241d29a6099815302aa2fcc57480dd14d12ce6124908b09052cd65f088cf0d992c2e0de9134840318dc1004b09888e0ffa542c2190d45251e3e980569213086423389088ddf1e24377491984e6076a43fc40107f920ce7ed80548f77179c1c088c08e27126435bc2450db914d643f83ea89b3150480142a78c62467a029c0530267054c0aa81051a81029605287390e662ce2052cb0b1605014e2fa838f02b2054c0a48155071217bc0ab80530266029407080df137a257c29a8a270f72086423382a709b219c435b885b0eb60cfc3c187951456250c4a390c90aee0c4c604890110e21dac35285190d7a181c3958a288d6f13640ac81530d261a440268d0889b3054c0ab85e7070213643d786fd0dfe02f226cc0530eb636a2153c133014a03840aa815301be179c1c0859b0b3e288c42d868f02aa04cc05280df01c2054c2ce8a1f0b3e1a4442d40a582b2054c2fc8393054e25dc052846708ca))) (q (ReplayFast.packedGroup 6 0x485c0bc41dd8292072e23381798f221772076c153026601ec4df807f00a619142f383810b9616742cd8afd160203b408c8b050d1e054c0aa8a1902b225dc15685190ce22a143c88906823317e41c9868b0d7103b60a985cb0c8a181c07686a70c3a2c12076c15302aa28640ac8977137e0ab448288c70c462be203fc07b0266014c32285f5071e05640a9814902aa055c03f80dd0af2037c4bb89cb160e04640bc88750e561efc57c860701da2c1490c85170f72262448288c7114a0a7c2cf81dd14d105e608c807b026601fc06e815301be2c1c2bc80530c8a05542fc83930d7a477c3dd8aa510b640b42cf9207063e1dbc49890c902f20d9490c87950c4e19c435c41798d7a01fc099807b01be03740a98b07154a40b418f857900a619143b78939120224c4864815523be1eec42d92070b3e04640ac89770bea0e3c0bc83630f261b8439486070c4e03b43538b0482f31af403f813300f6037c06e8153160e2a94816831f0af2014c322876f127a24ec0aa91df0f76216c3d98119029222740bc834514d105e60a98157139605644bb85f5071e231c57c862b0df21ca208cc07b026601fc06e815301be2c1c02981550232477c3dd8aa510b6481c85c8cd8823304cc03d807f01be054c06e8b070bea0e3c32840ed88ce1194582862515f101fe03d8133023201fc076838f0bea1804395411b920a016402b411982a6055454180e1145103b603d85f5071e01fc393407b826617d41c7815902aa01ec53f896d01da085410c8a3d1566046457487bf0c4e32c4394411980f603b40aa837102ae271c28c80c500f603b45998bb102aa05644b682111492014c0998a7f04322acc3318a950afe0dac32287fd1812046c3b641158a320ab46f440ed8232055403d8a7f0266054c512833d02ae271c0a483890bde03b439682cb0f021eec42d87b30b5a094457482ad241503b608c80ed02aa01ec53f8153144a0cf40ac896d00a617d41c7814900ae016408a81cb15d21c9c0bc87b123be299c65c830d06f1072e0aa815900f625b407681572312271a08ac15502b201ec4b680ed00ae01640ab89c706d204640aa807b14fe054c512833d029205e40e58379061a299c37881148397055409981530f661bc442d417982ae055403d89c7053e0a945378a670dea045208cc0ed02aa01ec53f813302a6289419e815912da04642e3811b02f2216c02b87e5039643246f341cb8236055403d8a7f17620c4c3da8153144a0cf40ab89c700a619142fa838f02921f9c02c8c0906f21da415686bd0e4e2ba20bcc15500f62ec408c81530b8e29fc18987b501da289419e8157138e05644b68149241a29bc37a8ae9055a484208ccbb10232046e39685e70702054c0aa8133176201ec53f87331182216a08cc15500f629fc18987b501da054c512833d02ae271c09980530c8a17d41c781490eda24c449d893d2192227414f82ad054a29bc5748a670dea216c2d68793114a1b84289921f0e4d03b60aa807b14fe054c512833d02ae271c0ac896d0266014c3228149072617642e8846108ce116c7f18ab3153a198c32f8bb1149603b43b6893d113a0aa41568a3d15d2189c23640ed8266179c0a9815507021cb439980a590b61a2c3d6407b8266014c322815300f6273c06d80a5023203b41b182d305922ba428c811b176230c4245812d926e3794062411b826601ec06d80a5023203b40a98155067e216c19d8adf06722bc4167815912fa0c44029864502362acc23381791422199458b8027039604b448241cb82b2054c4be84670bce0e045428671151d05e623380250392212c096c05900a9046e2f385f907260e0418b411982b2054c099807b01b625f402987b90f6a2acc59b865f162e009c65640a582b2054c099807b01b625f402985e702aa0e04108820b0432284456f8ab30cc2029434687c0814b05640a9813300f6036c4be82191566014c0aa82111422198c58b80270cc22ec43ab80a51a0103b60a9813300f6036c18889cf029205541c485ef01da17242e7850d0a26146428b8b2b16462ba458885110ec6216c44e86f30e5a4824367878081db054c099807b01b6273c029864502aa03b414f82ad054a2bc45748ae70dea216c08a8bb118621d5c904848b127624c486481190b4a2cac37d8cd70f1a2aca08cc15902a604cc03d80db12fa052445284670f262acc3708cd6822b0e242f786d102271d6c3c040ed829201ec18890dd01da227449e881f12021f4c0ac81530266036c4be80530c8a179c0aa8381022a01542e38025004e28447f186650cc62ec4559876d150a1cb405286710f5903b60ac8153026601ec06d897d0622014c322815508c2119c7f18ab30cbe198c5d88a11004a046203dc13300a605640a9814902aa0e4c0ab8b0313ce2654089807b01da04b457487b70a32046c8ef87bb10b60d2c46e8c350396181c0bc846d184505e60a4813302a62c0c0ac899502ae279c0968ae90f6e1464076811302aa014c08d91df0f76216c1a588dd186a16b403d864508b604541088b970cc22ec42c188a512761dba08ac81f10e61f4c08a80548237055c4f3812d15d205644ca811b186a08640bc411b82a62c0c09985e702aa17e41c9838102360d2c1a3885b177e0c5e34682dd0d71046e0ab89e7025a2ba428c80ed00f6044c0ac899500a605242fc83930396) (q (ReplayFast.packedGroup 6 0x8fa076c5890f01038610686a4814b19e4352407f818a0a2442e87fa80f710541d7846b07f5014e3a885b50f5900a60a98155026603b442d807b0052038406f807f00a6167450f859b0e02288a03fc72d0f75014e099807b0052037c070815302aa014c076885b0672285c19d8ab51425014e0a98155026601fc03d802901be055c07089bd055a14640ac895f0f6e014c32285f5029217e408a811914220c3c05285770aea15cc5158a1d1442197c0898a26814b24f43228153029205542ee876d014a28aa08cc15502b2054c4af8149023217742308467143a198c513411982a60554096411580fe04cc03d802901be054c0ab815501c226f4156815912be1edc02981490232284408a812d8aee15d4515866514390456099815502a601ec01480e1029201fc3db80df02b2257c0ab89bd055a0464508851900a619141c78393022a28ac05288cb120219845138219120607744398607141e0c348928a1482330c3c108889c822b01fc099807b0052037c0a9815702aa03844de82ad0a3205644af87b700a619140a483130eda227449d8219042222945138a1108c2198c50e40ed80fe04cc03d802901be054c0ab815501c226f4156851902b2257c3db80530c8a052439f859f067e03b4515857706261db449d893d114a22742308467042228745138663142103b6014833f00f601fc09980df02a6055c0aa80e1137a0ab40ac895f0f6e014c32285f5029217e407685750ae62874510865f0cca289c508830f02271f443038609225a286a076c053026601ec01480df01c202942cf807f02a6055c0aa89bd055a14643db81490bba20140a9815702aa03144de40a582aa05640a9895f08c2119c50e865f144d00a603f87b700f604cc029864502b2054c0a48155137e146415680290d7a477c05280dd0af225dc3dd885b0b3e03b42328179022622941b5821112761dbc5088661205903b603d815302aa04cc029802923be029406e87bb10b6167c0ac89770af21af403f89bf0a321edc322814901da118445088a507be0f8c49186e3230103b603d8133014a03740a98af902aa014c01491df0f76216c2cf85790d7a01fc4df82ad0a321edc32285f50bf22bec076839b0226197c81688e70c0e0f52089c15302b225dc0a48b052432072a076c15302aa04cc029802923be01ec05280dd0f76216c0ac89770af21af403f89bf055a14641c7838907260e040768aff0752372490386651422009467840ed80fa44fc25b88d30ff902960a981550266014c01491df0f76216c03d8a190b4205644b186bd00fe26fc15685190f6e19140a480a501da2a04089836b0422290c331866114f230dc816411382aa05240ac896302a628642d080ed15020d2c152846102262b8c53c40ed8432119c15240a582a6055450c813300a600a48ef87bb10b60d2c03d815912c626fc03f87b7029215dc2ba8573059640b453c8a7d1502199436a82191486297c18a81148053014c099807b014a03b406e81550aea29e42b98a7d00522a0403f89bf0c8a05640aa896308ce086415685190bea17bc02b87e900b23794482913f131201e430484e3075229da052c15902aa01ec09980ed01ba258c0148a8108ce08642d0807f137e14643db8149054900a60ac815500f604cc07680dd12c6168403f89bf055a14643db80530bce054c0a483810596029451981190bba229454b8805127609445218211005229e432f812d205a292c396873110e6216c1a387ad0d1a293a128c2cb02aa26fc15685190c8a0e3c1c48661205a235452f816704fe01e489f402982b205544b1821100520152096c2cb0c8a0554331865f14961db4816411980f604cc07680dd02aa0294519815912c601fc4df82ad0f6e014c0a9846108b6119453c8a7b14ee198c3148a430232084442d834b04a2044a052c053026601ec06e82cb02b205544b185a100fe26fc15685190f6e179c0a9814907020b24230845b14f229ec32f902d025a1cb439880a4825b03740aa815912c605244df85a105960b242308a790cbe40b43318a4b0c8a04b43b642cb82aa15dc2ba902d0cbe29e2164c215054b177454b8056822705640aa89630c8a05242e8846114f2198c32f8a4b205a227449e876c81db04cc03d805302b2054c0aa8977143203b442d811304a211842338afb160a198c32f8a110eae009468040ed82a603b4562815912ee01fc03d813300a6179c1c082a508c2119c90b8afb160a1eb432f8758854b26fc0a9815912ee08540aa8a190af20ab428c87b70c8a179c0a483810f22241c2ee859d15fa077458281190d160b720eec60b131103b60a9815912ee04cc02981550bf20e4c07692190422082c5088add0cc62bec23081130c3a1a3435c40ed80f6054c0aa8a190af205644bb807f026626fc15685190f6e014c322814901da216c2cf817915f20774128811308c2119c22d8afb160a2bf4331865f215a28448168add06361db41a48db2822704cc03d815302aa216c128859f143215e403f89bf0a321edc029864502920e242f788a51276122c089902c84a30e242f7872d0f02481a0eec15302b225dc0a486070c5209420bcc46502f103b603d815302aa28642bc815912ee01fc09989bf055a14643db80530c8a052407681dd0c0e1874128c903160907760a98155143205644bb81490bf20e4c0ee8b050d72) (ReplayFast.packedGroup 6 0x3a226f1c06d1ded308661086dc9bc301b47764ddd80da3c126e4c635188131a634e8c689b7701b478547d7a13a04dc3eb894a9b5301bc0328edc99232e245ce8c909aa31c6436d48a3915a228c4594c2b80de30aa69ec54707d505e636d81790db134b63a98d1586a61eba689c59308553406137816e85431d741504cfd8dba1b5c67cc2bb211d228e7f2885710d11ade3ae86b68e031c1c36c46cb80021c0222ec5430c663ff2208c24d18b90ab6256824b046a215442787f72246233c81e808701120e941d386cb0222145c22e82ad018a1044451880099e301c47a54a13881e071c5094cd980ca3b1a66bc32104f1334e192812099a30b1480e4cc18c5e436a65dc24d095a286e2048a1a997312b481e4cb78c7203ba658c30b11fe13042484bd78c662f5a656c6390bf9329e2b483fc9923103c0868b2b074d30fe23e81b8922f415c48b4c3b86aa07f261cd0c3090930de000912320ae1b061d386c109091b7e0ae86de986b100430946df8e0e19643ae86de8fa321f482887d0986312942424c2b80ca3b62612c2f50365113e0fc844e984718cc5d14c1f80da3b9a60ec07100ca3b2260dc75d0d992b160328ac4982f019476b4bf38c822422227c0010366113c162884497c710b40274bd78c5e3e02429c2d514f2214c8154bbf894636fa5dec3b7074529ee31a8a7a976319045d1c5430bfa403482b83bb11f12e5e2508e7a9713103c50dca1b20792e1e01987e1105d2d6e31984071a9d2cde0e28a94966712b43074b2b974600ca591c1bd162f0b548d34b11838e2ef2583c40f038e00ca01bc03721f92c1620c8d2a960707147f64b0181e2048a57fc1c721f92bf681e82350fe2213a57dc635194d2be62078bf695e304841928ae9865e06c2573c54505b20e5e3188397137d1fae00687eb0025067618b81f9088e0672571c24b20792b7e11390e095bb0924567c2d5037a40ca164c44705912b160368eb4900b201449e491d848e38f2483c91d107305dc41c8906956b103c01f4ab3894243ca552cf4f038e397254ec24b12052a5631a81a08c9312b41268648951f15a41ff4a85848e058a4dec75d13792a0e3838616908f20c44234a818c6a06fc53fc2d5202529ee01b8247192129e616a81a094df019475f4a6985ae0682533c0651d85297e0328ecc94bb019476d4a4f80ca3b8a525c3c51c2529260368eea9487290c31786371e81290e79f86311e8528f63178ecc942717f47f08be12246235c8188a13074528ce125808694530b64318902e944b0f3c1d64a1f9166121250ec2fb036123062a188c0943745bc1d34a199caa21ea50ac4ad17ed284e72b865a8ca7129455c4615878a40c47fb88cd02c200fc329861494233a6c3188ea2941f0a5405d49e7a0421b2a4e7c63f17c1272e28d84e2938f1d7c3188b34932b150c47c83bb07d91efe162899502c91eee3dd86330f7d1afe0a586be937f1d7c3a349bd82ca197446b882a932b06d4717499184f609fc17d82af08c525f603b806b04f525de14a910c92db0d5400249638c7603ba4afd039201a41441dd848692830b54054492581ee249249fc34d06112496192812492471d3c193878092130b54817490385aa08d247ac62f19f123c61ff91e12131239e2ef85e109c523962f585f109c5236624988d9092d237631785fc91b7055c0aa809a91b31614271486d836a21b40d848d58b121df2469c1b5058a38ba463c6410bf9230685d83a48c1f40c47fb88cf02c60e9430786ca916f309436648a18a860b5482c48758a860faa436c2c52055216e19c886c909722a44599031108f215c8e5481f8c66446c60f481980ee08fa3f3c2c51a2d1f6e2c2858d07f9034e06980128fa3150c8e047c18c820fb23dfc6411d551eee75986351d4d1ede27b84928f1b0bec68b46558ac6425c326d09b07fd192e3198c3e89c30be45c444df89c217a426f46498caa19241d3888110fa20c4470864b02c91926326864902ca1e343664655a07203bc5fb88e110621b3432a81648f63126484447ad892a1e4629890228f1b2384416476f878a36fa3b1c5410c7a3ff23abc5410c7a415239fc2d701511cc616b863f205d02a60df906d01511c5e818901523911c0611a905910aa14c4891907107f91bee2b780288deb0924379c2d90a8a4162371c5e10add1b461fd83ff080214c483546cfa0aa2fdc360c53110fd1afe3d98fea8d1f18e452e468d8c6a3f5a08ac11503591a2e3dc89028cfb0544484465180324712315c14b1fe918263178c1a8bb3190447a440b8c66102a2ebc6331981172e3208940839716340e545c39a5a37da14dc30d05351686010912a8b0300848414579a2960fea2bbc0291875084e31982128aeb18cc5c3420d863e2362052c20d01491446158918e8a1b106c8db405f80c6017a245c7b5116d11862338a84831f160c8cd418d831e0e340c64413879a470a1bcc1c520fd0dae32083e886d300743ed43658b06122a089c06f0225014e1a9805286c70cbc893433f8a4a47ba18bc01923d10c561af85c2861f00747ef42dd80ee124a169c35322c50b3e2c9907a859714ac33e42c988020fea152c53111b509460e9816e83bb00841fe41cb89b617c421541798662163c3c1414984de05a2099c4c5076104b617091d0823301bc11f4115835e006400080c9188a24fc05b4113852a)))) (q (q (ReplayFast.packedGroup 6 0x89c0da846d02ca18644994a4f949e12847594a4f984213bc32180011fc630dc504883108020fec52782491672059460bc75d1ad9293e60b8e8723aa111c5274c218c860f8c70982d519423acc3b88e8b0c7640e48db901518413a2e6f78e458c0637d2650c4a12056215c7f146f386fe0c02321c64507ba0f8c0ca86f319421b842778ddd0ee2437438982c51c8a0f8c3968de90c0a0f143388643126245dc24c849f0dba1b5c3b382bb1326423c62a4e4587c61dc472284990dba1b5c1228619046a19a442781b520dd39161f187711fc628247718401048a199c30c86d89bbb1bcc7594ca18de63acc6f783e30ee200043018601194237a41e28ddd09321b741228165036a458c86d4ddd87c63f8c1d28ee310fa091482886d9090a1bc46ae4c21893230826d4c8b3110212843604d6d836a19b2650c3e3105e20b461b901509321b7436b82450de2372c11a42a18d3a0a843084c1f848a46ea376c6dd0dae091438382331ada1bb20aecedd0e26057465047418ee219b21f1c3e30e8230460368f008e8301bc1f1874122912e6e25191b68e8330443a082d70c7e36a41f180ef1b761f3442b8235048a091c5cd8c1e9b77128c3ab4c119b52470c3a04763848a36323a0c7411b52128c1f18c111b7636a425183e300de01b46ee86310ec62be47224ddd8eae307c8358f1898231d046d484a307c630446ddc7571bb930466d48a49848e128c77188b3110230423a0c74114920f8c0008da920d201b477386371b76111c7454a49800236a483483e300de3b9c31b863100da29242238e88949329248358f228e8336a425182471fc630dc3fc883110ae08d42fe87411bf747044548ff7074e0e941df8a848d97128c12386ca9b4b3d5479d8fa31b4a3f6a542c2471dc62a140b28087011205c401580c1002637ea6d4c3e315891bce25082490d973b8c7f143e387c61bcc03780010d9636a425191b70c7619047e78fcb20d2111c75846cb8d960f8c3798ebf23d218ec3208f870de600048348fab088e3a8a8f4cc411e791b2e1f182d50de647a43208ebf1f0e128c12386caa3d31bcc5d18f871dce3afa1f1c6f31eae0f8c37980d900de3cf475f906b09463e946488e7087c71bcc0378f690de63afc25182471dc60f8c7c38fe3910222cc00086c09c6718bc7d546f39c661bcc2a2806f1fc6128c8e088a91fee0e941e2919d22df17fc7af4fe38de6299a719c6f30a8a45bc5334c7389de38ca379c6f318e618fc7f14c738de61af416c854518e647a431e86370c6241c48e088ad1012418472e80011fd6430c83484471c5541c670990711ca947a63798fe385b215148f44c7380de1bcc16c854501b200047f18e1323d218f431b8cd91bea436c37ac1f9062e111c8768c7306091bce2a286f30c7e41cc31f85451d6647047f188a31e711bce37a8f5309421bcc1258e128deb151406c806f0dea481c25086f3049641cc3188a5f20d63952903c6f501b201bc7598f39094641ac7d08c911cd93fae7f58f7e8deb3f8c37a8eb2a187430c79b51ef8d6e12128f4d1e920a91c6638c86d6937f18c44df46b789321ada8f4c499239340e435bd015016608d435b8746a0d700047ed81d320d547162f1856ea38718fc77351b797c22ae47fb83d68a7313bc21b85388f5345843d4519f89de46528cecf690c6e3d8a793c7710ccd3c6e78d863d1e4d0f8e25188b3110203bc8e083e3074d466e0ea82e70361463e1498e80a31306d4200866ca30316ec3d351758ee2477c3aa90a906fe1f3a8b7d0532381349e0328d2694bb01bc52e5163835e07bc854514b8c7a03ba782c7711e09424636c91132121450624c903ca25b12b462e512b8e9e19b2894c35f0f5d16fe3b88d2d0b7e1d4a874c5430c72415286ec001236a06ca782c6dd0db21f6c782471381de1b3c3898ee2a1b7019474246ef8c6e1bba869c4a31e523cdc31d90551dce150c79750c780da3b92861cd9b1fb63e7a85dd0c120c134b63b88d2d23bd41a625183fb07fe10042989068a15b3e7c7a790931df142763b886dca133384c6fa8ac5212718ec6204d5780da355a848c5250e51422e7c08f7f0c763fac7a45069a0d2470281fcf9f207e3d4278cc06d1e31420e2048e68a07f00047ed903f0bf21ad27f9cff31f2941fe0368ef2a0f701b477f507194be3acc7ed81d317f2348a81fc39b1fb6074c81f506d8ada00a2835c38107120c140d8503f8bde17e4874502d9dba03ba7fecf570c6e3d427facfa50c6e3e7a7f9cd8f1fb63d3256ccfdb03a60e241c78ad89fd735fc7ed8f2e9f930b647e44f1b8c7218dc78d4a83848a2a0c36d46f589421bd27f1c24709461bca7efc06d1df13f6e00081d322513f5e2509175172d1bee1c085ef07120c1437d4553883a154c0ee4fd38a863e1a7a1ced50c7a3b1a7a0c4a122f93cfe858816e9e0b149426d4eeb8f5e1d4a32bc06f1eb90a8615086569dcf128c3674ee3800220c442b91c89dbb20c442b816511a608d276dc06d1df53b6616d87369daf03440094e8780ca3a1a75fc0651da93ace0328ed09d4f092439f49bd848a26f272bcf371e5e18bc3674e5580ca3af232cc8ef0cb138f60378f5a8d9f00043674a6780de299a709c0651d8137d60328ece98d318bc6344def80ca3b4a377d03907061bba6f5c75d0db937a60328eca986707446194de780da) (q (ReplayFast.packedGroup 6 0xf8e0379148855b000422e9069094630dc156815d23aa3b6c2238de6855b190c22e8079045e0f8c0ae800120d2378477382ad20f613bc5268401194e38fc481840f1df10ab630186011db60ab43178fde8c871174251815d218e091c7f186cb1062215c0b282351bc20664367445d958a05763e8815d1492190c251845d1c7929263e8864309461b3c317806f0002190c834815d22a51f460ae87d10946299a3e8ca490fa205748db86411c7929263e8815d0002190c2519069186e47540379152914718ec58547d1914601bc32184a302ba3d6c3e883a521d20f148b78f62914701bc451815d1e89228e03788a307c6057452480791ec2240e00081d31fb6240c56c81af02d60e4c34487710c3a42a2524ca5d1a4e3f6a451c06f0c8605747b0815d1e560f8c251807902ba000423e839b1fc61fe472f903d048a0934450cf051ec919466148aa301b62c82321c15d14cd072e8dc903c82bb072c321815d09461944648845d1cc519464508651114619440e5864302ba128c7be877321263e143018f808ca3190c0ae85430c821942451c8a10c0e072c321815b02ba128c52484ef090617fc84588a29143072c321815d094622843018601149e3d24874903e949f072c321815b02ba128c8db8feb0c72430a450c1cb02ba22847aa84ef149a3d242048e5c9143072c321815b02ba22842778a4d1fd610247348ce71fb51d8e33386850ea5194645191c0839719440e58dc90c8519460ae81cb09461d8c3288a4f1eaa1dcc7a64a4f8c063b9c3178f508ec718043b18651839605741f180010946190c6488ee70c5e0e6c73586511c5524ce3b890a8855b00048b589028397072c0ae83dd05aa0ab40ca8643094601e406c800120d230dc42a91d5046a09140b68933149e3e54856877314df180c7d14a4f87c6000423e839b149e3c147cc87731f59293e3018f051f4d24ce0c18e23088e38020e5c1cb126600040ae864309463d341e283a510f6220443e87dd0ff241448e0853107fa100472e810d00662e7481e4933839618043b1cf55000205741f19069085a190c25184ef149a120c6b78e8f080222ac222843f07fa3fa470a855120ca060c18583bf1dad072e00080d902ba01e41f1864315e2128c117847d073641a43b1916b12660f141d2887d20a2470429883fd23c2240c734842b039604342f483d51515240e4168ad88ec705741f18643094601e41178601120613bc5268483080222a43f8876303a61d0456c47639cd238843b1903c92673fcc32149038c8622860ad8da4905b074c376c7710cd1190e41686430dda05742518f29236e1904797482d8c861bb40ae84a3105a1dcc86986031e7520b60ae84a3186e190c3768f2923aa24cc79946ed82ba091c37684a3105a0f141d288810fa2215c4818f48905b0574123882d0dda128c45084ef149a120c8bb88a911660efc3f8885712062a12450ca4911423d343008f5494933df447bc6011f0920b6251882f105a1fdc82b9015011247648e046ed82ba091c2518c371fc620bc42a87f9046a022416a80df1bf5190e0ae84a311ee1dcc37686431e5e3ccc87489338bfe3cda47bc6ed0c8605742518f2f1e761f4430083a510ff0f1479946ed8c860f8c0ae84a3000241a437686e109de29342418401115a22a41fe88090fe214c443f83dd1e6a3a342238e5690ff394481e906104960b1486e8f388ddb05741ee864309461bb479d8f350c06395a376c00102ba0f8c321847d094601e41cd8f3b1ca2180479983c5074a22043fc903d048a092c7828f388c8729240ae453990aa472a1cfc6390a7105761cf84ef02ba336447c8ba3115622a47f48ff70c8637a41e2803f07c24192321c15d19b22e8c31c85ff1be90e7e0ae8e8b19b20b2631c8ba282bb08bc06c83e3073e057437084ef10fe0b243218e1305aa37a41e287731b92126452f87710dda1b7436b828104de09a4394908f132614b460a88f701791dce1e2871389de45da321c87f073e17fc70990931be90b260ae84ef073e384c321863b1bea3acc25082c88c87371c759415d873e057472a90990ce23a2a1cfc64310fe0f8c1cf86e100020e6c30290db0ca3111c0fc83fb07fe012c0d7855108ea4592321c87f07c61c4c321839f09de1b84000839b0bfe37d43179039202a414486d84870a620ff48f083ff088a194416282f5046a47c4122875302de1dcc8b2487f82ba3952389ceb30c860e7c2778dc70c5e12846fa82c98002282416490da8c87297c0ca815d0e26190a383c49922ed190e1f1839f09de057411780010e0e1284504840107fa39540e9912b03610e7e0ae8def045e190c52f86011c8a37a472a83c5237e0e7c30488cd11de3acc0b88c6902da103c1398e388c87065432286430e271af483846438c8639521cfc4a1000218bc8df90731fee14c443f839e8e0f29bc321c06515b105760ae864314be16065408e1282bb190c0ad815d0dc21c1c30290db000207e4223858100951c1e1f18ddd02ba13bc3218001073617fc52f8df50c5e0e2c38990510ee6121c29883fd23c210aa0aec6431bba3a2c6f786011bd2297c1e291bf0d3a18bc30488ef02ba03ba321c3e30c8630842778a4f0ee224cc24c86dd0dae09143838e1305aa08d44288855199e415c37484870f0e3572499c3e30ee200047f18a09106210041fd86670cda) (ReplayFast.packedGroup 6 0x5641c98157001a468c8f442a1837a404a06ec0dd00e2054c0ab82a109fe02e2225c41b075d0a8606e8071045e0e3c0a9838102ae33da0afc2c5137d03766c382a11996057c11785f5071e05541c485f90bde0e4c0ab844b00da01940ae84dd04f2180c30086b90e561f2c252824b01ba2fac5f48d4b1ab6354c305869d0766274c6ab86fb03151f2e2f785f509ba0e3c2fc83931a5234dc1d883b3077e0f6469890b9031605c43048d350df72b6420d906c88970a845728c210f96348a150cda102bf057c03688db02be01b46cc415f999618046c7822f0df6332c0ab815302be02dc15086010c060e3c0ac8393198600340b8818b00ca0004117815902a60e4c1c08d9b1a1218240238d95120607fa150c15902ae0efc0078cc282bf332c0a9815702be00045d3415f99960a04663822f0df60e3c0ac85f90726055c0af800d001e05c41df83d10316180c37f86b9054220b46ca8d9b0c12363a150c22f077e1bec2f3815902a60e242fc8393070241b418081ff0eaa011c3b8845103c20fec0b78401075209141198851109e23444778d951b1e366c31782a082bf332c66385f502b2054c2fc860107b234248d480470c06079c21682810bce17e422583af07de106c01482c5046e21440af8d951b1e33046cd4ccb845e332a663ccc711b6331c6ccc15302ae2e9c05b4cc7845e331c3008ccb8bea179c1c781530702055c28182990179331e0ac81570bf217d41ea800f199605746634ba78e0602e246dc5f50bce054c6cc47cb91b61264122815302ae02dc05c828109ca1f2a572c15302ae02dc5d380b881bb054c0aa8a6315ca037406d90588df7179c37d4d6f881a0714153419f8c82067a673cce7241a00046a0c38f02a60e040ab80b701721c0c14c4ce79986481c906815702b20034673800102ce17d42f3815302ae02e4089850299cf35fc905920f240e42ac1c7920d000206d40ac815307120e4c1c08157017213946b790b71a82190467390bf198600340078167077e090416281a1107a210c7f487e1101a0ef401983df20c1482e90591011a11483e17e8567005148360ac8153241a34240238695235148362f385f9089646a4684520980e24822905c5e7071217bc1c0920aa0db179c1c485ef070241b2905c3070ae200a2904c5e7071217bc1c0806f00da41b2903c3890726076a8f8c2c5048141b6180906c9b33055c6cc51e982b2055c00751d9899a134c18551c3857e47061118190a373163426e519ba2be1ca28cbc4d70db542660bd9099002945be2048ffa9e330bbc00b8f18a2d705b4868816ea2cb16d424651538efe1e142a6858f1fc5423e394908f0a4a124a8a4c8e111d144ae2c78752a2131ebc3e785bb091914862908527092543a61d983d49ad714741ea474d9d2a10dc74e46a58a36163c185435786ae02ea2edc32d0f01173603780ba86eb1d343d543678bb60dd41b385cd0cea1a946b58794843f087c34c50dd8ee21b62869c0eb028d432e2c8812081eb08940ed40f181ea03c400150c380020902856c21f035d3f9e0e6892182f605aa0bbc9211fce05da3f9c7dd0fe53b761318edca1270cbc184822321251a061118680a13308940b55093844a0032845c239091a3f8c04c9071816a04126ecc4c1092924fe157893e99bb0b5466e8a7892db1ab48584849894a432c81e4585855e28744b6909e841f1dc48ef87550b6a16142b641c9894a376487e903d01121b34107831d039221241b2428d851a095c11f506f8192078a2c8c09b013e1644093506ba2f61c4202ec05d030a0f4c00a503fa3b21212542c1f715093fce7bf8f6b081e398a7f5c4fd092d3f4e7e98f931dea151c7bd4fd39fa615142a08ef29fa73f4c7804fe380ee1252478c7db11e13f7e01081ae9f9f01dc27f8ae9852a02fa080c01d15d20402371c5850dc613727e5cd971eda3dd42528ec49b2f3f2c6cb8ec89f9712b42518f8e9e47437c2b74651894a194278dc001213d2ade55b86989e3301cc08083570485252e0e881b0915f0c34457486190c2252a2cbc597024d22be15188ae8127024c0924ee785da0bec3d54edda1ae090276bc5290e493afe36e86d70a520aec39446a98d523ace33586670662163c3c04eb1898a124a326c64d07f923c628d88f09d1705cc0b14e878b0a146c2d8830a9b4b36941d84e5788120faa722c4770ccd1c8e391852d017602e41ab82989bf7478487b83fe9beb0abc15a86d8995718e46554ddd91f2429443a4da5876643ac24a4d6d85b23d5a6aec3b1075e146c8844d27838e059259cc21b1671329e0c19196994309cc0b646d1888e1b42214c17b08511a2e0a8868a8cfb1ee433e4a2f8c6a28ba315c7b30c55324e1ee8f1a841b1ed410647c58c7e1f120d1c63f0345029622c80a49923007c6534a8f803e2a3a61bc01d23351d863da8760985318cc6494c2182ae055404e8d22982b007c0108eec967304241ad8202950b07c41844a5d84460cc40f04a4f86460c02524c7710ea51f4631d89630f9a29e222ec4a108b91b2e16286c1803206c222ec02104923b74156c8b311021b020aec15d0d960ab422e84a31bc61dcc83d42ad8bfe0ab40ae907f0d96057476d907b0d9f13bc1cec639086e17f455c888919c20e745ab46cb8c02180c156815d158a378c83f8edb078a18e45df4643865a09e2156c15d055a))) (q (ReplayFast.packedGroup 6 0x6c32a523d897e0c2a6edcddb18b9407e252824d203d1c5610887149c231d3c708410b887212642b38d05171a0bf488682450112042c8384501887201d49078c9089f313e4280830aa47718041ec5239887e0fea91bc07109ee034405d5235819202da6abc63d1aad48ce2068df2a4630994089522f84ca08fa916c15d1c3948ae1308112a45312843b9522784c248961208c21047d488e2d88570a44318fc80b521f80ee00a2432c17d02d50c3612a8004853704ac27280be84630c34118829b10ca0b7a3b5c76b1ba212c249fc321127d48762d984690615486e0e6830906a60d740d94be9843a0e341bf8be8a4330dec1c381fca42f103c0e2865ca42b0bec909c24123da090a27ac4950926152c27a830aa42312f43db520f8aca105420c801f098e12e418591270b820e42893c10902060c94893520d803e482e2b2864c856b0ad437c89938c3e264a904c46f061535ee3848d7aa40f06f40cf51ed855e37dc717915d000947a611c8d2ea3c700748ecc1d302b206c40d791d182de446410e90b681d703ac056809ca2931c246d391490c2d473e5428d8aa353007c1fe51a3950a06ba2cac41b0bdd049e48d859502de0cac093518d89fa0c2a706c3c51c1911e60648478a2ff008432a44798026003423c83d484ef032424a8493013e027427e832b0b1609dc15b8cc68f77005c00e87baa2f714c47fd5171870e0e3413b516b8192027404f811d01d609dc15780b6a2b33fdc8028c2898bf317c04e51558ac612527e7c4c9092523c624688f11fc521ce037887322fe3f3a8a8c40d054d450e0398241239e0012270c01d221a161427050cb8b4a432a41cc2b10611051e0a3883380da450a38ac189004a20ca313c22b0c4e32ba305c29d0511030e0a7857d00fa030a0bbc60b02ee1c523ecc8130c1a20e23ebc5ad0cf61f5a052c0a5068e1f62727c2f10eb60d641214e43868616ac09b4517853e145c062427d860a09f41a781ae8eff1dfc19891549c8339047218e4ea29f12fc1d9513f8cce478c3354cdf8a3a0c2a1bbc327061102ae8c580ab1db900a60148d5486e7337c1b98377196b32d489f47e98fd21f4c6f288cb06e60312191c32306120bd40f0514d89922afa1b0c31f06c144be2d484571149441e0a685831b820d92314c22b0c52442a87bc6251325087e116821ea1d70f341d843c78c1a0f1a86bd027109d367e2c9865f1b3e1274215459b858e0a62105c20b00ad116e0a5845b21a913ce23f859b09e543562d581a6a1a311d403150cb8dce1e4a5ecc7b917b120462d3881086eb0d4c1ba4edd88ce3b7285fc3450f2542e627d84968e571cac0c6819104462fe285bc321069e0c222fdd07d23d617ec22550b389720c2a856c569225d15d60e285750e720682855c46b0615426e7d382491ec51f663ec8136a127385c71282491c1d384624486dc9497292c708508b8b7a140a836c5bd016d41ae69b83b0998b33140b2435786ae051a435c86b022d38ee1268e3aa00315441fe4ebb9d76091c78a4ff990863f6e40680e68b3b167422a83df087539fe7218e7f05aa393a721c2db05ae390a38ac2ab0c161c5276ec21900ad3a1e1c3838d04f137ee0358da5898e352a6d0c567221a422c5c64d9b8002032404d832f2195035e05c80bf0a4e035a6ccc139017121ce7e784ff10e603f42464d95837a0592080c2e70201363e67b824e9b0f019406480b89aff0f241d74d75898a352a6aec385056e16426adc51b0a05355e2a0900c9a97352c2494d538002012a014c0291db9352e0148da4950b00a45424d418052357269bc02923b11a9601486a491e300a44784d35805237ea326c0290c99161601485849a6300a47434d29805241aa49fc029127d348e014916a9a1300a48494cf780523f6a658c02919611956014865499cf00a48f6412d805204b2214c0290851332e014917a998f00a48c64cc3805247421fac02907e9330601490ea984300a486b4beb8052426a5f4c02921a9168601485a0974f00a48684b098052453a574c02922992b96014915895b300a48a84579805215e2002c029000923fe01488fe912300a444847ed80521fb20d4c0290351145601485148bf700a42fd49d3805243da1ccc02907310c2e014830a861300a418449b9878a0e947fc83ec9207199c33688db844e442a449c63d0a8214d2445d10d05fa0a044494873852a090a429c01b161121460b5816d075e0ec4331862d0c02149436982bb0e4d20b60eb881d845605aa3e5c01b0a191f1e030881d21590ace0378ae881af0acc06b46fb876e2d5a311d0ef0ac600041ff45f9886e1cd22fac02b01cd17be00d91708bcf1024495456b8c7a222a1c9c1bd10a50e3e43b81bd0f8d0e2600f8102870301cc87f415983a605aa0abc6331371055617d824282230bec231410f8222043c43940dd894645da014c0dd00de00a45fa8d0882a718e4494402999861bec0ac8ce702de48240aa802902a6055c05b82391a8105660ac8d0883ff06fc686415982b2054c1c9838103fd05560ac815307260e040aa81ff1a11055606e85e702a605542f783890ada15ac88380171a110e266bf85f507020e3c1c48393216517d60a980dd02ae01bc05c84890c8214c42fa81590bf2330c8f4800d0c460f541d98401200224aa06ec0dd1ae907fe00d804700921a540ff46fb871e) (q (ReplayFast.packedGroup 6 0x296c53984b3868a1f5a003c30b0b321cb42e785d50a0e001c3b38931127243243e9805712f6494c4d94025a0b23ab47168a99134a00945d24207937642fc4c740ff8e820234524909d0ee21d54190866908e61b5c15d852d0a3e081c000823b01fe174493742078ee217843a0808d1492161c3aa805508fa081c17e8271a09215b2103c7710dae1c6c28f8722811b1d043b8866908e61b5c84e808d0b0e16d418587210e3645d2046c7410ee219a423982bb23be0c841a983090d621ab404686f11a5902362f0925480ab1dc433486d70c3201543ac87550de245d202ac7710dae19a430c805509ca1d04239909d040e09c429682c1011a1bc437c8a490b0e174a138c055040e02741a8834d09ca02f204ed09d04ca0c843b886d70cd218643a082bb06121ab404e8271149102762398587096603fc07b809c896749bc0008c5e840f42743b886d70cd20154272874108e612cc2c38207047208ec31384e50b99189e29685d3817e16dc18542078e8242743b886d70cd20c8430c805509ca0aec13a80930a5a081c2e8c6ad0b5b0c2449f8351017912d622b910686932bb45758af5063b168c22b831b8f6a441a103c473103a1ae2049c741213a1dc436b86690c3211cc15d87290c4e05aa02ac7410ee219a423986d7213a0aec259858700aa487447f830b0b6e18643948caf044208b40268e9680ab1d043b8866908e61b5c84e872100aa0e1c19086b90d0a1d5202ad09d0ee21b5c334809309661dc436b871b0a3e14a429687210a0a1d042c3866908e6427415d86450d7a1cb48ba8755124a0154184846d127e42dc35c83510ce20c6c6438c8917562f3c62689fb154631d46008b21063e081c2c183488637295c4e6831b155e2ac454689c5148e295454d8a6d14460c74103834988ae0a7c35f431b829a01f44f68a05140627dc3d98767225e24ea02ac2050456088411684b514ae01545d68a0316fa26c455782a9004a0c6c03e89e280ab1ed43b38937127224f445c87d3096201544e28a47147629540a7831d055222741a48ab080ab01f44f689d912b600942328054896b321c92b8c8917562dcc5e789fb15461ed418e82a9069236cc1b244b3857629248ef835306420c2435886ad04e31bc439485e11a59024e3b886690dae427415d8271096614140498a4923be0d4c18486b10de21ca2049c4b30b9e1724282909d04e201e43a087710cd211cc36b82bb0c8a1af43968587061616d42db85b10126321c5908c890ece24c430c90c90e521b84929409388e614142c3830b0aba16c42b085d50b9e1af4396850f0a26001c3b38937117212d41cd8422800f0aec62a8bad140643dc91d8093000e2abc38a89b089674274139827100f21d043b8866908e61b5c15d86450d7a1cb42d685990bc21e8c1cd88df077e43dc31286e10f36292473e85610b6e16c42d991f3247632bc15a8205044208b400691f70ba2174c25988b50faa432449d8767165e494c64f45d398022f3c6438c7519122dcc5d583450cf60c7414e8d5e8ba3174c2e88a57190e441c55145ada13a09cc132827100f21d043b8866908e61b5c15d86450d7a1cb4935858706161c8429685290a3e1c6c46f8abf22ea1d54936856d07e649bc33886ad0d1247cc73e8309066e0d442d689cd14af15f42bd8aae939b295c25845ad979e27346438b2119122dcc4fd8bab04120c742d682a91abd295e45a87d5219224ec3b38b2f14ae327a937c6b906fe1ad4180526d8b0e15a421151758ee219a4169868522e949ae84e82710ee219a436b82bb1492477c1a983090d5a1bc43d747a38e821dc433484730dae427415d85e124d629243d192550d620c22935c5df0e821dc433484730aba108a45bc8b7046936960348da4a28f18bc8a34b09879e0ec4293800e95d32b6420a841916122ba4488524180ee227c3e68895206218d40df8be4a2870a5427f8819091a0b740298601067d3f3e08885850f1906c600e82f906d2450c0d8425f84b2097c1844dab8ace10e45c682fd1b551c3613282411f9e132409880a32482162c38652698ac60fda679c41b19e6112a932c41b20fa14349324e37845e247412582491c6d46fe2068612a10f18bc8df869d210d499e2a290bb22f93fe63e282db1ff1407e80f8c17179949961d983af08d634da5e6cbcd21f9498e17a8308a4c310245de8b56920f09cc050460d8c1a241a92fc07b19ce0eca8b4c1f9003206bc868804a8c530564314916890a3060c1e88850a1870bec861909e91b71dc41d7874111b6199a430c0c9001d1e5e0008d7485131b9c1a2829f0f2e218414447978dce1e5a92ec4651189496e5358aa30dce2aaa92cc3f707f6007c2b749cd8296053c4e6525782a205344b442eb85d61d5292ac79b0f3e1ca41c686b8a08b0d1c3eb4e7d8456062a6ffc20900ad37f66ff83c51bf9357e3d98d5e8b4b168c2d28b70858314b4160872896971a143d74b4396860d141a08b4a90ff21fc7964d539aa602ea72dc24920891b2646786c88f2f0d143cb491d9cb6247473e525386961e4a58dc47b045a2c6a928c7ed0aba0db2927c5bb1491493643d9079136d492e3fc890ea49310541855247878a433206ec3c501b9014e23187050c06014a922c4c509291f2e3e5801b19ce10fc83e51c384e62fe465091c30db5490e12e8c42a483122407b80a2a47f) (ReplayFast.packedGroup 6 0x266c0a785a3034d0c4610b82a908ce32d211cc96515222a245468a93045a2a2a04ed09d0ee21b5c07e8cf90582027411c823b017508b623380f58b4604d204ec7710cce001c84e826506c6474c36b80fd19f20b7411783ef057609c40c487290a0a17842f885e91d7e0b042008329036a091432286bd0e5a1d6404e904b1bee15a40ed90bd01ea0dfc10280150f9e19c411682df1c0a0c445258461021a37f2230c165170e37f2188c311138225945488a89151a2a4c5458a5114ee053c15487b908ce168c2bd833b1fa90c4618e87b506c20c4425a8954863b27c403e8c50862324dc49c8de5120211844f780c7189d0b7e28482df12fe2d8c5af8b6116ba160c25942df85be14b423287b506c2441c49c890108c22dec2d18b6c85bf26144c0831d130d08b600a8311045a0b7c4bf8e0d0a3d08b670285ad00fa0f1c1168e0d0946373c77445ad9c16381c70691328623005428483110b5a1da42e6831314f916b62d68a92862324c449c886312020c44230881312c90c4618885ad9c1a3862284ca37146a258451c8a3b147e168c22b815107a902761b182dd045e062419486450e5a15b406c910d1b160d648f48399061219c421180f5040a0e6c00a85090a3e054416f8a37146a28e451d809d147d0b7e296848b063e0d84498893910c6240416f846100fa275216fcb59168e0cec16f452d96ee2df45b78b810afa12ca28fc961129e260c4c3807d0a5914267028509029e16b42e887b9096a259c4b2897112d225ac2d1851e896b01f44d489a5135a26642d184b48ba325bc03e89aa8b5b0aa406287fb0ffa20044318c09120211841888555153e0ed4556455586ca01f4645431198322f241888a908a1308b41e344b38b4619f21e3c95b129a255c4aa831d12b908b61e38a01140e27244fe89f913de1ed42bd83650b46302411643c788ce1a8c47d890510c6219c1e389e513b62704188c33b06220b7a1f7c77101fa3afc84e86d705761ca433384b30eb20fbc17b44b384e21dc436b909d057603f439485e106a61a443d74271a13a1dc436b82bb000e199c07e8cf90e5217a42f0875514923afc259850906fe073c52782dd047609c228fc4570269142684e87710dae0aec00380fd19f21d5416083290b5912ce524856905ef0ec428440f781ee246a07ec7710cce427400383290dae0aec38d84b301fa0c243ce875514920bdc2c3851f211215b228fd09d0ee21b5c15d80070cce1c6c25980fd224a0ca4184879d0eaa0bdc48d8a490b0e48741a890b7127e0cdc37086450d7a1cb42cc85b10a5217442ea85550a0e147c0a6857d0ba6182c5a08ca90f72116486a460b8f661e4c4a48825114a116409b8b3a8ba72ffc64185d30f25155628385cd126243242578793026e1ed45168b3d0aaa2c7a2eac32905760c2419b86bd0baa173449890c9095e1e4c09b8b308bab2f545978c9f208a31ea07fc21901fd174619482bb06120cdc2e8829d0ba61e4c5558bd3191e323418f860b10be05345ec45d3928a217c30545d1980e2bbc5db904517f514a629485cf0f26250c4a48c09104a17345aa8ad31c862dba2e7cb7f170a2dc45c18a410a0e1ed42aac459220d14a65bc8acb168e41145b444b3882e1074185855d0f36292207ec007039e0dfc3b886d70e36199c84e80fd0842107c185879b0eaa29242b0808d0b6e293c11c802481fb1dc436b80fd06df1bc43aa41358a0e0f5207ec0fd026a001c111821b03ae1dc436b871b0dc2199c84e83290576191435e872d0de21be437b8a4900aa12cc2aa80f7243a036417e842304ea114c03c836f190e315464f8a570a1e18aa1b7c14b091628ec5468a9b14da2a8c5568a5515620a7428785ab068619e43b040fd826a1dc436b871b0cce191439686f10dee292402a84b30aaa03f407b921d08462cb458c8a2316622c3c5978b2108a61ee42d483498a1e441a09ac7710dae199c27284b30de2427400383290ee21b5c15d81d705fa09d403c843901b2088c10d871b0dc2199c32286bd0e5a292404985550ac203dc185921d0fda114c37c85290a0e04d41a4814b0b4e0f545ff8bbb208a304a1a4c349142d04d609a836f068a432c4a18c090b9a2c541da8b1c8b9b15ec3b3436f9682122c51641358a0e052c2d3834307aa04d428f84af0afa20441b788708a5314a42d385cd068604d4410882510be2524865860b16f11736535848b180914a6510848b164d0f563da857b07a912ce00381cf06fe1dc436b8a4f05ba12cc3788a488a1317a42f88422896f089c35c405580aa11c472244b38b0e15b42f1842287ab23146048766845b0544284925c8443177c2c38d2c840f0a741a0828683130d7400240ff853a1f6204ec7b50af61d9c2d184571b81024e3b887551492161c2db80fd0ad902362c385b10615015629483d4800f1dc433486d70c321d040468a490b0e42743b887550cd211cc36b82bb01fe1ca418586f90dee16dc0038025847602fa003c741011a29242c380ff243a1dc43348473061616dc36b909d05761ca46578221045a0134102837f0aba15842cc86f70df2180c37085310eaa0c841628055048a191435e872d012609d403c809d23e6108c060839b11be0efc01280070a5a147c2be84b7116a22fc864881b040e06245c78bb315b62ea42598b8a8a5b15ec25b8dd10ecd147e5508ac11456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbd41a8804d0046000a103c0ff06ca24c449c84af120208841a440f78b763452049c09d0bfe1dc438c809301ee052e52485bb1a5903de04987710dae427415d80070652199c04e87210e3204d407e80c5044a17fc063861f0c42030c30386450d7a1cb404685b10ea203dc229850308fa10e417b820704e203fc2be814b015a0b7c25888bf11762a5c4808221136a37fc5ed42df8a26143c4f840ff98a2322c60280ff1359052e0a686bd0afa0d1c10b814b120a1f54258850f17960b7c4cf43479676315c5ed8ca9068e143c3d990d4840f19142c18365126224dc49c84af10ba22e4480820704420d2425885c90a1e2f248c28b12869331dc5928e431805081e32280ad06a20c2410281cf0d4e293c117834917a2081c60143498962144c28789ee85ef1af417b80ad06a20c241028059153e2aec55e8a9112de2a9c4e485a90a1e15ec1b940598d4e23ec48288fd21920164604835f0b9a0d24138435f80ae25a21a4cac114e60d142d486750f290bde35e80f581ea0bdc138897115760b7c52d42f78ece17342e38aa71532294c0528a2081eb24c449c84af120203d4110c2170d4d03d654f8a711c86289a049c7710dae427415d80070652199c04e87210e3204d407e80c5044a17fc06386070c8a1af4396822101ea114c2f184171a5a1d4407b80930692496c2e6893912020bdc44882050d4e2af453886e715590d263b886670dae02743908719026a03f484e82bb000e0ca406282250bfe03d420b85e31a5a088432286bd0916036417bc56d00e2439a049c7710cce1b5c04e87210e3204d407e909d0576001c19482250bfe024c0268ea08237362c2b640f58ee21b5c333809d0e421c6409a830b0236157407a849d084503d63b886670236027438c81350dae1c84185855d0c3e03d446f842281eb1dc4333809d0e3204d436b87210616427415d82390bfe031c07a411b8ee2199c36b809d0e421c6409a830b0472187c08d83b10845046e52487710cce1b5c04e87210e3204d484e82bb0bfe031c08d8d34847317fc1ed85b71491089623a822500c601841858309093a108c0a28e46844342743b886d70576001c062809d0e3217fc063861f0cce1c8409a80fd0c42030c322827104720c2c2cc8220847319143b886670dae02743908719026a03f484e80070c42030c30f82bb0bfe031c06282710c0e178c20b8d2d01261d441168c9717b6303459d8ca90dce4112116c239045a0b7e33c80aa84e3312c5ff89a701fe31f2110c09d0ee21b5c30f822118ae0ed464b42218ee21b5c04e87190c3e199c390813501fa188406186070c8a0ec41104239933e0ed44d84221842e052c47d88a7044208b65ea83b51795088622c867908760f7421141a78eb216d43aa414b88b21a9a09ac5ff044103f6234921d13a62922061c7710dae027439087190c0e199c84e800706520aec32286bd0e5a03f42ff861f018e08840a587551492031407b808d08a611d409a80ad06a20c2410281a7045a2ddc5c28b6316aa28fc4eb87b30a1e0a7c5b785a9018508b62e683611471069e49b89391bca24043538b6113aa145c5a9414b8c0e191439683db031216ec401830b0872114c23a891b026b04d42e3814b11fa30243b38b6f0b562b4a0a5c14b0b5626044c48b6c82972b444648ac2826b04d451b8b5d13022db45b48b6f0b06143c3454135829604d45c08b49014a2b4a0a5cacb034e2d1a09ac14b0b9a0f54498850f095e2b1c8c28b4481fb02743b886d70c3e1dc436b809d0e421c64333909d057617fc063822101fa105c185855d14920ffc1ed811b800202fa07ec771213a1b5c15d809d0bfe181c33380070c8a1af4396809301fa114c23a811b0312052c09a8b6b159a2d7c5b98b7d0b5608b209ac1350b46169c5644135847204d45b783b516c508e65658b4716d2069e0528b748297052c0a88974823703f4229811b013a17fc0498771213a1b5c15d8719018e181c33380070c8a1af43968755018a03dc5a182390b4a14a40d387b504e21b9c5188b4f06922d42138c5cf16f108e65b58b7f16be2dcc5be8b7b06ce16a4116c50f07a903f604e85ff012603f43b886670e32088421141a7970a1b9c5aa40fd8ee2427436b82bb013a1c642ff80c701f9046e04e85ff01261dc433387190442427436b82bb018e34b42f1842301fb127446f80f5a0ee02f2049c09d0ee2199c1ed90430125031e8f48d2f069a0a62062c34f000902763b88667213a001c19486d70576191435e872d01fa1ca41608cf91d7e17c42f0850504e206241f7809d05ee2a3c48d8239018a031c16f867122521ebc1ac80bc818f0e648b090bc818b246c0d380f5029e031408d822d018e168c22b83d5062226d2063ca9f018e31f2188c14f0b460f5455d857d00fa0dca116caad192e031e063880506c9046e4d58aa71916321463b84650f6a046a062c2a91026241464080c481eb0f1c23280f5138627f44ff89fb13ea1ee408dc5a3220d03d623281510236281c50080f513f1046e23282150236204a0d3c91b034e0f1c4f589f113da27bc4f48151045908e611280610612006c1af804e834f053c48d8239034e0d7c8b682991aa5069e0d38c4f1332311c6288bc7161a1ee42c18310834f15f403e81a7133a315c6248bc916261ed4188c34708b5069e3dc83111316265c4bc8459068e) (q (ReplayFast.packedGroup 6 0x125a234c89f08d1023e16d863f0a8a023a312c40f0c49189e1218321047d189650c83a28c4318d40e28a7886cb155c1b2441d883a105c1854619821a182e59583a28bab1f8c45945d390ca0c222e8c01b083633cc8f583b321be1f2c26e45cf9aa226f438c45cd874e44ec43d82451fca309c68b45c984ca09022e3c165227620bc24c90051b5a3f8a2c1c65f1259117e0a68583227101f622f807c8b5b1dd436c45ab876246e41d74587803617bc42984470b0e066c02781410add169e03792148b4b3de42a08f6c83eb1f6c291830a800b07bc0fa8005216e1b022d1c4a319891666170832903590fbe23083ee8aff149416e457b89421c4a04cc099223d15ce26c8df88aab0304507453385c2006482d83088a5b0084478452982e2136228fd247204244b228bc917072900d60648861002608a401a818b06fa0adc869809a8a2718cc5c884070a65142603b837b070e0b9421d450780ee454c1968c428a0b18d4842450389de19ba171c25d05c513ce00f80750ca9136611c8478896b249c04f44b3a4324392253c4a1236d123e25383c30749122e04f847b8f1e026a091c1230b163762234c88118510dde1a7837688cb0cc433291fe88c30ac415b881888b738fc00b8e2a88b31c246da4449881a2c0a21dc2430eb2090419682af0611095e104830904ae0a2c11f4425a3c20ff420e830a8847111418543ef830a0c221eac75d0e010f1e16d87c51b9a1d121dac63501dd0e66221830a81bf18d406f4373849a228a1b8c1c5237d0bae2a18c3081bf129412681bf21fa0bac417882b0fee3f9404480df03410d9e81f80888147027c051806712350d962a5830a86c71b6436e85251a210d8600080ba86bf39fc7208e7305b239e21a5c425084e43842c6849c86930c2c26d8347883e0d16355866686870b5c3af88b6868301a4913429f84d61ffa056c5070159083e107800680ff0a7c03f433983a2486a19bc2bf0e550c7631e84d8862311cc6cf4301a16a05ba17bc5231ac1023618f808c85d712945e642df80ea4832161c635242d0aa603a920e851b0d3c69442898c7a2232143c06b0e19082e232820a84e3007c3dd423980d64842058c073016108c60368d98845b01a4146422588d635aa110c265232d0856170894a841301a492142078b12248a102c01922c5063631483ae8313393c775415197de3184007414f800207e402741358c823e1a062c27b0189046e0de81c71d5502ae1e280aa81ff103c51740fda0560924364884e804b0124224802481eb128c59f40c5831a0b0a061c77505d502b62b984f2814b111c547409d9c6e247471d8e5281270ce4118408d831e160c435407d8afe1ee43278dc10ed9018e47f849680b30d3c90c8300804b11041854007a13a001c01282270ee21b5c15d83290612024c49f835100fa016423d8619195e0b04892801300c501f600387710dae009411386251d7e180c8854059a13a1dc436b809d00fa1dc484e800706521b5c15d8025044e0c2404e809305ea023489286f700b102763b886d70c320092049c7710eaa1e743d08619011b1ae42f8872880fb180c67c82c10179016602c8151017901661948918804b427400383290ee21b5c15d86450d7a1cb4333809d0c0e1c64390813501fa188406185ff0c3e031c01287590eaa069c1ed81890f9e0c2c112833708a60164401847d0872246c07a8207029a024c03c807d02a20234056836506e20a7449c894712a5024e2be809304e2029425888b5117612bc48082211676390c60640a58b92143c58a8c57014a2f2a049c57d029a02b418f8365053a1dac49885c90a1e12bc5759185176901663b8909d0dae0aec04e87190bfe031c33381350e4200940d3830b082e1d6422987550f9e0dfc19b8007065203f40c4822507b6187c31080c30c0e1914396805902a209cc55f811b03b5016635e809300b2053c15480f5015a09c407f82df045a26d41888c96815b1ed418f8365127224f4480889d0442082410a898c80b30164046409381e2246a02cc059042a251c49c85cd06c2270a046c27113a2281c4ef85ab014901661e3895b0a0e2562012c771213a1b5c15d809d0e3217fc0638007012601e4046805907b60d4c665802523cd0166046909d0ee21b5c15d8007012601e43338329013a1c8438c813501fa031411285ff018e187c31080c30c0e1af40a8805908a60c2c11c80bc80b301e41b182bb018a191439680ad042e0162056c0ad042a08242e8895082a3004483b40ad815a05441a28a5882a30a740a88aad153e2af44e4867b0511054618e8815126d02b64f08c0300fa29c2046d09d0ee21b5c15d8007012601e43338363065202743908719026a03f406282250bfe031c30f86210186181c32286bd0e5a03dc524808d0b62114c20b85030872123c17b8ccb0612479c102822f068602b402c8151063a24c442e828713c201f46014287853a0d04143434597a201f44ee434186820d145ee4151953e2aec55e8a9112de2a9c52c89c90af616a428781510fd237fa18ec55506c2281a02cc7b900b208840a6890511fa30241b0827101fe0c7416f807d0afa44bc5064343809a03d41a1874d04e10d0e0a687b5063e0d944988939127a432448082210686227414e8c0f17fa2ee42d4905f0f290d0e1a18c0f06962bca1a1c34106860d1457042f7818a) (ReplayFast.packedGroup 6 0x102a1d6cab916ae100424c83ac92a70f4446a4951a0a247ba395c2450225173e31c86411e1513e627c8c448a27101c31985cf0932144c89d875d048a4682347d0110765167e0328bf486272fd47444285849213bc384908501de40e441f8e5b205e2cfc667883120a20a0c14283130932375474584870d1e167c6af46859dee3bfc7798f010c7a01dc2b88eb5049a1a1228ec0710e5508a60348ff1246a311401a851d211500d61148034929f0c7463687568b7b032462f4035a46a31142de80348ae301dc2638f1d05ba13dc27e85710bd630f42c583ad21020f624a6c0770e55252e21b82888e57131475892450e56488a4a4c4991bb5251e0328d78928b18f42778db6928724dc71f493d88122fda49dc409007d24de2049003172a2fda496c1bf080e24b23f3c2450fcd161617d8585048124b692085cd07d6249624c85311fc5248e0b88ca4923b18cc5f091590bf9246624c80068cff02dc33f80ba922f41446b448cd8192311491a906d2116461c2f88d4082c703bc5f08dbf1062233424c8a8302c524162508b3e91fb097c12048fb9b3a001a051c27317f2237c00580a291c7032403284d70766420404f832b219d2356652801301a216aa051c4d701460eca299c00503650ac609682ed0a6508a64308ca504520ac40c548c985f6083a462c261113922ee2db8d86917309146bc48b780e2131c13b48b580e2352a452c7971345227e064805c913b20646108d16911b099c889486b89de20fa433c1711af521962a68dd890c715742a8885f87621c661e7871890bb3d3c77c84e11f490ff61fe91e11a2520ae2938523001d20962158427098a12e469a8d2a8223399c73181111cdd20862d88cde903b10dc6e245a58b4a3daa1abc3570171205640a881d1f923c2240ec2d705aa3c9240acfb31f9a0b6c78946098c262914304481383a61b02408d0a5226d201612d83088efb074c18045978efa235425f8fe286670ccc2cb4803870e080a27ac4f50aae1252400c3f7073310f41cc447788ee112a21fc2d9046903b682591eb01da19aa211c43f084503b619880ec81af01c427e814101ad1ffe291851d05b91ff62ef85e109b90d0e12583428ff7000487747e9897e0d9418583fd0d0e000424b47d9897228923ebc3fb07fa10f41b247d580e2035a3e5c58d21651eee47f84908f731e54394838505763aba3cac6db0f2a1b5a3d9c48d05ba156c85947ad80ee484a3d1c4b906c90b3e1678783065a05ba3cac32d0f051e4e743878f865207823b6c10d1ff11dae0b7911919ad1da6113862c8ecf146c91e45a18446238a230d21308c20b841768ba70b411d862c486d68e5733f42c98d028e471d6407b87528e430ecc66083b08e330f2c18547158dce12fc93490ab075d077e0ef91ff03651c363f08fec8dcf106492446878b6216e41fb467b803648e2327c6870ccd145e20f83cb075d04463038e6d0222193c73285170c7218cc3208e6b1cd239740e98cf723c605641288e3f02e209142a19115093212941d983b11c7210841df8c5f2292002c3ae8d590d5a19a228bc1110c9e399459f81110c9e39942fe900509320ecc20088750cf5044673686e71ce21c340888e6500de145c27785fd20ae20fc47c8281221a38fa28bc6411cba138417d8e3f048613bc47c82810a2d1c367288e6d1cbe0924386807100ca01b47328e391c7e129480c82ea8e1b39b472880031c56116c00c8bf31cb91b9e736863d0bfa415c3738e5f022239942a0848509320ecc200831c8dcf39b431e8e510492376c24c83b3080222f433dce2b035638fa327ce6d0222397c1ee867b1ce218f48a587cd0c9e05c46bd83bf076212642638ddb049638e2327c16d02d6193c0da8e6903a629a472e467b9cda044472f83dd1bf619ec71c816d049605c4386866f9bb632646bd41118c0e01dc6fd8d4b1c7212643738ddb0c7a18cc7388e690cde0442386c6411cba01c4380cbf51c5519be33786f9a28639ba337c5631cc637ec364867b0cde1e343208e5c8d931314003466f8ac6398c2988dfb1c7239b4373866f0cf6394468b9003226a081c8c441119cce01dc35f8dfb1c7249147f184971cda126425c86e702223974364841b083e398c185864109f6376c737411180ee125c9228dfb0f1a45fc088867b0e0639ba364cdfb1c7201dc9228e6d0dce1b2473346e7848a093440c8d1718423942364c0771fc612649228e6d092e1afc1d781a907ee398c3208ddb09fe39ba35fc421229d1ac6209868b0d4f107c6bf46a3895a2cd2345c30b11fe3faa33ec27b132204441c2832d018d19ee7368e630cf639a4327867c8cf739b41228e390cf619f6736824512fa19f4342cbe1119e317424c8d4a8cfb09ec31c86411cd639744c882fb070e0cb42cc9199062e480233dc66f0c8239748ec8675803238aa337c0ef17c2215c4678c5d093210e46a58e3f00ee33dc72f8a9d1cb9193e1228e630c8a18cc5f088cf1b4e31743ae875f093239c43278e6107620ecc23891dd0cde38e42528e651fc61d646688e5e8cdf09143278e610c662f844678c5d09320ec41df8d7b02e2440c46683b308023f8446b8c691cd6369c3af8e7120f2099c6fd8e6510ea38fc8e785d91cb9193e3198be1119e317424c84ad080e475c71c8e6500d61eb2315c66b19960d541ac86988c53422427f849922f6))) (q (ReplayFast.packedGroup 6 0x285e15e8d5c933f00644cf49c580e227122cbc5070b2d283e20a83b2859f164c167425780de095a029c053091908860348220937f01dc4df40a381463282506c41b0cd9118603b8460940f10648a74a0580ca48d217bc58d05ed280e31e8d3c8b17162c5804a0180d248ba04cc32b0131172603485c893ff129480f45758c7a15d2087c14d021d031e15780c693fb00048b5427780ca09da1b4c24d095a02220d8c63d0c723eaa058c0b103620d541b449fb8a8e3b622a7c0750a9e37621b5d00906d527e6035800293ef1c7436d49f580ea443a4f8c01903650d163b8834493df150c34746cb836a1b2a4f6c1bd19b927ae7f08be11fca40c433e49e98c8220d20c3c499094a001c7e840d3830e034a4f2c4a12275278e2988a48903b18e440e47f3a07a1fcc7f649e18fea40e24efc401182d2776320893693b7091c5e08233036a215436087f7101a0b1481e8b9520c127660f98308830b03243f78257030a016c00649d7803225624eac5310129274e8c8810892cb10044b249d1803a0bfc6c58b39061d273617f91b51b1527262b38dab171a443417e8da10eb20abc13f87790a0d054e21b8152938b145c35f89c19a9612e434549bf826245342e482651c2126f60c587ea856b0e1c8b885908443088491782b511bd26ee5428c2506111e163aa85890f0926d6148830885370a0414d49b3993a0902424c24d10910d9e25184a11dc107c61238366839f0bec0e781f103591d9e24c8ae28353158c000909707fe1d9c20c849103520ec24d8c5b908a1188e311926909ee13f420e49ad8aba0ffa4d4c635167d269e00f8073000526966488d8b061e119485649a3888e45a42f7499fa1c60c24661905a933b092c4cdc4a5011126662008fec932f097c35686ec932301a490a498f8946211c156498d848a45024c5c06900052626035917e930f158c78e49858aba20023b3c4150b1a106c2b18767000220923b3c563248a43bc3b389838b7634aa4c0c70d0bf925fe0e38fec92fb03441ab497b84920b5481a49798dfe08f229cc82f0a71174600d92650ba125d63178af892e31574488496f8ac649a440086912255256e4738490929b01c48bf48af8f3e34aa3bdc63515f11a1600c81f9035d187e1428ef31286255c78045858a821a3a189c6851dfd0a1677985850626187c3bd89431dca3bbc14286330c823bb477d86031dfe3be456282471dc622cc6b492050932001c77e428582ba3bc4000872d17c240e481890151df6180c77f8d3f167e0a1456284991dfa091c8e5800702ca3bb40df8ef88c3f0c4c00085851de63b9465b883110ae187c77791cb1589187e7778ac51dda091c30f484d89ae001a189cef3129a1dec772884d06263bb2426cd430c823f843ee8fe51c7e20d40de91f5240e05cc0d0913506762134457494d86263b947798cad200a16140998eef086e250c1ce8ef10ce23bb402084011c7e228c0ab82491df2236c77e494388223bd22c2c22f07c616123c6c3bf20c916163c6815512b616123c6cef30f1a1904776478d9dca3f845f08fe520623bb433e8e3e8d0b180c77d467d837a2f9230fc8a31c7d1046342861f1de610443018c931dca3c0477d8eef2072405433e8ef11bf63ad4123823512de0b5c7764685a28610460388ef30266187c3bd8ee50d0a25344a18eef1de214742088efd1dda09243c6494d928619f2342cef30c3e1a144a1c63d1e011a1603b8ef312863bc430f8133129a3b943428efc8c3f187c03883128f1b40e43c6913492df32dc771831292d31324003477b82663bda367c6932331187e0998ef31dca187c3678eed0ef6180c7778efb1de201c46fd8eb5048e000c451845a8ef71b3c77b80711dda1dec7788d75082337ec3208be1119e10440de896922691dee3208be1119e40c4787877b1bf63c5420888771d6d1dee6ba8f0e8d1701c434546cf9dda190433ec0711285187e8a18ee502663bcc30f867d0d9e01dc776864117c23f844678fe51de210440de91350fce0682208cdfb1a9612647268e350822392a367c8a51de119f678b8f071bf6190475c867d1e422f8481888771c9119f603b86c9248a3c7c29892411c921034495461f80ee3bcc7768641128504ce77986010bfe04cc77f8efb1dea18e43678b3f1de2126424e8e088b9f00647f841338b9e17fc3008ef30c3e324c7728eff1df63c0421b914b040220c40f380710cfa3bc46fd81331d6a3bf487e81b512b606ba299c019056214cc68b47618ef6488a30fc5cf0bfe18047798ee51df618e43b08dfb1d6a187c7778be1048e40e481881650f1b40540da8e890d9608d23b0cefb086e18e4778867d9b8a38fa30fcfcf0f1a1e5c33e45cf9de625bc2e74133898a04cc9228eb10792187c3b0882092df17fc77d8eed086e01042008b671c11173e77985ff0c02173c7788efb0d9f3bfc3678ef48b9f3bcc0388ef10bfe173c4a1496b8e4e346c15d823e92d3092475d40cd91be135c03288e3076611c41ec85e9019a317a1cec639073911fe2a0863d0bfa403482b83bb1b710f7e1e28d4f07be41921cec437073a46dc23f900c92cf493401f44c38a9a130a2e3c409037a3f740d087e70b8d259621b80408bcb18f42f287c08d1f415424c868e92c32a546e689be92bb211c077495b80323a224acc58502a9255e21b8d5692ab339c36b440b886e) (q (ReplayFast.packedGroup 6 0x151c04a474980e22fba2dcc1a922fd13b600e85b883d707ac07184ed1d19186600e8cd480bf11bc02f45b980ea482a27ac071004219342a5855703820fea1d5c021155e47ac286841b09ea152c1fd84b9079a0eaa1c8c0750aca0e448f084510b72125a280c071098a49147588a07141e155c27b830a89db00643e441eb8a0207ac276423f871a0a2c11f45e589422be22e5c40f0c3114fe00c90e305fe362c09c8cc3016e032c8c945019e6e140445b84ec8a033cb427685011e6214fc1648f2e8a7f01b430f450189da038c55d853f1e623cd446e8e510fee431c72a8065021a3a3470785011e72289c4cd4501800201ec4d685010ad70ec44318419079e2af229fcf311576290c79e8e511e6a395486382d915ce151453e90390d6e3ce2280c00121f2111492f44ed9d1a2fd407140ed81da11dc22843df80420dec1c3820321d90a1e1cb88d3054d0a0e38d89548203007409c888f153204048c842318a8a0b6463940e381c601c40718ae103d7057479841e994024534057828681c73cdc0718f28838312ec3db40e395c2038c21b8a591ca1052e24b849502961c8c2c789ca82431e242a385e481c73cbc7468ae10462006c91f904d07be038c8a187a71e763cf43c4863b02420b147288ee51d7a23c429881c08243345c7288ee51d7a043416d8121150d038e118801b209a0f7c91f8f2b1e7a038c16b908915a21264298854b0aae39447728ebd0ef6418c79a8a2709760fea071cf3d01c63cea0e0c74921464182071c2d70c7613b46e98dbd12c61cdc6b28d671ca23b9475e81eb03d2203414187cd0a7e043407181a1026e070466d43df8036159409c91271c610c961928306853713bc81c85fd20a222241ef848684633cdc7988f2904622a741ee8e0f0a020a6c30f81530a861e5c44a889b02260a5401d87f11016091416280e91e5a04ac50280b71d7a030425180868537140454e823105362d94746429b9e5a3a3421b81390f820a6c4bb82b309ca15ac79e429b915a2b22118cf29153a18e421b83dd0462187c0a985431136202c79582d50b96220c12fc29b01d108c62808e0f153a3cb412f8e8d019223d431c8437027208c45028f3509ca45cc2b58dc711063cf44f18f3884bf140454e8f2d0c722b8a11fc25f047d2a7654e8f2e95c72e6c75e4ae18a023cb23e0d0790f8214c444782fd1e62150479e4adba09e0ef2564cebd1e76128c6b445018a023cda2f6c531217114067948ac9086e14042f6863b0bfa010404a8889080214c42468ad3875e139467145ed8bda3caa568c4ff092d2b3627d830a916f01bc7954501959217b42808e0f1e622b2c30f81530a86226c4058f2b0f2e0a5401d82c501d204ac5028acd1ca11e5e31d843721e23cea2f2c2db0bc917b679485ed0a022b442088e0f045e1e5c5698ebc8f2f01c40018797116d2b4e03880030f2e28c479c4ad18bda440474645ed9e623ca42f68ac8959b418475e45ed8a0217b430f8acb83563a322f6c4370c7617b2564c5011e5d2b1e0da86ec9583106c6b986b10bc61c5255ec01b08460ffa4d6c4cb09a2339c21189ac939f0ec44c986da8fa30b642a290608cb3273c3af86588a033cdc28087d1155e2b023e8cf35157a3cac7948e51038a20cc3e88ee48a0314047468ac380364132280cf290a023cda560cabb15391406280863b07ba2a6c75e8f311e7240747ff82c505aa14c4772888f1d1928c651889628a0318ec1ee8a9b1d7a3ce480e82d705aa3cf42808ee4957f1adc8be4abd87ba08bc54d4abb80022ac62e885fa82430cac0904aaf8836340a556c4b900c52a8e010904c954310743eb4a9f8836145c35883b289eb008407684770d6912f61b284bd09e92a765f78e8c87f3100415342a98aca3f8c246851b003e12fc15483f887f7006c211841d07f52a6e54d8f2e87f3108c1fc4a9b9d1a3cac44cc01b1fe10b9e0de8d0e825310b4028889882070b9c09481029533007403380029517129454540a184e6028254ac40d063927c666189f09527102418e4a91836a44ea545c24b1bb52a0e122825094fb0b649334a1799ee2fd2011c16f03a6008a15ac2b5137a285c3f54a77821a151c7ed4a738496418a538c6390c663e7a536cd93210529ae47f8e4e94d3151c16d906094b706fc3e241358c7e04d252cc4090081295e7f080ef1fca20c45ef8a9494ab19042048bf7124a400a351c24d0d45171e32085c694a707140e38f288e2f2f8438b903894a3471c89a4a4b9efe18e47cf4a4783623e0431b8f86948b3de431b8f7294573fd43188e32944f289c1238a2a94833d9472f8ec310ee3caa401c409117909f60108fdf1c5e0d3c401827c947f06a487747a7a30245943d34a3b8aca007c4784a37848e10fa51ac2d9203528c642b8a9c945f091c7634a2da0e2090a515c24b1e71289e75e82491da11a060b691c102dd06360e9818d02b219a411590a0814302840b6868102dd25266a582451291159e2b38d0505fa44348b9875a88bf117c4e44a25926e38aa511cd931be51fa6320863d1ead141e42a884305ae2e7a22fcba10ace0bf42838758863f0c7c22f471589721c52358c4b90fd10d2e03886b0855711cc1a54177855605da4b7c96f1ae524b6320892c9443106c75940ed883603b21e3c63f078d10ee727843a94330934599460d842e1832075c00101d5) (ReplayFast.packedGroup 6 0x2e5452e836f15a10d762ff860304c605bc0b6835902fe16821acc16f02da1a041c28d18842b0bec267878502aa0db410a830d0f5d05561ac835d1e360552186c2fb099e1e1434990c3035a09540e6830c899f096c0e891fa861b247c184421585f62cac0008215143a427c3c284cf061a25e2595cb2b0dfe0552149c2f105252eee2bb856d0bc616cc55b4bb98a8603a25d6cba902de05b42d0cd190b420dec2cd823c8e530bc45d6452585e2247a176c26304a23f9c5d4816f03a205e4184852505da463c3944bb782de05b434082bf02f1017e0e98fe7175229d40b7825b21622e2c02f82ed03ee2d325dac255051604625d6c06f17592ece8c38d5b07612eb6148824297572aec0144783875e041c1d945258bd214943c191d293a72c24293909900c104ee09d89d2975309548894ba584aa06040b64b9f8c821612149c29304852e560b785a102d90db63fe836d07652e4e4908308924b2be449288588aeb10345f08fe1200623bc7f28574843f110410f4acd8a8e0b6c831496d83ae25b2535c89d04aa096c03b8d4b097212fc8de8309199620b4335841f1599288644e825504b601dc6a584b90d4e29ac2e9461b953e288422586a9105a186c8854b91836a0c025c7c4090c7a28525c6c63d0a8e402a234c4690fc611225c5c3091996248210fc1f3043e01325c3c07705220bc4121468d9fc20b6c2a3868d117913ee27e87b280a70a4c27d8052970b0a442314b83836a3fb22b5c01b00f615e44d6856a8f2729643c7c3b307620f3c373476990a2060c53a8d8d07a212743c9878f0da61da25bfc85116fd25462a28950970341848608e7a9123224455e4b7f830629d41e891030e1e00425bec40106012dee82b85078c7e141a5bccd5902d506a60d48d7516ef2b0438ac1a90e2a4552354c41b19e61aa422583b307b211dc7594b75884213441d949d983f627625b9c79f06912dc620d857890231024251881116852dbe2b18882920f33bc67a90f881f7413444184ff120e03ec6c34b6d82d6440c387800c920f220c84484ff11761c2a25ec06b09791ae687c8ab708e61a62133c26717f204c4483832f23e5099e09880f1120d032e13380ca85e7007454282f28bb7330c184813f008d0a5e06482970b2204ec05b405f8d7242842f585db2279011e00c804f00be011a179c1b305e606ba5b5d04d003e366a5b4c0ef0f9a47c40d04b63a07203bc80a87cd173d179e89190050bcd2b36566806286df088c0f08a5d0b420dbc2d64b618a62220a483c06b0992241a3cecc33111a1e7454282f50f422d343c2491f8f421e122f3c409123e179a5afc15d049d0c8e19189f096bb01941398d792385045603280c90cfe04523cecc331fce223418444cf85ea1e743c24337994209cc3b880070db2133c84883368f0b1e143ad485f9e3a156426184c710bd2d663208bec94b3178452c4b5196a22d4a5aac40d1be12d4e26b80a323852d4626b88df194209cc6b145d39996174a5a7d1db02de246c81249159406245421f4005800a06ba5a4cc0b07cd032e065809e968f06ac7794b459066238a27ccb2f09f12cce2db8b3289f3145c27c4b438a8224aa5a0d00520ae24ac636913692a7060c4a94b3d98823bca59dc40d11792ce62218b35950a1a62269ca6d075e0ecc269871894db106420a871920d50bce0e682f3061104060368100935b006c4d6453f80da14fa1a5c39b14d906160328184863f1ed418f42178d7e0d2a0bbc21702ed014e029881885071784141482580ca42020e4c24d039118a603886288b1b1634412415f8a5a1eb4298815e966716c46c34b3180d22562597c42109a60eca464c4e111912cb61ee85310a860a1417f8c711b152cae17d89b29057413441591b8964f110c48846a988361aa41d948fd849610fa19fc7710eaa1e8447e405385ba0cfc0294b21955e106c1d98eb308ee1ac258fc63500ee2552054c81908c6091416280a894af06fc0378a56896f412c23b84b695ab103456a4985930a1c6258ecdd718891c8e3918499183528fe31e8ba29363071c312498382e236ba4adc5bf08a226c44ad4715897e158c51f89830e292c660388d7495eb145c2258cf3083612dc57a90e90eee041a2fdc01f0bf5168e12385a2962b1264589c1b519892c3e2a3896185b6258225ec4bd0c992c36035824e940f18fc5034b03836a0b148194b018a8e4182173c2d705cd2bf6896924b1971097e01085fa846f0b642a2919504be08da57ac5170ee212da579c41b19212bbe1258b9295db091c575c007041e12641628afc95c7150c424498f8042263a1c3c3870b2120de81c82d5106d0da6086836895c301c491f426b84d64372568cd2f0479162e1998cd30b161d62564c63512a92af60038771034e339a54ed1471e2226da50fc43702ad0d9e2988a1e830f12640038367030e3b7a543c5311979135600384cf09aa0fec52cc55d157912de50684b72095290e20085312129010e0df8042946745f488287c4940f0b5c01c49eb8c7e27aa500c4091125278e2028fec932b401482b8994933713bc06e476d837a1db24bbc1bd0f89258e0de8a7892ab06fc52b48f58bd617c426e48d3999619aa45bc94f1e79220e0388ad08f93129451947c18a8e04221c8c01d0721042672b911120c1040e00e8103021108fe1be823e8f4f0434204860a8f2f)))) (q (q (ReplayFast.packedGroup 6 0x24421b4c1031eb22a8c7618f67039203d47ae802101de1f8c3fc83691ec201c43268e5f0aca103c0e38fed1ddd0da672f8e91035613d477783691ec9040e0e4810300420e4638b8247209a3b3a081c1c902060e44010895d075737bc001439195460eac1c8902c875717f4444873d167e14c424c8911085a1e341d8410382b6040c0e4802115461c5c1228247144e3b147668e39046325d420781c7093237ac68640ed804241f42868ac1155e0eac076410380420724118926502061c5c1c8c15b048e289c2808ec884632a8c08181c901de20c4118895b04fb3a5c1c8827d036a059415bc2471d0908c655181c901de20c4118885702b6040c01083d721c60adc32a85631dc624442df8a26856f387415b8f8e87af056c1eb84f51f5e289c21f81ab1df90f5e7c98ec9146e469477a82c5055b30dc8c9423184921efc817410395460724081802112ba3a12081caa30392040c23e85d08207008411881030042257476988fb0f2908c64ae8ece8207040c7bc8f77046204e60d58ef0820700840ae895d1daa3b4c118873d1d6a14c42a98139020507261eb8f671ec6467431b862f039225347ae41c99ec2397c0ad89a51dde00840ca847d209a2ac4761847d1ec23d642518d69055a22a43fc8831119e40f40e4824511410f5e2f083d714562f2c07bc5b901ed0f5e1eb894d0bc2056c55183d712b600844d28af121c639947648ef5021a17440ad8ec9048e387415b827b09be3f2c53142b782b6001c78287db09b6148c2938275056e004a4adc95b0b723a5a4adc0211d2e158c48891e112b50f5e2f08b2b07ae0eac5e443d78bc22a8c3ea87b7165629141eb86371f1a21540d587fa90ab091c51b88550fee32e427a8fa687af17845518b2b1f2606ac52287b7048e1f54010815b0ff62bc408684f51f5e09ec65c84ad0fea298c43e87db13960f5c5324bcb9f1a18bc7c54bc99f1a18dc7c947af8f5e18dc4fc8f8c8f5f27e47c945e18042056c55185e1145625444d28971147a14e4123898f021a1fdc4fb80891026126424e86048bc32a8c23e80210bc2143483e8abb23d61ebc2a88bc117de11425e3ce0513fe38925e0c41b0be211dc5078f2709b91ebe2f0847d15762fbc59545e182b62a8c23e8021176e269487187a3000e1dc478284990fb6136c12282750bc20df469687af0a6246bc3aa4bb7948a263c3db4b3982ba000a595ce9d15a318dc7514a3d947a3b3a4fbcf730c5e3dc24b8cefb0c5e3be24a8ce6b0c5e39a2409ce210c5e388a3fdcf010c6e3bea3eace710c6e39aa3dbcecf0c6e3b523d1c15b0042289c7e587950a72211c3fb82ad1cc240f477847959da21174762470b84ca35e2382c4471c8d1b46250801b0da119f6421882f0cf9022e3138243017e022c09f83068d730adc316442580360fec2a584248c3b214c2f78557082a1b9c3d187b68983422427f888301ae1f5409c870a88470914568435394920d4c8ef433987fa2f1a141c0070ee2158c35c84c1149234d437e87fa84d30b644a841ef95ca07440e68ad90832105401089bb04d2351c15f86db0996339c1cc8970829f17fc5728ad9082a2b7c0f781d1083200845db826923360ce459c814599ce1e52027cae503a2073456c8419082a18040a2861d059e0ff41418309009e1b9a026cae503a207346a4830915b2106420a814f19862cac6fb90d106a20134222842319ce43aa369d0f903ba152c21146b98e3612ec36b414595b210544d68b2704d227da027c02108460514661804e8c3b2b6420a82cf05062b940e881cd15d200845e083d904d20ec419c83090da6457438243779346214c223831703f23f9c16986b883df2b940e88ad9082a00841fe8339167206be673878e829f2fbc4298447033a053c791414983a62f244098019035e07bc66183770c3a05225e4c269030205a2115c1d302b2478c0b78d59045609bc1bf821d0dda0c145a64bc182de2f04340461d8c3a19a2595ca750306363424e83d11b062caa4c9c9930dad2f1e6658d01171527463d08b8a911f0bfc44789d097831c740bc4ba1859e1b72593c019164d2d8e16c80e696571b4c3164b27800a16360e68be902d512467f383fd000b0064002832383a20c8a002c00502dd0ff60bf8d4685573f9c0c18d8d16ce12741e886d3055618b207bc021212e158c48891e107fa1d642c684910ea61a4437e80f696133f9c7ef8e2f222e42dc0b7464395ca07340e88ad9083200845b88a590646033c584418d83a60944428818d2232190a0a7c5b7029d2c260bf871900251e4e0108ae5039a07444dd8ad90832033c0bf81e300260ea43c94ad18932271a3c9c793134524562ab8b268ed709142008914865b074c128876b223206b413c832d21f61a26344866894bb0a0491b49d3814a324454784150832110c1cc871913a61e3a030c061161125e603a8ef2923f0e34743868091a70b5c41cc64116c51e16131878517563c1400080288f0b098c3b886d91742083c178816d057e348a32fc74b0d31160e18486ad11a515b65d4806f0e5236445c5444d90a2181219acba91716332c172825b0ef20cd21aacba91b222e2c17887a11c9e0904121875521be0d54226856d0ffa16cc1d985830d31113686f851721fe158422687190d32197c1d74293975236441498b8a8b433a048d6915d10710dbe131816f02da) (q (ReplayFast.packedGroup 6 0x844a68bcb131e1b2a0e4c1030c0204040e4815b00422a8c4ae8ecd1d9638e403d8717038e289c7428613135a10120e4c1010042072437b8276839303bc01089890caa08c477182471d89040605681030202291c7c3860101de17f4407885720ae072413e8f7b088a000400e82371de511164ae878d1d8d09f607788570cfe10fc779801d0e2d07267be8f6b078a1dbc24c8e9500321c5c122824704923b1c7c181630db6386c0b8871b08f104060808103039218dc13e8607088909f6010827d0979135e419856e897b18dc01084bd1f2641345db44bd8faa18dc010847d09da1fec7518e290f5e1edc03884ff09ea276c52e88d884fb12dc28691eb083603b42c4856f186e497c3c041c9820200840e487170dbe008438b824704fa2a8c147c1ab1d0909f60108717048e40e482686148393056c010810303921c5c1248a27097a17ac2f185f107f63a7a0e4c10308fa008438b80ef048a20c40e484f504f9040651580ad051e144c2fe903920ae135c30c8f7b1f0e3bcc7e9810105b22afa26bc83309ad1b7e0ad86de89af00840ad87170492135c513859f1d3d135e12382452072135c30ac77f1d6a09a476a44d7804222c426b91570db9144e2899039202a1854779801d0e2e19fe123853e8c2b3e1c51b853f9bf63b1a289c15b00421404586867e851f28ac056853f051e144c30a801d0ded185607788570f523e1c7bf8ef302023df430a843e8f53008437bc7170cea091c0ad86cb0c2a1b7e8268a268d9741347664615848a2f84477908511a21a741e2876f0c2a184424c86de8ceb2ce47c44513851e144c118c02102b61c5c1238629046227e45134231804227e4118462993f23b32118c0210e2e091411886748a273df47f98d4e851f3dac010827792ba06c68268ec482033e1c7bf8a291f0502b60d880ad0a2609dc17f81011d3909de1478f8d04ee3dcc1ee8efb0c523e9c7358e9d15c6167c76746299df621347678aed1cd50a3e414827784ee3e34081853f1f2e0f1474e801921c618a41478efa8c533f5c7d380070932230229fc60102050a3e17f853f051e27c213bc2771d9e091c3654513815a040c0d88a711f3e144c7b986291f1a17f44ca86191df518a68448883098e14c482086748a273e7c5388103080e18a47c68b5b1f2e2e8c77d830f036a144c84d89e51f4d18a67cf840714e218a2056c103015a06c21abcaeb0c3d02b605684370c720f740ad83570bfa401449486f70c3d02b608a86e10c02056c21b863907ba42142fe8fe9200a1bdc30f815307da2d5c7b68d851b123e2420183c50ede02b41de46f780da27544474391838e46fa0e4d14d09921bdc36d41b1839206c474e8019072111163008f9c8393040c0d881c901de215c41885fd200a0f740ad81530c3e00748e589571daa167c75141c9836207241abc4451bf60ab62cf8e96839304547b6881d1cc904564ea8882820704540818f5b1ec60d5c7b087a9086e3d9c31c8ec303920eb47ae90f11dde3a4417f82ac83933d9c7b4894b1eba01c43df8f5912963d7421b863901de17f410088310392079c7488f650032403c87e47bf903a397a3d4c59f1d210d5e08a8f6302060d5c7ad43ad80e22fd47484357886e237480281571cbd045608183570f1a040c08a8bd706ae3dfc7c28a471d8e0eb47bd87a91ad2481424c80071f051ea645988470ddb006474a43ad86ae040c08a8bd71efe291c1d684e3938a386a1d6c3570206056c08a8a4713ea3bcc0388ec7048e2f5c7bf8f6b0296153474a801921c647f41d6827b1c363b1c7b58f83095a01c41238e63021a276c5318281246e138a1d6c007093212ec302868b0d5e3c9c376840115210d5e0818115148e29c431c83ad1d9e045431c87a884ef01940ad8969098627d484d8dfb04723dcc34585e31c46032413b859f06ae331c735849902e2102457b43ad9f520eb47c687bf105320a47b943ad9d3a006442388b31ad248141d64829938a388a3dfc2470d963e342518e9d1ad2006442546cb93ea3bec7358cbb14360eb648c8fa68393401421b88292489045608a81c91da6167c75041c9822a091c077883110ae059411a86cb1d41045608181c9075a04543d4c59f1d39045608a878d8b3e3a5208ac4370b3e17f444481151d3e37ec46f878d1d2d045607788571062092465181650e2e0a040da801d022a38021d6c3ad0c9b3b3c12385e181de20c40b281b510ae08d416286c11d390eb62f0864d09de17f4444843719c20efc1d645e181de20c422285e08f2b38ac0ab8e9a888b11143bfcec9048e1c5c380c0191d2d111622286748cff289c38b444580e217f480280ef10ae20c43fc815b136e10046818a271b6208d40b2871705020b140da802b003a00640d6867f22623a120e4c1030392111432687011d8a091c077883102ca06d442b8235058a1b047494701903a19d671c82470cea1c5a326c0ef10621786763824702ca16fe0da855381de215c11a82c50d823a52291cec701ea3daa0e4c103039211167c08f731cd60da62fe912324c10726032836900ca07221b4cbf51d2507260e4881d0e0107265fa8e948207040c0e48f6706d22a8c29184451eb9148e0ad8ec31ec63d9c01085b90a0203b47b48f6504f61dfc7b08789049a1d7c3d48bf0888b13bc59f84990bfa415c2438e911c2e14c41ebc78f088a) (ReplayFast.packedGroup 6 0xd9e17f83171d210c6e4a28f9c84ef09dc18d83619e960d5e74b81f183f20c5c0f88586863707647b682770bfe3e2474b85ef0036100401f8d4f110218d431f87f91f163e4c26a80a5000e3c147648e65131a3bd213bcf6d0bfe3e241e28f7b1d2e09dc7a5868500320c5c0da82c5209a3b2418d8f5d01623bd43d38e64863706d45ad8f8b03a6469c79842778bfe3e241b08f7a83b3076413b8f6d1f1e0c6c7bd85ff1f120d5c7a583618c82353c2048e6486af17fc7c48e9716b63e2c3428019062e06d40e982c51e6240dc4c58f5c863709dc0ec827d80f230745f78e9684ef076413b827d1e8e180c7bb831b1ed62b0c749431b89de19042fe90571d2623e45b28ef084fb413400c8e9284ef17fc13b827d02ba0c6c9148bf51d310c6e0ae860317ea3a8213ec15d17ea3a7a13bc15d04ee3d4c74f8bef21fe3e0c5d88efc84ef057430185ff094209dc7cd8f4d167e190413dcf7d17de3a6213bc60324523d5491483c50942180c6df86411f0a1b447504205a0da0d820ecc6030bfe08147e5827b03b23b447648ecb1da62acc48b887c83b317fc301820504f63f2c0ec8f991f5a1dcc7c741d98bfe180c102827b1f9609dc7c88f890e120f149238dbf10f221f446888e10c22185c62e86c70c8e05c4122824b1f1605a47ae81d903ae2ed44da811884ef17fc301820504f63f2c30185ff04ee399c7cd84ef149a10247be86d11d3109de3018ab310fa41446b48e6f11c222043fc815d04fa09dc164c1ab1d4109f6122824b244a3d9a13dcfcb1eea3ddc7628f6d1ede1c2490284ef115622a455c8ccf119e0e546ea8c5d15de1b1c70c8281048a3d643979113047a3de40b7816d04eb0bc45d342058c0617fc7e582051e5a3dd47bb8ec51eda3dbc135c24d20324812102c5ff0c0609ec2ff860304ea3f2c1028f991f5a266c7c742058c0617fc1028f911e623e24384824d13ce491a102c6030bfe09ac79982051e7509ae30185ff0c9209ac7338f9b1f2a13bc5268401081227fc7be8531235109ae12686030bfe0f14923857b198a220473781bd1eaa02c400e884704d509d67e585ff0c0609d47308f2d1eea3b147788f6d15c621247b5853110a63a4a13ac27504f73b447648ecb24523b4a13ac275078a0e94440887d0ff24144470827b1f5a35a47c7427b84f644b413b8e6e84f7289c1268ee51e623f5c54d4277a25a32e477f42759dee3e247cc8e671e663e6c902824d218a32e2135cf591eba3b0c7b3899b1ebd08165599067240907c601085ef088e214c0fc86850ea21a6402586631635072605681ea809f37dc10d89110832106c8d8875b0eb21a5c8ad8bc308ca013c10141c38c0639aa081ca8114f63ad2080ce9d1d36184c74c40ad81123d8c0568f5b075a3d7430c82c91ddd03b60448f59015a3d6c7b181030c023d7c4b384091cbd03163008f5e815b022470b80ad01123d8c08180c501da3d842e8825e81db00840768f650bee20c48268ec315fe397a076c6011ebe397c0e38c35004243e40ee85b324bd031605680891ec6040c2dc80ed0a023da47b086011eca1d7c7af908708023a443ec86d2815b02b40448e5f1eb20084081815b018a3d748268ec30202128c7b284a71b5209348ce87f9134a4482080c6011ebe3d747ac8ec304ea128c8ce876e818b397c7ac802102b618042768f5f1dde0f1474889f9211213d4761827b15e2239c47281f51eca09340868a60815b040c30080891ec63d843178f591ebe1a741e289b11cbd022608180ad01123e0401080c5020218040e180ed24ca2bd471141c38206031405680891f0204043008f73129a3e3422e8aa304ea3e9a080c0c5015a02247c0802102023dcc8f5841b01da143493285311f1a3b3c4ff925f1f4d04060448fab015a3e040628e6b15463b3c12385e1131e3e3459584ed10aa3bea062c0ad01123e040108f9f0202070c0628ecf048e14e43f087f702b639ac4d281c71df63fb4636903c83873dcc5518ecf129a263c7c641019456022432680c5815a02245518f80811302b4081815b0202072432280c503e218047be878d1d8e138c7bd82051f0609ec37684a5048e1cb442385391166243c3fb8c31175e1b34044853109d6139c3ae831b0ea6114c219869f0386459c5f342059ef6091c0ad80070932398c1ab801d05fe211c1b391de83e3040c3008f6b02b63df41e282051ef609ac76381870b460e940da888110fa0c3c3fc885720a207c4142426b878a09ac7c18249094245e430784e51c36213c58e426b878a001c24c83a510fa41442428e950a620d4c4cf871d04d508167be83c51d2a00644fc8ec7048e08147c184ad14323314427886c840b1dc40038b1504090316081860104ee040c08081c90c020084871815b096e143483e91eb24ca03b43b88777040e1d2c57a8a27178237dc717830b08a2330c0da871f13420a0483a80c484ef040c08081c9129a056c4d2802115462bc413a84df144e3f2c13d87a314c6399477a810d1d9109d60ad89a50042438c3b880071e0a12643ed84db048a09d42f8838d22ce24cc33381b50802059489d882f1cc23bc43868ec4839302b40e48f7f0c5e1bb422242378b7e44d2118ca131cc5072608081c90c5e00840ad82311ee208dc51e82470a721fdc4d28e6912e240f424c8e9b1026218c1eb423780f218bc01086ca8463))) (q (ReplayFast.packedGroup 6 0x7662ff8e1f010a02c430183dd1c4e37e42778e01035638242a188f9115a22a482b8809119e07647028aef20c2389416282d9041e38a20ecc59f118e3852058c0b1010a076410a83411c2d08562ff86031c3e389c7128e05094a481459f88a90c8218cc4678e151c422a0c62e41d99c2e03360378028816317fc05886410c6603340ec8f611e9e2ea4267830d150a098c86141d98bfe02c4066864103b215b47a241d98bfe02c406683dd19ee285c748804106821e141aa40cd8c7a18cc3f48f6904623e92058c6030082021406680b103b2161410a423185da017a10ac3dd1d460e047e9868e83b33d9c7618e5f1ed213bc54a8db91d223d844568a17101206ac7a28a691ddd02c60208085016203361a089ef1dde2d9474840b1810a02c402080cd1d2206ac4f78eee819b0214277804117520f74037856d0e5200a46c8830906da05ec4f7903911aa41441c1871921be222c77e92051d6902c6301804107ba3d9c1a08e6f00de15b40148fa3042a2fb47aa4085819a3bd40588f4b010a0d5c7bd4085810a3cc40588f4b1cca07647648e970d0a285c0da8f8b0c6610344c041d981620ab47a540b1810a3cc405880e980f20d047ae8c1d019a3a5c77a8bef05aa20e47bd40dd9fb205b2058c5ff010a3cc43018041016203360d58e9681633bd40668f5d05aa372441c80b0819b03343208635016302c47bd40cd9d923e247c8806f244a00a41228f8f0cde3f846ed81710fba12640b583b3036a266473240858bfe180c02080dd01d23d2c7bd8e970c8202145b280cd00ca3bd47328f8f037a2fcc89a901312163d72042cf7b0c823b240d58ef5106e3d7432b8e65037a043470e8187048a093412081191f1e0b141458dc30342273c0b8884309321f843fb8085005a0304028800c830f06f40b291bb105e12643f089e281d31c0406e8f7b01d23e4c8a588571d2e061c32b8002830f0c5c162904d234a3b22074c0e91d2e1a1418b81b5058a41348d38ec881d33d7432b895881bb09f476483611d2e010406e88991eb9037653d80b19f16174474b404184ee180c0208f770162076406e80011d2641347f8806d1eb23bc416a80e90e7a2e8c29888531ed503a632086350c7e3dac7b88f7910a6001c782853120b9037613b8041016203747b58e9304ee180c0208f7709de02c40ec8853003614c424388a920a21fc481c86350c7e41347b88f791d8a02940038f051cc2263477840dd8c822e8c74990ff1de1010605882770bfe19c40ae80410c7e037427785fd128a2cfc4449057093e126c24385310a7609ec1e28d4f20ca100421684550b3a0fdc4538d7d1b0221c206ec6030c7e17fc7cd83c5223a100475085ef1f0a15044af404184ee02c402081d90bfe037474c801b0ce9037606e83c501d213bc3898499000e061c1d184010bde3a6c55a8e2a830f21f489190510bfa121c31a853110a63a6a074c15d0c062fbc75040dd9d46111c00d904d20d23b52020c0b104ee180c2ff8041026a3e1c7d8829b1f390106058827703b2180c2ff80411f0a3df427780dd1e5e03a431a8f7f066e061c3b940e98a462cfc24c8b5c81bb0f148bb8499000e3dfc31a8230808309dc05881d90c8201040038499236d010632085fd22460d2c5de8040816302c413b80e902ba0374138cbef1d1d037613b86030bfe07c475084ef1d32008406e904d1d0903a60588f47018707c474940b184ee076430180c306ce09c47bb8f471ed613bc0588ef10a8623e445688091d2607e418b8019058a0bec0748f7902562f8c144427183b209dc06183670bfe0c3c138831b1e9a02c477b431b84e20c6c27783c516b60eac4a28f5701623c021d5c72d0756217218dc6030ce23d54058831284e3180c2ff8271075a0f1418d43ad81b23d3417d864b041e3e5218dc0d902ba192c18d8f551e9e13bc1d5c707000d0c6e4eb82fb041e3a6a138c6030bfe0c6c1e28a3f1f6213bc47c88a91fee4514138430f84ee05740ec80c306ce180c7c28f4901623bcc1878f87053e3dfc11f8e9505620c5a187c15d13ae3a5214fc6310a05030e13b86030bfe0a7c1d680c31f0a3df47798f490ee6128c54c8ec6818709dc301829f075a07642ff8671061e030c2778f9b06262d6c00e8fa307561d5c4e68fb08757128c1d5430f9eaa3d343b9894509323d5c0038b5b1e9d030e1d680c30946120c4548ff721e60f5a061c3ad0c060f5c061827114023c0476a8b651d4509c673789451ce1030e30185ff04e238fc7378e39061e0bfc6c5877304361a4c8da849901862d740f2427188122d6c6a78a090932001c77c82710d950f5e30185ff1dee0c6c17f83171d310eb67788f471ed6180c7bb8e9303f2362c7bc8363999a0a2214fc60304ee07642ff829f1eee3d1c7b584ef0a8623e445688091d260c5c00c82c5209a3b148308e60853f03640ae83631f0a3df43b9849909463b1c5ae8e1b053e20948268333132600d21b1c54306c60c6c1e28ba30c7a3ec427783ac86370c6c7cd43638c960d8c1e28f9b1f2a13bc0038e670932102450443638c96150c1b18fa309de2e8c1d6c487115622a47f48ff720ca0f841d143638a86057406c8007041e1dc424c82c51872416409582450db20d8c16080b686cf180c2ff8f591ebe3d9c7a28f5b078a13bc4a28f6906ce3bbc32588f91ec222a40038ff713e5) (q (ReplayFast.packedGroup 6 0x1a642da83f707520042030cd8f0836112c2e88abb17560fdc34385fb0a6216dc24288b310ae02e405f82cb050205b412282331ed23d145198eee801f016402085ff001e106c67985171d660c04113846d014a0fdc2698d311175003e00787fd00c22dac0b74061911a010422185ff04da025c0488bef00c22b940b589211b460c243d2869918760d6c502406182ce078a007c0590c0601042ff84d3176623d4007827701e605b40b5910301322b7c03087ab0d32111c1fa8147020e0c0c183823b0711041e020800f04ee03cc0b5860300b2134c5d9816d0bfe23d456f80610f561a6422391e5004220ac56c406186fa0dfc03040f38082003c26988f50c062ecc0bd817f00c22e5401081f115b21f1c4154061927e0c8413c830904760d4405f400f8082134c47a800f004207c456c87c7036607d437381f70a4e10a400a400f8082134c47a805900c21a5405285e9079e149c26b885319fe003a052c4dd2372437c1fb40618082134c02c80850c0612640308001003e1b8c05283bf05ee0fdc21680f31cde3d5477f8fa31f62071451940f389de316c83240a582a216aa030c04100b215e40fa86e70a4e4264052885300c10296020860307ea2adc18a870500c1016602080850c0617fc05280f303b2049c4559051199e016486f855d0ad21e3c38c83af082a0fcc3738ce70a4e041c84c87870f421a4c16981b3035e2ea44028bac835f047c81c84ef0dd206bc3848f950c6a3d320d7cfa10c6a3d4a02cc04103b217fc42981af07621e3c0a186bb08861e7c0f78699151e1d6c1ae8058835f01040ec8251020e06bc3cf84d284a307bc08e84cb07ee1b9c3cf87530eb61b545ca41af8082041c3488250824f010405280f303b202140938143020e1a443cf84d3035e09461fb83ff082a0bdc8dc800102a3149c0a841af808202940798085024e07646a28142820f01040ec8143035e134c12883f521be1e0c26e8107082a149c84c8ab704ea1d5413bc71123a205aa13acbc31a4205ba128c7530b1e34aa0d7c5df0aba34aa0a1c3b107661e3c1e79251083222ba093c1d90c0617fc1fe81ef06ba274c08e811f09de35a424384990a620ec41d9878f1d7e273c3cf8775024e1bcc3ad4127862215dc85b8698823f3d9c7aa8eff1b923e8a08ec43d088606ba079c0a50162010404286030bfe3e14079811d1ad2481424c8f8307620ecc0038ebf0796164c213411d81e6021430180b11f0a13bc02085ff1efa0294459905110ae04747c1811f1eb6049c122823504660b14140814302d609440e681d71e923dfc31a903884a309bc1fe83090aee1e843aa87710daa0ec41d983cf24a1050e13783fd02f60c242bb87a10eaa1b541d883b30e420f3c3f6800b028602f2093c0410bfe180c05280b1010a3e147be84ef01e604747c183fd233641440b686db0db216b40bd84d10ee20c247bf87a1207218d47a48a8505e60bd45dd411f808217fc30180a5016202147c28f7d09de03cc08e8f8307fa466c828807900521e1413191ad00023dfc2d6817b207226ec31a8f48823b22a446788ab199e1294577839518ba3d6c1408245175205b40b78275047903ce042860301623e1427785ff1efa02940208ec716a63e0c07988ab199e0e541408cd9119903ce763888d09de35a424384990a620ec41d983cb19b2000c412812701e6047408f842713a21d6a052c0b11c3637e405288991c0102962ff860300820214128819504fa007c2b48a8f014a2bcc13b807b085a110c348835919ce1d6c12283b1058a0efc14490651d410a2644288871fca405459b82351ec109f67008d390ba22bec71042778ad22a3c6488af30d222c12128c0410c06094456c8e1484a3106c70083771c29076620d844b19e626142a887770c9e0fda075c5070a822d02058c6030082021413b80b101d619047aa8a171d4103ae16489ef1dfd02c62ff8041010a02c40ec827704fa0f74277828901d6094450b829b1a760ab47e98f0116f6121a156d0531ad212641d980071dfa2a2c75a812710490a6e4f78eec851f0b1455e425184ee02c402080851d1223e46ee8d3b1166100474788570efa1cb412840eb8bfe09f41478b5300ce43fc74f886b167e0a0424c8cd5188a03ac502428f851e478c1568a8b035613bc28b8e9f07fa0ce41bf829b093235a482b850711223a8a14dc3b3000e10044498ea2851309dc32082890536478c156c1ab1d1d0a6e7768a171d110a2631e8641010a13bc2ff8603008202c40ec827704fa0f7406c854311f222ac45688a91166333c40488cf10ae09443f48e5d05123b048308aef058a083c7a9428980f22d4c7a983950502384c466425184ee0764058822f07ba094450b82451d4646ac107879d065909f613e86411e9a285c74c427d9d32285c7a68d3b051109de04286030bfe09dc7cd8f9509de3a6413e828983563bda13ec6331bba1034733427783b202140588603008219c413b84ef04fa0a2477c88f91152233c74d829b0c8218f47a78fa50b3e12447668aef1f410a6e27788f91d3622b440490570a8634cc8788f4f085a0a2e2278bf4851306ac74d427d8c661cf44f7854104fa3a8c7448c3f0c323a3a13ec63303563c0461f8eed09221e7477e8a8b1d690766042804103b2388431989ef1c0209ee0d58e0884ef3e8c319823193de3a8410ac1ab0625) (ReplayFast.packedGroup 6 0x414447c8ee5218e43fa01ac0091d1a002c79a86031e7602140f888531e5214c431a873c8017002402080351d1a165404280090c0600d479d85ff0016010479780591d7a023c00384d10ee2132c04884990692069c7728d69058a150c456880920c23942047ce8d1e663ce42529205167e22a432088cf1e522bbc18b82fb1e5501660048035010a180c79d84ef0bfe3ccc0058041109a3ce438480590162023c05284991a6e12043cf88a90ea6233c659408f9e5e3a342a1808e80b321347978531014a0164058c5171c1d02967978e8d0766100480186410b3e3ca202cc5311e663cec79c870909de3a3424c8d37099a34c424085610b661c9445690511dca31e4404907920720f84495828b1e5100d60058009010a010430185ff006a01640528b2f016213bc0798f7d1f06386c384851701fa04141d88d37099a34c42d9872518a60edc63c410596661c6207ec10507621c643cf87530eb61d74162810701fa3d6a083c2fd06662092082c4991a6e1e7c3a9875d0d8e2b5c48640f3965e17fc20d926503b2112c679802107b220041cc8477209644fc32f40b18c0603ca052c603006a010405880a501e73e1420d85ef1d4102c6763841b0bde3a12052c08500b200d402085ff0126106c2f78e9900c23a7a049cf7d1f060186252826a80b300d40058009010a0104426800709a21dc4265809109320d245b981a714920b14298855d1d8e0a1424288ad101241847314035808217fc1ee80850012002c3018059022200d47d68ea100c23b4c1ee81ab0b3e0a145d88f5480c30f743018ae300c20a1202cc6030082002c1ee80850012213400384d10ee2132c04884990692069c1428e7b058a150c4568809006a039c737810d1da500d602080850012002c02c84ef07ba17fc7158e010a2e00d474f884d000e024455e8e8509320a141628d690a8642ea01ace9907ba1cb4049828511f22b8c45590db1d0a333c0018b2f019200d41ca871905020812049cd0b1a0e036430c8e8f0c8206f44f4883f202644d40b9809280b30214277800900160f7402c8a0b011d0246426800709a21dc4265834916e615845244059810a0104004800b00b20efc27783dd075e06ac2008285076e150c5a44059810a190427780410012002c1ee86030bfe024472e8e150a2e01640d58421050a150c47c88ad101202941d480b11c263b0401a800281632124830828f1ea5029672e80071ea62b8c70985bd1d81016602c83ae812313bc1ee8b2d003207e418b84871b160b1445588ad050a3fa4404906519922ee202cc64109de0f741d984991ad222ac4568fe90fba2024832842d07ca0f8402c808f83560a1202cc51705163d3472e80591dae3d4c57187091d82319c6358b2f10410166426874117063b02005c009010a0104005841b0bde3a3420d8ea31c56097c41983b31d1e3a2424c81bd1465002e00580850082180c33880591f6218f41184061a0f643fa02cc0850016002402088b709de253c75181ab1fa61a3c24387e920ae167c00c85cf1daa14e47b4400b801202143018f2f1f0a3e1c277800b0c323bcc8ca88b31d2a167c5fa80191d8e211c71e400b9f0e3d2409a8503001500960d58e94801f27ac7a440098162002402c80850c063e147c3800f1efe3e1c74a8a171e9204d42818b46801f0a7c005cef320fe43fc74a400980b2010404286030bfe0024007801f001601ec2bc8b7117661b9c20c82cf22be051401283b11a6e388403084ef1c4d018604780611c4d023e7cc8ecb1f3a18c432940619c4a1c2464d875f1c510096020800f003e2dc42ff8059001601ec2bc84190dce457c0a280850c0600241df80250a62214c1ff842d1d4213bc83288871fd20e0c84280611f2a3e847d2873b1ba901863188e02804b010402c800f0016007c03d8b710af21064373915f028a100430180251cde3e8c7d68fb1054e0a1c0e28f54804b01640428041001e007c5b880090e7a38843188e28801f002402c80410bfe003c20d844b19e61aa45ba8801238a0f62007c00900b202143018e091c4238a414f8e268013010402c80850c0617fc00783b107661e3c1e784010832106c16784430f721c9435d800b001206d448d802500c214c42da85b70b620fcc34c8711011e02447d186cb1f4213bc3284091853e0a9c7d6408f9f623e747d28faf09de1c243418c950c8e326a030c1b510a6244425986990f0e01847d88f9d1f4a3d5c7d784ef1baa333c28240618a8a01847aa8fa312c23eb2030c4ef011d009677e8ef9054e3c02005c443003e157c1ff40098082003c1d8816b0012002c4908ae500b2180c2ff83b3083610641e786bb0f1e110c507802510a60ffc00080610d320c542dd80b8811f023c14f8f4e80c31a4c0fe8c3b06b641b42e24025888616d42db85b107e62adc0128c3b0179003e02c8041001e047426584d100c21b9c92c40618082003c08e83fd0bfe2d4c24c8059010a180c2f1806115ca05bc490824504c609bc3de8099061228343d28ab703ce0d3c1ad80a50a62157c24288ad11663f9442b8091046a20541af83791d823d5c53e8eec814b0ffc082811f1ad222b44598fe510ae024411a881506be0de47608c1514fa3d5a048cf691e8a068c77740618bc601042ff8603001e0ff48cd811d16a6126402c8085036a01840a7817915be09bc0b390e50e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x23c00c80d11e5e025c11782fb09c2275c7e78a1d050a30ac731820f1ef606d47c190fd049a12940e54097815a3cba047c0e51d2901f631c8e9c80ab002c0798107012e01f405b8055001225a40358bf501920ad202ac009020e01f44e2800b01e6041c04b807d016e0a14091808f00aa3d7c7ad8ec31d220f1434281b50f4e397a02ac097016e0a14301809d000e1264047811f00321a140fc831721c6416c4dd81b5058a049c8198245048e1b647638ecb1c72015416082bf078a00540288cec823f3a5474682b71d0a286c715408f9eb23cb47628247011e3a4a04ec0970c0602dc142809d036a1a147498e91144e3a647428e9f0a3e3a8204ec11f062e0b14093809d026a04dc0958f59206e3dd209bcec3206e3b4209acf5b206e3e0a04ec09d011e397a095ccbb0f4e0f147cc412790fe3cb47978e510f4e3af2091c00b00fa002405b82850ee2047c18b874f017301c405c411f823e3a3205cc0b911ca125208fce931d2a38ac7428cbb1d3d02e624a849711ce1a9205bc9f5001101f6083800b01e602dc3198059012e3d6c05c807d03f2362c00c81f921da01e466c80c9011e09142c840b7801603cc08380b900f2025c7b08f7f1d3600640fc831713f2362c30182c51f160a147d1854309de23e48238a5f115a0a0406480b71012211205cc07d012e047c7b08ecd048e02e208fc6331eb63b1c123808f1d29025e17d831700b20bec08e800104860904157831709c2073c21d818b137a209c08f8209012e0c245428155035a1d548f286650cc20044874846b0d31047e08e800105f6073c19f824304820abc13f85990ef21b3a08ecfcf0011041e005810705f60c5c70041079c1e385c0058e011c3618cc71080090d0a06d418b82c5206e389400384c91c0a0416123808e81e703cc00540fd9c3618e471140f38bfe07ac07980ad045e3a5471e89d681e717fc072c0d103d618e405684e1050a039400c8e9c81cb39ac27082fb16623f3c1078ecf1f1a2b8c7d340d197ae292a05cc08f00b101f679a86331e5d016674d86331d2900be03881c08017002c017864100b2386c00486410c6a3dfc09a807d138a3daa052caad092501f6320807d0123180c7c2407d8c7e190431a81351efe009405285ff1efa0f14779867100e2125c24985591cc601f40488f8312d212ec65881231d8e0d14086892f151901f632086351efe04d42ff8f7d078a18fc01280a500e2124c24c83a510fa238443d88090fba21e44688e951cc6125c2ac85311de60eec03e8f8312d212ec65881231d8e0d14220810d125e2a2203ec64109d213c47be83c5073635f431f87091b5e1b1c62e861102e20c6426c807d1d8e3fb40cc9060814b13f47bf80251de613fc7c284e50bfe3df41e2867100e213dc73180911f0625a4003877110ca3b1c2448763061604342008473158e182a048cf7d078a0e6c6be80911b5e05c426c8ec715fa092c1268f5b0ada3cba048c709078a23ac474888922460e0c1de83a5007e123c6ea8455095616a463f4085837a47e40b28171048a0e1c3f5405980160164004802f0c6a002c0308bef0c7e3a8a030d155247e1954877851b12de0fc43118e9a80b3002c020c071001100be0058e15005e3a3c0208f4710a601647a585631eae18c47a7807110a615947768e5d003627e4760810d0aae109429885ef080213dc06880b9025603944038ff7007e17fc7a6405980362ce2017c00b00123a3c7a4800b1c2a01047a386331e9e1fa42ff8f4d078a39748a2887b20f221e44688fe9081211f467881ab0c063bb47aa8061005e3b044b484d913063d4a017d14510f620243ee84090f4e0434017821100b101861de82a507cd016608683e5085e10d483080e500ae0cf44118136808300d47a580411e921fa431989c51e9d010601a8f4b153e3d3c31881a91ead00d623e80088017002c7a88ffd0c7218bc7a48f4f006a3d1c56085d11d1d00d67a886391e923ff401a8e8f1e9633c491f403582ba3d4431c82711e91002e005863b0c823e0401a8f8d00823dcc0ae8bef0c763a72020c63b006a18d47cf86411f0218fc7d5851708360ecc5b38af51a6e15743438d870b820fda01ac63b1d3a18ec3208f810c7e2b847d5400b9c2a18ec711400980b2010400480350bfe002c042860301223a8474c8e0110663a2414f8ea3014a01e40308e9f023a02c47478021122201ec2ae8ce710c502c631a810314ae3a42052c8331d120a7c7518e8521b62d1412781431d1e12644d4409180b2002401a80850c0617bc0f88853080214c45f78091158a1604533409180362fbc048848709de3fc483d8f5515023d9a048c8ad20a21f7481c86351cba25fc6f040598082002401a800b1cd23a6c419805917de07c477c806f1e9e3d84123818680b3297c5f740098016002474d80091d2a180c04280091d4218cc277903920a223e47448de70006186422d8e8f152a2fb47514009806a002c0048f7f00b23bcc0488bf51e922a0431a89551eb5024671e8cd91502091c7a4808f862e2c0c342405981b241fc87f4009801602143018671001208546118fa2801300d4004800b010a13bc02c86410c6618f47a78fa5165a006418b82fb1ec2121c42586ca80b3021427780090bfa415c47c804103560a144a78f00806b002400580850c063cec79a8e8d09de00d479786332072) (q (ReplayFast.packedGroup 6 0xa046d3873308b103ce5808e2a80fb002c0728ea305b203cc742807d203a3a7a03ece9501ca3a8c02f8ea100fa17fc74c82d90a8e036407b851d1d2503de00583c520721adc6df40f380163a540728ea305b2151c0798e9f09924722079c00b05b2151c7f08397205e423474d8e8d117a1d1c200875d11a644f4747407d9d2a3a743a6920280bf01c4700860100be3a4c0058e990f621dba02fc0f300be01f43018e95022a3a7202fcd751d3e017c74680f301ca3a6c07b8e85161a03ea07bc00b01de20c457f8e2a80bf03cc6ba8e9f01ca3a8c6fd8d4b0c063a1424c805f1d36271c122824b244a3a4202fc05f031903ce6ba8e9f1d1e03dc7468d4b093204140798e9a820b37ec74280e51d460d0c748889d048a271a07bce8f01ca3a8c6ba8e9f01e63a6c75388731d2103ce54f85170c063a546a58e9d097212fc04a85ed0615039600580e501e63a4c70089c500e235d438a8e951d3e3a3474d80ef106238ac8208aff0a623c7474240f3801601c470080f71d2a4554715849901e6018603890ef09fa2dbc2b1839b0c8a188c030845108d611bc430814a81fb1b641228b13132d03de00583691c550396700807101ca3a5407e8e9301ee126421c84950a62153442c8e9b000e3a7c25685bd1d0903f600580e51d2a01c47008d751a963a7c25c84bf0d160f2c1d7840108ea00440b881831d3203f475086fb1af503f670080711a9612fc25c868b07960ebc20089c51d36039474a8791110503de0728e9500162fdc2048e2a81e72be474d40e581ca01c48aa84991c0238ac0d48e9309e63a245b7856302d605b483782451d0a2e2474d806102950396005807122aa12640d48e931c02060c3b78e9881b7002c7ee40d585aa35b2068c499000e3f2a05bc0711381023e0328c5e80ab1ca45da8cca808b3d2c0ae8f46805b1a0448f82790322440a011c2b9057a05b2005c023008a00b400586311f0d002e0058045005a3dfa023c0c900d23f8c412809f065647ca016c00b004618f43198fa48017002c02a91d9005a008c023800b00aa476401680451d290166208800880ab01540058019008a18f474a40558046002c00c8ea2808f18f47514045801601546c78045008e002202ac0470016008c51581f11421011e02c800b00aa002c0478d8f005a002c0478059122a008455082df008d023e3a48e9b004618c43a48ea280b3008c51580451b1e002a00ac02111e2155c3d68461009e17c421e87d70fda11d4239801505c221cc0678ee71669013e01088f10f8e0d9423080770ffe148400a404780e213dc4be4045805a008c568802d1d3900f61178088805b00f40118a4700161864005801903f243b418b802d00460c1409f804700160c5c0168023003207e48768305027e0d34502800b009e011401e80590c7a041479740598016008c0278045020a3cf2027c03d005a008c7b4863d1eb5011601e80231e8500f6016800b0032008c01e819d0de900f601e802d008a002a01ec637005a002c01180ad1e7900b60378bf50015009e01382b103aa330c6fb40279fbe04b471740238046002c013802d00b2204c01e80f71796013c5728fe70c86025c0bf91130572078a01ec0f7179600f4027cb5f13ed00f607b8bcb007a28f44a88e2f036a2b6402784010a6215742b4878f12e212647f685d5090900f607b8bcb1c5e2d7c4fb8ad9009e1574536402d8016008c0168911007a023c6fb869722b600ec0e4402d807a008c00587511bee00b40fc85a70391023e01e802300160bec3a881c90d222442016c023001600f48b080211c5e37dc10d8203023a1e642e1802c807b008c0058021007a28740e480598046002c4a68008808b02b479b403d8046009c00580f70046009c0058021005a0bec3aa833103bd00b600580090391009e0058023004200b44d2805900fa023c90a82fb132204747e7909f143a162c0f5803d004e3e340ae8f72807b008450e81b5213e086c7e7811d13220bec03e90e322c20c24101803d0eb2069c2a887cf07f618048d986fd0dfe1bc42f880d51f96137c11e86b50a5e091433383bf080233147308ef10fe63b1201ec6650e960772013c7550eb61dc433286610aba3f2c26f90f9008a00f405b8673154e2c946318c2d004e26aa05bcc65155626bc5948c2f004f009c06d8e3e811f023c0e485631222008484b86950d223f7c3328752811f023c746809d801202b2047c1f1039101f612f8a9f0ba101660058023005a008470780591c322b0420d926523d638748008531178201f455e8bc680b3016401092151f9e48b203ec2fb00b302b402ac9a31c0100b60058d8f0047008c0168055001601f40bf815900b101f601180550016386c3198e2103a64462011c02d00aa002c011807d00b2074c5a68a850ef21a2203ec02d00fa3a52011c05500160ba417a802301a22e2c07e40238016015404b8fe700aa002c1748097039a023c17d82ff05ea0b140168e1b1c2e18cc71080230ba61ab430182451c3e08ac3348e27046a38943ae884f119e369a047c00b2346023a04bc2e924c500b6005801900aa023c34281f9062e04740da81d3039a0c8c6c582c5005a386c3198e20805b05fc0b6888d048a0ae40068051012e18cc7318f5b1de600b476340979cd23b347b08ef9005b043411a90d70059023e00591d901a10156005805501ca) (ReplayFast.packedGroup 6 0x20c457f8e6280eb002c08e8f871eb601d4797867f0e7e051611b8f4880eb3d6c08e8f870c8a37ec763814500ea3e0c00589c7203a126416c89791a9501d60058645023a3d6c6fd8ec7028a3e1c6ba8075146a3bca0a2c24504963e0c2628ba11a05050e24e8e1a827f22742118d4a827b3694763411d80e2047409bcd751f05047608e81359e9204b65fa808282574404041411d8016398c0e281950d7a191470d808322023bcc08e8f8520260b1416a8f5b12aa118c4d98f2f05021e1c5bf84591ef90476005808322023bcc8449143098e3d6c3628ec6823722744a48f84822b28bc7ad40ed81da07aa083c43706d504160058ba282033db41e28f8881eb002c6f6843081e7002c88e40b180164212042c00b167d020e00a800b1d2e007c74a80211d26020c74f84a1167e3a84301839d1d39020e00580831d46013c0038499002a3a5c01091b71d25020e00a8e97003e11fc74a404f9d36002c0108e93003e3a542038b57076e4472010c01f0256380200fc00b002a3a5c0428ea31fc23f9481c9015009e3a4c0ae80b11d1a020c00f80211d123a3c2a2886920e6041a058c00b1fc23f940588083809e020c74940b1810a3a8c00f80211d123a3c4bb8e2a809f20cc00580151d2e0214751903920a202c474f8e890a8a45f47ff84991d0a436c1d98419009e317a058c00b002a3a5c0428ea3207241444198e8922fa09a424c8e91076602c420d8e9a810b002c04280f30002007c0108e891d1e310474880f500520d0408e8e9e81e738ac0418e930af22dc42008e9b020a3a3c0e280f30c02180c0804105810a2b940da8e01022a1e4c0804085820a021404180f31d2502160058e2b010a3a44746801f00423a2474782d50541041671580851d1a04140058e910c023a647f08fe50236007c0108e8912c63a3a08dce91025a09241238e9f1d0a180c45892651d3a02b42008e9b0236184a096c00b207240545289135037a3a3a042c0f5010903ce0968e00810b002c74689a7002a3a5c75080ef10623804096806f1d26021407940f581ea3a3408986030b4e091474e8e8f114638aa07ac00b020a03d474f80151d2e17f43fb89a71d120d047158e85094a1cac81e41059d261804715810501963a3207ac6010c0603d43b884b682573a5400a8e9702563a8c09a89571d3904d600a800882570054004800b002a3a5c2fe90051d2a3a743a6815302563a22096c0150012181408ac00b002a3a5c24e84990c020452095c00b0c323a3c74e8015210a47545ab8fe9200a10043ca8b67075e236c1df8903077a1ddc27287830e3204f46c3412786a60ce207ac0150012181407a8021213e287417d83df043616840f240f59c563a6c00a800906de294c07a8e8c824740c408fc00b17c102c6110806f00523a344198ff101620084747411d8016005474b8e85094a045659f8ea08197032c04141079d2200a474f40cb9c56002c00a8e971d322e6c74285fd22460f140ae91451b7e396474a84991d3e007c065827317f2366c34041058016020c00f80211d123a3c0de80f514fe3a4207ac00b126a044a079c0f51d09030600585fc8107005459c8e9680fb002c829405f997e15fc393405d801644d200ac00b01ca3a8c03e80151d1a017402f8e9b01063a4c5f08fe111de423490f8e9f0ebe057c74782c31c55020e02f8e9b00ba01dc00a8e8d01ca3a8c6ba8d4b113a108c74f405f80ba01dc00a8e8d00fa039402f8e930a02186c6a5405f801601f402e8a3b1d12005474688c51d0a38ac90f889d1d3e09144f08cb880bb3a4402e800b01de215c3e680151d1a01f47448071049e21a4747404f8192380200ac00b00fa0394751804f1d3603bc7f087cd211a01747448a5b1d1e005474f8a2902be3a4200ac00b00fa0394751804f1d36017c75080ef0f9a01747448a5b1d1e2f848188e0101063a4403b80150a5a484c170824504b214c416281650e6e06d474e8a851fbd020e0058e8901de215c5f09031146e3a1486d8084802b002c03e80e51d46013c74d805f1d4203bc3e6805d1d12296c747807704820b1429685310e6e380400a8e9c80bb0b7c03e404f801601f40728ea3009e091416f8e890bfa2f84077880d2062215c0388e01010a3a147158a371d2209044f582c51d1e4184298852c809f03cc74f800b00be0394751807d05be3a240778857087e3a4403b8e0117c240c40b281b50bfa1fdc0f48e851c5604344f580831d1e030400a804f1fbe1fbc302805d040503ce005807d01ca3a8c2fe8be101de1fdc818885701e63a4c16f8e89087e3a4403b8e01010a38ac65c8e84810b03241278e2b010a3a3a079c07d153e380203ece011c56041c74880f31d26041474f807d1d1201d474a80e51d4618647478d6f1d36145c6a584b9097e13ec18541078016041474f807d1d120394751822f020e3a141258619202e3a3a083c00b01e63a4c0828e9f00fa3a2402f8ea1098e127474c8107077e35ec66a80c902e227f40f1816a820f131c1d8410581e601f474480751aea3a4a079c00b00fa3a2403a8a251d2901f674a807d1d2203cc749800b00ee2892079c07d1d2222940728ea31d2a3a7c0798547012a17fc74e40f3801601f474880d91d2a017c75080e51d463a642fe880d17c2233c07b80f31d0a15c474983c51af614a470040f780160b1468b8463048a))) (q (ReplayFast.packedGroup 6 0x7608e8f49003a3dac0cc8e1a803b02447c1800b04ce3b1c731811d012e3d2458c8ff31fc203bc70d87dd10ae29d46c683fd243e3f9c0da8329048a3d6c1848fed046a3bcc83f82c5003a04ea048c00b0736051c76384ad02a23dec0488ff317ed054600580a3028f051c07880919c3629d40e98090828f051c0a88f7b023a04d20a8ce63022b002c7bf81431d8e04547b58e1b030632842f28f82822b050c763847d16a2254c70d40f1812e3e0c0058f7b094e3dac4288e1a812f002c0338f6b012e3d2408e8f7b1c36060c65080a397363b1a04bc1d314ea386a033ce1b0016025c0338f2f02a23d6c0418bf521fe2cf47a440978016019c79781511eb6025c7a48c4120fd025e0058e6300ce3cbc0788f7b02a23d6c0518ec72072202c30c8ef3012e04347c38fd316c503c603a8d751efe33dc048c11d1e91019e09e80911d8e053c7ad806b00ce0562048c00b0122091c0358e630c3203c2048cf7b1eb601cc04881551cc501ce03981588123002c7bd80911e9204547e99054822b3d6c7bd88c91efe054c7314091830e3d6a035c00b1de608bc09e8f7b022a3e0c0a28f49015a01ac76384a5167e02420a2c00b121104560a28f4911c604547794145845e027209ec00b025a3d6c33f813d028904b603b813d026901ae01e800900d604b20ccc85105563dfc03a8952822b398c0c3800b1eb604544f64187845e020c71e90ff1de6002c731814f1d8e06f40c3824516d104f60058e63001e3dac03a8f7f03323e0c2718f8701064404779839305b63d6c1c7813c8333003c7b58e63001601d47bf86c91f0e37ec4528f5b022a0b9a007c11d1e5e386c00780d2823b04747ad800b1882063208ec05503323d6c08e921f1f0505e60d58082823b398c0ca88c51d8e05e47b58e1b033a12b46c68f7f048a04745c48f871de617fc2b3419d8016065470d8a751b1a06d40eb81991eb6145480982c5170906660058e1b1b1a091453a81b519ba06360958ef282f32dfc70d40258016398c0778831004a059e1248d94804b002c79780251679056687f80828217002c2cf88691e9103c65858f4881a7034c7bd80f11cc6020c08581b5037a05e2085c00b17363b1c064800b02ba03bc8db8831093212d2078c00b01a63dec5cd8ec702ba3e040568f49236e126473188b91145034e7ad8e6301a6045400581992269034e03880370262132470d80c9209a209404f832b12e5003e0059143006e07a47638071047e0e6c0698f7d211e0f14079876f1fe6126473180830dae001c24a82dd001e1d82069c00b228603bc3e687e3006e07a476380711cc6020c0078ef302b204347c38b070bfe2e1c4eb8f7f22123d243b88dcb0071003e00580ef0ff201c408585cf001e3e1a01bc03702ce06347bd80f1078a034a0b3cf831eb609240b38e630333002c0da81bd0aa63d220b3c00b1f06059c7bd84a11b7e00dc70d80ef077e20c4491816082cf3e0c01b805d04923d6c0b380d381a63df201bc00b1f063b1c01b8f831d8e12b40cc83a7001606d420086a30c921d743368f7e8333002c88d4191801603ba0c6cf830317002c25341798d0a3d220b9c00b01b205745cd8ec70192099424585c881a701a470d914301921fbc07883bf01a632941f782e30c4e0974023847b0b3503c6005814f1ed601a470d8dbf0932125441280f1008d059e005814f1ed607a47c18607078a386c8a184d910ce3e120a7ce1b1bf6059c7c2814f1e920d047978295007613e416280431efd059e0058f7b09de08847c18e1b1cc6053c7a481731efa20fc14085fd20ae1b840b3822882e7002c4a983d11e5e248c41a414f80d204b208dc2c505ae17247ad40f980fa2eba02ac00b1efa01bc0a7811b1c3600a47f88f7b1f0640e482881671f0a48ac01d8ec700aa2ebc77984e501f20aca0b3c00b1ef621ac90282810d423b1a0a7c06f029e00a47c1414f80163dac7be814f1ef6450c7c285fd078a386c89190cd1af614a4763414f9ed63df4250814980161dba08dc00b00de00a47c19143023501560058f8301b201547c3814f1ef63f4c7ff405580aa01d44e28f7e80ab002c7c18f7b094a254c7be85fd0fee05247bf8e63207a0914125816f00aa3d6a0a4c00b1ef617f43fb84a5029240f47314149848a05bc0b681b502e205220a7c00b1f0601d47bf8851029e03bc7ad885711f90566005810d0106386c03b81591f06059c7b5812d029e3d245bf82db071e3cba0b3c00b095a17f46df87f7078a32e47be8245049a36347974159801601dc452921f047e3dac79789eb0bfa3d243f08533160e3dfa0aac49902aa3dfc0038f871d2a3d6c71e85cf001d055600584a31ed612647ad864502a23cbc0e383b3076211c42138593126a1b720a9c00b167e3e147ad8e3d052a044c6aa824520763cba0a1c1530932128c0a18f6a82a7002c59f88f6812f3d6c1fe847d1de604340a98f491fce025c10784910105054e0058d3305aa2034073853115f6049c7bf4151845e38f40144149801218247c04005803205242c68d490009053e0058f7d00ee352c24c91431f0a376c122824d113a3cba0a3c06b02ba3dea09bc76f1ef9047600580751ed612b408e8245049a3cbc6df8e1b078a36347be411d80ea3dac25689c680eb04747c3807500ee04dc014813f1f0504de797807500ee04dc29f800b01de) (q (ReplayFast.packedGroup 6 0x1ac02a802500ce3ce47368faf1ea60b6c2a381731da24184086880b1ff2226c0da8b7d125505ce06c8055004a019c79c88c523b62d3c3b58f6480e700440048fa680cf38940088fa700d63d4c0b9802500ce03043f080830036214c2f789f91cda15942008ed1037a3fb477e406782e60094039806700a105ce0b98f75048639b20b9c0fb1f1e01ac7a9807303221f3404191011dfa271473689771f5d03ee00880351f4d01ce0398fad0022180c7d3407380d63d4c7d081bf02b603040c890570f9a01cc7c784ef01f6009410988f9033e3ebc0418efd03ce0d8a07dc0731f1e13bc060905700223e9c04181a510a501ce7d081910f9a01ac7a981bf00e63d940b98efd01f600942798faf140e39b207dcfa102b601ac7a9821300860b5c7d740739f4201ac58f8f52807707f4012401180763e3c039826700763e3c07d8f7500763e3c03980830022099e0828024802300ec03980d900223ce40358f53003617448268ff11f42040c7b2403b9cda389401d82671eea01ac7a9807300223ce433881bd04d23d9416a823684d301c42e391430e5200948848563247e1d4c3ad8061064e454a01dc0111e7201ac7a980731f5e0b6c01d426780223ce4035805500e604f421b8f531cda06f41328faf138a3e8456a8a1f05aa49047b242658bf2401c3e2403b9cda06f411b40118022009401d80551f1d00ee008802500763dd407dc15d00a32fbc04140119c4a00ec7ba8011081239b2008c43700763dd407d810b112e22547f490271fee00fc7cc818314ea06d4736803100a20034008852b077e0f4c67083a109ca12643dd80c91f9509663bb8782807700ec0358f53033a01ce0bc8efc8077389407d867100d63d4c7b283411da200ec7c781a900ee22742b38d4b004a091477e849900e63e84128ce6d02a7071420687f280e701dc149844c80773d9401d80731df900ee71280fb00d63d4c1288025086e150c0a98fad0ada00ec7d082c5214e39b2128c899010503ee7d7808304b23e3c07d806b1ea6015401291011dfa17e416d85471136202c6fd82511da103ee12c8f8f01063dd407d825f8e92009207dc06b1ea60f7412c8f8f01063ebc12f8ed11c4a440477e89fb01f63eb212fc06b1ea6440477e82db046639b212ccfaf00d63d4c12c802504be3b441328f75102239b2132c06b1ea609640128b9f1f5d097e12c80251f5e01ac7a9826501d6097a132cf751f5e09640128541010601ac7a98b651cda3bf40e990050346097e1a08f6484b30964561808284b33b440418faf003601ac7a98ff110663d9477e82d7034615144068251a0c239b2005c00b0d19093e005867c8487002c1b4423d801609a211dc00b106d08de00590128467002c3e0423180162492115c00b142908a600585748443002c2f2421b801634ea10ac00b132907fe00581fe8423002c48241098016042201cc00b00710826005873c840b002c32c4203801624f20fec00b13dd07e6005916e83ef002c34741f580162e6a0b1c00b02c507be0058af883cb002c6df41e3801624da0efc00b1bb50776005862483b3002c41a41d7801617320eac00b0a05074e0058e56839f002c6bd41cb801617ca0e0c00b0a6906ce00589b8835f002c6ee41ad801633720d1c00b1a65068600591b6833b002c620419980163fea0c6c00b10e9061e0058d4e82e7002c53c4159801634320aac00b17ed054e00590f082a3002c6d8414f801640ba0a3c00b2019050e0058ab88277002c801413780162d5a09ac00b207104b60058fe08237002c43441158016196a085c00b07d103c600583ea81df002c1f640dd80161972069c00b0e8d028e0058744813f002c3a1409780160682035ce9f001601ac01286191dfa2fd40388ba31f1d01ae04b850b00d63e3a04bc06f049d01ae0358fa11eca11f40418e2503e23e9c0448f39049e05745848f75036a254c56c8c351f31024e005895c80d711f412780679f1e057455d8f7480ab1d240414037954a06fc4894025806e3d6c02a8f2f004a04b47bd4037804a3dec0c680371f06027c1178e1b01a63cbc00580251ef602447be839b001e3d246a78ff3142e020a01bc00b0d7a019c7be80ef17c21f3442b8ff700d63dac01b92471e5e3b1c085808280d7002c0128f7b01de215c03a8dfb1efe3b1c125843f09c63e1a033c6bd01b2024479780371ed601ac70d4025812e3dac01280671f05021e24c83b1077e091436180dc804b024c0438f5b004a336409a40938016021c7ad8be1119e03bc42b824b1ffe129436682350a621d7416287390eb23e1a043c0871e5e01560488054810f025c7b5814f1d8e021c0a18f7c810f002c04b8f6b029e3b1c117860701463e0c04984a5049a3e140778ab90ff213940438e3d0aa9028e04b809f80ce3daa04bc00b01e2025c0488f2f006e386c0b98ef3022a028c17e8f871736027c76340a38016025c0488f2f006e028c07841158016025c0488f2f006e03c470d81731de60be4051c5c9014503c604b809101e23cba04fc00b1e92046c0488f2f0542398a04bc09f0942025c7c1409f801604da04bc00b012e3cbc7be815d1c360ff41e281151d8e03241398bf9013e026c24c8d09065e2cfc14b8f84822b002c5df4097812e03c60698e1a812f386c00580371efa05743b7849909461c2c7634091803a3dec73180f10229) (ReplayFast.packedGroup 6 0x10dc036800123b23be49198e3e80d701fc6f08005004a01b4000815d1de2022486391d91df2019475a807109de03e4744806b1c7e10340e08e0909223f4a002c06d000205747788089218e476477c80651d6a01c45728ad9036a10040818edb0c263bdc027860120f613bc07c806b000a0132081c06d02ba3bc404490c70002476403881f1009d02261f1807100de056c044814301bf07c455d804e80ff0574032806d00e201fc0ad80df1de20f8c0a18abb02063be20a1c06d00b2187c76d40df84ce01fc0ad815d00ca037c0138ec51646398206fc19500e201bc55d803701be3d8458b8a5e81bf06540388abb006e01940378a811d86397c06f807302860b1416d8f69000201ec0378e17003e26b4431878f173229620a1c0971086007c3f0880d1fda290c830407f82ba01bc03f8143218e3cac72a8e8d03d63cb416a859510a6394479a85310c4242bc830414380da050c038815d1de22aec77c80010af238fc20081c5032e378c30980091db5065e0368065032a0574778806f0ed238220a1c19d00de01c41358abb1ec201b477780651d86000472f8579038a0434200806880ff075403f802500da01bc777807104d631bc060407f804a01b40ae806504123bc475a80eb182220e416680411db6065c03984a5049647540a18151010a1fdc273807f0f91065e03680251db60b14038820f1df206e42058eff032e18046f191bf1c7d082610a81a283ab01c40d8c00903d506061e681810c5903d61c6838503c24462059c53106a5024e000809281471a6c07a40119632004204fc10d00d3036401940359ee200d40e28e60806b3ddc3c48f71006a01cc3af838b078e02cc0418ef101462a1c04f40358f123554131828104820b1404b883d1082333c05986eb07aa028a013c267006a39847ac8f2d004e3d1c041801b00d23de42a2876d036101a67ac8e611ee6009c7a38f2d04e23dc4041801b08fa01a40398373036101a600d8f2d09aa3c1476280d1183d009e7308f2d00d23cb403780830b4e009c7bc823f0a8a01cc42481d51d8a08b47bb40699cc23dc40e385a71ef20a7c08f8f77206201a2061c543041100f61338f2d007a11f4061423d9eb209a411e813484e309c413ac06f159109c65408f5884df24fc8f6426d873639bc73383c5074a12640038073219a073c71c81710ae509ae7ae815d1eb1068624c81548317062c03980070932068212ec1871e650966004860484af20b43318b7902dd08e66558e6a8443236c1d782591205057e70f81df1c4d00a6336866908e64362010c029044200840af422184a23b12014cec314ce00a403982391d8a38e411882211d9108e6043815f9d92020c0fe815e804301c40108bf503563b046e48eb483eb2c64043801082bf06ac75a4087a2863b4c0fa8ed5010e00940af80c1025a02c408f8021200a423446888cf035638e475a8a030a8e2cec2008ecd0bfe3b2c38480f701a61d74333869b0c220efc1d7415f9d9e021c012843703ea3b540608021200a1cd48808eb4810f07d476a91431da601bc5908ecd0ebe04b4846815f1d82021c7678789014600840d582db1d69021e5908ecd1daa3b4c096908d02be3b0408f88cf016223440c887cd0ebe17fc51d8ecb0c3a3ad43848da714b61b1c0438e8c83eb1af40fa8b77004907d671c82391d9e10dc0fa92331d9908e6037802113ae3b048a18ed30ce2176476681f5938a3812089cecd004238e45ac8bf51d8103b66fd8b7f0981019e7a280ed00ce10047b48021035622f477740679632019c8ed8ec300423da40d58e5f1dde35bc2a3810d1ec22e447fc40ed80e22c640338f451a96126425c84bf0d1603b47b185ff0c063d7c7b38709023e233c36385d90eba0d1c7b040ed9c2e01c46a584b9097e1a2c6fd8f45138a0f2c7b083af0802397c3b481c5153a3d7a06cc7dd0259006604181b50d0a3e344db8e1d112a3fdc01f8f89003229d47c58f31038e399200cc68500320e6c36091d901da0e9c1588d97013701bc11f4069924e044a023c40102a9004e0348013008e3d52009c0131e96041401280830036262a009c013073626fc2618073033e3d3470a82390e52095c44f868a808f011c8a18f4a808f48c40c5807280273d5c0098f550182415c918914300e63d047a540139eae03640ea8f4b073607a4039819f1e9a385406487ef0026345c192809a802703243f7825d07de004c1df81e50932011a022c04508fa33c402840459e8e3d2c02281f51d8101167a3808304a20114012426995ce01ca128c4070bae0edc0794045803627e40228002849f036421f8a29048a092c7948b4f1d81080e5608b20834b22940c887e308be3bb47a781a51d821ca438a80251cba41042068fef0a623fb47948e150a1206d45da8b92834b261c78e80250a62410472e419f8182448c3038f47248e48a41e28ec11e96073c0b884d91c2905ce2508202825312840aa40fba00a1f842068d250252055a03bcf57049e3cf2039c073002300447d380770bfe3e6203bc07100ce3dd41e280831cda2fbc012840901e5019e039819f00223e9c033802500aa0022033c0111f4e002407d8fa100ce3ce40358f5300ee37247b2407780ce3ce46fd8ed101f63e840358f5300ee22746a582450932094207dc0111f4e002407d89c51c4903ee07d8f8f02e6067e0958efc82e7)))) (q (q (ReplayFast.packedGroup 6 0x6ac6fc8e091c0a3884125815281db020c035809d0e9206ac07680251c12389c4fd8e22824b049419790f482c70f74098c10f010504ae0ce8ef8821f0094570806a821312640ef40a382d63cfc0b880a281fb04c403940c58a9e00bc0cd8c5901364822059c5ff01fa05e401280b300ee043c0f1809d018a061c7a68f5f1dee3b2c73382d5046604240358531024d043e04e84091c7e39740ce8e5e81fb009405981b91c3d03161a58197030e3e52059c02503c62c640bc8077013a03147ac8f471d8a3bc416a8e6101fa0ce40d1880d14d24184059806a81fb2c6470c40c582f2078c03b8b19013a3d647a38ec51cc23dc47788449178a188204dc4fd0ab633ea03bd21f0136450c0f48b19013a11f403b8f2d1e8e3b1407e806b0bfe27240628943021e09d47b8410f800e1dc424c86d9183e398207ecb19013a3d1c796817f1cc101de03b8025013a050c72e407783d2026c8a1847d004a04ac4a181810bfe031403b85c71cce0f1407e806b0a8e0b6c1e28e3919d239bc0608237039622f40a4814702c620340db878b0b52100c2548175021e039a07ec729000e1dc424c80fc80ef2c6404e81810bfe3af443f8e51171a1e9c0ca8077036a1ca43b889970db1060608c8ebd1e6a060472841e3899209cc65085ff0c061b6c15f80c482e7027479441198b8e24b473440cf823205cc35c40bd819e02f20eacf7103a310dc51141cd820a072630f80591df507064a7806a8247048c87e41b9830e10246fc409d813a020a01ac2431bf100060008034822700040894077800201da050c001014104fe000813e832f000448e41958002179a052c0010149022e000808a831b00044ee418980020a4a0c0c00108d105fe00089ea829700040a54177800228b20b9c00112d505760008864828700040f141418002189a031c00100c5042e00081888207000472740f18002355206fc0011bb1033e00085208193000462140c58002423a05fc00117dd02f600088d8817700045f540ad800243ba04fc0011b2102760008bf48127000405d408f800202fa035c001011201447bc804f004a078c73840518002022458c808300e644045fa8f011eae39c40358f3d15ba3da4564811f1f4a40c402888771da901ae027806b004902260008f93009e009404190ff020a3c02042c243004901fe06a814e80f710248919005228a0edc085407186f61492037cb190b2d01b600091cc80d7000404190ff17ea39c47808f5700d6000409a819d0fea3da444e88c5048a3b548a08d4a80d704147c940658f8603c2028cb2f098e020c0d5808f019238a2001c0010005013e0008050808b05cc039403d82f23bc200fc0111e8d00660228024800b3a0c08f400180e2001460e806f003e09ac0368ef500023cc4049823b19e10006038800500de007c135806d1dea013c0388005003e3db401e810100da3bd460e8065000247647c5806b1cca103c2e58019036a2c24012406b80e2001470e403d80e2001470e8071000a01b477a806f003e09ac53a8d8d036a091401e81ad19e100f653a81b500e2001400f8f6d183a01b477a800123b23e2c732840f013d007e0388005007a3cc40368ef500de3d740278071000a00f4798801f15763e2c0368ef5183a2b9456c81b5080239947f687e1010607c446e8f8c807b01c400f8abb000a3e2c0368ef500de3d7460e815b048e250467883570391007e00f800500e20094798806f000a01c47ae806d1dea00f4027c19d19e101363b889212151010616a8f9314ee141a01ec071000a01b477a806f1eba307400091d91f163994206803d1f260b645019111160100f60388005010601b4732800123b23bd460e8b27223206d404f401f800a01b4038806f1dea30747ae8247004e007c6784027959e399200fc06f00e20272002c15d000a007c0ad8041009a00f4013404d809a00940fe8004809b0104037801f015a01c406f4041803e001403f815d00e201bc7a38f451c2604140128abb048e00dc02e401f800a007c012854302ba010402680951ee50136002803b003f01ac03f8071003e3ca474681f103d5007e002807f009a384c70a815d1e8e397408681350fea202c3e8801f1eae15ac4ce8072809b00048ec804f02ba013470c807103e200048ec8ae915ca2b6403d81d1039a360c2ed8023010a02f40a086e722be060456c840115ca06d400091d91c3e38843098e22810b09bc6bb404d80e207c400091d902ba2c240da80851cc239a47358ad90c86100402686131ccd021658481b500024764002815d00ca02147b88ecd15b2190c20080891f49021600091d900e207c47f38907161201b40328af1000a057403780c51d8a08f40868f7906461244067817f22260aec26f8fcb13862aa451c8aa7010a14640bb40c5961206d403881f100024764002806515b2190c200804d018a04d4309880b1f561f4476740c5800a37a47ce80899fda40a43e8404d809a254a035c00500fe0194038806f000209ac7618f2b1e8a47647b0806b004a2b9456c81b50802397c7f687df0fc241444798e17003e190c0f88f691ec6467c8a380c51ecd01ae037800500ca3b0c03f8f4500d63da400091d91ec22a5472f406b80de00048ec8f611cbe10340c680831136385c248905105d601ca002c07f00da37840358eff000a0094036815d1de2022486386031db6) (q (ReplayFast.packedGroup 6 0x14c7aa4061963237ec04e801500e63b0472e824d026a06ac3fa88b522823bb2016c6870849008e030802d0046013c03180c1004a3cb403d8e5080c7001c04e802500d604cc003806b013a030403d88d31cb901860118f5900a3011c02781530049011e04e8f44805b008c01680471eb206443e68051000e01ac2ff8f630f7e009416f8eef0f8a06f472f4051804600b40238f5f1eb2064406081870f9a448c2008e5f00463d64016800700d624ec0de80250f8a38c47774047800e01ac01ac2d7029e01cc0c892210f9a09141238a071c7237e42648946805b008c04e80fd1e8d00a607680828047001c04e802300522a7c0168f45163201cc0ad809d08fa053c04180d50356250a016c00700a2008c0148a9f02b611f4016819101061f340d58e5f12ee250a016cb1900e6001c39880508053020c70b80bf00462c640038073035601fa011c023153e009400e8029010621440038b1900a22a7c012809d01da4404301811111a63bb42a380d5032204ec40784011602476c760402980462a7c012801d000e014423e8e8d02e6440416b8e51128604d411b8547117a202c2fa40238406009400e8e0f000e0144012809d11a6385200ec09d00ce3caa003c007003a008c4e28e0e8047001c00e802308fa06a40bc8943004a271458c818100e5008e8a1802d000e0074394802900460e3404e8035083e076c3354035800e1afc05b402d800e00b435f86050d5e02da016c0070d7e1aac05b402981920b943bc81410652069c3aa86690dfe2d2a011c007163237ec00e872904fe0c2468b881900521c0c0114029800e2c6467d80a5040e107c35986668047001c6fd8b19003a09fc40c8d170e520c2435f805f016e178c20f86b30cd6199c111820706ea33ec05a8023079218b2011c605043e039200ec0070d7e37ec0bc88b5024a12e400e802d00460cd428b8028805b001c510801c805323fc08140238046001c00e8bb5013e22d425c86050052018c20f86ab075e160c23582f10c561b92014c0070046181400e8bb5013e22d424481031996160c184816b083e1f2c12b80bb043a16ec34c4023800e29ac00ec0071bf62c644e28217005a1444011801d09fe024a00ec007013a06a40128067042e271458c8073116a12646fd8e050496057a003c0072286011c003834100ca007401a80291c0a01842008409004a158c0a580b90ec5018611580728053011c00383410ee2098c05680b301e2345c0a58df505e2332c01440359bf20076003856d008d001e023806502f2027400385310ac6009409a80c1025a40548028fe503a6397c72e811b1c7d001e68e8499008e001c0328179013a00740a8819d02923bda00ec065006a1cb40ba8025021e0182003c03500ca011c30085ff1b1a09140038073026a238400e8cfb0e46347200ec0c1200a14c42b1801d028e074c3a680ed1cbd001e01a80471b1a29d42ff8601000e1dc40938489018e042c0474035821a019401a80248287001470b410d95c20392056c563015a493c0ca410b82f202741ed875506a2293a032c04700ca3d642b68e1880cb011c04e8f4702f20674778404780ca3cb402380651d1a1cb40f5810f0bfe102412e4013813a004a032c04700ca1cb40a1814480cb011c0bc809d1de23d1c03285ff021601cc4b4800702ba00bc3018ec509321a2c8dd85e3048e065403b8f58821702747a381bd02460764762817109b23862032c047013a3d1c0de81791de23dcc032807312f63d6411b87e711450196023809d1e8e06f40bc8ef10e5a25a4003815d0ee200bc76284990d1646ec08685e302c6091c0128f592286042c30285310d5e3c9c2008064808f3984728872d008e051608780e4808f05e471f8145008e01cc04e8e5d01822fcc89180831cbe09b46fc85ff030a052c4ea8e6a808f001c0ae84bb008e0c2c47f924f00c5011e2f18195008e00920cac00709761dc44b48563083a1d8c0a54047800e12640ca80470689065600384990ee225a4302814b0d5e14c43338401033105163008145000e0a0c24c80251cce070c21b8b61036505168a1807302f2027472f8e3f028a39720c0ce17013a2fcc70a4175813a3d147ac8153831a397a03fc15b0392027403f41339e8e0b5c9108b9d046d03b6002860501da220c2988095026505460a48f4c81db220c298908909321d240d580251df639ac07681f91ee503b604e8f5105aa2c646fd807314e63b3a002c0ed000a03f60278025013a03be1218e5c800b013c04e800501c6020c076802501de020c00180fd1bf209ec20489b7200a068a07eca751b1a06d412281ad031a116a077ce2314ea36340d581b5048a06b477d4005810603b40028e6b048604ca002c6070182020c8028133086e01ec0778ce919ca14c40028247049203f471c4133817e0092002c19110ae20c40b2800502a208d40dd81b7053a216a076c22f01da07ac099813d1c32388c58c9093114637e209ec09d1c2904ce04180ed03d602740998f471ea22d9c05f8401195604f2099c0ed03d6054c58c8b67220202fc0398401027a04cc56e823882a703b40f58f731cc206f405f81ab004a04cc21b8acf15ba099416a824700e601ac56a8ec512d23dc2076c09d01da29d46c681b5048a020c0d58b7f1de206b47a340ed813a385470c8b1900e603b45bb8dfb042e22d401284990106) (ReplayFast.packedGroup 6 0xd68a882050d3a399a018c015003e00b4003802f010607ac04e83dd0036043c0968fe5006e048c3e280310c521a7410240319ede3d7c1548ef6805f027401780e300e6020c58c8015243e03b47ac402f803e0054003807316323dc401482751eb100b60168b1900e600b404e802f01c63e5c6fd8ecf006200d47d4808301da450c7b14035821222d2018c245049622747b1402f803e04b47f2811f206200bc7b180391cd500be0b38e6a805b00547b9401f813a001c016801f1e9d00b604e8f50803f027401680e3005e03048028015003e020c0768f45027e043c50f8e5c805f027400a8ea5013a3eec04e8e75000e3ee40609005143e02fc7db402d805a0054017401f813a007a017c09d1ea2020c04e8f47000e027472e8f4f072202fc03a402d813a3f140168007013a3f0c05f8e7716aa3ef2016c09d1d5100560168e67005a00bc00a8e6b017e0f1400380250696041a017c09d1cb900b600c8013004705e40038ef88033008c0e2840f0032004c1da81ef01e605643f187cd095612b43b28d250066045c40b87d30059008e009809d004614c401780250aca3bb2017c40f0275008e207802303423f8a011c023081e004c04e8f03030e00c47834023881e02740118fe3030e090c4198fbd0bfe00ae002804680330064011c49903dd006620780f300461d741e28019081e027401580dd036a071c7a6809d0bfe038c53a8e1480470f1400c8013013a030480280231f8e3c340178fe31f6a00c62ff8004805f0274298856503a63f02011c3c50026027468e853103a6008c36e8245006a00bc2b28191162200c201ac6dd048a02743388005032220c469380e323a6011a018c09d159602cc7a8402f9e0e17fc7854023813a3ef42b28f068033103c0e280690ef6004c23e80230afa07142078019011a063c25489390fa600bc1d181dd10f61f7476e8d24805f063c49c89010fa624c446184af081e07141e083c5063e00bc07f8d250fc2409c42188f3112a0edc1dc8b37022a055c19d80e10a9204bc33b85ae805f0714016883b11de3b7408a402d84160de200cc1c5081e03646928019022a00ae46b812c80332bec06d87330e720b44207801907460f0c23382190f6a15f40a6837900ae02ac3f287d323aa19e425788cb025e0ee443740198432103c43d91231fca47541bc8b370676061c0f6918a8027004c00c806b021a06340124019802601ac0728ae1013a001c00c82431f7d0066072801304a2043a009c803005e103c0158019045e1cb404e802d018204b40c8813501e6061c0f787e111ae20c41c183c309320b7427280131e52071c0b08165022a05647f682a311da377c3064013a43e02740098073095a3b02016c02d013a3d52017c02b013a001c7a7402b80560302016c09d10e60a5427f808a8057006416d880d224600b41e2803f074a12647f1853101ce00ac11b402d805a001c7ca8e21001e001c04e81b5006e29d479a402d85b611f4017401988fa006416d802d005f07142078b37108620ec3f0912311de00c40198fed07460e9c16181150afa0f0c3af84b1117e2a5c76e402d800e3d8400c802d000e047401785ff1f2a061c20085ef019500be00280ed019500b600c8007006a3cd200cc007013a3d3c1cd809d0031008e0e2840f02b1003e16d8236800f003c011802f00ee00b402981eb004a2c640038f730b8e39aa003c015001e00bc01191431632014c0168025000e01ac23e843700ca018c7bb4065804600b40178025086e00548a1800f00a601dc0f5800700d611f42e38e6f00c70484100894303ce0312029c023019a003a017c02f082e19ec00a402f801e008c0178365091a037c8c6400f8046450c00740399b2a1f9c01c400f80aa003c01680530046001c0358073004a3ddc730817f1e5a018c7b985ff1ede047c0c880a3119e1f340da80f7012d018e003802d00d627ec09c801480c30df41c2830700d9014e0118dfb00aa00b4003806b00e60094031889d116a09140fa8499097212fc029807b00c22b3403288510d4e0c2c06b801480f7008c031889d116a026424c8dfb03ea096c1228bb500aa0094039807f00f6044203fc023116a12fc25c889d04b61a9c2e9830b0f660bbc2ad817680f701ec5c5815e80a7008c031889d116a026424c8dfb03ea096c1228bb500aa009403980070ce217fc4b68053061201ee0038023005a01ac0968809002a29a478c80659dfe077c77b406380aa00b4012800700d6005403281110bfe018a032c023005a009400a812d1012001c0358dfb02fe3af40d58a690391014e02a81110bfe39aa007c02300a60f140c380b108023fa400781e50932005416e801b09ca2b6a007c053023e3fdc1e28607073600b4039800f248e063471c8e6f1bf214a40e7405380a617fc02a802d000e01ac012818d002a018e0d580619cd639bc4fd8e3e80a701540128e6700462954016c02d0c06018404e8023005a17fc7a680531eaa067c039818700ee10042f78014805b008c04e802d22863d52016c063005a008c27282dd093201841dc81e480c7001c035402d813a3d440308023013a1bbc140801508c60b1472e87370a623f8c24684990a3605542008409005a0092030c053013a3d1a029c09d1c2a008c04e80611e5222d425c84bf0932227412d8245176a2c640398b8b10a2145c7a6830b03be))) (q (ReplayFast.packedGroup 6 0x3ddc0098f668017005472f800b1cc1005627780151eb210240d781791ddd005627780cd00e608447b78ca701f23b12009c0cd0089004605f8025000e003e0828179039100360fe827a8007001c05f8e27004a387c00180171c120e7c2ff8e22801708440668072800f000405f8e1d0002001c73280851ed900265bf8258800f000404e80251e96002412c8f8d12ca2d9a002c1bd00ba08dc12282c5058d00060418001000e027400680051e6a00dc12f83dd001601ac0078f6102f201dc0098073024600d4710400f84be0f7404e8007001a001479a80371e9e11f40d58943002625ec008400b84be0f7404e8007001a001479a80371e9e11f40018017001e250a002c00d0002001c04e800b163201cc0028f29006e006404e80051cba1034003800d1e5200dc0058b1900e6408c09185311e3a3b02002c00b001a005400d801d00d6084c0028f3a803b394458c8d6f00e5006e00680151ca207140058b1900e6000400cc025021e0fe42f7401580162c640398001002a009408785ef0ebe10040ff4015813a001c01b800b163201cc006847d07ba06ac4a18015161e01aa00ac00d042600145ac8e6e8017002c016800d002a3cb458f803e802b0064005802d007e00340008007013a39847288119006e009442985ef0036111c2a58401085611d405481d70932410c05a8048801b005400681ab002500360068015001700fc0008671003e02fc0d58025003a364c0058237204601ac0e285310bb2220c737401f807e0b540d5801d9c7e00647784015801a027405f81ab004a005400f8eed1c7e08a400e401f800e003458c8073017e06ac0c8885701821fdc00a8025013a067472e824f00d637ec089876711690056003809d02563d3a006c001000e027400a9101017e02cc039801f048a00340098b7f116a3e5424c81df14dd003600085ff003e000400a80bf016601cc0128007013a003403380f504b622d425f8029061202041e580b7004500a60398001000e01c4011c13f00d500360008015017e02cc00f80252202001c6c9802d176a098412d89d9001a0c24038806b117a008c778400d800202fc059805b02f6020400680bd044a353200fc0bf004a440400f8013113a00b2009c0071cd23dc40098ef8804708c445e8e3e803f027444e8066802b005444e8e16802b001400a8b1900e6000412285ff116a12640af40159c32000400a80250bde001c429854b085611d42b28ae1088e006c02f8001013a012c03081fb03e60c2412d81410bfe345c8c1828d02d100560038e2100020f740598073013a00547a38e61038a454400ecb5900d5005600c8df8800b180c000c005000e02740008015034a007400a8055003e009200ec001005201540128007013a3e7c7a885d91f5100560038055004a0014017803f002a00740f5401580aa0004012802f000a118c17882c5028220640038255061200e4029834b002a248421b8252803b02a408c8f70802b0154012804700a5000601780051032005413181eb0002001c09e80a91c410056000800700d601cc00e8e208003001c04e8005005e050440c801500022c646d2860116ce0f44209802316fe09fa011c38d19ea033a000c0150c0200e401f806b005e001423182c5000e008c7b88001008607aa011c06b00aa009421b80070bae3e8c4fd8022803b00bc0028819048a118c16289c7072e12642988d1c800b00c43968131003a00ac00a8005000e056c7b08f631cbe006450f8f59112a2c64031401d806203940188015000a001c5708f61004a00740164031802a0014003809d00623d84035805701c629d40da805080af0054002803100d6001c7b0802b037e01460168b1916ce0fe4039402b80560052017c05100ae00bc0f58015000a02747a28f631eb22c6403980831cbe0194012801b06e627e47614065802a001402b8e5f00a23d6458c8f63005e02747a280071ec2287c44a80639bf640c4520405180ae0054002805080bf3d8400c8e5e80af015c01f800700c6017c01781eb02fe39a2031c02f163e07aa02fc163004a00bc02b81eb000e00fc08c80391ee2017c7304057805e07ac58c80731b4a001c04e805680bf490450f4057810e00dc091402f802a001c04e802f00ae2c640378413116a01cc5d2889d093212fc122825b00c60c24300817d00be05ac0da82270c5a47a41e483a900d60c2c35889c7013602447a78f9f04ca3be2031c291005d015e0178055243e005404888c5000e0274029804703062db405780bc80a700e400381d4808f001c6fc80191c4100fe003809d1e9e3d1c00c8e5c8073001c7cf8f73003239aa017c02f002a060c018c143002900be00a809d000e05b40b59103055e180414c837f03c100b672f80191eb100a63008014803f10dc8ea809519562224298840115a633ea00ac02d003e005400380310052020c0178f711eb200e40e8810e8073001c8a18000805f020c014803102b600bc00e825e805f00c400f802d000e020c017889d116a091424c803900d604fc7ca81df22863e8a01cd1d511121cb40878095195614c42008cfb075e13946754031810603b400381eb013a00dc00f8015000e00bc0f580311ee23d847108e6902fe01ac091803590be3b32018c02d0062009400f802f03d600d40358213007200b40f5803f22863e6a01fc3910df100e67af83911cbd) (q (ReplayFast.packedGroup 5 0x5402780251df23bdc71f80131df5000604181ab0002001c00b806a800f002c0048011000e013c01280030c06062477d821b1ec5000600380090022013c01280030002003c0c481c08003000400580090022001c0278025000603ac04481f7195620e42988401058a1d641d7875b0eee1e6c38c400f8012013c01281ab001d005e00580070012013c5cf8024802b003404e801116fe001a006c0830012001c027800d0049002604e8001000e00440048b7f1c3900260008f8900123e2c02780250006180c7c68e6500270dc400540098016000400880e90002002c00880071cca013c01280031d92020c0d58ef500123d7470e82d50082180c1108f8d080210dc51880a700e606d402640098002004402780250006180c7c687970112062470e4003800e004c001809d00020022009c00103d63a3405f81ab00b23cc479d80c30049000e009822f00063802009ce0f0002385c0038e1d0016380413d80bf04360092003c011000e004c0058017004a006c03e8001058a00547ac801900e6005c0128f6d003a3b14175803c803b00541a08f58802b0054005401b803620e47ac401b8002005c012801b1ef21694096800100163db47f29079211a025c5a189df01a5006e0008017004a39847b68179068203447788ec50a862e02009c0070026009400bc0bf1d25004e0038f710002002c7b6810501823a4c77880fb1cc1001e0098001002e0224003818b0035001e008801b000e007440f8020803b3b34251834b02a9001e04e801100360d2c0948155000e01ca00dc04f004a000406091231cca10248a28cab1a3e040200bc0170021006613182c6802f004c00b8019152636ec71c40198016000400c8001002e03340398ec9171e399200bc00b0002005c6c48d8500f204b406087dd20f2448c732840903a645140aa81370a6e14f428784570bba206c00d82d703263d746b880328037002c0008237036a05bc130801991a63d7200bc0790a820c7409680c110b21024404908d20ae05e471f800b0a820b6c5cb8016802300040d8400b813a002c02780ef0049002e0008f4b1e8e020c00581ab1dd9002e05f803a800b05e40008005013a00440058f4a802f039c10680d28023004c0ad83dd03990016041804f02b600440278025020a00047328001013a00147a5401585aa00f2005c00b0027013c012400b801600047ae800107ba056c70e8e650106090c7b681ab12862b740138073048e238c764401183560722007c1051ddd002e1ee815b001d001e24c80a080070004001860704b1000e0018011000e027405f8025001606ac5bf81fd1ded002e05f80250022000c003800b1cde) (ReplayFast.packedGroup 0 0x2800d0002020c0d580030c0600240278025020a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43457 : (runProg 6 (evenMask 217) (s43457,get4 s43457 0) p43457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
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
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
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
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h57 h66 h70 h75 h83 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u35 (R u3 (R u1 Z92 1) 3) 35)
  have u7 := (R u35 (R u3 (R u1 Z101 1) 3) 35)
  have u11 := (R u35 (R u3 (R u1 Z103 1) 3) 35)
  have u19 := (R u35 (R u3 (R u1 Z104 1) 3) 35)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s43457 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3436,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1198,Z5043,Z1198,Z1198⟩,⟨Z1924,Z5687,Z1924,Z1924⟩,⟨(R u115 (R u113 Z2603 113) 115),(R (R (R (R Z6735 u4 4) u7 7) u19 19) u83 83),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨Z478,Z3641,Z478,Z478⟩,⟨Z1360,Z5144,Z1360,Z1360⟩,⟨(R (R Z2105 u9 9) u33 33),Z5836,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2810 u51 51),(R Z7016 u70 70),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z665,Z3829,Z665,Z665⟩,⟨Z1513,Z5262,Z1513,Z1513⟩,⟨(R u75 Z2234 75),(R Z6098 u70 70),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3044,(R (R Z7422 u19 19) u83 83),Z3044,Z3044⟩⟩,⟨⟨Z1030,Z4791,Z1030,Z1030⟩,⟨(R u96 Z1646 96),Z5413,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),(R (R Z6419 u19 19) u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3207,(R (R Z7608 u19 19) u83 83),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3463,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1236 96),Z5066,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1967,Z5723,Z1967,Z1967⟩,⟨(R u115 Z2663 115),(R (R (R Z6813 u4 4) u19 19) u83 83),(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R Z510 u66 66),Z3672,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1420 32),Z5170,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2144,Z5865,Z2144,Z2144⟩,⟨Z2853,(R (R (R Z7105 u7 7) u19 19) u83 83),Z2853,Z2853⟩⟩,⟨⟨(R Z718 u70 70),Z3862,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u96 Z1546 96),Z5292,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),(R Z6168 u7 7),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3092,Z7476,Z3092,Z3092⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4871,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5477,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2405 48),(R (R Z6438 u19 19) u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3252,(R (R Z7624 u19 19) u83 83),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z341,Z3522,Z341,Z341⟩,⟨(R (R Z1305 u81 81) u121 121),Z5087,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2013,Z5751,Z2013,Z2013⟩,⟨(R u49 Z2700 49),(R Z6934 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z565,Z3719,Z565,Z565⟩,⟨(R u96 Z1458 96),Z5192,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2168,(R Z5964 u4 4),Z2168,Z2168⟩,⟨Z2959,(R (R Z7215 u19 19) u83 83),Z2959,Z2959⟩⟩,⟨⟨(R u75 Z768 75),Z3881,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1577 32),Z5312,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2312,(R (R Z6298 u19 19) u83 83),Z2312,Z2312⟩,⟨Z3125,Z7560,Z3125,Z3125⟩⟩,⟨⟨Z1103,Z4911,Z1103,Z1103⟩,⟨(R u35 Z1819 35),Z5538,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u112 Z2436 112),Z6532,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7664,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z403 u70 70),Z3579,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1341,Z5117,Z1341,Z1341⟩,⟨(R u48 Z2045 48),Z5794,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2775,(R (R (R Z6961 u19 19) u70 70) u83 83),Z2775,Z2775⟩⟩,⟨⟨Z634,Z3773,Z634,Z634⟩,⟨Z1497,Z5234,Z1497,Z1497⟩,⟨Z2187,(R Z6046 u70 70),Z2187,Z2187⟩,⟨Z2999,Z7269,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4752,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1627 32),Z5378,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2337,Z6344,Z2337,Z2337⟩,⟨Z3168,(R (R Z7583 u19 19) u83 83),Z3168,Z3168⟩⟩,⟨⟨(R Z1145 u70 70),Z4998,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1874,Z5597,Z1874,Z1874⟩,⟨(R u112 Z2473 112),Z6664,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨Z186,Z3445,Z186,Z186⟩,⟨(R u32 Z1206 32),Z5053,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1931,Z5697,Z1931,Z1931⟩,⟨Z2645,(R (R (R Z6780 u4 4) u19 19) u83 83),Z2645,Z2645⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3649,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1385 u11 11) u19 19),Z5149,(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2110,Z5842,Z2110,Z2110⟩,⟨(R u115 Z2820 115),(R (R (R Z7069 u7 7) u19 19) u83 83),(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨Z670,Z3842,Z670,Z670⟩,⟨Z1517,Z5266,Z1517,Z1517⟩,⟨(R u48 Z2247 48),(R (R (R Z6118 u7 7) u19 19) u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3054,Z7429,Z3054,Z3054⟩⟩,⟨⟨(R Z1036 u83 83),Z4812,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u96 Z1650 96),Z5427,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),(R (R Z6423 u19 19) u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3222,(R (R Z7612 u19 19) u83 83),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z263,Z3488,Z263,Z263⟩,⟨(R u96 Z1244 96),Z5070,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z1975 u70 70),Z5732,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2673,(R (R (R Z6817 u4 4) u19 19) u83 83),Z2673,Z2673⟩⟩,⟨⟨(R u75 Z542 75),Z3697,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u32 Z1430 32),Z5175,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2151,Z5871,Z2151,Z2151⟩,⟨Z2867,(R Z7112 u7 7),Z2867,Z2867⟩⟩,⟨⟨(R Z723 u70 70),Z3868,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1556 96),Z5297,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z6194,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3103,(R (R Z7489 u19 19) u83 83),Z3103,Z3103⟩⟩,⟨⟨Z1076,Z4883,Z1076,Z1076⟩,⟨Z1749,Z5486,Z1749,Z1749⟩,⟨(R u48 Z2409 48),(R (R Z6446 u19 19) u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3259,(R (R Z7628 u19 19) u83 83),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3531,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1316,Z5097,Z1316,Z1316⟩,⟨Z2023,Z5764,Z2023,Z2023⟩,⟨Z2742,(R Z6940 u70 70),Z2742,Z2742⟩⟩,⟨⟨(R u75 Z593 75),Z3756,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨Z1472,Z5200,Z1472,Z1472⟩,⟨Z2172,(R Z5992 u4 4),Z2172,Z2172⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7220 u19 19) u83 83),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z777,Z3885,Z777,Z777⟩,⟨(R u32 Z1581 32),Z5338,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2320,Z6308,Z2320,Z2320⟩,⟨(R Z3131 u57 57),(R (R Z7570 u19 19) u83 83),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1119,Z4917,Z1119,Z1119⟩,⟨Z1856,Z5547,Z1856,Z1856⟩,⟨(R u48 Z2457 48),Z6566,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3324,Z7681,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z440 65),Z3614,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,Z5127,Z1348,Z1348⟩,⟨(R u112 Z2058 112),Z5807,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z6966 u19 19) u70 70) u83 83),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3797,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1501,Z5247,Z1501,Z1501⟩,⟨(R u35 Z2197 35),(R (R (R Z6051 u19 19) u70 70) u83 83),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7404,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4761,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1632 32),Z5390,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2341,(R (R Z6352 u19 19) u83 83),Z2341,Z2341⟩,⟨Z3180,(R (R Z7587 u19 19) u83 83),Z3180,Z3180⟩⟩,⟨⟨Z1152,Z5013,Z1152,Z1152⟩,⟨(R (R Z1894 u5 5) u33 33),Z5634,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2477 112),Z6680,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3451,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1215 32),Z5058,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1948,Z5706,Z1948,Z1948⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6796 u4 4),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z495,Z3658,Z495,Z495⟩,⟨(R u75 Z1398 75),Z5153,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5855,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u115 Z2830 115),(R (R (R Z7096 u7 7) u19 19) u83 83),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z678,Z3852,Z678,Z678⟩,⟨(R u32 Z1522 32),Z5272,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),(R Z6140 u7 7),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3074,Z7438,Z3074,Z3074⟩⟩,⟨⟨(R Z1040 u83 83),Z4848,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u96 Z1654 96),Z5453,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R (R Z6427 u19 19) u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3233,(R (R Z7616 u19 19) u83 83),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3496,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1255,Z5076,Z1255,Z1255⟩,⟨Z1980,Z5738,Z1980,Z1980⟩,⟨(R u49 Z2686 49),(R (R Z6895 u7 7) u70 70),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u75 Z550 75),Z3704,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1444 96),Z5182,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2159,Z5887,Z2159,Z2159⟩,⟨Z2879,(R Z7127 u7 7),Z2879,Z2879⟩⟩,⟨⟨(R (R Z746 u7 7) u11 11),Z3873,(R (R Z746 u7 7) u11 11),(R (R Z746 u7 7) u11 11)⟩,⟨(R u96 Z1560 96),Z5302,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,Z6210,Z2295,Z2295⟩,⟨Z3108,(R (R Z7494 u19 19) u83 83),Z3108,Z3108⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z4892,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5505,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2428 112),Z6472,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3264,(R (R Z7632 u19 19) u83 83),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z353,Z3555,Z353,Z353⟩,⟨Z1330,Z5105,Z1330,Z1330⟩,⟨(R Z2028 u99 99),Z5772,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2749,(R (R (R Z6946 u19 19) u70 70) u83 83),Z2749,Z2749⟩⟩,⟨⟨(R u75 Z600 75),Z3761,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1481,Z5204,Z1481,Z1481⟩,⟨Z2179,(R Z6014 u4 4),Z2179,Z2179⟩,⟨Z2985,(R (R Z7224 u19 19) u83 83),Z2985,Z2985⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4737,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5356,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2329,Z6324,Z2329,Z2329⟩,⟨Z3147,(R (R Z7574 u19 19) u83 83),Z3147,Z3147⟩⟩,⟨⟨Z1126,Z4935,Z1126,Z1126⟩,⟨Z1860,Z5568,Z1860,Z1860⟩,⟨(R u48 Z2462 48),Z6620,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3333,Z7745,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z447 65) 75),Z3618,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1352,Z5134,Z1352,Z1352⟩,⟨(R u112 Z2067 112),Z5815,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2787,(R (R (R Z6970 u19 19) u70 70) u83 83),Z2787,Z2787⟩⟩,⟨⟨Z651,Z3813,Z651,Z651⟩,⟨Z1505,Z5253,Z1505,Z1505⟩,⟨(R u35 Z2206 35),(R Z6062 u70 70),(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨(R u115 Z3030 115),(R (R Z7413 u19 19) u83 83),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z989,Z4766,Z989,Z989⟩,⟨(R u32 Z1636 32),Z5396,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2345,(R (R Z6404 u19 19) u83 83),Z2345,Z2345⟩,⟨Z3189,(R (R Z7592 u19 19) u83 83),Z3189,Z3189⟩⟩,⟨⟨Z1178,Z5019,Z1178,Z1178⟩,⟨Z1901,Z5652,Z1901,Z1901⟩,⟨(R u112 Z2481 112),Z6700,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z232 65),Z3456,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1221 32),Z5062,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1955,Z5713,Z1955,Z1955⟩,⟨(R u115 Z2659 115),(R (R (R Z6808 u4 4) u19 19) u83 83),(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z504,Z3665,Z504,Z504⟩,⟨(R Z1408 u83 83),Z5165,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2136,Z5859,Z2136,Z2136⟩,⟨(R Z2837 u117 117),(R (R (R Z7101 u7 7) u19 19) u83 83),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z695,Z3858,Z695,Z695⟩,⟨(R u32 Z1532 32),Z5286,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),(R Z6152 u7 7),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3080,Z7463,Z3080,Z3080⟩⟩,⟨⟨Z1051,Z4861,Z1051,Z1051⟩,⟨(R u96 Z1658 96),Z5462,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,(R (R Z6433 u19 19) u83 83),Z2401,Z2401⟩,⟨Z3248,(R (R Z7620 u19 19) u83 83),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z330,Z3515,Z330,Z330⟩,⟨Z1281,Z5081,Z1281,Z1281⟩,⟨Z1991,Z5745,Z1991,Z1991⟩,⟨(R u49 Z2693 49),(R (R (R Z6904 u19 19) u70 70) u83 83),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z3710,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u96 Z1451 96),Z5186,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2164,Z5951,Z2164,Z2164⟩,⟨Z2891,Z7196,Z2891,Z2891⟩⟩,⟨⟨(R u75 Z761 75),Z3877,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1573 32),Z5306,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2306,Z6224,Z2306,Z2306⟩,⟨Z3115,(R (R Z7498 u19 19) u83 83),Z3115,Z3115⟩⟩,⟨⟨Z1099,Z4902,Z1099,Z1099⟩,⟨(R u35 (R u3 Z1774 3) 35),Z5528,(R u35 (R u3 Z1774 3) 35),(R u35 (R u3 Z1774 3) 35)⟩,⟨(R u112 Z2432 112),Z6508,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7647,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z3564,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1337,Z5111,Z1337,Z1337⟩,⟨(R u48 Z2038 48),Z5785,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2756 u50 50),(R Z6953 u70 70),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z618,Z3765,Z618,Z618⟩,⟨Z1485,Z5217,Z1485,Z1485⟩,⟨Z2183,(R Z6026 u4 4),Z2183,Z2183⟩,⟨(R (R Z2994 u114 114) u121 121),Z7240,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4744,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5366,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2333,Z6332,Z2333,Z2333⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7578 u19 19) u83 83),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z1139,Z4960,Z1139,Z1139⟩,⟨(R Z1869 u99 99),Z5580,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u48 Z2468 48),Z6640,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3341⟩⟩,⟨⟨⟨Z459,Z3633,Z459,Z459⟩,⟨Z1356,Z5139,Z1356,Z1356⟩,⟨(R u112 Z2074 112),Z5825,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2797,(R Z6981 u70 70),Z2797,Z2797⟩⟩,⟨⟨Z658,Z3823,Z658,Z658⟩,⟨Z1509,Z5258,Z1509,Z1509⟩,⟨(R u75 Z2225 75),(R Z6084 u70 70),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u115 Z3034 115),(R (R Z7418 u19 19) u83 83),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨(R Z1015 u4 4),Z4774,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u32 Z1642 32),Z5402,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2352 48),(R (R Z6409 u19 19) u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3193,(R (R Z7596 u19 19) u83 83),Z3193,Z3193⟩⟩,⟨⟨Z1190,Z5032,Z1190,Z1190⟩,⟨(R Z1919 u97 97),Z5679,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u112 Z2485 112),(R (R (R (R Z6718 u4 4) u19 19) u70 70) u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3437,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R Z1199 u83 83),Z5045,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z1925,Z5689,Z1925,Z1925⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z6747 u4 4) u7 7),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3644,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1364,Z5145,Z1364,Z1364⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5837,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2813 u51 51),(R Z7019 u70 70),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z666,Z3830,Z666,Z666⟩,⟨Z1514,Z5263,Z1514,Z1514⟩,⟨(R Z2236 u99 99),(R Z6100 u70 70),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u115 Z3045 115),Z7423,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z1031,Z4792,Z1031,Z1031⟩,⟨(R u96 Z1647 96),Z5414,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),(R (R Z6420 u19 19) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3208,(R (R Z7609 u19 19) u83 83),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3464,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u96 Z1238 96),Z5067,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1972 u70 70),Z5727,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u115 Z2664 115),(R (R (R Z6814 u4 4) u19 19) u83 83),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R Z511 u66 66),Z3675,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1424 32),Z5172,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2145,Z5867,Z2145,Z2145⟩,⟨Z2864,(R (R (R Z7106 u7 7) u19 19) u83 83),Z2864,Z2864⟩⟩,⟨⟨(R Z719 u70 70),Z3863,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1547 96),Z5293,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),(R (R Z6182 u19 19) u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3094,Z7479,Z3094,Z3094⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4875,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5480,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),(R (R Z6440 u19 19) u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3253,(R (R Z7625 u19 19) u83 83),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z342,Z3524,Z342,Z342⟩,⟨(R (R Z1306 u81 81) u121 121),Z5091,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2017,Z5752,Z2017,Z2017⟩,⟨Z2705,(R Z6935 u70 70),Z2705,Z2705⟩⟩,⟨⟨(R Z588 u11 11),Z3733,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1463,Z5194,Z1463,Z1463⟩,⟨Z2169,(R (R (R Z5978 u4 4) u19 19) u83 83),Z2169,Z2169⟩,⟨Z2962,(R (R Z7216 u19 19) u83 83),Z2962,Z2962⟩⟩,⟨⟨(R u75 Z769 75),Z3882,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u32 Z1578 32),Z5328,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2313,(R (R Z6299 u19 19) u83 83),Z2313,Z2313⟩,⟨(R Z3126 u57 57),Z7563,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z1104,Z4914,Z1104,Z1104⟩,⟨(R u35 Z1820 35),Z5540,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u112 Z2437 112),Z6548,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3318,Z7673,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3589,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1342,Z5120,Z1342,Z1342⟩,⟨(R u48 Z2047 48),Z5798,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2776,(R (R (R Z6963 u19 19) u70 70) u83 83),Z2776,Z2776⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3774,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1498,Z5236,Z1498,Z1498⟩,⟨Z2188,(R Z6048 u70 70),Z2188,Z2188⟩,⟨Z3005,Z7287,Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4757,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z5380,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2338,Z6348,Z2338,Z2338⟩,⟨Z3175,(R (R Z7584 u19 19) u83 83),Z3175,Z3175⟩⟩,⟨⟨(R Z1146 u70 70),Z5001,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1879,Z5603,Z1879,Z1879⟩,⟨(R u112 Z2474 112),Z6670,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨Z187,Z3446,Z187,Z187⟩,⟨(R u32 Z1209 32),Z5055,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1932,Z5701,Z1932,Z1932⟩,⟨Z2646,(R Z6783 u4 4),Z2646,Z2646⟩⟩,⟨⟨Z486,Z3652,Z486,Z486⟩,⟨(R u75 Z1389 75),Z5150,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2113,Z5848,Z2113,Z2113⟩,⟨Z2821,(R Z7070 u7 7),Z2821,Z2821⟩⟩,⟨⟨Z671,Z3847,Z671,Z671⟩,⟨Z1518,Z5267,Z1518,Z1518⟩,⟨(R u48 Z2248 48),(R (R (R Z6119 u7 7) u19 19) u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3060,Z7430,Z3060,Z3060⟩⟩,⟨⟨(R Z1037 u83 83),Z4816,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u96 Z1651 96),Z5429,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),(R (R Z6424 u19 19) u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3224,(R (R Z7613 u19 19) u83 83),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z267,Z3491,Z267,Z267⟩,⟨(R u96 Z1245 96),Z5071,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z1976 u70 70),Z5733,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2674,(R (R (R (R Z6888 u7 7) u19 19) u70 70) u83 83),Z2674,Z2674⟩⟩,⟨⟨(R u75 Z544 75),Z3699,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1431 32),Z5177,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2153,Z5872,Z2153,Z2153⟩,⟨Z2869,(R Z7113 u7 7),Z2869,Z2869⟩⟩,⟨⟨Z724,Z3869,Z724,Z724⟩,⟨(R u96 Z1557 96),Z5298,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),Z6204,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3104,(R (R Z7490 u19 19) u83 83),Z3104,Z3104⟩⟩,⟨⟨Z1082,Z4885,Z1082,Z1082⟩,⟨(R (R Z1759 u97 97) u114 114),Z5488,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2410 48),(R (R Z6448 u19 19) u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3260,(R (R Z7629 u19 19) u83 83),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3533,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1317,Z5100,Z1317,Z1317⟩,⟨(R Z2024 u99 99),Z5766,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2743,(R Z6943 u70 70),Z2743,Z2743⟩⟩,⟨⟨(R u75 Z594 75),Z3758,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1476,Z5201,Z1476,Z1476⟩,⟨Z2176,(R Z6002 u4 4),Z2176,Z2176⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7221 u19 19) u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3886,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5339,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2326,Z6310,Z2326,Z2326⟩,⟨Z3134,(R (R Z7571 u19 19) u83 83),Z3134,Z3134⟩⟩,⟨⟨Z1121,Z4926,Z1121,Z1121⟩,⟨Z1857,Z5549,Z1857,Z1857⟩,⟨(R u48 Z2458 48),Z6604,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3326,Z7711,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3615,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z5131,Z1349,Z1349⟩,⟨(R u112 Z2061 112),Z5808,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R Z6967 u19 19) u70 70) u83 83),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z646,Z3799,Z646,Z646⟩,⟨Z1502,Z5248,Z1502,Z1502⟩,⟨(R u35 Z2200 35),(R (R (R Z6052 u19 19) u70 70) u83 83),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7407,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4762,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1633 32),Z5391,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2342,Z6380,Z2342,Z2342⟩,⟨Z3181,(R (R Z7589 u19 19) u83 83),Z3181,Z3181⟩⟩,⟨⟨Z1163,Z5014,Z1163,Z1163⟩,⟨(R (R Z1896 u5 5) u33 33),Z5635,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2478 112),Z6686,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3452,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),Z5059,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1950,Z5707,Z1950,Z1950⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6800 u4 4),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z497,Z3660,Z497,Z497⟩,⟨Z1399,Z5155,Z1399,Z1399⟩,⟨(R (R Z2133 u97 97) u121 121),Z5856,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R u115 Z2831 115),(R (R (R Z7097 u7 7) u19 19) u83 83),(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨Z679,Z3854,Z679,Z679⟩,⟨(R u32 Z1523 32),Z5273,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),(R Z6142 u7 7),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3075,Z7439,Z3075,Z3075⟩⟩,⟨⟨Z1041,Z4850,Z1041,Z1041⟩,⟨(R u96 Z1655 96),Z5455,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),(R (R Z6428 u19 19) u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3234,(R (R Z7617 u19 19) u83 83),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3510,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5077,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u35 Z1983 35),Z5742,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨(R u49 Z2687 49),(R (R Z6898 u7 7) u70 70),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u75 Z551 75),Z3706,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1445 96),Z5183,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2160,Z5934,Z2160,Z2160⟩,⟨Z2882,(R Z7147 u7 7),Z2882,Z2882⟩⟩,⟨⟨(R Z747 u11 11),Z3874,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1561 96),Z5303,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2300,Z6212,Z2300,Z2300⟩,⟨Z3109,(R (R Z7495 u19 19) u83 83),Z3109,Z3109⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z4893,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5508,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2429 112),Z6476,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7638,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u7 7),Z3559,(R (R Z375 u4 4) u7 7),(R (R Z375 u4 4) u7 7)⟩,⟨Z1333,Z5108,Z1333,Z1333⟩,⟨Z2030,Z5776,Z2030,Z2030⟩,⟨Z2750,(R Z6948 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z605,Z3762,Z605,Z605⟩,⟨Z1482,Z5206,Z1482,Z1482⟩,⟨Z2180,(R Z6018 u4 4),Z2180,Z2180⟩,⟨Z2988,(R (R Z7225 u19 19) u83 83),Z2988,Z2988⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4739,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5359,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2330,Z6326,Z2330,Z2330⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7575 u19 19) u83 83),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z1128,Z4939,Z1128,Z1128⟩,⟨Z1863,Z5571,Z1863,Z1863⟩,⟨(R u48 Z2463 48),Z6628,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z449 65),Z3619,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1353,Z5136,Z1353,Z1353⟩,⟨(R u112 Z2070 112),Z5816,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2789,(R Z6971 u70 70),Z2789,Z2789⟩⟩,⟨⟨Z652,Z3816,Z652,Z652⟩,⟨Z1506,Z5254,Z1506,Z1506⟩,⟨(R Z2212 u11 11),(R Z6064 u70 70),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3031,(R (R Z7415 u19 19) u83 83),Z3031,Z3031⟩⟩,⟨⟨Z1002,Z4767,Z1002,Z1002⟩,⟨(R u32 Z1638 32),Z5397,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2349 48),(R (R Z6405 u19 19) u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3190,(R (R Z7593 u19 19) u83 83),Z3190,Z3190⟩⟩,⟨⟨Z1184,Z5028,Z1184,Z1184⟩,⟨Z1906,Z5658,Z1906,Z1906⟩,⟨(R u112 Z2482 112),Z6708,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z233 65),Z3458,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1229 96),Z5063,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1956,Z5716,Z1956,Z1956⟩,⟨(R u115 Z2660 115),(R (R (R Z6810 u4 4) u19 19) u83 83),(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨(R Z506 u66 66),Z3666,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1414 32),Z5166,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2138,Z5860,Z2138,Z2138⟩,⟨Z2840,(R (R (R Z7102 u7 7) u19 19) u83 83),Z2840,Z2840⟩⟩,⟨⟨Z697,Z3859,Z697,Z697⟩,⟨(R u32 Z1533 32),Z5287,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),(R Z6156 u7 7),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3081,Z7467,Z3081,Z3081⟩⟩,⟨⟨Z1057,Z4862,Z1057,Z1057⟩,⟨Z1712,Z5463,Z1712,Z1712⟩,⟨(R u48 Z2402 48),(R (R Z6434 u19 19) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3249,(R (R Z7621 u19 19) u83 83),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z335,Z3517,Z335,Z335⟩,⟨Z1286,Z5082,Z1286,Z1286⟩,⟨(R Z2001 u7 7),Z5746,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R u49 Z2694 49),(R Z6906 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z3712,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u96 Z1452 96),Z5188,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2165,(R (R Z5954 u4 4) u70 70),Z2165,Z2165⟩,⟨Z2892,Z7199,Z2892,Z2892⟩⟩,⟨⟨(R u75 Z762 75),Z3878,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1574 32),Z5308,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2307,Z6228,Z2307,Z2307⟩,⟨Z3119,(R (R Z7499 u19 19) u83 83),Z3119,Z3119⟩⟩,⟨⟨Z1100,Z4903,Z1100,Z1100⟩,⟨(R u35 (R u3 Z1783 3) 35),Z5530,(R u35 (R u3 Z1783 3) 35),(R u35 (R u3 Z1783 3) 35)⟩,⟨(R u112 Z2433 112),Z6510,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7648,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z385,Z3566,Z385,Z385⟩,⟨Z1338,Z5113,Z1338,Z1338⟩,⟨(R u48 Z2039 48),Z5788,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2757 u50 50),(R Z6956 u70 70),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z621,Z3767,Z621,Z621⟩,⟨Z1486,Z5220,Z1486,Z1486⟩,⟨Z2184,(R (R Z6032 u7 7) u70 70),Z2184,Z2184⟩,⟨(R (R Z2996 u114 114) u121 121),Z7243,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z883,Z4745,Z883,Z883⟩,⟨(R u96 Z1606 96),Z5368,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2334,Z6334,Z2334,Z2334⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7580 u19 19) u83 83),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z1142 u70 70),Z4969,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1870,Z5582,Z1870,Z1870⟩,⟨(R u48 Z2469 48),Z6644,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3372⟩⟩,⟨⟨⟨Z471,Z3635,Z471,Z471⟩,⟨Z1357,Z5140,Z1357,Z1357⟩,⟨(R u112 Z2076 112),Z5826,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2807,(R Z6985 u70 70),Z2807,Z2807⟩⟩,⟨⟨Z659,Z3826,Z659,Z659⟩,⟨Z1510,Z5259,Z1510,Z1510⟩,⟨Z2227,(R Z6088 u70 70),Z2227,Z2227⟩,⟨Z3035,(R (R Z7419 u19 19) u83 83),Z3035,Z3035⟩⟩,⟨⟨Z1027,Z4778,Z1027,Z1027⟩,⟨(R u96 Z1643 96),Z5404,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),(R (R Z6412 u19 19) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3201,(R (R Z7605 u19 19) u83 83),Z3201,Z3201⟩⟩,⟨⟨Z1194,Z5036,Z1194,Z1194⟩,⟨(R (R Z1920 u97 97) u117 117),Z5680,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u112 Z2487 112),(R (R Z6719 u4 4) u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z184,Z3439,Z184,Z184⟩,⟨Z1201,Z5046,Z1201,Z1201⟩,⟨Z1927,Z5691,Z1927,Z1927⟩,⟨(R u115 (R (R Z2626 u83 83) u99 99) 115),(R (R (R Z6751 u4 4) u19 19) u83 83),(R u115 (R (R Z2626 u83 83) u99 99) 115),(R u115 (R (R Z2626 u83 83) u99 99) 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3645,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1373,Z5146,Z1373,Z1373⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5839,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u115 Z2818 115),(R (R (R Z7040 u7 7) u19 19) u83 83),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨Z667,Z3831,Z667,Z667⟩,⟨Z1515,Z5264,Z1515,Z1515⟩,⟨Z2242,(R Z6112 u7 7),Z2242,Z2242⟩,⟨(R Z3048 u121 121),Z7426,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z1034,Z4793,Z1034,Z1034⟩,⟨(R u96 Z1648 96),Z5417,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),(R (R Z6421 u19 19) u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3210,(R (R Z7610 u19 19) u83 83),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z261,Z3465,Z261,Z261⟩,⟨(R u96 Z1241 96),Z5068,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z1973 u70 70),Z5730,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2671,(R (R (R Z6815 u4 4) u19 19) u83 83),Z2671,Z2671⟩⟩,⟨⟨(R u75 Z539 75),Z3677,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u32 Z1425 32),Z5173,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2146,Z5868,Z2146,Z2146⟩,⟨Z2865,(R Z7108 u7 7),Z2865,Z2865⟩⟩,⟨⟨Z720,Z3864,Z720,Z720⟩,⟨(R u96 Z1548 96),Z5294,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),(R (R Z6184 u19 19) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3099,Z7482,Z3099,Z3099⟩⟩,⟨⟨Z1070,Z4876,Z1070,Z1070⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5481,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R (R Z6442 u19 19) u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3257,(R (R Z7626 u19 19) u83 83),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z346,Z3525,Z346,Z346⟩,⟨Z1307,Z5093,Z1307,Z1307⟩,⟨Z2018,Z5760,Z2018,Z2018⟩,⟨Z2734,(R Z6938 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z3750,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨Z1466,Z5197,Z1466,Z1466⟩,⟨Z2170,(R (R (R Z5980 u4 4) u19 19) u83 83),Z2170,Z2170⟩,⟨Z2965,(R (R Z7217 u19 19) u83 83),Z2965,Z2965⟩⟩,⟨⟨Z770,Z3883,Z770,Z770⟩,⟨(R u32 Z1579 32),Z5330,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2314,(R (R Z6300 u19 19) u83 83),Z2314,Z2314⟩,⟨(R Z3127 u57 57),(R (R Z7567 u19 19) u83 83),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z1105,Z4915,Z1105,Z1105⟩,⟨(R u35 Z1821 35),Z5541,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2453,Z6552,Z2453,Z2453⟩,⟨Z3320,Z7674,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z434 65) 75),Z3591,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1343,Z5121,Z1343,Z1343⟩,⟨(R u48 Z2048 48),Z5801,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2780,(R (R (R Z6964 u19 19) u70 70) u83 83),Z2780,Z2780⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3793,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1499,Z5240,Z1499,Z1499⟩,⟨Z2189,(R (R (R Z6049 u19 19) u70 70) u83 83),Z2189,Z2189⟩,⟨Z3009,(R (R Z7398 u19 19) u83 83),Z3009,Z3009⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4758,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1629 32),Z5381,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2339,(R (R Z6349 u19 19) u83 83),Z2339,Z2339⟩,⟨Z3176,(R (R Z7585 u19 19) u83 83),Z3176,Z3176⟩⟩,⟨⟨(R Z1147 u70 70),Z5002,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1885,Z5624,Z1885,Z1885⟩,⟨(R u112 Z2475 112),Z6672,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3447,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1210 32),Z5056,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1934,Z5703,Z1934,Z1934⟩,⟨Z2647,(R Z6787 u4 4),Z2647,Z2647⟩⟩,⟨⟨Z488,Z3654,Z488,Z488⟩,⟨Z1390,Z5151,Z1390,Z1390⟩,⟨Z2116,Z5849,Z2116,Z2116⟩,⟨Z2822,(R (R (R Z7082 u7 7) u19 19) u83 83),Z2822,Z2822⟩⟩,⟨⟨Z676,Z3848,Z676,Z676⟩,⟨(R u32 Z1520 32),Z5270,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2249 48),(R (R (R Z6120 u7 7) u19 19) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3061,Z7431,Z3061,Z3061⟩⟩,⟨⟨(R Z1038 u83 83),Z4822,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R u96 Z1652 96),Z5430,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),(R (R Z6425 u19 19) u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3228,(R (R Z7614 u19 19) u83 83),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3493,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z5072,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1977,Z5734,Z1977,Z1977⟩,⟨(R Z2680 u114 114),(R (R Z6890 u7 7) u70 70),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u75 Z545 75),Z3701,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1432 32),Z5179,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2156,(R Z5879 u70 70),Z2156,Z2156⟩,⟨Z2870,(R Z7120 u7 7),Z2870,Z2870⟩⟩,⟨⟨Z740,Z3870,Z740,Z740⟩,⟨(R u96 Z1558 96),Z5299,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),Z6205,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3105,(R (R Z7491 u19 19) u83 83),Z3105,Z3105⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z4887,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5497,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2411 48),Z6452,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3261,(R (R Z7630 u19 19) u83 83),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3536,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1327,Z5101,Z1327,Z1327⟩,⟨(R Z2025 u99 99),Z5768,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2744,(R Z6944 u70 70),Z2744,Z2744⟩⟩,⟨⟨(R u75 Z595 75),Z3759,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1477,Z5202,Z1477,Z1477⟩,⟨Z2177,(R Z6008 u4 4),Z2177,Z2177⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7222 u19 19) u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4733,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5345,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2327,Z6320,Z2327,Z2327⟩,⟨Z3135,(R (R Z7572 u19 19) u83 83),Z3135,Z3135⟩⟩,⟨⟨Z1122,Z4930,Z1122,Z1122⟩,⟨Z1858,Z5557,Z1858,Z1858⟩,⟨(R u48 Z2460 48),Z6608,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3328,Z7726,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z443 65) 75),Z3616,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1350,Z5132,Z1350,Z1350⟩,⟨(R u112 Z2064 112),Z5809,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R (R Z6968 u19 19) u70 70) u83 83),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z647,Z3801,Z647,Z647⟩,⟨Z1503,Z5250,Z1503,Z1503⟩,⟨Z2201,(R Z6056 u70 70),Z2201,Z2201⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7411 u19 19) u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4763,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1634 32),Z5393,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2343,Z6384,Z2343,Z2343⟩,⟨Z3182,(R (R Z7590 u19 19) u83 83),Z3182,Z3182⟩⟩,⟨⟨(R (R Z1173 u7 7) u19 19),Z5015,(R (R Z1173 u7 7) u19 19),(R (R Z1173 u7 7) u19 19)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5649,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u112 Z2479 112),Z6688,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),Z3454,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1218 32),Z5060,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1951,Z5711,Z1951,Z1951⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z6806 u4 4) u19 19) u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z498,Z3661,Z498,Z498⟩,⟨(R u75 Z1402 75),Z5160,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R (R Z2134 u97 97) u121 121),Z5857,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R u115 Z2832 115),(R (R (R Z7099 u7 7) u19 19) u83 83),(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨Z680,Z3855,Z680,Z680⟩,⟨(R u32 Z1530 32),Z5275,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2259 48),(R Z6146 u7 7),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3077,Z7441,Z3077,Z3077⟩⟩,⟨⟨Z1042,Z4854,Z1042,Z1042⟩,⟨(R u96 Z1656 96),Z5456,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R (R Z6430 u19 19) u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3235,(R (R Z7618 u19 19) u83 83),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z328,Z3512,Z328,Z328⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5078,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u35 Z1988 35),Z5743,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R u49 Z2688 49),(R Z6902 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u75 Z557 75),Z3707,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1446 96),Z5184,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2161,Z5942,Z2161,Z2161⟩,⟨Z2887,(R (R Z7189 u19 19) u83 83),Z2887,Z2887⟩⟩,⟨⟨(R Z748 u7 7),Z3875,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨Z1570,Z5304,Z1570,Z1570⟩,⟨Z2302,Z6214,Z2302,Z2302⟩,⟨Z3113,(R (R Z7496 u19 19) u83 83),Z3113,Z3113⟩⟩,⟨⟨Z1095,Z4899,Z1095,Z1095⟩,⟨(R u35 Z1770 35),Z5522,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2430 112),Z6480,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7640,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z377 u7 7),Z3560,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1335,Z5109,Z1335,Z1335⟩,⟨(R u48 Z2032 48),Z5777,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2754,(R Z6949 u70 70),Z2754,Z2754⟩⟩,⟨⟨Z611,Z3763,Z611,Z611⟩,⟨Z1483,Z5211,Z1483,Z1483⟩,⟨Z2181,(R Z6020 u4 4),Z2181,Z2181⟩,⟨Z2991,(R (R Z7226 u19 19) u83 83),Z2991,Z2991⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4741,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5361,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2331,Z6328,Z2331,Z2331⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7576 u19 19) u83 83),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z1130,Z4948,Z1130,Z1130⟩,⟨(R Z1865 u99 99),Z5575,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u48 Z2465 48),Z6632,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3620,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1354,Z5137,Z1354,Z1354⟩,⟨(R u112 Z2071 112),Z5817,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2795,(R Z6972 u70 70),Z2795,Z2795⟩⟩,⟨⟨Z653,Z3820,Z653,Z653⟩,⟨Z1507,Z5256,Z1507,Z1507⟩,⟨Z2218,(R Z6072 u70 70),Z2218,Z2218⟩,⟨Z3032,(R (R Z7416 u19 19) u83 83),Z3032,Z3032⟩⟩,⟨⟨Z1004,Z4768,Z1004,Z1004⟩,⟨(R u32 Z1639 32),Z5399,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2350 48),(R (R Z6406 u19 19) u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3191,(R (R Z7594 u19 19) u83 83),Z3191,Z3191⟩⟩,⟨⟨Z1188,Z5029,Z1188,Z1188⟩,⟨Z1912,Z5662,Z1912,Z1912⟩,⟨(R u112 Z2483 112),Z6710,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z237 65),Z3460,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1232 96),Z5064,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1958,Z5720,Z1958,Z1958⟩,⟨(R u115 Z2661 115),(R (R (R Z6811 u4 4) u19 19) u83 83),(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R Z507 u66 66),Z3668,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1418 32),Z5167,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2139,Z5861,Z2139,Z2139⟩,⟨Z2841,(R (R (R Z7103 u7 7) u19 19) u83 83),Z2841,Z2841⟩⟩,⟨⟨Z703,Z3860,Z703,Z703⟩,⟨(R u32 Z1534 32),Z5290,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),(R Z6160 u7 7),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3082,Z7468,Z3082,Z3082⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4864,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1723,Z5473,Z1723,Z1723⟩,⟨(R u48 Z2403 48),(R (R Z6435 u19 19) u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3250,(R (R Z7622 u19 19) u83 83),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z336,Z3519,Z336,Z336⟩,⟨(R (R Z1302 u81 81) u121 121),Z5083,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2006,Z5748,Z2006,Z2006⟩,⟨(R u49 Z2698 49),(R Z6914 u70 70),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z3713,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1456 96),Z5189,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2166,(R (R Z5956 u4 4) u70 70),Z2166,Z2166⟩,⟨Z2946,(R (R Z7202 u19 19) u83 83),Z2946,Z2946⟩⟩,⟨⟨(R u75 Z763 75),Z3879,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1575 32),Z5309,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2309,Z6230,Z2309,Z2309⟩,⟨Z3120,(R (R Z7500 u19 19) u83 83),Z3120,Z3120⟩⟩,⟨⟨Z1101,Z4904,Z1101,Z1101⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5531,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u112 Z2434 112),Z6512,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7661,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z398,Z3572,Z398,Z398⟩,⟨Z1339,Z5114,Z1339,Z1339⟩,⟨(R u48 Z2041 48),Z5791,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2759 u50 50),(R (R (R Z6959 u19 19) u70 70) u83 83),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z622,Z3769,Z622,Z622⟩,⟨Z1488,Z5224,Z1488,Z1488⟩,⟨Z2185,(R Z6036 u70 70),Z2185,Z2185⟩,⟨(R (R Z2997 u114 114) u121 121),Z7247,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z894,Z4749,Z894,Z894⟩,⟨(R u96 Z1607 96),Z5374,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2335,Z6336,Z2335,Z2335⟩,⟨Z3158,(R (R Z7581 u19 19) u83 83),Z3158,Z3158⟩⟩,⟨⟨Z1143,Z4975,Z1143,Z1143⟩,⟨Z1871,Z5583,Z1871,Z1871⟩,⟨(R u48 Z2471 48),Z6648,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3375⟩⟩,⟨⟨⟨Z472,Z3637,Z472,Z472⟩,⟨Z1358,Z5141,Z1358,Z1358⟩,⟨Z2083,Z5833,Z2083,Z2083⟩,⟨(R Z2808 u51 51),(R Z6989 u70 70),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z660,Z3827,Z660,Z660⟩,⟨Z1511,Z5260,Z1511,Z1511⟩,⟨(R u75 Z2228 75),(R Z6090 u70 70),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u115 Z3042 115),(R (R Z7420 u19 19) u83 83),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z1028,Z4779,Z1028,Z1028⟩,⟨(R u96 Z1644 96),Z5406,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),(R (R Z6417 u19 19) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3205,(R (R Z7606 u19 19) u83 83),Z3205,Z3205⟩⟩,⟨⟨(R Z1195 u83 83),Z5038,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5683,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6721 u4 4) u70 70),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z185,Z3441,Z185,Z185⟩,⟨(R u32 Z1203 32),Z5052,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1930,Z5692,Z1930,Z1930⟩,⟨Z2628,(R Z6779 u4 4),Z2628,Z2628⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3647,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1381 u11 11) u19 19),Z5147,(R (R Z1381 u11 11) u19 19),(R (R Z1381 u11 11) u19 19)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5841,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u115 Z2819 115),(R Z7050 u7 7),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨Z668,Z3832,Z668,Z668⟩,⟨Z1516,Z5265,Z1516,Z1516⟩,⟨(R u48 Z2243 48),(R (R (R Z6117 u7 7) u19 19) u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3052,Z7428,Z3052,Z3052⟩⟩,⟨⟨Z1035,Z4797,Z1035,Z1035⟩,⟨(R u96 Z1649 96),Z5420,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),(R (R Z6422 u19 19) u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3211,(R (R Z7611 u19 19) u83 83),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z262,Z3467,Z262,Z262⟩,⟨(R u96 Z1242 96),Z5069,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1974 u70 70),Z5731,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2672,(R (R (R Z6816 u4 4) u19 19) u83 83),Z2672,Z2672⟩⟩,⟨⟨(R u75 Z541 75),Z3680,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u32 Z1426 32),Z5174,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2150,Z5870,Z2150,Z2150⟩,⟨Z2866,(R Z7110 u7 7),Z2866,Z2866⟩⟩,⟨⟨(R Z721 u70 70),Z3866,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1549 96),Z5296,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z6190,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3101,Z7485,Z3101,Z3101⟩⟩,⟨⟨Z1071,Z4881,Z1071,Z1071⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5484,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R (R Z6444 u19 19) u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3258,(R (R Z7627 u19 19) u83 83),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3528,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1315,Z5096,Z1315,Z1315⟩,⟨Z2019,Z5761,Z2019,Z2019⟩,⟨Z2736,(R Z6939 u70 70),Z2736,Z2736⟩⟩,⟨⟨(R Z591 u4 4),Z3755,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1471,Z5198,Z1471,Z1471⟩,⟨Z2171,(R Z5990 u4 4),Z2171,Z2171⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7219 u19 19) u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z774,Z3884,Z774,Z774⟩,⟨(R u32 Z1580 32),Z5333,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2315,Z6304,Z2315,Z2315⟩,⟨(R Z3130 u57 57),(R (R Z7568 u19 19) u83 83),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1114,Z4916,Z1114,Z1114⟩,⟨(R Z1844 u4 4),Z5544,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u48 Z2456 48),Z6560,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3322,Z7675,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3613,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1347,Z5122,Z1347,Z1347⟩,⟨(R u48 Z2050 48),Z5804,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R (R Z6965 u19 19) u70 70) u83 83),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3794,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1500,Z5242,Z1500,Z1500⟩,⟨(R u35 Z2191 35),(R (R (R Z6050 u19 19) u70 70) u83 83),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3018,Z7403,Z3018,Z3018⟩⟩,⟨⟨Z920,Z4760,Z920,Z920⟩,⟨(R u32 Z1630 32),Z5389,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2340,(R (R Z6351 u19 19) u83 83),Z2340,Z2340⟩,⟨Z3179,(R (R Z7586 u19 19) u83 83),Z3179,Z3179⟩⟩,⟨⟨Z1148,Z5007,Z1148,Z1148⟩,⟨(R (R Z1893 u5 5) u33 33),Z5628,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2476 112),Z6676,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3449,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1212 32),Z5057,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1943,Z5704,Z1943,Z1943⟩,⟨Z2648,(R (R (R Z6793 u4 4) u19 19) u83 83),Z2648,Z2648⟩⟩,⟨⟨Z491,Z3656,Z491,Z491⟩,⟨(R u75 Z1396 75),Z5152,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2122,Z5852,Z2122,Z2122⟩,⟨Z2823,(R (R (R Z7095 u7 7) u19 19) u83 83),Z2823,Z2823⟩⟩,⟨⟨Z677,Z3849,Z677,Z677⟩,⟨(R u32 Z1521 32),Z5271,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2253 48),(R Z6132 u7 7),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3073,Z7434,Z3073,Z3073⟩⟩,⟨⟨(R Z1039 u83 83),Z4847,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u96 Z1653 96),Z5452,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),(R (R Z6426 u19 19) u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3229,(R (R Z7615 u19 19) u83 83),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3495,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1254,Z5075,Z1254,Z1254⟩,⟨(R u35 Z1978 35),Z5737,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R u49 Z2682 49),(R (R Z6894 u7 7) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u75 Z548 75),Z3703,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1440 96),Z5181,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2158,(R Z5883 u7 7),Z2158,Z2158⟩,⟨Z2878,(R Z7124 u7 7),Z2878,Z2878⟩⟩,⟨⟨(R (R Z745 u7 7) u11 11),Z3871,(R (R Z745 u7 7) u11 11),(R (R Z745 u7 7) u11 11)⟩,⟨(R u96 Z1559 96),Z5301,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2292,Z6208,Z2292,Z2292⟩,⟨Z3107,(R (R Z7493 u19 19) u83 83),Z3107,Z3107⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z4888,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5501,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2427,Z6464,Z2427,Z2427⟩,⟨Z3262,(R (R Z7631 u19 19) u83 83),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z3553,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1329,Z5104,Z1329,Z1329⟩,⟨Z2027,Z5770,Z2027,Z2027⟩,⟨Z2748,(R Z6945 u70 70),Z2748,Z2748⟩⟩,⟨⟨(R u75 Z599 75),Z3760,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1480,Z5203,Z1480,Z1480⟩,⟨Z2178,(R Z6012 u4 4),Z2178,Z2178⟩,⟨Z2984,(R (R Z7223 u19 19) u83 83),Z2984,Z2984⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4735,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5353,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2328,Z6321,Z2328,Z2328⟩,⟨Z3141,(R (R Z7573 u19 19) u83 83),Z3141,Z3141⟩⟩,⟨⟨Z1125,Z4932,Z1125,Z1125⟩,⟨Z1859,Z5566,Z1859,Z1859⟩,⟨(R u48 Z2461 48),Z6612,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3331,Z7729,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z446 65) 75),Z3617,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1351,Z5133,Z1351,Z1351⟩,⟨(R u112 Z2065 112),Z5813,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2786 u114 114),(R (R (R Z6969 u19 19) u70 70) u83 83),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z650,Z3810,Z650,Z650⟩,⟨Z1504,Z5251,Z1504,Z1504⟩,⟨(R u35 Z2203 35),(R Z6060 u70 70),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7412 u19 19) u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4764,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1635 32),Z5395,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2344,(R (R Z6402 u19 19) u83 83),Z2344,Z2344⟩,⟨Z3184,(R (R Z7591 u19 19) u83 83),Z3184,Z3184⟩⟩,⟨⟨Z1177,Z5017,Z1177,Z1177⟩,⟨Z1899,Z5651,Z1899,Z1899⟩,⟨(R u112 Z2480 112),Z6698,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z231 65),Z3455,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1219 32),Z5061,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1953,Z5712,Z1953,Z1953⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6807 u4 4) u19 19) u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z501,Z3663,Z501,Z501⟩,⟨(R u75 Z1405 75),Z5164,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R (R Z2135 u97 97) u121 121),Z5858,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z2833,(R (R (R Z7100 u7 7) u19 19) u83 83),Z2833,Z2833⟩⟩,⟨⟨Z694,Z3856,Z694,Z694⟩,⟨(R u32 Z1531 32),Z5280,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),(R Z6148 u7 7),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3078,Z7447,Z3078,Z3078⟩⟩,⟨⟨Z1044,Z4860,Z1044,Z1044⟩,⟨(R u96 Z1657 96),Z5459,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),(R (R Z6432 u19 19) u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3236,(R (R Z7619 u19 19) u83 83),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z329,Z3514,Z329,Z329⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5080,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u35 Z1989 35),Z5744,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R u49 Z2692 49),(R Z6903 u70 70),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z3708,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u96 Z1450 96),Z5185,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2162,Z5943,Z2162,Z2162⟩,⟨Z2890,Z7191,Z2890,Z2890⟩⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z3876,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨Z1572,Z5305,Z1572,Z1572⟩,⟨Z2303,Z6218,Z2303,Z2303⟩,⟨Z3114,(R (R Z7497 u19 19) u83 83),Z3114,Z3114⟩⟩,⟨⟨Z1096,Z4900,Z1096,Z1096⟩,⟨(R u35 (R u3 Z1772 3) 35),Z5525,(R u35 (R u3 Z1772 3) 35),(R u35 (R u3 Z1772 3) 35)⟩,⟨(R u112 Z2431 112),Z6492,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7644,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z3561,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨Z1336,Z5110,Z1336,Z1336⟩,⟨(R u48 Z2035 48),Z5784,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2755 u50 50),(R Z6952 u70 70),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z617,Z3764,Z617,Z617⟩,⟨Z1484,Z5213,Z1484,Z1484⟩,⟨Z2182,(R Z6022 u4 4),Z2182,Z2182⟩,⟨(R (R Z2993 u114 114) u121 121),Z7235,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4743,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5362,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2332,Z6330,Z2332,Z2332⟩,⟨(R Z3155 u117 117),(R (R Z7577 u19 19) u83 83),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z1134,Z4950,Z1134,Z1134⟩,⟨(R Z1866 u99 99),Z5577,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u48 Z2466 48),Z6636,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z452 65),Z3632,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,Z5138,Z1355,Z1355⟩,⟨(R u112 Z2073 112),Z5819,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2796,(R Z6976 u70 70),Z2796,Z2796⟩⟩,⟨⟨Z654,Z3821,Z654,Z654⟩,⟨Z1508,Z5257,Z1508,Z1508⟩,⟨(R u75 Z2219 75),(R Z6080 u70 70),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u115 Z3033 115),(R (R Z7417 u19 19) u83 83),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z4773,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨(R u32 Z1640 32),Z5401,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2351 48),(R (R Z6408 u19 19) u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3192,(R (R Z7595 u19 19) u83 83),Z3192,Z3192⟩⟩,⟨⟨Z1189,Z5030,Z1189,Z1189⟩,⟨(R (R Z1918 u97 97) u117 117),Z5671,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u112 Z2484 112),(R (R Z6717 u4 4) u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z238 65),Z3462,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1235 96),Z5065,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1962,Z5721,Z1962,Z1962⟩,⟨(R u115 Z2662 115),(R (R (R Z6812 u4 4) u19 19) u83 83),(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨(R Z509 u66 66),Z3670,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1419 32),Z5168,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2141,Z5862,Z2141,Z2141⟩,⟨Z2846,(R (R (R Z7104 u7 7) u19 19) u83 83),Z2846,Z2846⟩⟩,⟨⟨Z704,Z3861,Z704,Z704⟩,⟨(R u32 Z1535 32),Z5291,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),(R Z6164 u7 7),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3088,Z7474,Z3088,Z3088⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4866,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5476,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R (R Z6436 u19 19) u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3251,(R (R Z7623 u19 19) u83 83),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z340,Z3521,Z340,Z340⟩,⟨(R (R Z1304 u81 81) u121 121),Z5086,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2007,Z5749,Z2007,Z2007⟩,⟨(R u49 Z2699 49),(R (R (R Z6933 u19 19) u70 70) u83 83),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z3715,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u96 Z1457 96),Z5191,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2167,(R (R Z5960 u4 4) u7 7),Z2167,Z2167⟩,⟨Z2958,Z7212,Z2958,Z2958⟩⟩,⟨⟨(R u75 Z767 75),Z3880,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1576 32),Z5311,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2311,(R (R Z6297 u19 19) u83 83),Z2311,Z2311⟩,⟨Z3121,Z7557,Z3121,Z3121⟩⟩,⟨⟨Z1102,Z4910,Z1102,Z1102⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨(R u112 Z2435 112),Z6528,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7662,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z401 u70 70),Z3575,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1340,Z5116,Z1340,Z1340⟩,⟨(R u48 Z2044 48),Z5792,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2774,(R (R (R Z6960 u19 19) u70 70) u83 83),Z2774,Z2774⟩⟩,⟨⟨Z628,Z3771,Z628,Z628⟩,⟨Z1489,Z5230,Z1489,Z1489⟩,⟨Z2186,(R Z6044 u70 70),Z2186,Z2186⟩,⟨(R Z2998 u114 114),Z7249,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4751,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1608 96),Z5376,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2336,Z6340,Z2336,Z2336⟩,⟨Z3163,(R (R Z7582 u19 19) u83 83),Z3163,Z3163⟩⟩,⟨⟨(R Z1144 u70 70),Z4977,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1873,Z5586,Z1873,Z1873⟩,⟨(R u112 Z2472 112),Z6656,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3376⟩⟩,⟨⟨⟨Z475,Z3639,Z475,Z475⟩,⟨Z1359,Z5143,Z1359,Z1359⟩,⟨Z2084,Z5834,Z2084,Z2084⟩,⟨(R Z2809 u51 51),(R Z6991 u70 70),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z663,Z3828,Z663,Z663⟩,⟨Z1512,Z5261,Z1512,Z1512⟩,⟨(R u75 Z2231 75),(R Z6092 u70 70),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u115 Z3043 115),(R (R Z7421 u19 19) u83 83),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z1029,Z4789,Z1029,Z1029⟩,⟨(R u96 Z1645 96),Z5407,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),(R (R Z6418 u19 19) u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3206,(R (R Z7607 u19 19) u83 83),Z3206,Z3206⟩⟩,⟨⟨(R Z1196 u83 83),Z5040,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5685,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R (R Z6725 u4 4) u70 70),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43457 ok43457)
