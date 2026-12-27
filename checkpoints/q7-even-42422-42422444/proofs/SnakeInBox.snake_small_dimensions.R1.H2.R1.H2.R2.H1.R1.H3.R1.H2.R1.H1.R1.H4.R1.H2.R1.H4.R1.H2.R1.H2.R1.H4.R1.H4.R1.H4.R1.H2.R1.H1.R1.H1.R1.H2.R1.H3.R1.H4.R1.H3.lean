import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s26223 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6862891440528599253016) (lf 90117) (lf 90117)) (node (lf 1378133375302656034) (lf 8043708253324154880046) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 65426781003799) (lf 141303753949302) (lf 65426781003799) (lf 65426781003799)) (node (lf 3514795) (lf 90167335747610) (lf 3514795) (lf 3514795))) (node (node (lf 113811198828687) (lf 7896026202248525037592) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094124061) (lf 9371927886321861476428) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 9002902895471056437256) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 9002758795676143108132) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 8043735265026314502172) (lf 1302559) (lf 1302559)) (node (lf 11953868503918762827780) (lf 738678858970333196) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 136355079848104) (lf 76973196804108) (lf 136355079848104) (lf 136355079848104)) (node (lf 3162467) (lf 91267653271590) (lf 3162467) (lf 3162467))) (node (node (lf 128104447402149) (lf 6641611585233067819048) (lf 128104447402149) (lf 128104447402149)) (node (lf 114362968211596) (lf 1157552658589745188) (lf 114362968211596) (lf 114362968211596)) (node (lf 66528306077785) (lf 91262015455254) (lf 66528306077785) (lf 66528306077785)) (node (lf 1143997876691820568) (lf 7382859858) (lf 1143997876691820568) (lf 1143997876691820568)))) (node (node (node (lf 40134926016521) (lf 7895918115857467949080) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 9371783759039157452854) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 639585919380340744) (lf 8120901719) (lf 8120901719)) (node (lf 3440913) (lf 5503336474) (lf 3440913) (lf 3440913))) (node (node (lf 6493974569610265067656) (lf 7822347312344609701912) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16980091037) (lf 9372026966613175435342) (lf 16980091037) (lf 16980091037)) (node (lf 14967070879) (lf 6051171644292049518604) (lf 14967070879) (lf 14967070879)) (node (lf 3408193) (lf 891802893421166628) (lf 3408193) (lf 3408193))) (node (node (lf 999903581619609742) (lf 7822176178857304195102) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 117661570236615) (lf 738668406630522894) (lf 117661570236615) (lf 117661570236615)) (node (lf 1974385) (lf 1098956382188814350) (lf 1974385) (lf 1974385)) (node (lf 3244399) (lf 1107994367903711282) (lf 3244399) (lf 3244399))) (node (node (lf 12550791341) (lf 7896026211044618059816) (lf 12550791341) (lf 12550791341)) (node (lf 999913480378695822) (lf 8657715250) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1702428837122097210) (lf 90167201529878) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 1080959575597105187))) (node (node (node (lf 106507) (lf 8043537104443686584344) (lf 106507) (lf 106507)) (node (lf 1107989974287311014) (lf 8043681238323460374586) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564270233) (lf 74774172876808) (lf 14564270233) (lf 14564270233)) (node (lf 3195163) (lf 1044943972181000218) (lf 3195163) (lf 3195163))) (node (node (lf 47830836387863) (lf 6862900449926877265948) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292319) (lf 9372063002007264231514) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 891789696731136012) (lf 1827037) (lf 1827037)) (node (lf 3342663) (lf 891803990382493734) (lf 3342663) (lf 3342663))) (node (node (lf 10773132750418941878306) (lf 9371765731446508404766) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 128106595147973) (lf 141302814277654) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727329169461) (lf 747675610717143054) (lf 68727329169461) (lf 68727329169461)) (node (lf 3375481) (lf 891820483862380612) (lf 3375481) (lf 3375481))) (node (node (lf 1433647) (lf 7896134297435675148328) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 141300532396102) (lf 16174948559) (lf 16174948559)) (node (lf 69827243663423) (lf 134148203626518) (lf 69827243663423) (lf 69827243663423)) (lf 963883575726948387))) (node (node (node (lf 112161729937549) (lf 7822203197156533583896) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416622761) (lf 9372080998813587701818) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 9002758780282980319240) (lf 1810525) (lf 1810525)) (node (lf 3260709) (lf 127551536955418) (lf 3260709) (lf 3260709))) (node (node (lf 50029725442059) (lf 9371720694350722990108) (lf 50029725442059) (lf 50029725442059)) (node (lf 1548473) (lf 88519813251080) (lf 1548473) (lf 1548473)) (node (lf 1908841) (lf 8560036924712169029644) (lf 1908841) (lf 1908841)) (node (lf 3227987) (lf 8560181054193896308774) (lf 3227987) (lf 3227987))) (node (node (lf 100617059377319) (lf 9298059819944828796958) (lf 100617059377319) (lf 100617059377319)) (node (lf 181425459019852) (lf 17247649818) (lf 181425459019852) (lf 181425459019852)) (node (lf 66528440148023) (lf 882783600478027790) (lf 66528440148023) (lf 66528440148023)) (node (lf 3441021) (lf 1098987168514850886) (lf 3441021) (lf 3441021))) (node (node (lf 3288702993) (lf 9150503889449974857772) (lf 3288702993) (lf 3288702993)) (node (lf 64327672045651) (lf 141302814310504) (lf 64327672045651) (lf 64327672045651)) (node (lf 2105593) (lf 7382646806) (lf 2105593) (lf 2105593)) (lf 8043483056850111528976)))) (node (node (node (node (lf 872488965) (lf 8043483061248158040088) (lf 872488965) (lf 872488965)) (node (lf 64325255864371) (lf 9371765743541136310324) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215052822) (lf 7305541231908302716936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211529) (lf 91262820859930) (lf 3211529) (lf 3211529))) (node (node (lf 113261375897743) (lf 9371765728147973521432) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107765) (lf 9298276018015710412876) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 74774173335560) (lf 1826911) (lf 1826911)) (node (lf 3195187) (lf 90165456814116) (lf 3195187) (lf 3195187))) (node (node (lf 34636696870927) (lf 9298140883638609985564) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747322053) (lf 88520081686540) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129722466349) (lf 78067070582798) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309923) (lf 1098969576731738150) (lf 3309923) (lf 3309923))) (node (node (lf 128105521160359) (lf 7895990182247599030312) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 90170759004196) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445145505848) (lf 5503139862) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 918821190502735902) (lf 134148204118098) (lf 918821190502735902) (lf 918821190502735902)))) (node (node (node (lf 9740205152083657170948) (lf 9297870665461944008728) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 34638307680279) (lf 7896134305132256542774) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973385241) (lf 882780298318888968) (lf 5973385241) (lf 5973385241)) (node (lf 3162391) (lf 134148203626522) (lf 3162391) (lf 3162391))) (node (node (lf 1286297) (lf 9298086838244058185752) (lf 1286297) (lf 1286297)) (node (lf 8523341883) (lf 9298140914424935563348) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 738667307118805004) (lf 17114587343) (lf 17114587343)) (node (lf 3522881) (lf 891802894360690724) (lf 3522881) (lf 3522881))) (node (node (lf 270365) (lf 9150341752166807830558) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 1157533965415399438) (lf 1646665) (lf 1646665)) (node (lf 111225898279995991998988336) (lf 738668407570071566) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3408241) (lf 7382646834) (lf 3408241) (lf 3408241))) (node (node (lf 12483674284) (lf 7379535391378320605224) (lf 12483674284) (lf 12483674284)) (node (lf 122059683840142) (lf 17247879218) (lf 122059683840142) (lf 122059683840142)) (node (lf 68727732084829) (lf 882796790993436694) (lf 68727732084829) (lf 68727732084829)) (lf 918834384642424867))) (node (node (node (lf 1155085) (lf 9371702677753190219800) (lf 1155085) (lf 1155085)) (node (lf 3825655861) (lf 8043708259921224646714) (lf 3825655861) (lf 3825655861)) (node (lf 6376087635) (lf 738665109035188232) (lf 6376087635) (lf 6376087635)) (node (lf 3326235) (lf 1107994367903711258) (lf 3326235) (lf 3326235))) (node (node (lf 1252047977422454807) (lf 7895918118056491204636) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 17114325151) (lf 9372081028500401651824) (lf 17114325151) (lf 17114325151)) (node (lf 1826977) (lf 76973196132364) (lf 1826977) (lf 1826977)) (node (lf 3539273) (lf 91266847490086) (lf 3539273) (lf 3539273))) (node (node (lf 99517413531813) (lf 7822257243650597011486) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035269) (lf 17247977494) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104933028053) (lf 891790796242960398) (lf 139104933028053) (lf 139104933028053)) (node (lf 3473785) (lf 1044942872669470788) (lf 3473785) (lf 3473785))) (node (node (lf 11142112670088899641358) (lf 9150548923247225389096) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027432081) (lf 141300532625478) (lf 14027432081) (lf 14027432081)) (node (lf 115457138711704186097745982) (lf 107759387836438) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 1144027563506122787))) (node (node (node (lf 1171471) (lf 9150368770466037219352) (lf 1171471) (lf 1171471)) (node (lf 16711622825) (lf 9150666034429723279432) (lf 16711622825) (lf 16711622825)) (node (lf 6241869853) (lf 1044909887320375304) (lf 6241869853) (lf 6241869853)) (node (lf 3211559) (lf 8188166170) (lf 3211559) (lf 3211559))) (node (node (lf 10404368998033204142090) (lf 8043600157037493141532) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1515697) (lf 88519813513224) (lf 1515697) (lf 1515697)) (node (lf 66527500509225) (lf 1044912086343630860) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391829) (lf 9076689888258703278118) (lf 3391829) (lf 3391829))) (node (node (lf 1384489) (lf 9371864810638310735902) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 10805428250) (lf 1679437) (lf 1679437)) (node (lf 1684415537855774774) (lf 891790799732785166) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3359103) (lf 1044943973389238342) (lf 3359103) (lf 3359103))) (node (node (lf 7583703057) (lf 9371900847131911159852) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262711230532) (lf 141302814425192) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3219847) (lf 135247849947158) (lf 3219847) (lf 3219847)) (lf 9371657637358869921808)))) (node (node (node (node (lf 4630618117) (lf 6420178589958019465240) (lf 4630618117) (lf 4630618117)) (node (lf 11363464596172608782372) (lf 8855419039062914973748) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122060287959238) (lf 9002641686692668473352) (lf 122060287959238) (lf 122060287959238)) (node (lf 3293453) (lf 1044926379994693658) (lf 3293453) (lf 3293453))) (node (node (lf 44531361898505) (lf 8043618169236979400728) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685107381) (lf 8855401038958056620110) (lf 12685107381) (lf 12685107381)) (node (lf 6376087583) (lf 9076842994153359736840) (lf 6376087583) (lf 6376087583)) (node (lf 3391797) (lf 1098968476816916516) (lf 3391797) (lf 3391797))) (node (node (lf 52228882882575) (lf 6346436652957855711262) (lf 52228882882575) (lf 52228882882575)) (node (lf 14228750533) (lf 141296640081932) (lf 14228750533) (lf 14228750533)) (node (lf 1639378441399271468) (lf 747675606019424270) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3228009) (lf 107759387836466) (lf 3228009) (lf 3228009))) (node (node (lf 128105521160357) (lf 7379508369780556333096) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449731143) (lf 1157552658723962918) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812229816) (lf 134148203429910) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 927833887449874467) (lf 134148606820434) (lf 927833887449874467) (lf 927833887449874467)))) (node (node (node (lf 110512261243017) (lf 6641584554839210524696) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638307581975) (lf 9371900852629469298742) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 738665108095582216) (lf 14564384981) (lf 14564384981)) (node (lf 3293463) (lf 107757643005978) (lf 3293463) (lf 3293463))) (node (node (lf 1745053) (lf 9371909843336049639448) (lf 1745053) (lf 1745053)) (node (lf 4228243487) (lf 8855419057754612645974) (lf 4228243487) (lf 4228243487)) (node (lf 778329) (lf 76971317051404) (lf 778329) (lf 778329)) (node (lf 3260741) (lf 1107975676206137380) (lf 3260741) (lf 3260741))) (node (node (lf 1319069) (lf 9371720695450234617886) (lf 1319069) (lf 1319069)) (node (lf 57729259986953) (lf 1157559254183215118) (lf 57729259986953) (lf 57729259986953)) (node (lf 140753663492272) (lf 8560027918612425900046) (lf 140753663492272) (lf 140753663492272)) (node (lf 3506545) (lf 1099005860212703282) (lf 3506545) (lf 3506545))) (node (node (lf 90673421238059478307602444) (lf 8043618178033072422952) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465169) (lf 141300398178372) (lf 5436465169) (lf 5436465169)) (node (lf 114852675792889672121417788) (lf 91266713174038) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1080966172666970147))) (node (node (node (lf 81000833945388945089052676) (lf 7895981166252251250712) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120639541) (lf 8043744288718243676218) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694811) (lf 738665113061720072) (lf 67626072694811) (lf 67626072694811)) (node (lf 3473693) (lf 7382646810) (lf 3473693) (lf 3473693))) (node (node (lf 31337759301641) (lf 9297870667660967264284) (lf 31337759301641) (lf 31337759301641)) (node (lf 499769) (lf 141303619682337) (lf 499769) (lf 499769)) (node (lf 1810593) (lf 7231862344203410636812) (lf 1810593) (lf 1810593)) (node (lf 3260747) (lf 7305793449980110340134) (lf 3260747) (lf 3260747))) (node (node (lf 12080971941) (lf 9150422816960100646942) (lf 12080971941) (lf 12080971941)) (node (lf 7969930299079227113608) (lf 91262015512602) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 138555110105300) (lf 78072707956750) (lf 138555110105300) (lf 138555110105300)) (node (lf 3219847) (lf 1107993268392181828) (lf 3219847) (lf 3219847))) (node (node (lf 12819226791) (lf 9372026945722454507560) (lf 12819226791) (lf 12819226791)) (node (lf 50033618231379) (lf 141300532723782) (lf 50033618231379) (lf 50033618231379)) (node (lf 140754602934462) (lf 107760327360534) (lf 140754602934462) (lf 140754602934462)) (lf 1135026961187029027))) (node (node (node (lf 25840603750411) (lf 7379508360984463310872) (lf 25840603750411) (lf 25840603750411)) (node (lf 67624193450035) (lf 9298086866831360507980) (lf 67624193450035) (lf 67624193450035)) (node (lf 8389369933) (lf 74774978379784) (lf 8389369933) (lf 8389369933)) (node (lf 3326247) (lf 134148606820378) (lf 3326247) (lf 3326247))) (node (node (lf 10478020867438799962124) (lf 8855274910680699322396) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 2105521) (lf 141296371859464) (lf 2105521) (lf 2105521)) (node (lf 1621361843598065704) (lf 882782498282045452) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3318163) (lf 91266847752230) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241161) (lf 8855419026968287068190) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315628109) (lf 10805526554) (lf 7315628109) (lf 7315628109)) (node (lf 139654621749462) (lf 1044913186124136462) (lf 139654621749462) (lf 139654621749462)) (node (lf 3539327) (lf 1107994367904038982) (lf 3539327) (lf 3539327))) (node (node (lf 16174686383) (lf 9150566939844758159404) (lf 16174686383) (lf 16174686383)) (node (lf 14832804037) (lf 10805526636) (lf 14832804037) (lf 14832804037)) (node (lf 3285391) (lf 1108019656671526934) (lf 3285391) (lf 3285391)) (lf 9371765723749927010320)))) (node (node (node (node (lf 22541129293829) (lf 7379409281792660979736) (lf 22541129293829) (lf 22541129293829)) (node (lf 134702591025317) (lf 9372026952319524274228) (lf 134702591025317) (lf 134702591025317)) (node (lf 135254830145734) (lf 6051171642093026263048) (lf 135254830145734) (lf 135254830145734)) (node (lf 3293455) (lf 1107976775717404698) (lf 3293455) (lf 3293455))) (node (node (lf 79724190736521) (lf 9150485864056349065240) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058205) (lf 8855419053356566134862) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 74774978854920) (lf 6375989279) (lf 6375989279)) (node (lf 3359035) (lf 882795692421578788) (lf 3359035) (lf 3359035))) (node (node (lf 122608365592719) (lf 6862945487022662680606) (lf 122608365592719) (lf 122608365592719)) (node (lf 179225630408775) (lf 1098966829160628236) (lf 179225630408775) (lf 179225630408775)) (node (lf 69826438094895) (lf 78070828711950) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309933) (lf 107760327360562) (lf 3309933) (lf 3309933))) (node (node (lf 8560081976655523119240) (lf 8043591156435308150824) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028197523471) (lf 141298385240102) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827377979451) (lf 90163309215766) (lf 69827377979451) (lf 69827377979451)) (node (lf 1080958476085461027) (lf 8188182636) (lf 1080958476085461027) (lf 1080958476085461027)))) (node (node (node (lf 109962438312073) (lf 7527028270378879615000) (lf 109962438312073) (lf 109962438312073)) (node (lf 93696104730989123407757334) (lf 9298140897932261146678) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 891787497707880456) (lf 14564368585) (lf 14564368585)) (node (lf 3424537) (lf 1098986069003108378) (lf 3424537) (lf 3424537))) (node (node (lf 14295670937) (lf 6198817663272125448220) (lf 14295670937) (lf 14295670937)) (node (lf 12819325103) (lf 9150666044325327929434) (lf 12819325103) (lf 12819325103)) (node (lf 729169) (lf 738667307118837772) (lf 729169) (lf 729169)) (node (lf 3211591) (lf 1107975676206350372) (lf 3211591) (lf 3211591))) (node (node (lf 319523) (lf 8043591150937750011934) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 107756703195158) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2007157) (lf 747675606824828942) (lf 2007157) (lf 2007157)) (node (lf 3211639) (lf 8188166194) (lf 3211639) (lf 3211639))) (node (node (lf 11611185293) (lf 9298059825442386935848) (lf 11611185293) (lf 11611185293)) (node (lf 5436416017) (lf 1157559257807093828) (lf 5436416017) (lf 5436416017)) (node (lf 1153060609204125884) (lf 107756703334422) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 1080976068271767587))) (node (node (node (lf 112711552868493) (lf 6862972505321892069400) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 9150566947541339553850) (lf 12416639157) (lf 12416639157)) (node (lf 14899970267) (lf 747672310437429256) (lf 14899970267) (lf 14899970267)) (node (lf 3522847) (lf 127550597431322) (lf 3522847) (lf 3522847))) (node (node (lf 972878685320454280) (lf 7379454319987958022172) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564857) (lf 74769005494280) (lf 1564857) (lf 1564857)) (node (lf 2105553) (lf 747674507313201164) (lf 2105553) (lf 2105553)) (node (lf 3457357) (lf 882796793812254758) (lf 3457357) (lf 3457357))) (node (node (lf 10846928735012546469922) (lf 7822320294045380313118) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8560262142083443753096) (lf 108856349040666) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1135043461982617780) (lf 7305793436785970806798) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3342715) (lf 107760327704644) (lf 3342715) (lf 3342715))) (node (node (lf 855780697969049742) (lf 9371765739143089799212) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 185823505596499) (lf 17247879250) (lf 185823505596499) (lf 185823505596499)) (node (lf 1056889) (lf 1098987168514752534) (lf 1056889) (lf 1056889)) (lf 1144050653250650147))) (node (node (node (lf 9961593105864873598986) (lf 6863008534118911098904) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11585104751533025091610) (lf 9371909871923351961676) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832853197) (lf 9076680864566774104072) (lf 14832853197) (lf 14832853197)) (node (lf 3522857) (lf 7305658340891777351716) (lf 3522857) (lf 3522857))) (node (node (lf 10478164998020239958028) (lf 8043681221830785957916) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 46734412161093) (lf 141296371974152) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835670185) (lf 1044912086343893004) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473761) (lf 1044926380263669798) (lf 3473761) (lf 3473761))) (node (node (lf 89464347826477860678565896) (lf 9372026940224896368670) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912724033677) (lf 90168610930724) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144050661371592886) (lf 1098956382189502478) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 1143993478645309456) (lf 1107994368172539974) (lf 1143993478645309456) (lf 1143993478645309456))) (node (node (lf 11879653521) (lf 9372080991117006307372) (lf 11879653521) (lf 11879653521)) (node (lf 48934106587207) (lf 10805526638) (lf 48934106587207) (lf 48934106587207)) (node (lf 3350935) (lf 891802890870751258) (lf 3350935) (lf 3350935)) (lf 9372080975723843518480))))) (node (node (node (node (node (lf 286725) (lf 7379400274593406222360) (lf 286725) (lf 286725)) (node (lf 1378133375436873762) (lf 9371927869829187059758) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 65427317907479) (lf 5239505895649074839560) (lf 65427317907479) (lf 65427317907479)) (node (lf 3547567) (lf 1098968476816801818) (lf 3547567) (lf 3547567))) (node (node (lf 95668115996815) (lf 8043600154838469885976) (lf 95668115996815) (lf 95668115996815)) (node (lf 8389107771) (lf 9150666036628746534988) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 891787501197901832) (lf 16980353229) (lf 16980353229)) (node (lf 3506477) (lf 747687706284572708) (lf 3506477) (lf 3506477))) (node (node (lf 17044242358287) (lf 9371900838335818137628) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459208065542299652) (lf 738667313360044044) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1117024664621220008) (lf 1098955282677858316) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3195235) (lf 1098969576329035814) (lf 3195235) (lf 3195235))) (node (node (lf 97318121824393) (lf 6715398561528040243240) (lf 97318121824393) (lf 97318121824393)) (node (lf 120960239378572) (lf 141298250907684) (lf 120960239378572) (lf 120960239378572)) (node (lf 66528305946681) (lf 3355656214) (lf 66528305946681) (lf 66528305946681)) (node (lf 783712100156727324) (lf 134148204101714) (lf 783712100156727324) (lf 783712100156727324)))) (node (node (node (lf 40134926082057) (lf 8043492068447412797464) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339772796967) (lf 9371846809433940754486) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401625) (lf 639585921125171208) (lf 5973401625) (lf 5973401625)) (node (lf 3457297) (lf 127550328553498) (lf 3457297) (lf 3457297))) (node (node (lf 7674638256168252850316) (lf 7896134288639582126104) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564735) (lf 9372062995410194464846) (lf 1564735) (lf 1564735)) (node (lf 14967038159) (lf 6124958620587021942796) (lf 14967038159) (lf 14967038159)) (node (lf 3440961) (lf 891802893555384356) (lf 3440961) (lf 3440961))) (node (node (lf 999903581619609742) (lf 7895963155152276619294) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 13826064583) (lf 738668412871671822) (lf 13826064583) (lf 13826064583)) (node (lf 62129856946281) (lf 1107963581577773070) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260783) (lf 108859839004722) (lf 3260783) (lf 3260783))) (node (node (lf 1433773) (lf 8043600163634562908200) (lf 1433773) (lf 1433773)) (node (lf 114363102445710) (lf 17247649842) (lf 114363102445710) (lf 114363102445710)) (node (lf 1702429936633724986) (lf 90167335747606) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 1116988373152940067))) (node (node (node (lf 1812062219) (lf 8855193843688383250456) (lf 1812062219) (lf 1812062219)) (node (lf 135252682408119) (lf 8043699252721969889338) (lf 135252682408119) (lf 135252682408119)) (node (lf 16711884953) (lf 1098953083653931016) (lf 16711884953) (lf 16711884953)) (node (lf 3244315) (lf 108858899480602) (lf 3244315) (lf 3244315))) (node (node (lf 47832447000599) (lf 7379409283991684235292) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325175) (lf 9372081016405773746266) (lf 17114325175) (lf 17114325175)) (node (lf 1827033) (lf 76971317084172) (lf 1827033) (lf 1827033)) (node (lf 3424585) (lf 91264968441894) (lf 3424585) (lf 3424585))) (node (node (lf 10773096719422698307588) (lf 7379535385880762466334) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 110514274869385) (lf 141303619682326) (lf 110514274869385) (lf 110514274869385)) (node (lf 1675407239156768852) (lf 9002758783581515202574) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3408249) (lf 891820485741428804) (lf 3408249) (lf 3408249))) (node (node (lf 61026184060967) (lf 9150512894450206359592) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027448465) (lf 1157552660871446598) (lf 14027448465) (lf 14027448465)) (node (lf 69826975227999) (lf 891820483057057814) (lf 69826975227999) (lf 69826975227999)) (lf 981897974504865827))) (node (node (node (lf 918828892453732493) (lf 7895990173451506008088) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622745) (lf 8855355999663247949896) (lf 12416622745) (lf 12416622745)) (node (lf 6241869909) (lf 747672313121783816) (lf 6241869909) (lf 6241869909)) (node (lf 3309861) (lf 7382859802) (lf 3309861) (lf 3309861))) (node (node (lf 50031738724379) (lf 8043591149838238384156) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548465) (lf 882780298318979080) (lf 1548465) (lf 1548465)) (node (lf 66528037642313) (lf 9002758782482003574796) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277139) (lf 891803992932794406) (lf 3277139) (lf 3277139))) (node (node (lf 11678318759) (lf 9371846796239801221150) (lf 11678318759) (lf 11678318759)) (node (lf 181424653697034) (lf 141302814277658) (lf 181424653697034) (lf 181424653697034)) (node (lf 69826975031351) (lf 891790797048430606) (lf 69826975031351) (lf 69826975031351)) (node (lf 3473789) (lf 1107994367903809606) (lf 3473789) (lf 3473789))) (node (node (lf 7583703085) (lf 9371864818334892130348) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158341) (lf 1157559260223012968) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105585) (lf 134148203888662) (lf 2105585) (lf 2105585)) (lf 9371648630159615164432)))) (node (node (node (node (lf 2483101701) (lf 9371648634557661675544) (lf 2483101701) (lf 2483101701)) (node (lf 33538661834789) (lf 8043618184630142189620) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415303) (lf 8559919828922833928200) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293449) (lf 882796790993436698) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 7379535382582227583000) (lf 1187857) (lf 1187857)) (node (lf 4094009373) (lf 9372062994310682837068) (lf 4094009373) (lf 4094009373)) (node (lf 6376087639) (lf 1098953083654389768) (lf 6376087639) (lf 6376087639)) (node (lf 3277107) (lf 1044925280483164196) (lf 3277107) (lf 3277107))) (node (node (lf 52228882915343) (lf 9371927859933582409756) (lf 52228882915343) (lf 52228882915343)) (node (lf 116561924391109) (lf 882794047046451212) (lf 116561924391109) (lf 116561924391109)) (node (lf 68726792233005) (lf 882783596853772302) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342691) (lf 891820483057057842) (lf 3342691) (lf 3342691))) (node (node (lf 128104447402121) (lf 8855220874082240544808) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465223) (lf 141298251022372) (lf 5436465223) (lf 5436465223)) (node (lf 113643749955257345633878072) (lf 127550328356886) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 927828389891694622) (lf 135247849963602) (lf 927828389891694622) (lf 927828389891694622)))) (node (node (node (lf 92919001391241) (lf 9371657641756916432920) (lf 92919001391241) (lf 92919001391241)) (node (lf 30239992635415) (lf 8855364996966898057270) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901705) (lf 74772293795848) (lf 8120901705) (lf 8120901705)) (node (lf 3211543) (lf 135247849472026) (lf 3211543) (lf 3211543))) (node (node (lf 1482905) (lf 9371873814539030609944) (lf 1482905) (lf 1482905)) (node (lf 4228309039) (lf 9371927890719907987540) (lf 4228309039) (lf 4228309039)) (node (lf 14966972575) (lf 76969169567756) (lf 14966972575) (lf 14966972575)) (node (lf 3547567) (lf 1044925280483426340) (lf 3547567) (lf 3547567))) (node (node (lf 270361) (lf 6862963501421172195358) (lf 270361) (lf 270361)) (node (lf 57729259987013) (lf 141296774299662) (lf 57729259987013) (lf 57729259987013)) (node (lf 111225898279995991730552880) (lf 7231862345302922264590) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3441009) (lf 134148203888690) (lf 3441009) (lf 3441009))) (node (node (lf 1417261) (lf 7600896320263237877800) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 141303619682354) (lf 5436465229) (lf 5436465229)) (node (lf 68727329366109) (lf 891803990382395414) (lf 68727329366109) (lf 68727329366109)) (lf 927841584031383587))) (node (node (node (lf 24740957921293) (lf 6420241640352802766872) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655833) (lf 9298086856935755857978) (lf 3825655833) (lf 3825655833)) (node (lf 67626341195859) (lf 7231862342004387381256) (lf 67626341195859) (lf 67626341195859)) (node (lf 3375389) (lf 108859839004698) (lf 3375389) (lf 3375389))) (node (node (lf 1252047979033067543) (lf 8043492070646436053020) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 9371806279240076607646) (lf 9372081032898448162936) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810649) (lf 1098955282677186572) (lf 1810649) (lf 1810649)) (node (lf 3162443) (lf 1098969576328544294) (lf 3162443) (lf 3162443))) (node (node (lf 98967590600869) (lf 7896044219945569435678) (lf 98967590600869) (lf 98967590600869)) (node (lf 128107668906181) (lf 90170758299674) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104933028021) (lf 78070828908558) (lf 139104933028021) (lf 139104933028021)) (node (lf 3506553) (lf 107759387951172) (lf 3506553) (lf 3506553))) (node (node (lf 11879702695) (lf 8855419032465845207080) (lf 11879702695) (lf 11879702695)) (node (lf 16174948553) (lf 1157559257941311558) (lf 16174948553) (lf 16174948553)) (node (lf 115457138711701987074490430) (lf 107759522054166) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 1080981565829988387))) (node (node (node (lf 25840603766799) (lf 9297942723055982067736) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622809) (lf 9298239987019668127816) (lf 16711622809) (lf 16711622809)) (node (lf 6241820749) (lf 74774038855688) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 134148204118042) (lf 3227943) (lf 3227943))) (node (node (lf 10404369013426366930954) (lf 9371765730346996776988) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1515681) (lf 141296371646472) (lf 1515681) (lf 1515681)) (node (lf 1621361844068098120) (lf 76973062111244) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3424597) (lf 891803993872318502) (lf 3424597) (lf 3424597))) (node (node (lf 26940786663461) (lf 8043735266125826129950) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436448837) (lf 134151224066074) (lf 5436448837) (lf 5436448837)) (node (lf 140204444672215) (lf 78072574001166) (lf 140204444672215) (lf 140204444672215)) (node (lf 3383707) (lf 108859034009670) (lf 3383707) (lf 3383707))) (node (node (lf 11879702701) (lf 8043744281021662281772) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771141) (lf 17247879276) (lf 134704738771141) (lf 134704738771141)) (node (lf 3227907) (lf 8188166166) (lf 3227907) (lf 3227907)) (lf 8855193839290336739344)))) (node (node (node (node (lf 4630814725) (lf 6641539518842936737816) (lf 4630814725) (lf 4630814725)) (node (lf 11363716799950966136882) (lf 9150566944242804670516) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135254830153943) (lf 9076428662987640897544) (lf 135254830153943) (lf 135254830153943)) (node (lf 3162383) (lf 91266713174042) (lf 3162383) (lf 3162383))) (node (node (lf 82209907429036952849072140) (lf 7600959361861928157208) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107373) (lf 9150548944137946316878) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 1044909888528777224) (lf 8523604055) (lf 8523604055)) (node (lf 3424565) (lf 1107975676205875236) (lf 3424565) (lf 3424565))) (node (node (lf 52231030431767) (lf 6420223629252828135454) (lf 52231030431767) (lf 52231030431767)) (node (lf 1630279) (lf 1157552656979132428) (lf 1630279) (lf 1630279)) (node (lf 69826572574799) (lf 78068681228302) (lf 69826572574799) (lf 69826572574799)) (node (lf 3178861) (lf 107759522054194) (lf 3178861) (lf 3178861))) (node (node (lf 128104447385737) (lf 7600869298665473605672) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302181903) (lf 141298385125414) (lf 5302181903) (lf 5302181903)) (node (lf 9445854497302006923448) (lf 135247849275414) (lf 9445854497302006923448) (lf 9445854497302006923448)) (node (lf 783720896249823267) (lf 1108013059601694824) (lf 783720896249823267) (lf 783720896249823267)))) (node (node (node (lf 92369178460297) (lf 6715371531134182948888) (lf 92369178460297) (lf 92369178460297)) (node (lf 65425170161687) (lf 8043744286519220420662) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564384969) (lf 747672307484540936) (lf 14564384969) (lf 14564384969)) (node (lf 3326231) (lf 1044942872669356058) (lf 3326231) (lf 3326231))) (node (node (lf 1745077) (lf 9371927857734559154200) (lf 1745077) (lf 1745077)) (node (lf 8523341871) (lf 9298140915524447191126) (lf 8523341871) (lf 8523341871)) (node (lf 761945) (lf 76973061881868) (lf 761945) (lf 761945)) (node (lf 3293509) (lf 90168141430820) (lf 3293509) (lf 3293509))) (node (node (lf 1319065) (lf 7379481342685233922078) (lf 1319065) (lf 1319065)) (node (lf 57729259970569) (lf 141298384551958) (lf 57729259970569) (lf 57729259970569)) (node (lf 140753663295664) (lf 738668411596603406) (lf 140753663295664) (lf 140753663295664)) (node (lf 3539313) (lf 127551536955442) (lf 3539313) (lf 3539313))) (node (node (lf 11879686309) (lf 7600959370658021179432) (lf 11879686309) (lf 11879686309)) (node (lf 5436448841) (lf 1157552660737228868) (lf 5436448841) (lf 5436448841)) (node (lf 114852675792886373586534460) (lf 91266847391766) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1144024264971190307))) (node (node (node (lf 81000834017446539126980612) (lf 9371720692151699734552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825541145) (lf 9298122885732774887482) (lf 3825541145) (lf 3825541145)) (node (lf 8255135771) (lf 738665113867026440) (lf 8255135771) (lf 8255135771)) (node (lf 3490077) (lf 134148203888666) (lf 3490077) (lf 3490077))) (node (node (lf 10330573028833030774806) (lf 9371657643955939688476) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1056829) (lf 17247977505) (lf 1056829) (lf 1056829)) (node (lf 1777873) (lf 738667310205927436) (lf 1777873) (lf 1777873)) (node (lf 3293515) (lf 882796791933206566) (lf 3293515) (lf 3293515))) (node (node (lf 12081004709) (lf 9297996769550045495326) (lf 12081004709) (lf 12081004709)) (node (lf 8560226109437932765320) (lf 10804936730) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 138555110105268) (lf 1098956382189010958) (lf 138555110105268) (lf 138555110105268)) (node (lf 3244411) (lf 107760327475268) (lf 3244411) (lf 3244411))) (node (node (lf 11745419407) (lf 9298275998224501112872) (lf 11745419407) (lf 11745419407)) (node (lf 1522266157846528083) (lf 127554154201170) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2105473) (lf 108857154650134) (lf 2105473) (lf 2105473)) (lf 1117024657037197347))) (node (node (node (lf 43432789794827) (lf 7600869289869380583448) (lf 43432789794827) (lf 43432789794827)) (node (lf 67623924949019) (lf 8043735291414593568844) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241755165) (lf 882780299258789896) (lf 6241755165) (lf 6241755165)) (node (lf 3424553) (lf 135248118464538) (lf 3424553) (lf 3424553))) (node (node (lf 10478164982626875817996) (lf 9150422815860589019164) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 2105505) (lf 141296371875848) (lf 2105505) (lf 2105505)) (node (lf 136905372803273) (lf 882782500966400012) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375457) (lf 1098969576328806438) (lf 3375457) (lf 3375457))) (node (node (lf 57727112224777) (lf 9150566932148176764958) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315496973) (lf 17247977498) (lf 7315496973) (lf 7315496973)) (node (lf 139654621749430) (lf 78072708431886) (lf 139654621749430) (lf 139654621749430)) (node (lf 711647908310794256) (lf 108859839332422) (lf 711647908310794256) (lf 711647908310794256))) (node (node (lf 11879686313) (lf 9298140892434703007788) (lf 11879686313) (lf 11879686313)) (node (lf 16443416773) (lf 17247977580) (lf 16443416773) (lf 16443416773)) (node (lf 3293443) (lf 747687700647411738) (lf 3293443) (lf 3293443)) (lf 8043618164838932889616)))) (node (node (node (node (lf 40133315338245) (lf 7526983234382605828120) (lf 40133315338245) (lf 40133315338245)) (node (lf 12685058213) (lf 9372080995515052818484) (lf 12685058213) (lf 12685058213)) (node (lf 1777753) (lf 6124958618387998687240) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 91267652698138) (lf 3326223) (lf 3326223))) (node (node (lf 97316511015053) (lf 9298059816646293913624) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091061) (lf 9298140911126400680014) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 74774978871304) (lf 8523603999) (lf 8523603999)) (node (lf 3506491) (lf 882795694300626980) (lf 3506491) (lf 3506491))) (node (node (lf 104464343359630) (lf 7379454321087469649950) (lf 104464343359630) (lf 104464343359630)) (node (lf 179226167279687) (lf 1157559254048997388) (lf 179226167279687) (lf 179226167279687)) (node (lf 1648386740367253582) (lf 1044913185855062030) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3342701) (lf 108857154650162) (lf 3342701) (lf 3342701))) (node (node (lf 8560118005452542083208) (lf 7379517376979811090472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858267791) (lf 141300398063666) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727731871803) (lf 882795691481792534) (lf 68727731871803) (lf 68727731871803)) (node (lf 1135001672419213347) (lf 135248118464622) (lf 1135001672419213347) (lf 1135001672419213347)))) (node (node (node (lf 900812294652559497) (lf 7600815246673852039192) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135802102669479) (lf 9372026953419035902006) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885013) (lf 74772293828616) (lf 16711885013) (lf 16711885013)) (node (lf 3473689) (lf 1107993268392067098) (lf 3473689) (lf 3473689))) (node (node (lf 14295670941) (lf 6346391615862070296604) (lf 14295670941) (lf 14295670941)) (node (lf 12819325087) (lf 9298239996915272777818) (lf 12819325087) (lf 12819325087)) (node (lf 1056857) (lf 747674506507796492) (lf 1056857) (lf 1056857)) (node (lf 3227975) (lf 90168141643812) (lf 3227975) (lf 3227975))) (node (node (lf 417827) (lf 6863008537417445982238) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 107760797122582) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68727597867093) (lf 7231871352502177021966) (lf 68727597867093) (lf 68727597867093)) (node (lf 3252619) (lf 134148204118066) (lf 3252619) (lf 3252619))) (node (node (lf 12684992653) (lf 8855355982071061905448) (lf 12684992653) (lf 12684992653)) (node (lf 7583965201) (lf 1157560357318737988) (lf 7583965201) (lf 7583965201)) (node (lf 2089087) (lf 5503336470) (lf 2089087) (lf 2089087)) (lf 1117004865827602467))) (node (node (node (lf 112711552966797) (lf 7379481339386699038744) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639145) (lf 9298140900131284402234) (lf 12416639145) (lf 12416639145)) (node (lf 14899970267) (lf 8560036922513145774088) (lf 14899970267) (lf 14899970267)) (node (lf 3178789) (lf 127550731649050) (lf 3178789) (lf 3178789))) (node (node (lf 32437673631771) (lf 7600815248872875294748) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564849) (lf 88519813054472) (lf 1564849) (lf 1564849)) (node (lf 1712289) (lf 7231871351402665394188) (lf 1712289) (lf 1712289)) (node (lf 3490125) (lf 9002893904764476096550) (lf 3490125) (lf 3490125))) (node (node (lf 1324083581899038754) (lf 7896107270340352737310) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5302231051) (lf 108862456250394) (lf 5302231051) (lf 5302231051)) (node (lf 2023543) (lf 882783597793673230) (lf 2023543) (lf 2023543)) (node (lf 3375485) (lf 1044943972181098566) (lf 3375485) (lf 3375485))) (node (node (lf 3288719405) (lf 8043618180232095678508) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 141303619682386) (lf 1744981) (lf 1744981)) (node (lf 1056881) (lf 108859839004694) (lf 1056881) (lf 1056881)) (lf 9371630615761105649680))) (node (node (node (lf 96217938927759) (lf 7379517368183718068248) (lf 96217938927759) (lf 96217938927759)) (node (lf 12752224443) (lf 8855419052257054507084) (lf 12752224443) (lf 12752224443)) (node (lf 16980353243) (lf 882780301943144456) (lf 16980353243) (lf 16980353243)) (node (lf 3375405) (lf 747687703600218148) (lf 3375405) (lf 3375405))) (node (node (lf 12684861581) (lf 9371846795140289593372) (lf 12684861581) (lf 12684861581)) (node (lf 46734143692805) (lf 88520081489932) (lf 46734143692805) (lf 46734143692805)) (node (lf 136355549880520) (lf 76973062373388) (lf 136355549880520) (lf 136355549880520)) (node (lf 3490145) (lf 1044926381203193894) (lf 3490145) (lf 3490145))) (node (node (lf 97318121824421) (lf 9372080983420424912926) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793800333) (lf 141298250432548) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654554370230) (lf 9076897040647423164430) (lf 139654554370230) (lf 139654554370230)) (node (lf 900803493189935128) (lf 127550731649106) (lf 900803493189935128) (lf 900803493189935128))) (node (node (lf 16174686377) (lf 8043699246124900122670) (lf 16174686377) (lf 16174686377)) (node (lf 52232641470535) (lf 17247977582) (lf 52232641470535) (lf 52232641470535)) (node (lf 3416479) (lf 90165456699418) (lf 3416479) (lf 3416479)) (lf 5829873772398985314328))))) (node (node (node (node (node (lf 286731) (lf 7600761203478323494936) (lf 286731) (lf 286731)) (node (lf 1482805) (lf 9372026949020989390894) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 630578716099051528) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 1107975676205760538) (lf 3383707) (lf 3383707))) (node (node (lf 113260302041231) (lf 9150404799263056248856) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094074925) (lf 9298239989218691383372) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1044909887320637448) (lf 14832738461) (lf 14832738461)) (node (lf 3359023) (lf 882795691481907236) (lf 3359023) (lf 3359023))) (node (node (lf 34636696870935) (lf 8855419025868775440412) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463588810756) (lf 1157515273583230988) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 68727060930637) (lf 76974002110476) (lf 68727060930637) (lf 68727060930637)) (node (lf 3228003) (lf 1107976775717994534) (lf 3228003) (lf 3228003))) (node (node (lf 128104984289447) (lf 7379481348182792060968) (lf 128104984289447) (lf 128104984289447)) (node (lf 120960037978252) (lf 141298250924068) (lf 120960037978252) (lf 120960037978252)) (node (lf 113643749955258445950943288) (lf 107756703137814) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 1080949679992365084) (lf 135247849947218) (lf 1080949679992365084) (lf 1080949679992365084)))) (node (node (node (lf 9740061028098951421956) (lf 8855148807692109463576) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 31339772796951) (lf 7896125297933001785398) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973385289) (lf 74768535699464) (lf 5973385289) (lf 5973385289)) (node (lf 3490065) (lf 7248166938) (lf 3490065) (lf 3490065))) (node (node (lf 7674638256168252850312) (lf 8043708241229526974488) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341815) (lf 9372081009808703979598) (lf 4228341815) (lf 4228341815)) (node (lf 17114587351) (lf 639588118403596300) (lf 17114587351) (lf 17114587351)) (node (lf 3473729) (lf 9002902910864219226148) (lf 3473729) (lf 3473729))) (node (node (lf 1318945) (lf 8043537107742221467678) (lf 1318945) (lf 1318945)) (node (lf 14362935495) (lf 88520215904270) (lf 14362935495) (lf 14362935495)) (node (lf 62129856946257) (lf 78073513066510) (lf 62129856946257) (lf 62129856946257)) (node (lf 3285391) (lf 127550328815666) (lf 3285391) (lf 3285391))) (node (node (lf 1532077) (lf 9150404808059149271080) (lf 1532077) (lf 1532077)) (node (lf 122059751022734) (lf 141302814277682) (lf 122059751022734) (lf 122059751022734)) (node (lf 2072701) (lf 90168141053974) (lf 2072701) (lf 2072701)) (lf 1135002771930857507))) (node (node (node (lf 122891) (lf 9150341748868272947224) (lf 122891) (lf 122891)) (node (lf 1107989974287311014) (lf 9298077849736501100602) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241869907) (lf 1107960283042889736) (lf 6241869907) (lf 6241869907)) (node (lf 3277083) (lf 108859033698330) (lf 3277083) (lf 3277083))) (node (node (lf 47832447049751) (lf 7526983236581629083676) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 9298276037806919712880) (lf 12819226783) (lf 12819226783)) (node (lf 1827025) (lf 1044912086343434252) (lf 1827025) (lf 1827025)) (node (lf 3457353) (lf 1044926379994791974) (lf 3457353) (lf 3457353))) (node (node (lf 10773132748219717271556) (lf 7527109338470707314718) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128107668906183) (lf 141303753916438) (lf 128107668906183) (lf 128107668906183)) (node (lf 1675407239156768820) (lf 747675611656667150) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3424633) (lf 9076689904751377694788) (lf 3424633) (lf 3424633))) (node (node (lf 34637770711055) (lf 7896161319033439420456) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432137) (lf 108862456561734) (lf 14027432137) (lf 14027432137)) (node (lf 115457138711704186634747966) (lf 107757643005974) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 1080977167783411747))) (node (node (node (lf 112161730035853) (lf 8043564126041450856472) (lf 112161730035853) (lf 112161730035853)) (node (lf 16711622837) (lf 9150503904843137646664) (lf 16711622837) (lf 16711622837)) (node (lf 6241869901) (lf 882780298319118344) (lf 6241869901) (lf 6241869901)) (node (lf 3326245) (lf 134148204101658) (lf 3326245) (lf 3326245))) (node (node (lf 50031738740763) (lf 9297969746852769595420) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548449) (lf 882780302412906504) (lf 1548449) (lf 1548449)) (node (lf 66528037642281) (lf 882782497342373900) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293523) (lf 891803993067012134) (lf 3293523) (lf 3293523))) (node (node (lf 12215189671) (lf 8043699237328807100446) (lf 12215189671) (lf 12215189671)) (node (lf 181425459003402) (lf 10805411866) (lf 181425459003402) (lf 181425459003402)) (node (lf 1684415537923154006) (lf 891790798793261070) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3506557) (lf 108859839103046) (lf 3506557) (lf 3506557))) (node (node (lf 3288670225) (lf 9371873825534146887724) (lf 3288670225) (lf 3288670225)) (node (lf 12544200349672429731908) (lf 1157560359734657128) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3162371) (lf 8187953174) (lf 3162371) (lf 3162371)) (lf 6862900443329807499280)))) (node (node (node (node (lf 4630585349) (lf 6198817661073102192664) (lf 4630585349) (lf 4630585349)) (node (lf 64325524299827) (lf 9297996781644673400884) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804653068487) (lf 630578721870413832) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178765) (lf 891803990382395418) (lf 3178765) (lf 3178765))) (node (node (lf 9346855575561) (lf 7600896311467144855576) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107757) (lf 9372081008709192351820) (lf 8389107757) (lf 8389107757)) (node (lf 6376087631) (lf 1107960283043348488) (lf 6376087631) (lf 6376087631)) (node (lf 3309875) (lf 90167201644580) (lf 3309875) (lf 3309875))) (node (node (lf 52231030431771) (lf 9372026939125384740892) (lf 52231030431771) (lf 52231030431771)) (node (lf 13691846853) (lf 1157532865769537548) (lf 13691846853) (lf 13691846853)) (node (lf 1639378441600868428) (lf 78070828679182) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3178857) (lf 107757643006002) (lf 3178857) (lf 3178857))) (node (node (lf 128104984289445) (lf 9150368779262130241576) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449747535) (lf 91270270042150) (lf 7449747535) (lf 7449747535)) (node (lf 136905775554793) (lf 7247970326) (lf 136905775554793) (lf 136905775554793)) (node (lf 1080950779503992862) (lf 8188182610) (lf 1080950779503992862) (lf 1080950779503992862)))) (node (node (node (lf 110511187435657) (lf 6346436649659320827928) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633258023) (lf 9150512902146787754038) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973286937) (lf 74774038626312) (lf 5973286937) (lf 5973286937)) (node (lf 3227927) (lf 8187691034) (lf 3227927) (lf 3227927))) (node (node (lf 1745049) (lf 7896161310237346398232) (lf 1745049) (lf 1745049)) (node (lf 4228309023) (lf 9372026969911710318676) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 882782497342144524) (lf 17114587295) (lf 17114587295)) (node (lf 3178821) (lf 90167201906724) (lf 3178821) (lf 3178821))) (node (node (lf 270353) (lf 7379472335485979164702) (lf 270353) (lf 270353)) (node (lf 40136939708425) (lf 1157552657113350158) (lf 40136939708425) (lf 40136939708425)) (node (lf 111225898279994892218925104) (lf 7305649321597894688782) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3457393) (lf 135247849734194) (lf 3457393) (lf 3457393))) (node (node (lf 59926403915789) (lf 7822257249148155150376) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 17247977522) (lf 5436465225) (lf 5436465225)) (node (lf 68727329366077) (lf 91264968343574) (lf 68727329366077) (lf 68727329366077)) (lf 1144014369366392867))) (node (node (node (lf 42333143965709) (lf 7379472332187444281368) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639543) (lf 9371873833230728282170) (lf 8120639543) (lf 8120639543)) (node (lf 8255135827) (lf 738665111182671880) (lf 8255135827) (lf 8255135827)) (node (lf 3391773) (lf 127550328815642) (lf 3391773) (lf 3391773))) (node (node (lf 1252047979033116695) (lf 8855148809891132719132) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 516157) (lf 141302814277665) (lf 516157) (lf 516157)) (node (lf 1810641) (lf 1107962482066145292) (lf 1810641) (lf 1810641)) (node (lf 3195211) (lf 1107976775717503014) (lf 3195211) (lf 3195211))) (node (node (lf 98967590600869) (lf 8043618172535514284062) (lf 98967590600869) (lf 98967590600869)) (node (lf 128106595131529) (lf 90168610816026) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905641074869) (lf 1044913185855258638) (lf 136905641074869) (lf 136905641074869)) (node (lf 3539321) (lf 107759522168900) (lf 3539321) (lf 3539321))) (node (node (lf 11879702671) (lf 9150666016837537234984) (lf 11879702671) (lf 11879702671)) (node (lf 14027399313) (lf 1107994370789785670) (lf 14027399313) (lf 14027399313)) (node (lf 140754603131070) (lf 1098986069003108374) (lf 140754603131070) (lf 140754603131070)) (lf 1144031961552699427))) (node (node (node (lf 43432789811215) (lf 9371729699350954491928) (lf 43432789811215) (lf 43432789811215)) (node (lf 1531963) (lf 9372026963314640552008) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 74774173073416) (lf 8389369941) (lf 8389369941)) (node (lf 3260711) (lf 135247849963546) (lf 3260711) (lf 3260711))) (node (node (lf 10404369013426501148682) (lf 7379535384781250838556) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105529) (lf 1157552656710696968) (lf 2105529) (lf 2105529)) (node (lf 1621361844068098088) (lf 76973196328972) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3539285) (lf 1044926379995054118) (lf 3539285) (lf 3539285))) (node (node (lf 22542605918217) (lf 9371900839435329765406) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315497029) (lf 141303619682330) (lf 7315497029) (lf 7315497029)) (node (lf 140204444672183) (lf 78072708218894) (lf 140204444672183) (lf 140204444672183)) (node (lf 3408255) (lf 1107994367904022598) (lf 3408255) (lf 3408255))) (node (node (lf 11879702697) (lf 9371909854331165917228) (lf 11879702697) (lf 11879702697)) (node (lf 14564368581) (lf 141303619682412) (lf 14564368581) (lf 14564368581)) (node (lf 3252619) (lf 134148204118038) (lf 3252619) (lf 3252619)) (lf 9371720687753653223440)))) (node (node (node (node (lf 1122313) (lf 6715326495137909162008) (lf 1122313) (lf 1122313)) (node (lf 11363716799950966136868) (lf 9298140896832749518900) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135254427492550) (lf 630578722809937928) (lf 135254427492550) (lf 135254427492550)) (node (lf 3211535) (lf 91266847391770) (lf 3211535) (lf 3211535))) (node (node (lf 82209907429036952849072136) (lf 7822320290746845429784) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107357) (lf 9298122896727891165262) (lf 12685107357) (lf 12685107357)) (node (lf 6376054815) (lf 74774173548552) (lf 6376054815) (lf 6376054815)) (node (lf 3424567) (lf 90168141168676) (lf 3424567) (lf 3424567))) (node (node (lf 86441664369572614550798350) (lf 6641584558137745408030) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 47834058006599) (lf 141296640294924) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574767) (lf 882783596853805070) (lf 69826572574767) (lf 69826572574767)) (node (lf 3244397) (lf 1098986069003108402) (lf 3244397) (lf 3244397))) (node (node (lf 6789194545579406164104) (lf 7822230227550390878248) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449862223) (lf 141298385141798) (lf 7449862223) (lf 7449862223)) (node (lf 9445854496202495295672) (lf 8187494422) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 918828887084204067) (lf 127551536988264) (lf 918828887084204067) (lf 918828887084204067)))) (node (node (node (lf 109961364504713) (lf 6862945483724127797272) (lf 109961364504713) (lf 109961364504713)) (node (lf 65424633159703) (lf 9298122883533751631926) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885015) (lf 74770146344968) (lf 16711885015) (lf 16711885015)) (node (lf 3375385) (lf 107759387836442) (lf 3375385) (lf 3375385))) (node (node (lf 12147990681) (lf 9372026936926361485336) (lf 12147990681) (lf 12147990681)) (node (lf 8523341855) (lf 9371927891819419615318) (lf 8523341855) (lf 8523341855)) (node (lf 761937) (lf 76973196099596) (lf 761937) (lf 761937)) (node (lf 3342661) (lf 1044925280752042020) (lf 3342661) (lf 3342661))) (node (node (lf 1319057) (lf 6862999530218191224862) (lf 1319057) (lf 1319057)) (node (lf 57729796874249) (lf 10804936726) (lf 57729796874249) (lf 57729796874249)) (node (lf 1153054011328954544) (lf 9002749776382260445198) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3178869) (lf 7382859826) (lf 3178869) (lf 3178869))) (node (node (lf 11879686285) (lf 7822320299542938452008) (lf 11879686285) (lf 11879686285)) (node (lf 7583965261) (lf 141300398391364) (lf 7583965261) (lf 7583965261)) (node (lf 1153060609204125884) (lf 1107976775717404694) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 927853678659469347))) (node (node (node (lf 95118293082253) (lf 6641611576436974796824) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639529) (lf 9371909862027747311674) (lf 8120639529) (lf 8120639529)) (node (lf 14899970267) (lf 747672308289945608) (lf 14899970267) (lf 14899970267)) (node (lf 3359007) (lf 135247849734170) (lf 3359007) (lf 3359007))) (node (node (lf 84628054252200188107210760) (lf 6420223628153316507676) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 10805583994) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105561) (lf 9002749775282748817420) (lf 2105561) (lf 2105561)) (node (lf 3342667) (lf 8560172046994641551398) (lf 3342667) (lf 3342667))) (node (node (lf 1368103) (lf 9371783745845017919518) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 107762944606234) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136355885252788) (lf 1107963581577969678) (lf 136355885252788) (lf 136355885252788)) (node (lf 3277179) (lf 9076843027138708570180) (lf 3277179) (lf 3277179))) (node (node (lf 12819226767) (lf 9372080988917983051816) (lf 12819226767) (lf 12819226767)) (node (lf 185823237144659) (lf 141302814277714) (lf 185823237144659) (lf 185823237144659)) (node (lf 1056895) (lf 108858899480598) (lf 1056895) (lf 1056895)) (lf 1135039055815114787))) (node (node (node (lf 43433863667727) (lf 7896017195049270280216) (lf 43433863667727) (lf 43433863667727)) (node (lf 11585104751533025091634) (lf 9371900864724097204300) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8389369885) (lf 8560172030501967134728) (lf 8389369885) (lf 8389369885)) (node (lf 3457321) (lf 747687701452734500) (lf 3457321) (lf 3457321))) (node (node (lf 10478164998020239958042) (lf 9297996768450533867548) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9445588753034933305504) (lf 1157559253780561928) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136905372803241) (lf 891789699281633292) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408225) (lf 1107976775717765158) (lf 3408225) (lf 3408225))) (node (node (lf 89462576903014139050622984) (lf 9298140884738121613342) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 59928551661581) (lf 90163309215777) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144050661371592886) (lf 1098956382189486094) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 819734300642795536) (lf 9076897071433748742214) (lf 819734300642795536) (lf 819734300642795536))) (node (node (lf 11879686289) (lf 9371927868729675431980) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269854716100) (lf 141303619682414) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3318163) (lf 90163309215770) (lf 3318163) (lf 3318163)) (lf 9371864802941729341456)))) (node (node (node (node (lf 22541666230281) (lf 7600770210677578252312) (lf 22541666230281) (lf 22541666230281)) (node (lf 16443154597) (lf 8043618185729653817398) (lf 16443154597) (lf 16443154597)) (node (lf 5973401685) (lf 639585917232857096) (lf 5973401685) (lf 5973401685)) (node (lf 3375377) (lf 107756703334426) (lf 3375377) (lf 3375377))) (node (node (lf 114908697059465) (lf 9371846792941266337816) (lf 114908697059465) (lf 114908697059465)) (node (lf 12684992669) (lf 9371927887421373104206) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 1107960283312078856) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 882795695105933348) (lf 3350935) (lf 3350935))) (node (node (lf 122056529404046) (lf 7527028273677414498334) (lf 122056529404046) (lf 122056529404046)) (node (lf 179226167328839) (lf 141296640409612) (lf 179226167328839) (lf 179226167328839)) (node (lf 1648379043718479918) (lf 78072573542414) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3162479) (lf 108858899480626) (lf 3162479) (lf 3162479))) (node (node (lf 8560118009301034123400) (lf 7600878305864728363048) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 122609439662223) (lf 5503336481) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827243499579) (lf 891802890870751254) (lf 69827243499579) (lf 69827243499579)) (lf 837765192095219747))) (node (node (node (lf 1006739467) (lf 7822176175558769311768) (lf 1006739467) (lf 1006739467)) (node (lf 135802505322663) (lf 9372062982216054931510) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 1044909887320178696) (lf 14564368537) (lf 14564368537)) (node (lf 3490073) (lf 107760327360538) (lf 3490073) (lf 3490073))) (node (node (lf 116560313417880) (lf 6641539521041959993372) (lf 116560313417880) (lf 116560313417880)) (node (lf 17114325179) (lf 9372026973210245202010) (lf 17114325179) (lf 17114325179)) (node (lf 729121) (lf 76969169600524) (lf 729121) (lf 729121)) (node (lf 3260743) (lf 90168141660196) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 7896026205547059920926) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 141300532297750) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727597867061) (lf 747675608972312590) (lf 68727597867061) (lf 68727597867061)) (node (lf 3277175) (lf 135247849963570) (lf 3277175) (lf 3277175))) (node (node (lf 103915460010125) (lf 9371864816135868874792) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 107762945048644) (lf 14027448525) (lf 14027448525)) (node (lf 69827243729007) (lf 7248166934) (lf 69827243729007) (lf 69827243729007)) (lf 1135019264605519907))) (node (node (node (lf 94568470151309) (lf 7527055291976643887128) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416639129) (lf 9371927876426256826426) (lf 12416639129) (lf 12416639129)) (node (lf 1802459) (lf 747672312182259720) (lf 1802459) (lf 1802459)) (node (lf 3195173) (lf 1099005860212703258) (lf 3195173) (lf 3195173))) (node (node (lf 50029859676187) (lf 8043537106642709839900) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564833) (lf 74775447945224) (lf 1564833) (lf 1564833)) (node (lf 9445732885817342951584) (lf 7305658327697637818380) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162451) (lf 882796794617561126) (lf 3162451) (lf 3162451))) (node (node (lf 1324087979945549858) (lf 8043681222930297585694) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 6107537419) (lf 10805198874) (lf 6107537419) (lf 6107537419)) (node (lf 69827109511255) (lf 882783599672721422) (lf 69827109511255) (lf 69827109511255)) (node (lf 3391869) (lf 108858899578950) (lf 3391869) (lf 3391869))) (node (node (lf 7583703087) (lf 9371846803936382615596) (lf 7583703087) (lf 7583703087)) (node (lf 48933972369477) (lf 141303753916498) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105599) (lf 127550328815638) (lf 2105599) (lf 2105599)) (lf 5829873768000938803216))) (node (node (node (lf 113810124972175) (lf 7600878297068635340824) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548349) (lf 9150566957436944203852) (lf 1548349) (lf 1548349)) (node (lf 14832853149) (lf 891787498513547272) (lf 14832853149) (lf 14832853149)) (node (lf 3391789) (lf 8560036937906308562980) (lf 3391789) (lf 3391789))) (node (node (lf 14832345229) (lf 8043699236229295472668) (lf 14832345229) (lf 14832345229)) (node (lf 46734412128261) (lf 76974471200780) (lf 46734412128261) (lf 46734412128261)) (node (lf 136355549880488) (lf 1098955282677645324) (lf 136355549880488) (lf 136355549880488)) (node (lf 3514795) (lf 91266847965222) (lf 3514795) (lf 3514795))) (node (node (lf 101716168335525) (lf 7379472340983537303592) (lf 101716168335525) (lf 101716168335525)) (node (lf 120960239378628) (lf 882795697723179044) (lf 120960239378628) (lf 120960239378628)) (node (lf 2039929) (lf 1098956382592204814) (lf 2039929) (lf 2039929)) (node (lf 918817891967852568) (lf 1108013059601662034) (lf 918817891967852568) (lf 918817891967852568))) (node (node (lf 32439284441139) (lf 9298077843139431333934) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003847) (lf 141303619731572) (lf 65426781003847) (lf 65426781003847)) (node (lf 3449251) (lf 1044925280483049498) (lf 3449251) (lf 3449251)) (lf 6198808653873847435288))))) (node (node (node (node (node (lf 141839281766404) (lf 7895909108658213191704) (lf 141839281766404) (lf 141839281766404)) (node (lf 31339638579237) (lf 9372080992216517935150) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151174) (lf 630578717978099720) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 90168141053978) (lf 3178761) (lf 3178761))) (node (node (lf 113261375783055) (lf 9297978751853001097240) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094074909) (lf 9372026965513663807564) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 74774039117832) (lf 16980353181) (lf 16980353181)) (node (lf 3162419) (lf 891802890870865956) (lf 3162419) (lf 3162419))) (node (node (lf 52228882915351) (lf 9150566931048665137180) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463857246212) (lf 747686058225090572) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 68727060930605) (lf 76974002126860) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260771) (lf 91267653287974) (lf 3260771) (lf 3260771))) (node (node (lf 101716168335497) (lf 7600842277067709333544) (lf 101716168335497) (lf 101716168335497)) (node (lf 990906280989720716) (lf 1157559255659610148) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 113643749955258445950812216) (lf 108856348983318) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 1144000075715076124) (lf 8188166226) (lf 1144000075715076124) (lf 1144000075715076124)))) (node (node (node (lf 9740205152083120300036) (lf 9150296712871999160344) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339772698647) (lf 9371864823832450269238) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901717) (lf 738665108095549448) (lf 8120901717) (lf 8120901717)) (node (lf 3522833) (lf 7382384666) (lf 3522833) (lf 3522833))) (node (node (lf 7674638256168252833928) (lf 9150512885654113337368) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341791) (lf 8855419056655101018196) (lf 4228341791) (lf 4228341791)) (node (lf 14967038111) (lf 639588120148426764) (lf 14967038111) (lf 14967038111)) (node (lf 3506497) (lf 9076689887159191650340) (lf 3506497) (lf 3506497))) (node (node (lf 270367) (lf 8855193846986918133790) (lf 270367) (lf 270367)) (node (lf 14362984647) (lf 1157532865903755278) (lf 14362984647) (lf 14362984647)) (node (lf 62129722499121) (lf 6125057700878335901710) (lf 62129722499121) (lf 62129722499121)) (node (lf 3309935) (lf 7248429106) (lf 3309935) (lf 3309935))) (node (node (lf 1532079) (lf 9371765736944066543656) (lf 1532079) (lf 1532079)) (node (lf 999913480378695822) (lf 17247862834) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727732084845) (lf 91262820859926) (lf 68727732084845) (lf 68727732084845)) (lf 1144009971319816227))) (node (node (node (lf 221195) (lf 9297915701458217795608) (lf 221195) (lf 221195)) (node (lf 1515577) (lf 9371864826031473524794) (lf 1515577) (lf 1515577)) (node (lf 8255152219) (lf 74774978183176) (lf 8255152219) (lf 8255152219)) (node (lf 3293467) (lf 1098987168514752538) (lf 3293467) (lf 3293467))) (node (node (lf 1252030385236410391) (lf 7822131141761518780444) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 17114325167) (lf 9372063014101892137072) (lf 17114325167) (lf 17114325167)) (node (lf 2105567) (lf 76973061914636) (lf 2105567) (lf 2105567)) (node (lf 3490121) (lf 91266713272358) (lf 3490121) (lf 3490121))) (node (node (lf 10773132750418740527108) (lf 7600896314765679738910) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128106595147913) (lf 10805526550) (lf 128106595147913) (lf 128106595147913)) (node (lf 1675407238955171892) (lf 882783596854001678) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3449251) (lf 891820486546735172) (lf 3449251) (lf 3449251))) (node (node (lf 61026049777679) (lf 8043744278822639026216) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948557) (lf 141300532609094) (lf 16174948557) (lf 16174948557)) (node (lf 115457138711704186634616894) (lf 1044942872669356054) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1135020364117164067))) (node (node (node (lf 918828892453732493) (lf 8855220865286147522584) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416524441) (lf 9371864833728054919240) (lf 12416524441) (lf 12416524441)) (node (lf 8389369947) (lf 74772294025224) (lf 8389369947) (lf 8389369947)) (node (lf 3162407) (lf 135247849947162) (lf 3162407) (lf 3162407))) (node (node (lf 10404224882845128286218) (lf 7896026204447548293148) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105533) (lf 1157532865501102088) (lf 2105533) (lf 2105533)) (node (lf 62129453998121) (lf 76971317280780) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342675) (lf 9002902911963730853926) (lf 3342675) (lf 3342675))) (node (node (lf 12215238823) (lf 9298077834343338311710) (lf 12215238823) (lf 12215238823)) (node (lf 181425459019786) (lf 17247862810) (lf 181425459019786) (lf 181425459019786)) (node (lf 1684412239320891446) (lf 9002902898769591320590) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3539325) (lf 9076843028238220197958) (lf 3539325) (lf 3539325))) (node (node (lf 7583703081) (lf 8043735273822407524396) (lf 7583703081) (lf 7583703081)) (node (lf 12544308438262509879364) (lf 127554154348648) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3187075) (lf 7382859798) (lf 3187075) (lf 3187075)) (lf 8043492064049366286352)))) (node (node (node (node (lf 2483134469) (lf 6346391613663047041048) (lf 2483134469) (lf 2483134469)) (node (lf 64324987412517) (lf 9371864822732938641460) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568621101254) (lf 630578722004631560) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3244301) (lf 91264968343578) (lf 3244301) (lf 3244301))) (node (node (lf 26939175854089) (lf 7896044216647034552344) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389107741) (lf 8043744299713359953998) (lf 8389107741) (lf 8389107741)) (node (lf 8523604059) (lf 74774978641928) (lf 8523604059) (lf 8523604059)) (node (lf 3326259) (lf 90167335862308) (lf 3326259) (lf 3326259))) (node (node (lf 34636696838159) (lf 9372080982320913285148) (lf 34636696838159) (lf 34636696838159)) (node (lf 14228717765) (lf 88520081948684) (lf 14228717765) (lf 14228717765)) (node (lf 1639371844329504812) (lf 738668406630465550) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3211625) (lf 1044942872669356082) (lf 3211625) (lf 3211625))) (node (node (lf 101716168319113) (lf 6715425583125804515368) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989319) (lf 1157533967026012198) (lf 6375989319) (lf 6375989319)) (node (lf 136905641238745) (lf 7382188054) (lf 136905641238745) (lf 136905641238745)) (node (lf 918826688060915747) (lf 1108019656671526994) (lf 918826688060915747) (lf 918826688060915747)))) (node (node (node (lf 110512261177481) (lf 6420223625954293252120) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633258007) (lf 9371873831031705026614) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901657) (lf 1098953083653898248) (lf 8120901657) (lf 8120901657)) (node (lf 3277079) (lf 891820483057057818) (lf 3277079) (lf 3277079))) (node (node (lf 1482909) (lf 9150548914451132366872) (lf 1482909) (lf 1482909)) (node (lf 8523341879) (lf 9372081013107238862932) (lf 8523341879) (lf 8523341879)) (node (lf 778333) (lf 891789696731103244) (lf 778333) (lf 778333)) (node (lf 3227973) (lf 90167336124452) (lf 3227973) (lf 3227973))) (node (node (lf 1319071) (lf 8043555122140730982430) (lf 1319071) (lf 1319071)) (node (lf 44535120453641) (lf 141296774529038) (lf 44535120453641) (lf 44535120453641)) (node (lf 140753663492304) (lf 738668409717555214) (lf 140753663492304) (lf 140753663492304)) (node (lf 3482023) (lf 8187953202) (lf 3482023) (lf 3482023))) (node (node (lf 11068316686594672459788) (lf 7896044225443127574568) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965263) (lf 1157533969039278148) (lf 7583965263) (lf 7583965263)) (node (lf 114852675792889672658288700) (lf 1044926379994693654) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 927843783054671907))) (node (node (node (lf 42334217707533) (lf 7600833261072361553944) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639449) (lf 8043735281518988918842) (lf 3825639449) (lf 3825639449)) (node (lf 6107586587) (lf 738665112927502344) (lf 6107586587) (lf 6107586587)) (node (lf 3440925) (lf 7248429082) (lf 3440925) (lf 3440925))) (node (node (lf 1253401) (lf 9150296715071022415900) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 17247862817) (lf 516153) (lf 516153)) (node (lf 2105565) (lf 738667308058443788) (lf 2105565) (lf 2105565)) (node (lf 3244363) (lf 91267652796454) (lf 3244363) (lf 3244363))) (node (node (lf 11544101029) (lf 8855274911780210950174) (lf 11544101029) (lf 11544101029)) (node (lf 8560262142083443769540) (lf 141298250317850) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104664330421) (lf 78072573739022) (lf 139104664330421) (lf 139104664330421)) (node (lf 3187075) (lf 1098986069003223108) (lf 3187075) (lf 3187075))) (node (node (lf 97318524477583) (lf 9298239969427482083368) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948497) (lf 1157560357452955718) (lf 16174948497) (lf 16174948497)) (node (lf 1153061708849987774) (lf 1107993268392067094) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 1080983764853276707))) (node (node (node (lf 43433863553039) (lf 6715425574329711493144) (lf 43433863553039) (lf 43433863553039)) (node (lf 67624059232307) (lf 9372081006510169096264) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241820701) (lf 1098953083654127624) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 8188182554) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 8043618171436002656284) (lf 1286173) (lf 1286173)) (node (lf 1450145) (lf 88519813726216) (lf 1450145) (lf 1450145)) (node (lf 1621357445551554600) (lf 76974001635340) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359063) (lf 91266713534502) (lf 3359063) (lf 3359063))) (node (node (lf 57727112241189) (lf 8043744273325080887326) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167947789) (lf 141303753916442) (lf 5167947789) (lf 5167947789)) (node (lf 136905775308983) (lf 1098956382189273102) (lf 136905775308983) (lf 136905775308983)) (node (lf 3506559) (lf 108859839316038) (lf 3506559) (lf 3506559))) (node (node (lf 11879702673) (lf 8855419034664868462636) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206597) (lf 141303753916524) (lf 134705007206597) (lf 134705007206597)) (node (lf 3260675) (lf 8188182550) (lf 3260675) (lf 3260675)) (lf 9297969740255699828752)))) (node (node (node (node (lf 13745036271621) (lf 6862900447727854010392) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416622757) (lf 9371927873127721943092) (lf 12416622757) (lf 12416622757)) (node (lf 1108007568621101254) (lf 639585915622244360) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3244303) (lf 1098969576328445978) (lf 3244303) (lf 3244303))) (node (node (lf 82209907429036952849055752) (lf 7896107267041817853976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 9371909873022863589454) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 1107960283043561480) (lf 8523604047) (lf 8523604047)) (node (lf 3506487) (lf 7305793448880598712356) (lf 3506487) (lf 3506487))) (node (node (lf 86441664369572614550765582) (lf 6715371534432717832222) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1468220762757857351) (lf 141296640311308) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129856700463) (lf 891790796242763790) (lf 62129856700463) (lf 62129856700463)) (node (lf 3260781) (lf 1107993268392067122) (lf 3260781) (lf 3260781))) (node (node (lf 8560118009301034123428) (lf 7896017203845363302440) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449731087) (lf 1157559255793827878) (lf 7449731087) (lf 7449731087)) (node (lf 69827377979483) (lf 747687700647411734) (lf 69827377979483) (lf 69827377979483)) (node (lf 927836086473162787) (lf 1108013059870212200) (lf 927836086473162787) (lf 927836086473162787)))) (node (node (node (lf 109962438246537) (lf 7379454317788934766616) (lf 109962438246537) (lf 109962438246537)) (node (lf 93696104703966975552176150) (lf 9371909859828724056118) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384921) (lf 882780298318921736) (lf 14564384921) (lf 14564384921)) (node (lf 3408153) (lf 107759522054170) (lf 3408153) (lf 3408153))) (node (node (lf 14295474329) (lf 9372080980121890029592) (lf 14295474329) (lf 14295474329)) (node (lf 12819325111) (lf 9372081014206750490710) (lf 12819325111) (lf 12819325111)) (node (lf 1056861) (lf 1098955282677153804) (lf 1056861) (lf 1056861)) (node (lf 3162439) (lf 90167336337444) (lf 3162439) (lf 3162439))) (node (node (lf 303139) (lf 7379508364282998194206) (lf 303139) (lf 303139)) (node (lf 57730333745161) (lf 17247387670) (lf 57730333745161) (lf 57730333745161)) (node (lf 1153054011328954544) (lf 738668412401909774) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3277173) (lf 135247849947186) (lf 3277173) (lf 3277173))) (node (node (lf 12684992677) (lf 9150485872852442087464) (lf 12684992677) (lf 12684992677)) (node (lf 7583965257) (lf 141300398407748) (lf 7583965257) (lf 7583965257)) (node (lf 140754468700348) (lf 91267652698134) (lf 140754468700348) (lf 140754468700348)) (lf 981896874993221667))) (node (node (node (lf 112710479126669) (lf 6715398552731947221016) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639513) (lf 8855419042361449857082) (lf 8120639513) (lf 8120639513)) (node (lf 14899970267) (lf 7231871349203642138632) (lf 14899970267) (lf 14899970267)) (node (lf 3490079) (lf 8187953178) (lf 3490079) (lf 3490079))) (node (node (lf 10330573028833030774792) (lf 6862945485923151052828) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564861) (lf 1157502079175065608) (lf 1564861) (lf 1564861)) (node (lf 1777825) (lf 738667312890281996) (lf 1777825) (lf 1777825)) (node (lf 3391821) (lf 882796793678037030) (lf 3391821) (lf 3391821))) (node (node (lf 10846928735012546469922) (lf 7527172388865490616350) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8560262142083443769480) (lf 141300398063642) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 138554908508340) (lf 78073513263118) (lf 138554908508340) (lf 138554908508340)) (node (lf 3309947) (lf 1044942873877610564) (lf 3309947) (lf 3309947))) (node (node (lf 105015105872015) (lf 9371756731943835041836) (lf 105015105872015) (lf 105015105872015)) (node (lf 185823505580115) (lf 17247862866) (lf 185823505580115) (lf 185823505580115)) (node (lf 1056893) (lf 108859033698326) (lf 1056893) (lf 1056893)) (lf 1144046255204073507))) (node (node (node (lf 9961593105863934074890) (lf 9297969744653746339864) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 94905178124558541550665754) (lf 9298122895628379537484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853205) (lf 9002893888271801679880) (lf 14832853205) (lf 14832853205)) (node (lf 3506473) (lf 7231871364596804927524) (lf 3506473) (lf 3506473))) (node (node (lf 85837127663781805736280076) (lf 9371783744745506291740) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 88519813840904) (lf 1613893) (lf 1613893)) (node (lf 132506789159081) (lf 9002902897670079692812) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440993) (lf 91267653058598) (lf 3440993) (lf 3440993))) (node (node (lf 89464347826477860678582280) (lf 9371927861033094037534) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100344827939109294114897932) (lf 90170758414372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136356019486902) (lf 78073513738254) (lf 136356019486902) (lf 136356019486902)) (node (lf 1080943082922598416) (lf 1098987168917782598) (lf 1080943082922598416) (lf 1080943082922598416))) (node (node (lf 16174686381) (lf 9372026947921477763116) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 141303753916526) (lf 1761367) (lf 1761367)) (node (lf 3326211) (lf 882795691481792538) (lf 3326211) (lf 3326211)) (lf 9372026932528314974224)))) (node (node (node (node (lf 40133852274697) (lf 7822131139562495524888) (lf 40133852274697) (lf 40133852274697)) (node (lf 1098981675520925860) (lf 9297996782744185028662) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401673) (lf 7231763262812585050120) (lf 5973401673) (lf 5973401673)) (node (lf 3408145) (lf 108856349179930) (lf 3408145) (lf 3408145))) (node (node (lf 114908697043081) (lf 9371864807339775852568) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091053) (lf 9298239990318203011150) (lf 16980091053) (lf 16980091053)) (node (lf 14967070927) (lf 639588114645499916) (lf 14967070927) (lf 14967070927)) (node (lf 3375425) (lf 891802891676336164) (lf 3375425) (lf 3375425))) (node (node (lf 122058542678175) (lf 7600815249972386922526) (lf 122058542678175) (lf 122058542678175)) (node (lf 118211393167559) (lf 141296773808142) (lf 118211393167559) (lf 118211393167559)) (node (lf 1648386740299874350) (lf 78072707760142) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3211631) (lf 108859033698354) (lf 3211631) (lf 3211631))) (node (node (lf 8560118009301034107016) (lf 7822239234749645635624) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 122059751022790) (lf 10805198898) (lf 122059751022790) (lf 122059751022790)) (node (lf 1702429936701104218) (lf 90165456699414) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 927837185984806947))) (node (node (node (lf 1812045835) (lf 7895963151853741735960) (lf 1812045835) (lf 1812045835)) (node (lf 104465954168998) (lf 9372080996614564446262) (lf 104465954168998) (lf 104465954168998)) (node (lf 16711885001) (lf 74774038659080) (lf 16711885001) (lf 16711885001)) (node (lf 3522841) (lf 108857154650138) (lf 3522841) (lf 3522841))) (node (node (lf 30238650343447) (lf 6715326497336932417564) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292335) (lf 9298276025712291807322) (lf 12819292335) (lf 12819292335)) (node (lf 106390194915959185433296928) (lf 882782497342177292) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293511) (lf 882796790993535014) (lf 3293511) (lf 3293511))) (node (node (lf 29140078370853) (lf 8043600158137004769310) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 17247649814) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528305913909) (lf 8560036925811680657422) (lf 66528305913909) (lf 66528305913909)) (node (lf 3309943) (lf 8188182578) (lf 3309943) (lf 3309943))) (node (node (lf 846773498580074636) (lf 7822347321140702724136) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448521) (lf 141300398506052) (lf 14027448521) (lf 14027448521)) (node (lf 69827243663455) (lf 7382384662) (lf 69827243663455) (lf 69827243663455)) (lf 1144026463994478627))) (node (node (node (lf 112160656195725) (lf 7600842268271616311320) (lf 112160656195725) (lf 112160656195725)) (node (lf 16711622839) (lf 9372026955618059157562) (lf 16711622839) (lf 16711622839)) (node (lf 1818843) (lf 747672312316477448) (lf 1818843) (lf 1818843)) (node (lf 3227941) (lf 1108013059601661978) (lf 3227941) (lf 3227941))) (node (node (lf 32437539397643) (lf 8043555121041219354652) (lf 32437539397643) (lf 32437539397643)) (node (lf 2105535) (lf 1157515273314795528) (lf 2105535) (lf 2105535)) (node (lf 2900002) (lf 747674509460684812) (lf 2900002) (lf 2900002)) (node (lf 3195219) (lf 891803991187963942) (lf 3195219) (lf 3195219))) (node (node (lf 1324087980348203042) (lf 9150485867354883948574) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 6107553803) (lf 8657715226) (lf 6107553803) (lf 6107553803)) (node (lf 69827109511223) (lf 9002893891570336563214) (lf 69827109511223) (lf 69827109511223)) (node (lf 3416479) (lf 108859033796678) (lf 3416479) (lf 3416479))) (node (node (lf 3288703017) (lf 8043699245025388494892) (lf 3288703017) (lf 3288703017)) (node (lf 64327403610195) (lf 17247977554) (lf 64327403610195) (lf 64327403610195)) (node (lf 2105597) (lf 7248429078) (lf 2105597) (lf 2105597)) (lf 6862891436130552741904))) (node (node (node (lf 113811198713999) (lf 7822239225953552613400) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124085) (lf 9298140910026889052236) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 891787500258377736) (lf 14832804045) (lf 14832804045)) (node (lf 3440941) (lf 747687705479266340) (lf 3440941) (lf 3440941))) (node (node (lf 990895282853224588) (lf 9371864809538799108124) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1459212463857270853) (lf 141296639623180) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 131957033337000) (lf 9076842996352382992396) (lf 131957033337000) (lf 131957033337000)) (node (lf 3539297) (lf 1107976775717978150) (lf 3539297) (lf 3539297))) (node (node (lf 92919941079177) (lf 7600833269868454576168) (lf 92919941079177) (lf 92919941079177)) (node (lf 990906280989720716) (lf 1157532867380150308) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 66528440393833) (lf 90162369609750) (lf 66528440393833) (lf 66528440393833)) (node (lf 954846689523687448) (lf 127551536955474) (lf 954846689523687448) (lf 954846689523687448))) (node (node (lf 1378131176279400482) (lf 7896134300734210031662) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 47834326425623) (lf 135250735743094) (lf 47834326425623) (lf 47834326425623)) (node (lf 3482023) (lf 90167201529882) (lf 3482023) (lf 3482023)) (lf 6420169582758764707864))))))
set_option maxRecDepth 524288 in
private def p26223 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x64406808b001a002c80e80bd00ba017c0f9830916fe2df474282f504e60a4c40b46d9829201720dac1c501de040c00d8017003202440968069001a002400581b50db20b6417082e905da409c582880d103209844098287203205f48048cd0a033204c14380ef19b640261e580bc960b098c133815119ad1b660da81c50206006c00b8019011e0244096800d0012002c00a88a5160a0b5c16d82df206a203440c86d9101e4024679c28b0166207c23780f90c9e19442fe85ff0dd61a040d88cf3033e087c27c8539104e109c1f44cf3843a40f40c08cf310360c442858cf1089e20a4411847b0b7133ce1e290190a6e33ca81eccdb033a0c4427b901919e7209428388288db340f408190351032204c14382df05b60b5c07780bd19e60f2e1f8830907e6206c23980f90ca217fc36c83770b7220a428288250796410627b8536a07f0fcc10f503d8292335a81dc149037d2c160819035101a2c14407828b1632402414d882908ea03e432885ff0d0206ba804c15319ad2c661458819035e1a042ff865101f211bc2398475103e206c41483090bbe3344585900919b52c1681a881901de12dc4098287160a2c0414f88290bae11d407c86530c021d942d785390a8214f440f882708722c1e27c8594960312dc582881303e60bd426884d7160e2c045858181017a0fcc2dc8b190b2a20a429e8826960b204c2ef85e1161a20a441380bd0a7a0fcc58d44b783e60a5c0a48b0516020bd20dac0ef0206006c00b8019011e04b404580690012002c00a805d00be06d412382d905c20bb4813903b101a098412d8813102a0a1c815901f034220441558667096e20a410a8539203140ae143902aa077091c131826704ba09ac81689191252245c48a81a1050e244c15580ad096e248429f8214836b022c077805d025a22940da82db206a203440c81b9032a067c0e884f71266059c41282c31056145475e5039878a02f421c847f06120d641fa84f90b6e154a81ac4af206a02ac2208287126d06d60da81bb03722e265c48b8b05e940de09984af09aa0bd281ac4af015602b42208443126e25644af825108de14fc819c0f9042a193c3a38692a063177c24185b6914b01a4097811b204a038c452502f82920a5c10f502d8502091c131826704ba245448b902b83fa0a9425b8210a0530a5c0f982f4914b0b74034811d058a130c25084ab095e219403788a4a04f04bc08d502585ba01a408e82bb058a130c25584af204722340378858a03f24641338816a037194c16a86010d4d406624185b89373211c33689b8a02f085c809c17d02a124ce499866d102140260bd82f48cdb04cc22080d8895f04cc06c41c58206005c00c8009038a12bc33647298d9e1b82389c6f10ead19b60018ced038e4032257c003095d199e14786288b971cec30b44978baa125c2e5462f8baa172a314c5d708ea0b5407c86a104eb1d7c32641c58206005c00c808f0006406433381c7038a01bc13a84af845612ba13ac0ef0036005c00c812d011609d4147800b01161c4c000805f06d20d8c80986ca8be3000407686450be21b441b34275801603bc389901f000609d4257c0c70c5e17c4336815c880f1d7c3944275801208d480b869f0d4218142fd86990dde1da432680f9095e12cc234846f08e611d42e5800120360c64203827501da19048048642880f408c2038628a0470f5c2cf86e120431cec3a9501ba0261ada333c103203203bc00b80190116002c803822b203e406c14786670e2701740dc8e8c8ccf0064001815b0116199c2f387132042017a190c341064140861b48510a03f2de480ec1b900b9406e00c80170206401c047812d0012000c80b86a10bf6193407c846908e6406c0ad50098bd217b431586e120120322314c51101921c4c3a78628a037000433485e90d9a0d9280cc0ef011606ac02e5017844e08c416a50158e9e1c4a809c5e70e261442808c5e70e261432807c21d02a540367f1815aa0171c0c26f500987ae101a25bc6910d2617ec2fe86a10c9e0b5425b80f8a00f000c0ab80c70cda4016392862e8d7f1bc435f4fc59f8a0d9a2f5c5eb000d400e00385f38bea17ca2fcc5f90ce14006338831d1fff17e43604ffd820603b403c86410c2b1d4430a4ffb87263f027fcc31d1fef0f6435c87510dbd1b3e39d86ce9feb1ab42f385e58bca001a7f9c1b902a53f4e09c8fd28ccb17e43324ff19f661b727f7c169029d3fb628c85151455057e09c815e9fd714f429d82011fd33f7c1eb46e58de21b92383c70709bd3f9e26f83d70e0f1c1c7f2c7250dc505660ac8fe389be19a43a887029fc30f641018fdf8dca1bc4346415f838e057a7eac22d1fa93f765fb8391179d3f6e09c822d1f93137c7e482029fb33e943444fd783fe1a242f4866902b93f561158b449fa708b41014fd18e0e137a343c6871f9f1d3c32d4fcb9f963f367e484de9f97083c100460d8e9e18327d3cfa70d9d3f26383868b8e4a1a2a7e3c3651f8b001c367873b0bd53f0e04c8086954715845514fc19f720d9a7dfc6f10da53ef61b683649f770d947dccfad0d9d3ede7d786cc9f6b1b2c7d9c74f0d593ec63818faf8ea21ae27d6c5ed1f571c1426f4a99953a145454c4fa98a12142c55d4fa78e761c127d2c7510cd13e8e09c815e9f4304ec0ff4f9f85e20bb40b081969f3b136426a831f069d) (q (ReplayFast.packedGroup 6 0x1a416c90270466203413488270002002c130881304b620542ec82cb01ce19042f4862b019210843fd82ed05c2091c15e811b0a7214fc29e881f105212042dc42cb854a19fa15ec12d0122023c00c8017020606d4074806905b2409c119880d04d2209c13088130ff60b84123800d00020a1413f880f01ce03f4320881b0bd218ac06484210162207c29f846b0c8508ce1708247001a002c000826304ce097413588b9122e245449480b7124214fc213811b050a09fc48880e701fa190448e85e908d618ac32180c88237176410a86910bf61a843a182d50466161a074c103002e00540058009001a04b4048808f0032006c0da82d102361fec05780e881fb04c4242805b01fd03a600a800b001200340968091011e006400b801b020606d4168811b10320b8c4098cd1126601bc40e83bf05be0b6c16b87fb02622034074880f050a4104412867b160a03fc2408485103e1a0440d40e985c60b5c0818017002a002c004800d025a02440478019003606d4168811b0ff604c4669881f01d203fc230847d090a121c411881b10520b4c2eb8541057a166c2d787610bfa1bac22783e681d3040c00b811b002a002c004800d025a02440478019003606d41688cd3103e20641718cd1126601bc40e83bf05be1fec098800101fa016c40d846b05a60af41368cd510560b2c2ea8221018e18ac2f4864101d2123c1f288210866128c26e43e5883a0f4425f83e520131bd4679c75f0dd133561df82df05460b0c254881509ba19fc21f85d9104d0af61518001102e039c15b82bd0c82205441585e90492175431582d501921a9c20e84930df7180437d84be99a30ae4668881685a711ac17182a3023600540058009001a04b4048808f0032005c00d8103036a0b4400082d304fe205c07382b7057a0ae43208815105624cc2f4806f0c56032420e84930ac612fc37986050ed2171c22985f099a7040c00b801500160024006812d0122023c00c801b036a0b4408d80b10ff5334615182bf058e205441586838baa19fa171c103002e00540058009001a04b4048808f0032006c0da82d102361fec05782e28d0311ac284868285c7040c00b801500160024006812d0122023c00c801b036a0b4408d8813103220343fd868104fa0b8c14e82a101f6203c41486db10363344184881f02a615040cf8cd509f21562668c15319a12c0e20d8433087e10e44108827103e094429f846d0c851b6e238850b0d0706c41bb86830dfa1b6a340c12d011e005c08181b5002a002c004800d0122006400d82d10236204c58187fb0262206440682f503e607ec0f6880f104a24cc14285db00de207433d8b0501fe11842408485090e207c40d88290a82142c0d885b30d021cbc3b14b05826203f4582467b8bb60a14004800b0002122424f84a90946208c41588210566145466980c70c5617a432080e70b3a06bc2e48b190cf5334e124856305aa18bc5bec69f16331dac3b44b05877e204c26e841b086610fc21c8821104e207c128853f0c86118c22b88229607002c00085d30bba177c2f0882b1052209c144853d04a2085434885fb0d420b5415482af01ce031c32089618ea218aa4afc5d30bba177c2f0882b1052209c159895785120944452c53d1149046e00a800b001200340968091011e006400b801b020606d41688069025e046c08e82bb05820b141649025054612ac49689370baa19fc4028957105e01bc41d495b90b601bc449495785b600544ab8167032925662278eb292af05240d4467f84fe09240fe82d50cfe084249bc86d00de22aa496c85700de21f2402c85500de21ca3ffc7ff00de2012168c069026612bc20d84c30996135421e8441088610dc08e891b12b625644af88c30bb202d449b853f04a20b44321846b08da255c4b082a105ea03fc151805b125a0a14452c21505aa19fe348875f0d41190e2ec83e90dd217ec37a8743097e100c2c342d183e624b414282150d2617f433f81ae836b040c00b8019011e04b40348009001606d412382d905c2409c168880d04c2096c4098815205609ec80f44b78342203a168c2e105b2099c816827b123107160d08910836b06d40e281030036005c00c808f012204b4004800b002a229481a880d160a0b421e5c43f0b250b4640c800d0012002c00a84b705ae0b6c3218b19160633440cf83cb09c213e440f882705a214e410f4b198c860b7c16d82d7029233cc4074b01856e0ae40b3464385be0b6c16b80ef017a406421c83cb19a233c40c0845106b2208c26284cd08b112de00680090016190c25b82910436205c1398cce896f12dc58c464381de0034004800b000202f41ed8b0116fa333c669827308a20f5c07686e10e76190a5bec1b702a52c060778b0116332c644074b05802a005c45281030036002c004800d011604b400c81b5206a20644068b0505be0b6c16b80ef16fa40240cf84e109ee13e441288270bb602cc40f82d100ba14e481742d1884e11bc1f486e90dd617ec2fe87430c9e162c16880f887970b7c16d82d707e20fcc1e585b5051e20a25bec0ef2072017a582c015002e229400d881900322034077808b001a002c582900901de2df414b805c96fb03bc5be81f300b92df65be904506220dec13d903c96fb2dfc5be82f4a08b03bc821c30900bd40f622e881701c6208a804c0ef20392c1600b801b1032) (ReplayFast.packedGroup 6 0xf9e07e881a81e7204c4af821101e509de13f859d04ed0f960988295056e0bd2108c3bf0262128c18f84dd06a212040dac485062103ce409813112be03cc41385d904a20efc41084210162207c29f864301d2118436c882281e70efc21f84f9160e0d641ab83f3063e1a6440f882110460f445af80e8818f0474073801b002e0064047812d0012031c12380f3036a20dc48d88d904c609ac0878991087a26da0dac24704c2099c13488711032200c325889881e7031c123811d01ce005c00c808f012204b40068009001603cc108880d0ffa01ac087806d105e20ec17181b505020a2c41a81a110590b8e1df82ed05d217642ed8845108608a627985348423091c096808b00d21104131825d04d61ffc108810f00da08a4171815119710b8e17682eb07ce017c17181511bed0b8e1df830906f6054434c84dd169a12a42518dfb0aea0f941718e050cfe10044d043e783420f9a114c993138610f446d4211917224544948917050e1764078864d0c9e17ec2fe86a10d260b5411482108fff04b43ff806b021e260446a843d13191ffe45c89151252245c48982870bb20aac0da464b821e10f614385d903690b46037806d102103ce063826704b6098417482d9023a039c00b808b00d20034004800b002a02f4079805f197232f4403817d03b103ce21c83c5061237dc0c88358818f0474073801b002e0064048812d0012005406380f3106e246c46c84af0222106c21e8443136a26dc23785d905a103ce063811d01ce005c00c812d011601a4006800900160054336880d00d6043c088806d105e03cc41d41bd85720bd2079c66d0ffa20340de8afb15fe32e465f8afd02a2053c34c821b03d6210417a8cbd08d20b1c15c82bf01e6212441a88330c96167411786050ed2171a0dec66d037a0efc15f8833018a20fc315c4a3063e0e820dec3bf0cda06f402e81eb052e18ac1d241bd817a0f9c02f81eb061206f236cc49f09b90b2616482a28d33127c0ab891c8d032c2c58682f48c57131c26482f48b73127c29bc3bf07490d2e2f18536859301bc036893282af11dc23c8310818f211c08e80e70036005c047812d01160034004800b018e2064035810f10b6055c05982c90d31055e1f3820910e2200c0ab80bc84130b1c15c82bf0d01055e14380f10c9a17ec35081ed037a19ec1f883f310f6092433382d51136174c14f85b8818f082410286d905b6211c08e80e7002e00640458069001a002400580150c561ffc65f8cbd1986031c40382c702ae07440ce4157998613e41a5834102ae128c2084807900e215a3ffc3bf05b601740a4819f1bee0d041d1462b8412081436c8847023a039c00b8019001a002400580150ffe32f466180c7103a0704315481d925a201e115816719751ffe16d808b00ba05240ca819f1bee0d046fc839303a20a8e40e806b10bd083635082d484131b6416f82dd0546211c07380170032023c096800d001202f421c888b197e2bf465e8cc307e20fcc6658b070ffe0efc26e8489093e12a42518157056e031c104820d05aa1a7c35086050bf61da432680f1100e202c4048801080216742e347ff81ce00244458847017a32f457e84390db2005c00c808f002a1ffc0e082bf0c5718ac0e88cba9117211c05e800b001a022c07389368db3211c08e80e7002e022c004800b12b61b64445805d19722bec65e821b113a0bd236ccb4f0db22bfa4adc00b00120034073808b07ce07cc0de8847017a0c2402f8afb15fe32e40db82f4837b2d5c6fb8cbf16aa06f2315c22b200e01b443e41578aea265466640c7800608840ff86890bd218ac33480cb018e10040358ccd02ae08f465d4937a08640746fb49118a461472402c0c510f91ffe16f82db054604b43ff8805050e03c432685fb0d420b541248251125a244427c8593047a067248ec3bf123a137244ec1ed02f632ec11f822b10af20540358856911705245a59028837b06f417a484781ce0034004800b002a12bc21e84410d32022c187901d197d0b2636c82c88d330c3c6fb43e780ba054c65c42c9861e32fa08ec06907ce047213bc5c7044b2df416a411d825e01a408e8224846705240cf4225844a222c16482c505820aec1198017011e04b4005892d126e408c2ea82cb015e2012112c88b05920b1416082bb05be0a8c119812f01ce006c00b8019011e04b4004889d106e1ff44248835106620bc2ea828100de03c441d864b0c9a12ac1df86050bf61a6435082d5049a08944228277087e16742cc84dd108211ec423489d911608cc09780e70036005c04780690012005444e895b023b12ac08e495b85920b1416082bb05be0b6c151895a932b1004117888092b704b4496895b126e408c3ff85d5050203c432685fb0d420b54126891109f2067c21f821d160d2446453806f10d1227644582c505820aec1198017011e01a4004800b122212ac4ca46818d0222724cac12f0239247619f83a0922304b449690230ffe2014124902a911701a481347618c061bfa340c5d50c8119ee0b0823e8c8321ec43882cb111508ce034801504660f9e16c902687cb26bc4d880e913590b8e4cc899501d2265a169c5fd0e890b4607982bd897e19343af86f4846704bc25784c3023903a623180e8836b406c07841af85aa06bc350875f0cf903a624583e481cf04b4048808f0032005c08181b501d2))) (q (ReplayFast.packedGroup 6 0xa8e23a80f8852b0c0c13ec4df0d5a091e3a787008453133c17982e701fd08462ee84cf05e60b9c10880ff11d508462ee84c705e60b7c0e28a2116da036c104c11f1281071617382df04f506d6022836282972f441c88bfa823b178c2f08a7d0a0a2ae208dc3d901e7001c37187250bdd03a63a7860681cf19c47ff831a8193177425484dc818f10842ec824d0556158416a858905a61a8a048c2bd01f1023e16f84c70241006e00d80170032023c048812d00d20034005801501ce047406381310192091c17681b501d2203441b806d10760b8c1df80b1107a0a5420d84c3099610cc21f883f108a03144198259106214fc321846b107224741bf805b029637da074c1b505c2091c096808b00d2098412d826901d20714036820910f6224c4388899018a176444b864104222254213853f02360a14144884d113603f424380f28423128c1768131090210c407983bd09b903ce170813101e603fa104c26904b6098412380b10412084421e82c9110221d445784270a7e046c142885104fe0684447421184d2096c130824710e621f445388a10bb2109c29f82cb0236223414281a1109d0826062887d110a0efc2ec82c7093e0e920e2c26904b60984123812d1026205441385d90596407c058881f084e14fc08d8285096d03ce0d0806081d3096c0da806905a2215c15180e900d6031442d843d10c503a60da82d10546096c42b826904c20bb41708247025a206440988270bb202c440f84270a7e046c142880f01d210cc410864308d60f9a074c3bf042203cc41080e9104506d61768247025a098c133825d04d608240e2811100da06d44c8899b136e176416589a9016e26d4213853f02360a140d0897c836b09ac12e826704c60bb41238441016e08a41df80f304fa06d44cb89c9138a271c2ec84270a7e118c15c427d818a268c4c7899f134a118c213853f0c8508a612389c3132626744df85d9084e14fc165811b13560a140d0897e838b09ac12e826704c6091c48a89171252176416580b7203e2484213853f02360a140e242098412246c0358984841308240968441016e08a40358983018a06d44c44229877e03cc4948921124a06d42ec80e912450826104806b00da261a104c91300de247a064c0c7023a039c00d80170032023c048812d00d20034004800b002a0324104880d00d6043c088806d105e20ec05788310452174c2ef85e11372255c4224229906e0efc114827d052a130c1d24295907a0efc07981b5108203a441f427d906e10e413e42298bb208a442241b5877e04c4251831f09ba06d41a84229877e176c42181f1045109f64188837077e04c424084dd0952128c424883f0baa031441982bf04fa0bd40f581f1029620b44218285052a2114128855d0842125a14acdf707e637ec2ca83ff068237e213ec83704fa0a74150814b105a26e436d8839061237da104c069095e19b426184d3123601b41d289b28193031c08e801b002e023c0968069001602a4064881900d6043c42d80af03da04c44388209052a0bd42e985df0bc2226c4ab8898852b08240f682950542226c2eb85350c81032606380af01910b2643f80c511590b1e062887f01d2220a15cc4bf20120fa20dec4bf037a171a13bc4bf0c5e06f658c86f281e704c423e40c9802a002c004800d0122023c00b801b023a031c05480e7025a01a4064810f022201b4079827708361354219843f087217b415c83e503da04c41638881115e22b412485d90a7e0b2c08d888f04fa06f2163c0c5110a21fc2ec80e90b72220a15cc8a307ca201213bc1ed0c2e11841df82c9087a0f940988277110222bc2ec82cb111e0a5415c82f50bba15d4458855f16dd09de06288850c5609dc2ee88890aea15745b7427782620bd416382b9111221e42ae8277110611f623e86d88c5709442ec827d05420b5444386a10a7a17ec302c691042911860f6813107ca21f4124862b08c2229c2ec82cb111a0a5417a85df0c0a22a2315c2c7057222ac341888c8c2f21cc21e85ed90ea031443783e5857e192a164c1ed0bc213e423082110b260b1c15f857a81e701ac098812d00d20b2442a83bf01e6106c26184cb09aa10cc21f843910c621a443082510a7e190c235885d123a0df2079c3bf00d60444087812d00d203cc43485d904a210f443180c510ae17b41f285df10d6181614488a487cb04c41f284dc8bdb11f4240886501d221821f2c42104a2176424f84a910ca21b42ae827710b20f940f981fb1096219c142849785aa1a7c35086a30c0a17ec2fe87690cfa1d1431781b10a46162213bc2510bb209da21ec3bf0c5503ce1df806b0222043c098812d00d2178427c8b070422164c1ac853910c6156c062869910ae21942b6886d0baa03a44308549087a21aa064c01500160034048808f002e006c08e80c70152039c0968069102603cc0e081ed19a2192c40a80c908c2209a064c0c70262047400b808f025a002c00085d904a20b2c24b881700f20a5430b82f50bda177c316882901920a2429e84210235192e0f6853582c2076224bc2510bb204c41658817052a0bd42ee85df0bc620ac4148825055e157c1448513044a125a230c1310bc213e417a819f053a054a079c12d00d20b240798932887b0a2423385970b8e16bc3b4876b0eb503ce409895f026203cc26184cb160620a41508b0501fd) (q (ReplayFast.packedGroup 6 0x42c4448257057a178c51d807b1446138c21583b70bbe28fc2e984d9099e2fb42c585050e92289c2ff86c505c20cec1bb82f7070d0b862ee810b111201ec5118015003e0b843f8410b81aa17742f18a3b0bc228f403d8a2309c610ac2ef8a3f0ba60bc4173840305c602e405b8a0911d60a24128858b02161d0c0df85fb027a1812171c0d50bba178451e85df05c628fa201c2bd01aa17742f18a3b0bc228f42ef8a3f13b2141c5f682e38a7a0b8a15ec5e30bc201ec27d82bc86ef01242ee85e31476178451e807b1446138c21583b70ba6095c2c587450bfa042c095862111d601543f881e9012d042e02485dd0bc628ec2f08a3d00f6288c271842b0bbe28fc2e9841b021614143f88059144d0af629c80d50bba178c51d85e1147a01ec51184e30856177c51f84d9099e2f84283850513b2289c15e83870092016402d87f111d6042c12b825111120b8e05c8a08857b0fcc06ac07b061e177c2ee8a3f0bc228f4518853b0bc628ec03d8a2309c6136426782ed01aa289c1c380490b722fb428389d900b2016c3f888eb0806095412889a7205e282206ac50505f22ed203dc5dd0bc228f42f18a3b0bbe28fc1718a270a0a01ec518853b0aa22fb203dc4d901aa005426a807b092e0d5a03dc4b705ee17742f18a3b0bbe28fc1718a270a0a2b3c1da847101aa00542f08a3d0ba60bc4176834117c213944d3819f033a059c230804906ee105c36b85fb0dea12fc03d81b900c101ee2ee84d905e60bc4052807f00f60af2230c5dd05c6289c06a801509b20bcc17880a708c21fc225bc0d5002a135426c8359092f13842ee85e31476177c51f82e3144e14142f08a3d099612da171c0d5002a178c2f084d909aa0b8c24b830909fa0d6224bc5dd0bc628ec17189a701aa00542ef8a3f09aa0bb429a850713b20b843f8801d092d14d62ef85dd147e178451e8a3108fb14ec2dc8bec85c7035400a85e10bbe136426a82f105da0b8c23e8bed0a6a13841ac819f061208742ac453585c611f45f685350b7317842ef85508a6b0b8c23e84b78bba178451e85df147e174c20b80b3016228244758251083511f62ee85e1147a177c51f853b0a7a11f451842e381aa00542ee85e1147a178c51d85df147e136426a84cf0a0e12dc4ec82e10fe20b8c1c383590092016c27088eb080628c420b810b099714f423ec0b31411105e2ee85e1147a10bc05688888217177c2ee8a3f051e11d42f18a3b077607a409685e1147a174c179810a8807177c2ee8a3f051e11d42f18a3b077607a409685e1147a174c179853b084e042e2c587430e8a17ec2fe864d0c421bdc07b8093097e042c034808f12810b8e2ee85df147e12dc2f08a3d0ba60bdc1848a310a76109c23682e309c2162c3a185fb0dd20fa2171c5df0bba28fc1848a310bc228f429d85e31476035400a850713b20bc4176819f029215645f182118a462fd206ac5dd0bc228f42f18a3b0bbe28fc26c84d505e20bb417184e109ca269c06a8af106b2067c283850513b2289c0a483091412156429e8af481ab17742f18a3b0bc228f417184e5134e13842ef8a3f0ba611f420b8031005e22243f8812b085e0eec1088a2708e214142308049012e187c31086230c4a17ec2fe85ff0c021b5c31c86f90e620ddc06a84bf0a520bdc1ca8a2f1f3a28dc2ba840317dd11862ee85e31476177c51f8505162a013429a42118bba178c51d85e1147a0b8c27289a7005e1fc40188889082e11f426c84cf08c20e1c18484cb042227640258535845223aa108c5dd0bc628ec2f08a3d09ca269c2ef82f105ce06fc10881490ab1132e2ef85dd147e178451e8a310a76178c51d82f105ce2c5458d85070ab240ec4ec44618bba178c51d83bb0bc228f4217812b009210f604b83af8c4217f431c80d68413177c2ee8a3f0ba6131c17982df08ea0a3c25f82d502260822171c5dd0bc628ec2ef8a3f09b2133c17185070a0a276451384b7087a11841c3804900b2016c3f888eb025a07a423a828f075e187c2fd864d01f112de2ee85e1147a13541768257082e125e2578888887b17742f08a3d1462177c51f853b087a154457a443d8bba178451e8a31084e177c51f853b0ba6162c3a485ff0cea1d142fe86210bc628ec1718505144e141c4ec84d9099e0bc4173847d075e0e1c0df834d027a2f8c0bc85590292269a1d7c04900b21fc4096843c85c717742f08a3d0bc628ec2ef8a3f0ba62bc45f08347069a11f41d7872b0bfa1d1420b82e3146214ec213858a85c717742f08a3d15e2105c5f08347069a178c51d847d075e1cac2fe8673176a2f1c19483db05c6108421788890062269c0bc801306360c14240cfb30d6d105e12a8257134e00c444442e395e22f841a3834d0bba178c51d847d075e1cac2fe87450c722b3c2f08a3d0bbe28fc2e9858b0b1214f420b8a0901aa0b8a1d7c5dd0bc628ec2e984d9099e131c29683b5075e0eec5138a2f0fe20e1c04c83a688fb079c0f489a7005e1fc220bc55b0bba13542638be1068e2f1c20b8405146d11862ee85e31476177c51f8309144e1414578834d17c110f61dd809688370a3c23a858b0b660f9e3a183e58ebe1d72171c0b911110b8626c82f305e2016405342d18cc60b2e37886b28423177c2ee8a3f0bc228f4518853b04210b26301863e858f17842ef821d0aa50af651784991281) (ReplayFast.packedGroup 6 0x3e215ecbab172e0bb416f82bd1685192e300812b0c7a035a15ec23f05790a8e27282a28c8718e43a386f68c8317fc311463f8ed61952316c4d5098e1042315c5df0bba2abc5f68bb507c62f5a30fc0d7041203e230bc7510e71181e1398fc88c0b04dc09d8b7a83ff04ec2f085df0bba15c42b9855307ee088410283d51fbe07fa2f7c5ef000d17d62f085dd0ae517b609c8fd6882f2f1c5eb83fd17dd023e2f185df0bba023c20b8ac88bd317842ef8553016615422f3c36d177516e60108aec8b0b177c2ee85e11596178c56484d909aa0d6453784e3003e2bb225bc4110ae1125e2f085df0bba2b2c2b08ab6882f14244fc408f8bc6177404740918bc6178428185dd158e22d44e88a6d09d2008c576408f8a0a142c4fb4067882e023c29c80910092019c27085e10bba2a2c2ef8a8d0ba6135426382f305be047c4b4812708fa23fc23a828f01f219342fd87430b161614210855b082629e223ec5e10bbe02c405785588897178c2f084fa88370fcc18844178bba1784545825704a2227c0558a0e811f17842ee8a8b0bbe2a3404782ed05ce087c507853d00ce135426784c717b6105c53c841b07ea29d41e884591501106e186834117960ffc5a1441780ce135426383f7082e0c341a08410882f17842ee8a8b0bbe2a3404782ed05ce087c507853d17b6106c0b48ad1170e094414485e3150e105c283806709c21efc2e984d5099e2ee41fa801314ea050c213846d0cb6198c2c585e70bea1d0c3a286dd0d6617ec2fe83d906061d7437b83b70b5e112c25f4417882e05a420dc4cb00cd105e2ee85e11516177c546841708fa29d220bc08f170617743df85e11516177c54683db082e2ed400982e1040a14f420d4417811e17842ee8a8b0bbe2a342038a0f0a7a0fcc5f6440785da0b9c81f4317869a0c32170c30705a2051215ec22b00f5024604785e30bba2a1c2ef8a8d05ce0bc40df89e30a0e131c17982df045223fc5b3811f12d2036c0e28a4680cf17842ee8a8b0bc62a1c04889bd09ca2b340f3825505ce0bc40478067037e01242ef8a8d098e0bcc16f8b631682047c4b481050cce23fc02a80a90fea00cc44f82a3803a2bb2048c5e10bba2a2c2f18a8700ce023c17882ed033e0b8453384e3159a0edc21582e7037e01242ef8a8d0ba6131c17982df054602ac05980af006a29d447f8b41023e0264237828f012225a40888b2c8547023c17382f100ce06fc02482ed033e005415e85e10bba2a2c2f18a8705c2299c2718be3159a10ac2ef8a8d0ba6283c2ac828904a2162c3a180b10bf623fc32682a285c30b9c178808f037e177402480150bc22a2c2f18a87005e00c43fa889f025a07a41dd8097085e06c612b83ae80cf023c2ee85e11516177c54685e3150e0bc417689e30a0e2f8427184e514ce26f40cf802f0fea019c47f80610451023e04781b1029d0b1e18b82119f62137a0d8c1b9042102de0f18507051a06c429684070cf9023e10885dd0bc22a2c2ef8a8d011e14f429d8a0f14ea052405d8064811f0844024813d0bc2177454585df151a023c3fa80b711fe019423a828f0292283c1288109825240ca05bc2110bba177c54685e3150e015424b408f8bba177c54685e3150e023c0a489e30a0e08745f6408f8bc6177454383bb03d204b41088049027a178454585df151a174c507828904a20b1c44f82150d221a4c2fd85fd0c3e1a84327809305aa023c15188fe811f01a42f085df0bba0bcc05b808f0ab225a40848b6c858f17842ee8a8b085e09442ef8a8d0512178c54383bb03d204b41088049027a174c26382f305be085434885fb0c3e18dc350809301a60b54034810f024625a2108c13d0bc2177454585e3150e0b1c27184e514ce26f420b87f505c204b425b8149141e17842ee8a8b04a2177c54682890bc62a1c27289bd09c6299c10a86910bf618dc10880150062227c29ac42f01ad084627084d909aa0d6418883f304222fb225bc2e10bba178c54385df151a125e4f18507201e2fb2170c5dd0bc22a2c2f18a87058e138c53384e5137a105c3fa85df151a14f429d8a0f14ea05244f1806705c1105e26c82f305e200bc05342c78bc2177454585df151a178c5438417141e12dc1638149092e278c47f850717da02ec29d8a74858f0b1c265c5e10bc613f225bc5dd082e087450744978bba105c50782c70bbe2a342f18a8709b20bcc17881490326278c05380670fe911862f185e1030213f220dc55317d9105e2f085df040a154c2ee87bf09be1c0c2f486b90cd21c042f386ad0bc2177454585df151a14f45688b1b05120b1c3df85e3150e136417982f109fa13ec0b4819303020ca40538af5172e1fd4004815b02ba07a418180c717720c6c1a08bca858f17742ef8a8d17c20b1c5f185a717d1100e38084de86ef0104171c4df1f4e0d8a170c0bb11fd0af62f085dd1516177c546853d0a76283c53a80bb017223fc44f812908ea0a3c07c842f04ae035c104c64d0ebe18da085c5ff0e5903be523859b1501019e07781ab0a0e012c0338b1481ab178c2f08be3170e064c281407b8bba178c51d807b14460edc2f08a3d09c6177c51f82e113b2141c2e981e30a5a1cb42ff86f90d4a1cac2fe8639057a2fb429e8a090216222412b812b01aa10ac05d80d3041223aa170c5dd01aa178451e85df147e132c2ee85e1147a)))) (q (q (ReplayFast.packedGroup 6 0x101e11480bc86eb177c2ee8309151a0134058890e82ef177c2ee85e11596140c31185030d3e1a0c1a684b50bba177c20387f9025a005425c86fd0c4a025404b83750e661aac33c863d0bc22b2c0bb89d5006214d445b43758092023c2ef85dd0ba61364267852b0a5a19f41ba8bae82ef05dc0aa8674897317742ef84070ff2140c341869f002a178456586770cea05540c589d504aa05da203c5030d060d3434f80150bd2177c2ee85e115960bcc26c82f1014600bc016804913aa22dc12a812b085e12e43508aaf0c5627e402a890f080e035c143863d14361bf434c8677027a05e2315c5dd0bbe2a342f4808f0a1218aa350c5e909aa133c1fa44b98bbe17742f08acb085e01242f484d5099e016402b89f9121e0a2c20383f5155d101e2378406896b00542ef85dd0bc22b2c04782f309b20bc425c84b507760ed43fc8a8d014600bc016805900ae01244ea88b713f2243c12a828b080d1a7e04785df0bba079c0f489d5005e1fe233ec5df0bba136426383990cf919d626c84c705e20b7c33a46938d2225ea281c5df0bba131c16f82f3024625ec2f185e10d06140c0c586918bc2177417682df0c5a08fc2ba86528d07177c2ee84c705be0bcc091897b165a2d0433fc10316c519f61d38aa48ceb0e9c0ec806e8ce30764503406f8bbe1774552808f140e145c2ef85dd154a281c0378b2e8cd31bf4312465983d20eec04946558bc217742b842cd8bbe177417682df05990dd61ba83871519188e12a825713aa00c445b42cd84860b3230ecbd516820ffc55b449987e60c3a22cca3f0aea1162166c459147d03c6096806d0932024c30e86230ed61cbc32a8651022a0b3407845b9811e177c2ee84d909aa0bc4176819f06ae27542dc8a6e8ca7177c2ee85e11596135426382ed05be104c1218ab700f615840628b448c9b037422b8ac28c6f074c0444603811e177c2ee85070096243a300c343061911662ef85dd092e116455b41ff83fe0f6c2a845fd8256095c21780d30cd2162a2fdc6fd0ca516ce1a1803888b3030c5a240f581ea242c47b80e511a503d607a895501ba29721bfc4cf098e116a10ac309070d0826301865881eb038c06d897681232e445f2822d1749023e2f185dd0122023c114890c811f02442ef85dd0bc62b242f08ac709b20bcc17882ed05ce0b7c07a80a7206e1fdc45a820900ce013456b801d13a217a458d853d143208540478b14842b0bc4173903a8413136404884cf070503d62ef85dd0bc62b2414784750bc22b1c00a837f155a116407a88b5085e0822109c37315fd03d622c85df0bba178c564828f08ea04a404885e1158e174c26c84cf05e20b9c33f80b9143203d432786530bfa18043498765042616cc09e81bf042911662f185dd099e131c17982df08b10dfe2ee85e3099e131c17982df06fe116608f845912f10dfe2ee85e10bc62b1c21385df159214ec1478475025202442e984d9099e03d432786530bfa1804375876507d216cc17b837f00ce17a41ba8b1a88e3109c104c12904ae035c10480f487cf0a3c23a85af07ce161a10ac383011e019a109c53d04a2085201dc0b90075077e23a812901f105d626a82ed095d02462ef85dd0bc62b242f08ac7009219f445a812b085e095c0ba86b302ea177c2ee85e3159217845638091143214f423e8b4282eb177c2ee85e3159217845638091143214f435689790cfa22d412b842f0092174c17682df017e01ec121855b0b0e1d0c2fd864d035e05d448641af825611d433141758bba17842f18ac70cfa22d412b842f0ba6177c5648091143214f43568979017e01ec17682df0486156c2c387430bf61d74348828905ce084c23e80b116da2ab423685af04e61a82048c5e30bc206bc27e81af05da0b9c04885ff043d024634185e30bba06bc26c809109aa05d41ab816503be1ab44bc85e1158e19f445a8257085e04ac2ef8ac90ba60bb416f85390486156c2b885870aa20c7c3a28309154217f4033849907561bdc238461f8c760a36397867482eb077c00a8175051a06bc2ffc1b9029d077e0d780910d06136426a8359002a05940ba853903bd101e095861e83bf17742f085e3158e19f445a842f0256174c17682df0ce2156c12141758bba178c0d789d10d0605542f08ac70cfa22d412b842f02560bb4173821f027a035c31d81b90bfe27dc33a81df02e9024633e8039012106be2ee85e305da17a481789f705ce087c09e86ad12f219f445a85df159202cc556846d0c6e06bc34f428d8bc2177c2038550835f177c2ee85e315920a3435689790d061784563867d116a095c09580490ba6058450282b103b606ba36bc7470c711ace48684750cc6082406946a38d460b52356c4c705e60b7c08f46a184f6297a341c5dd0bc619f445a86830bc6177426382f305da0b7c08f823f12f21a7e05f807a8d330bb4173821e8d072ccc2ee85e105da0b7c11f8b3700f615cc7ea447188e212fa21ec12b087918de2ee85e10bc62b1c33e88b504ae10bc09580490bbe2b245a180d30a7614f431b8aad143217ec05d864d0cc6243233fc5df0bba178c56485e1158e14ec29e8aad0172286233ec2f30bbe17742f18ac90bc22b1c26784c705be02b405580a9023e2ab42ac890d12f214ec5b6845981ba116455e467184ae161c06b86698e96199e37e863c8b73139c2dc4663851e) (q (ReplayFast.packedGroup 6 0x25206cc1d30486059a06ac1bf035101be016806f0bbe17742f08acb0ba60bcc26c84d5098e0bb416f80d9023e095445b897b0256095c21786530ab6039c537835106b213842c4874b0dfa18f406980bf018228fc55b80d5047d039e2ef85dd0bc22b2c2178257025600b4034808f0ba60bb416f84e3004616244ea87410e961dac37e86850c7a034c05f8a3f0cf608fc503815503ba0ac40e440b581ce0572037c06f0742177c2ee82f3098e0b7c316811f12f61954329406f805a01a42ef85dd0bc22b2c04784d909aa01bc05a8aaf084e03c427184e514de27541ab802f0062005434f87f9116e04b41dd81b1012903c603780f0816b01bc05a80f19786177c2ee862d0c3902d6037802d00d2177c2ee85e11596023c26c84d509c6139453789d506ae0c2401780150d3e00c454687f9116e0ed40968257085e0ebc04a406f80de023c2ef85dd0bc22b2c53784e305ce0b7c13d8b63174a177c2ee8a6104e62fa2037c5df0bba1784565808f068601bc05a84e513aa0bb4178819d005a0c4c2ef85dd05e6135426382df023e03644bd88b7024e091406ac31f0c6d02d61a1806f0bbe177405a89d505da2b342ef85dd05e6135426382df023e2d0406a80d9116d03562ef85dd12f600b418982ed05be02fc1228a3f063e19ec04440b580de177c2ee85e11596023c17984d905e205a40a8814f015622dc15187f9014e0164059831080df177c2ee85e11596023c17882ed033e275427280b4805b177c2ee85e11596023c17882ed01e200b403780d507422cb427184e514de2754091c343033d03560378b270bd22cc42ef85dd09aa133c1148b2a80df03c417984d505da01bc06a834701b203c403780d5068200b42f484d5099e0bb417383f5043e17742ef8a1b116e035417984e10bd2178456585d3098e0b7c557853f0bfa048c4bd810316d90356037802d01e2177c2ee85e11596023c17984c705e20bb416f817709ca27540cf802f00621fe445b812312f601ac0368a07154a3e7c18f8458816b17a45f18b810bbe177417682e7043e2e941078a1a80df03c418985df0bba1784565808f14de0edc271842b00de0ce4362872f0c76112c56680b5116e095c06b40b58bba177c06a8a1b011e17845658a6f09c601bc2258acd076e10ac078831306721b0c3a386f70ba60bcc26382df017202d40918b41155e243c4bd811108de12fa06ac06f011e177c2ee85e1159629bc271844b159a17a45f183b7085603c418983390d8a1cbc31d82510a7e035c55780ad116d01be2ef85dd14de00b42f085e305e6136417882ed002a02943fc802113aa13ec0cf402d81aa17742ef84d905e20bcc01680a50ff204b4078831309aa131c17682df01b2048c45b897b003e007453789d5048a0c7c552806f00da2c7c05f867b147d09162ef85dd0bc22b2c21782570bd20bb416f8ab7018212545a180d30c6a1dac37784090ab615fc24b8b41147e118412240d5805a177c2ee85e115960bcc26a82ed01b222dc217825701a90e861a0844a86eb3f8c0ae42cd8e16137a12acae70bd22bd42ef85dd09aa133c575822987ea0f8c55740d5811e17742ef84d905e20bcc01680a50ff20eec0f485e11596033c21e80d509c2138c272858514de27541ba852315e103562ee85df09b20bc4179802d014a1fe40788aed08960d04114402d827a177c2ee85e11596023c00a80d50d3e0b34017802d13aa22dc2728255069e04ac217861f01ad0b362ee85df0bc22b2c04782cd09ca27540bf87f909b2131c17882df03b20e9403742298092177c2ee84d9099e08a41c3890f009a2a321a7c25502f10b3607880d5068e1a0a0bbc5df0bba0bcc26382df02462d0433f897a81ab005409e80f1062617a42ef85dd0bc22b2c04785d305e20b7c53783b709c610ac19c80d50d8e1bf4398844b165a05dc3fc803703d205fc2958b91038e19c20bbc44b0bbe177453782f309b20bc40518177061e0c3402c80b302a505de04785df0bba178456584e30bd213542678bb307ea2abc04785df0bba178456584e307c62f52078c5e30bba177c26c82f105e605dc05287f901e216e42f0834f09fa135426382ed074e01bc0b0862d01b215d416688b6869f17742ef84d905e20bcc0bb80a50cea1fe2078c5dd0bbe1364179817709aa131c16f80f106ae1184090869281e303c42ee85df09b20bc41798177014a1fe42f08acb011e29bc271834f165a2bb40468b12869f17742ef84d905e20bcc0bb80a50ff2118433a40f18bbe177417984c705be03c4090897a81e3177c2ee834f121e012404784d905e20bcc0bb80a50ff20eec0f484cf098e0e84552864d01e10cee21783bb03d204b4271801f012e0cec31386ab0d910d3e2ef85dd015222dc2ee85df09b20bc41798177014a1fe4024808f03d20eec2f08acb085e095c21e801d13aa0b7c263812112f618b434886530aea05841d0806e82ef177c2ee85e11596023c00a817709c6139453789d50d3e00c401788b70ff2095c21783bb087a17742ef808f0bc22b2c0bb84e314de13944ea802f0ff20d3c0bf867486eb012404783bb0bbe17742f08acb116e10bc12b812b0ba6035c31e86fd0e6214a4114890f0c0601344fc8a8d02920c24203434f8092023c2ee85df0bc22b2c0bb84e314de13944ea802f0ff200c426c84d509c20d3c2f483750d32) (ReplayFast.packedGroup 6 0x51e2ec8586828704dc0a14145826e051a0a0c137028904b609b8140812f04b404b4093825a024a06bc12b01ad034e09580d28b5f175c2d7460f8dfa195a003c69d000d182e34e868e8c131a7432446078d3a18ca2fec6f10c8d17de37886308ba31bc430845cf8de2182a2e6c7470d2916e639287368b6f1c9432245b58e761c522cac73b0c1d164e3a8870e8b231d4430445858e9e1cd22bcc74f0e19137e38484de897f1bfc25f453f8df212fa299c6f5097d14c637984be85ab1a9c16a43b78d4a0b52003c5f7000d04560938114812b04b404a4201827608020aec13902b9056e09c815a822f049c08b41e7876e079a1e5c5e1079506c62ef81b0814704d4051452f825a1962296c261205d029e09a80a6814304d405040a5826a029207fc13101fd047e097811e8a57178c29945298bc614c2265c5e30a5d12de2f08594892f17842c944598bc21642090c12f0241105e2ee85d0881f17742e743a98bba17321d3c5df0b6d0e8e2ef85b481fb0a7407e43538e8e19ca1a8c2d5097e1d84354433985aa1aac35442a38132020a12ac3fd067109061d484c507450566023814b86da3eea06cc0451ff5024620b809101b22f445e48bcf0b7a2f042ee84d9099e131c1cf84550a5211345948a9d03a60952048c0d9171e04e45e88bc9179e16f426a84c7081e2f042ee84d9099e0e7c22a844d156a2a742fe82a3012205a40ac40918996024206cc5e10bba135426384b701b102d609c80b481b3052c26385e10bba135425b82ed05be036426a84c7081e133c22a84d9073e0bb416f82408297052c1a884cf098e115426a840f08b20d4a1a8c4cf098e115426a840f17ee0e9c5974241892e09042958b99175a300411683508a570e4426a84c7081e116429f4091812217842ee84d5098e12dc2bc452997a22f042ee84cf098e115430f844d1539125609d8fe08123024420bc5e10bba135426384b688130e4419cc44d1ff1024624a809106722e6426c84c7073e0e4426a84c7081e178c2f08c0117d2187420b8a9308122a4427281611381052e26c84c7073e052c26384cf08ae13542078bdf0c3a14b45b9449586722fea20bc6390bc2177424a43578b461c4c369433989b2135426784c7081e0d5c1cf845506a6188c20b83390a46069c04785bd0a550f167db836686a71364263839f06a50d5e26784c708aa135420785e30bbe2f643038beb078a11340d28ab11566141c4f5435583a6059a1a9c3910a7d0d4603d8bfb0bc6178426c84c7073e3fb40a58584847f16f4294409182aa08fc0484339899e131c22a84d9073e0e4419c83530bbe17741a8409182aa178c26c84cf098e0bb416f8241038a0e7c22d809117f62eb46008be917e6052c11685231455024626c84c7073e055416f82ed04820d54048862b06ae148c04785e90b7a3f742dc462b975208b45fb457997922f3c5e18bd10c5616f404744118276190a11fc5e10bba135426382ed05be08fc20885788c87083c0a0461b8d3a186a30cc6f10c3118f6202831c897312e45cc46398bc2177431c8aa300f518e62ae8563145918ae5e48523178d161631585848c6b15fc2b3462d8b4e150a315c55d1459189e392873c8c4b1c943aa4495892a2a5a303c60717ed18765e8861d1801188e5e18be507fa2f5230fc39707262f2230ec3fd17bd0e9e26384d900d20e9c5fd8bc90c0e0e4c29f460797920ff45ec42038276080a301c7510d720c62123c4df048e196a170c13705c117ce226845316c10d561aa83530be517f62f085dd0b7a158456045f38bbe01ec1aa8599147117a62f185df011e2aec2cc8a568b73178c2ef808f0b2e2a7a2d8c5a709be168481087048b0b40047d1453f8bbe177454a8a970b2e2a3a1e2c5df0bba0f141a98a550b2e294a29ac73b0e4114b62278a8e8a57178c2ee8bf717ba0e442268a9914010f162ef85dd078a2942294c5a31f5a1d4a28fc13b1f91140e00385f30cdd12e65d6822b169112d609d8606892f0b7c17682410bbe2fec5ca8bf717522f6409c822d07fa01ec51a85990b2e3f8223cc5bd0e761c8428f447389be001c2f9870888b3116423c8bce88b311cc22c44098bc6177420489fe892b28a42af8a9288f32f042008b3c88e70ff42028b3e875f178c2f085df075d11665ee83ff1689112e38383d8884f16f428f4409952e145454844078ea21c7a1e2cab30b322ad21d7cac5139e13a4535435797262fbc1168ba686ab177c03d8a1d0b2e287a1a9c59d0b3600aa1a8c339153a166454d411d823a2afa19cc5df0bba2924526859714950bce2ef8067148a165c52142138426114c158421384262d9a15ec9db0b3227ca158cb1d06e62fca151c5190a2e023a150c1392019095604785171405091653f8a7b0a0e277a114c12904a6035a0f3c5db03ce139c29640a383ea028a0eec51d06c63efc39341c986a6134c1aa41b1854216da0bbc3c508f2137207cc5db0a5503c62ef82650a961642073c28f0b6101be096804d08e603e2016c257085e12fc32180d2805717742ef80e7116e00b403785e90bc22b2c17984c705be02ac50d80ad155e047c29f82bd03a6058c015808281cf00b4037801500d2177c2ee85e11596023c2e982f3098e0b7c0958257085e035c31e86390dfa1d1c3a58621023e25ec329855b0b12138c2728a6f13aa1a7c01787f90776))) (q (q (ReplayFast.packedGroup 6 0x88425c816710a20c8a0cbcbad02760b34305900b0b263e8410285e10bbe065c2a98bfc832f08145d68bf3041e2e2c0a8816909da02ae2918bfa80ff08bc32d407d8dd22fcc374807d015602443d184e106520bc41768b990272137c7df807f064606741c4817506c6011c5b9417586d21804423407f8272100c80a84e3029e06ac0dc82130a1d01f6055809109c6023c3d1848f09c213a421586e90652178c2e982f105da065c1d78467088a01a4191884902ea210c0958af9066a007c25f87eb041201fc03e898b124e0acc08a884b889e2f7a424c3290156138417882ed032e00dc04884450dd213642678099070618044248bf2888b111404848498156138417882ed032e13a427185e309b2133c1be88491375111619484d9098e0e941914377838e0a82055c0ab01220ca419184e3011e1e8c247842b0dd2174c4288167044220fc2ad8bdf175a2b4c57c8445066a147c37d82a9109902ae04883290dd202ac26c8323098e0e944258389006a0264158837681570ca404883230156059c428c4d9098e074c1d240ab8652212c37485e10bbe0bc417682e705be0884055855317122ff45d6884f841e20a2425c84b02fe02ac0a8484d8ede171a425c17f00711e8e3748bf306521e8c1b4830d10931ba4423c36d177d1e8e37483290f463eec09d8bac8f47001442446e986521ba404788470b2e1e8c2f1837f0f9e212626f8fbf06c20e2419180908f47211c3d1850b0dd2023c2cb85e3099e131c22d85e9034a27ba423c6e90bc6177c26784c708aa17cc55d4845841212fa3d1c6e90bc6177c3d1837f15761f662268bd68f471ba404785e30bc2177426784c70b2e2fac2de8bef17ae11543e78fd11fca15c4390c3f707b11ba619484e30e421e8c2918507099e131c22a85e10bba2f6422689f11582069437447a3812213642638beb06460e9419283f70f463f447f2882f17ad15962de85648f4704e43d181d317251e8e2f085dd0f4614543ec472189c617842ef84cf098e1c842918455157e21062268bd88e43138c2f085df099e131c5eb8455089a2afa273c7210a210dde17882ed05ce0b7c5c48b1d026e0dda1d7c3290bc2177c1d784e709c6274a41fc2ed05be090a41ec17f029d0b4600982d08c3f17842ef85dd1426285430f8a1690773fa4100475d82d21d72374c5e10bbe2afc2cc8a58828706ac0a146b18dd21ac241cc6250b4520de0e3815a906b1d1c18248339f7e0d92418c3e50a6520be22683d8905b1134225482982763f347d0482782723eaa412c22b0a3d165601e859490432f742de8bde8c3f166430f465d8cba3e940ae481f8b2613c2281c50302b9180e30186cc903b05fc0b1464b8c960b52240c4810631206e0f8852a90330b140904815867e0c3a409c5230e42143a0f7c1ef014d20461ac84c50825203e1c88362901b16bc1f2820c8e9f08840b241f783260d1c3a7814f064607dc3864807801a1cda402c22d02b9200e11a815c8fff0c441ed85468ffb13b43fcc1ab1fdd1fde11782028feb047c04447f1852e07ac17a476b96222c3c17a476996c22d7417a472f98aa1cbc75f4761845a3e823afc1f70a551d7610281508e2708b40ae81690e26054237fc4010dfd1d6e1fe831a8eab11fc1c145c58302058a112c2250b891d4e19986908ea319ec31540a38792028a3a7c193068e13fa3a4c3d50e8f0ca41fb83248e8b0da418847438afa154239ec3630a12147239dc34d061d1ce61b683068e6f17ac38f86cf0ca51cd634585ee84bf097c22c472f865a1a42168c30305a2050a324c3930c920c62396c0e500f11cae0b8815c8e4b0d0418646538652194a390d01508050bfe1ea86e10dba1b3c7d983630ce20bfa38fcff506051c5635f831c8e2708147d0470f801a17aa386c3c10a551c2e1b387098e520f5a383c6bf06351c1629184ee8ce7113c3394703845e1ae2380c31107b60f5a37fc23501991bf61b18fb506051be619e83228def0d04191467f82da19fa108c2110deb0e4418e46f386c61bc628b850e8ddf002c80146eb846a3e8a374cfe507b11a6e307869a8dc70d0419246db84220c6a36cc3690da70f6c18846c986da0b8a363c27d0d211b16187830d086211fc26e46c38026002c62b46b9841e3e82359c3290d570f6c18746a982da0a82353c56709d20572352c20502a51a86198831a8d3f06ac7f783690a120c3419484ee8c9b193426f469da0061a347d0469984b6090a10cc21920251a561e480a48437086c0a9469386f60c42348c36d001a0c0a347c2050aa91a1e196831a8d0b309c0068d9a8ca7194c191468382e619fe00581428cfb0d9c33dc3f70cf30e241934675889e0c8c192838907ee19ce1b387290c5519c619483890645165604680090bd616540294663841e3e8434381448cb7402c30b85668cb31bec3b746578b4a1484286465387120d8a326c6e507a919261b1864786520da418646459f5e0c6a321c44f0c561ca41b2463986c63ed417f46338406182c36a463187120d9a315c44f07b118a61c9831c8c47042c29f43e78bae0f9a016c12b005904261438108825304a4314461f82763faa238c46f08e102de2eb80b6845310a411440e78bae039a30ec1290cc5184612d867a8b931784583458b8bb2162a2c4c5d90b1103de09480f68b8f17542e345c58baa17222c3c5d50b89) (ReplayFast.packedGroup 6 0xb7c036811f005501b626c84cf010221041be809105e20bb417382df206e0d0c02bc0ad061d00ae26c84cf010221041c18049011e00ac28380670bba174c0ec805700da20ac4058853024e0a3c23a80f700b219442fd82750fb619043b281e9077614bc2d7810f02220b542c1853280db015c0ec84d9099e0204420838300920df4047802b0a0e019c2ee85d30256095c217807b016e043c088806d01820a3c23a80f70bf609d416a85270a65030647080590fc501b6088810f008a10bc12b812b09b2133c040884106fa0bdc1c18049085600ac04785dd0ba607a41dd833b00da0d8c36a80c10a7e0d44320828f012e1e1c00d8006818311d423688fb0612240a05bc2f7009224c44698059051e11d43f480f7067617ec4b18765061216bc29d896c80f7015c0ec84d9099e020442083830092023c01585070bba01ec49888d300b20a3c23a87e901ee14bc320865080f710bc12b812b09b2133c040884107060124047802b0ba602fc060807b03fe016405b81e9077614bc310864105a6044c0a3855b107d044e2d685ab076e044c29f40b7885e095c26c84cf010221041c18049005617743bc87e3051e11d407b883f0c9e156c1698147016e14ec32641ff89b2133c040884107060124047802b0a0e019c2ee88e1051e11d407b85fb0eca16bc29d853d13d202cc4eb405789b2133c040884106fa0bdc1c18049011e00ac28380910bc2177c2ee805b00ae24c442987ed01820cec4f689dd063e0c242a889e5010a27a4036853b1661076626c84cf010221041c18049011e00ac28385dd0ba6076407e80571262214c3f681270206041412b81e90a5e02bc33489d705120b520ecc02b099e131c22b81ff03b214ec05b804709b2133c040884106fa02442ee8675089e0c2455541ff808e024426a84c70ab6104c1938389016e100433941d9899e131c22b802b00ce17740ec844f016d076648588b304ae10bc1f340b780ce2f7a040cbf300cf024426c84cf0bd20e841be85f5010202dc03385bd17de07645eb8b83089a04dc36940b7899e131c22d80810fb202442f483a101022ed42f185e109f60d1c578800d0bea0ca427e816905da0b9c05b8461170609145f78bd7174e07fc1798bec848b1f442f085df0bba16f426f840300562b041658fcf0c060c140a083af17d902de04885e90742196c0408bb506d60dbc2fa85e30bc213ec1a384fd09c2177417882ed032a04f40ec8bef0b7a023c01580b7037227d20ecc08117ae0fd40ff8ba68103136426780910bd20e841be85e30bc213ec1a382f105da13f426385e7032a020432d8455109211340dc861e810317d426c84cf012217a41d0837d098e020422d82448103179c2fa84d9099e02442f483a106fa21042e085bf0bc6178427d85df0ba60bc416f844708a6165c5428a890a2a149428989fd14e20764040831f00d2259c53b8127022a108442245e78bea136426780910bd20e841be88410b7a178c2f084fb06520d1c23085e716fe2b7c348860504f9210621580668c3f178c2ef87b713be27cc28289ee8bcf21042f484610bea1364267809107420df417682e706fe09141b685e710922e6c0ff8bb905e7087c107861e848b178c033824505e629ec0d0851513f5210609b80910bd20e842f185e109f60ca41a3844d15d61b1c5d8482184fa112a3dbc1ab0bc6177c7d482448beb17a404883a1176e02442f48beb0bc2178c27d83470bea0ca45798b850d221dae09b827c8beb2fac04885e90742178c2f084fb06520d1c2308bb715e62e5409c86c68be704e41ba43f5827a2f5c22684cf098e115404885e907422ed426c837d0bc613842ef84d517da0fd41f18a7315522a9c1b7836b0cb602dc0dc89e682b705c40ad45e98be602445ea844d17c2133c26384550bbe0b9c16f8b6304f62e9413985e90276296c28286d28be717cc5f585f30be91b4e7d586cf1fa23f9442183608beb21042fa8bd883ff17842ef81fe8beb17d409d8ba88beb02447e88fab1fce3f9436783db07b20fdc193838906c20da41b68311176d17ce2f984cf098e11543698bd70a46023c2f4882104da17d4110851f17451b4e26784c708aa1b4c29181c50bd11b4e36987d1012213642638fd11f563f9c7f286cf07b20fdc193832507120e941b0836907b6136426a8311176a0f8c1ac8bed013211f402f46d3899e131c22a84d9070621343b587b70da61f4609d8ba68da72c5402084d9099e0e0c7dd8fe70da6196a3dbc4d9099e0e0c3db885116251ede26c84cf0706178c2ef87b70cb61b4c7f387d10a0a1f3a318c631064d1ede2f187b714f63eec2918041162d1dae17882ed05ce0b7c5eb876b10a301041b983650f6e3ee2426c4d9099e0e0c2f185df05e20bb417382df089a2f545eb876b06e6019c2cb8a850a462f62424cbd706da2ec2423c36710870e2439083268fd708ac7d047a394b6036c48446e9908e2fca179c5df00ce29fc2cc82f2848b178c2ef82448d034054365465b85e20bb417382df0cb60dcc340836d0cb72ed41b78b148c0704dc29e82470281154e2f085df1512141c4f044e9808e0d9a25ccfb906c1112e0098302888b1a2c7d040a98152017a215c08f0a0a00aa1d7c20507b6156219ac40108950b1e0218ffc85670e4c30181b484270db453142098aba0b1a0cbc09100fb1ba403e8329032e)) (q (ReplayFast.packedGroup 6 0x3a541d4829e80d704dc09d806b1d0e34a409083e7048204ec09b83ae848309043c543e7826e04ec69483c1820637d21dac18b02c50ebe1cc8e8e85e30f047474161863a1aec29a82f080d704ec09b8d2902c201aa19dc2910179058609d813702c204dc09d8df507ee00143398e88822310cc0884293872e0d9a0b0c3971d1d01ae09d81371a5205842608327095201aa03ec23b01fd01ae09b813b1d1e0c9c1c48325077e0ca4746806b0382206c1498e8b0a4601f43e587d70afa15742b88e92852704ec09b832707120c9419483470dc631241498e8483071f3c3eb859d0f6101ae09d81371d1a3a3c09c8e75064e0e2419283bf065204840b1825b030631241498e850dc63a2c265819f0a4607e43c687a100d61dda149c69106da079e35786cf0369060e09d81371d1a04e473a818b03060d0c745834b1d0a0df4291836d0f71058619385370649048609081e705260ed2090c1e705820a4c09083af02c21ebc1f3813b026e12b419d43e783ce0a4c1da8293075e079c16087c3094204821e0c5bd1d290ed616084ab02410ebe09b813b05260e8674783971a510dfe09d81370272059c73a433b8f92167474a41e7826e04ec09c8e750526079c0b381d102410bd639382f1884e3a520b0c2bb052605840f38120853f16f43e441e7826e04ec1498e8f1a5212ac25384ad072e1f243e087ab0ac615ec7494161826e04ec09c8e7505263a3c694810116f22dd4002829f038205840d08819091212ac25384a1064e3a1c1cb80790f221e5c3e187c10b96185430c86bb0d9a1c9c18c81b50e7a147420f83b508ca188c0f3429f84da04dc09d8e8f0202069419d4293827604dc09c8e7503fe001400181d305ea3a3c14981a9035607cc1aa8e8d1d2a0b0412d80ff053e0a740dd8ccf06e60dfc745818b18920bc402985d10c1a1c6436586f30a220d942cd879c86ff001427085230a521ec43ea850f0b3620cc38c4293826e04ec09c8e7505ea074c149836b84b6059a149c2bb04da04dc09d81ff027239d417a8e8f03a60404149833b9d1a3a546fa800508a603b42db85fd0da21d5c27483650b42168c28585190f250a4e0f9829301fd0bd609d8137027239d4179c1d302c50bc6045813b026e04e473a808d1a52074c04382951d1e04ec09b8e8d095604e473a81d305e60bd40d48e95067606140fd8e8b0a460bc219dc005071204ec09b8e8d06e60d8c368862504da1c3417885151bea114c2d142f5827604dc7468389009200140d581f3037e0b5c14b829f1d2a105c1b983630d964054288850f0b4e145474887bf0aae0ef41c083ef07050bce09d8137027239d40e980490f06012c3c981f3037e0b5c14f82930f4a1e7474a84170b321e9a178c78500961e62173c1ff052a0b9c0e581d105d9097612e816485cf0b7c0ff82e705db086c80b80fe843706dc10d42e785be04ec2e28d4d02ce0b0c11e8d551a9e14a46ab8d510a4616f43eb42df82f6058a169c13502660bb20ffc1ff026a04cc09d813905a62e3459a8b5305ce2c9416f8ae105db05fc01942e7826a04bc14a42df826a04bc081808d0ee50b4e09a81310276407458442d184a20c1a158c049037d0a560e9808284a33fc41eb424587fe3fe20ffc13b026e2dda0f8c3c103e20d2a0ecc6070d8107162298366837b04e41158502832f10d424b4177896612ec25e8599055220320bac2690b9104ae128853d028d049e14f83a682471df43bd82f90efd04760c4823b02c900ae01587f0822700ac3624111805605da087c02b09b903fe01582f481ef183c34b40c18f4625d205bc0dd11e902ae01e90028123182c100408189de1fe4287406782d20542015c06700562d2202bc49b056a06f2015c05706d200ac04080670bc2177c26784c716e6116c5ef844f023901f629184eb122214d4388405780ae00ac04080670bc6178426c84cf01560df45df8a830f76154c03e832903722c74008829480fb019c04885e30bc213ec532807d17d102ae033809107422fa401580810bc6178426c84cf016e0e0c0558a82816f024403383a117d2065c02b802b0102178c2f085ff02d22fec02d85230fa5015e06084d9099e0df404883a100ce03dc0b480b70686015c2d940f781220e840338be9032e00ac04085e30bc20bc41768bfb0a4627340918a68818300ac04080670122178c2f085df15062a242838b8b018213f427d83a102d20ca41688bbe8183019c040802b0bc6178454180ab17d102de5f48af902e62e2a047c76b060d016e80585930e0900ae015808f00b6019c5ef806716e6011c22780b70e42195205bc09106fe020403386e10dba1b3c7e7836506d21ba40ba80650f6e0e8457c81b917d21a0c5c5402b85da0b7c12184c709aa104c02d86ad0056019c1bf8bdf180210042af88e7127a28cc06e8b72811f016c26c84cf07061ab403382b106fe2dcc0e2884b00f723f44b280db148501b645d892f01c624aa02dc067099e131c1738b7301fe116c036805b08fa02c45ef8bfd0622113c3748bbf07c629ca036c4cf098e116c0338b7300da019c2ef80af08fa2f7c0a98bad17fa113c5c5820f142901b603684cf098e116c0338b730102141c23e80b117be2ff4227853b13cd01b626784c708b6019c5b980670bc6177c036884b157501b603385e3015e11f45ef8bfd089e14f4508402b898e) (ReplayFast.packedGroup 6 0x69c0d981b7004207fc11b80ff02fa058a11bc13b009e069c79c8021103a31ac79a81b919d60b440d98529058208f41618f37051616f411b83c3014d08de010813b0ef2023414a8d4e834f06a40d2c021009e06940a7817b009e069401081a705ea08dc14881ff01fe0adc0b342f5834a054c02742f183a203fa168c04f004206040a7804f0042068c2e2429d86560c0a14cc7b10fae16643ea429787c60b42145c28b052e1e8428c87c4852f1454289879e85171f243eb85170f4d048e21f843b061d044624e81108043008409d8139024633641b98ec6804300841fb81390276001470486431d85008609c813b00423b241c886791d81048e0108389027604e402781b9024606a47648397072234e47608089064e129c15d811e8247013c09d813903ce00840ff81231d920e5c69c81d503c7078c07f4123804204ec09c81cd1d920e5c69c4021827604e4761813b027200840028ecf01431134385406b906216ba030c44d07ad00861ed828b00c204e409d8ebf19b20dbc14b800506c61b2c2c290151f66183436685930652013c76380790f6a0084760832b0e5e3b140c9814f0356143c29084fe804304ec09c8ec7065233641ed804f014207dc010813b0272013c763814f02a6063438682050f2a04ec09c87b900d613ec283857d0a9615147654021827604e462a8329000a000c0d580530a1e008400f85210f1e048c27d82690483110c25740a187b6013c050900f043a06ac28885a50aad0286027813902763b1476580a104821ff428740a18a76138c286406187b60a2c09d8139009e17fc0dc81531d7e0a740308ec7014240740fc813b0272013c2ff81b902a63afc14e80611d8e028414c901c814312141be81b1077a0f1c0504299827204ec763804f0bfe06e40a98ebf053a0184002829706520f241be852b0982120c050839f064a0fdc70486731d850186027813b027206e43da806100ca07e414c8ec70e1a01ac24383a6853b04ec09c836d1d8d0a5e00280030df90a2e09d8139000a0c3c188832906d20d8c36686cb1f5e164c80a83191d8204e409d83411d8a0ca40278ec7010209062918ec8846f054c130814e831f063c0a741e7837217fc130815283c7086c02741dd82fe061e0a7829702a102863cb87c50a0e1f1a03cc385099a0e02035c06b0f721e5428387bc80d701ac28485050f3501ae3cc850b0fa9013e09b8005027604e473a806b02ce05940e083a11d1e01e4624818b1d16013c050813b026e3a32090c4a9082d013e09b813b0242333c09c8e7500d6059403c8c4903163a2c0b381cb03fe07440c380ff1d1e0e840e083551a523a3400289110a4614a4393861900ee013c0268799053a1e12090c137027604e473a806b02ca01e4624818b1d16059c0e581ff03a2061c07f8e8f074207041aa8d29000a06ec090836900c2022c03b86191d1a1c9c4884121827604dc746813b026e04e473a806b02ce059403c8c4903163a2c74783a103820014050c52303b901e609b813b027239d4035816707420d54694800300f204841b480a11d0a079c18140a182420da409b813b027239d403583551a52059c0e083a102ca05a403c80a1011a333c74781ff000a0de474681dd0566148c7438e8b06821b8c37b81618946044a090c137027604e473a806b06aa34a40b381c1074205940b4807901420234667808b02c21c74090806082c304dc09d81391cea01ac0b083551a52059c0e083a102ca05a403c80a1011a333c0458e8f03a2072c0ff857900c206ec07f8e8d023a1c147454121826e04ec09c8e7500d605840b38e8f074207440e581c103fe06ec07f8e8d023a244474540a1800a000c03b802701d2184a03cc13b026e0ca403c8e85061a04dc09d80791d0a0ca409c8e7500d605840b38e8f074207041aa8d29000a0da405083791d1a206c0da81dd0d96148c2c28e8b061e0f6c27d8e950afa16343168e908143005409b813b027239d4035816102ce3a3c0b281690742072c0e083551a52156c0908b7916ea00140018ccf014202343b9877500ee0ab4309861901d21834393802500a6014428e80bf0496078c14582370b9a1a8a03cc329027604dc09c8e7500d60d541968e8706460c942518079077a0e9203cc13b026e05841968e87065204e473a83251b320ccc745811d002a102c2578e8900d6059c1fb83a103820d546948121000a090417c83d50dbe18541e0807884831e243d480bf0ef907c6196830282c30dfc09d8137027239d40e8824102c212a4207416182c204ec09b82f11d2505860b0837f07420bd409b813b00d61eb43e680c51b31058609b813b1d2a04ec09b81391cea01ac120816102ca0c7c1bf81d10946103c1fb83a103a634a474781c11d2600142de84270f661c9c39186190c4e01dc2b281f103160624624801f0f0210dc25741f1826e04ec74581f109c61f5a0b0c3f706fe0e8409b813b1d1e070474981611d0d09061bf83a1026e04ec09c8e7503a209021d0c13b026e04e473a81d307410bd609d8137027239d41bf81d31a523a3c0e08e93000a01e430c82f486ff0dfc035c13b026e3a2403581391cea048414a808b03a602241c480050006058c0b48e95089a0d9c36686d10b223f941ec83f71b320ffc7438325065200bc0138c48853f096c0b1406b826e04ec0358d98848304dc09d8e8f1d26))))) (q (q (q (ReplayFast.packedGroup 6 0x3c60608253026a04bc06d87e7050204942ea82a9025501ee09780bf01b604d43f380c1012a049409882e509a2089403d82cf0496095c127893f12e624e406889710776106407a80f10ab615bc4b784930b8e1dbc37d82090217152c1d140f1825e04c406d841901ea04d43f383bb0502135c175812501e2125c12f820912ea138429c8bff0b5e1d8c3b2810b0df6170c0d2441989920b742b6840e80f704bc098807b05520fa607a81e189920b7420b40df85ca13441d3407b817e036c09a812f0fce136c177807b03d2078203dc0bf01b6089409a812f0fce0a04060809509ae049419c86a30ece1b5c11b895d00f624e406f897302ea14e42a58209060316bc4ba40df817e036c097807b1272030409a87e7024a089414086a30dae0b5411b895d054e25c42fd83390dda1d9c06f81ff05ca134418083a30a72153c4b5846f00dd01ee09280bf01b6089414086a30dae030403d80d680df035c03783e9002e1c7a180c0bf0502036c04a812f026208244ba80e70b5e14f42838539127214b403642a789b60bbc27b834a846f007c06b4225825e176c2ec897101a225ca03dc12f017e036c26d82ef00f6176c0f0c52b12e101ee05f812f01b607fc06081350fce037c00b80070d6a007c4ae820505020254092813105aa17ec037807b03c225ac1808309177907860988133046d04ae00e81e50c9502fe26882e5026202fc1d38908817f04bc09888cb054e030414180bf120e095c217812a81a7041c069412b8bae04c409a87e1025e232c04a84c9024a136c17782dd17e204ac20780f509360784270834b120a07a4291822483c304bc09888cb0936175c09a87e1024a051c48281e907760ce41a8874d0b56162a0a3c4db05de14aa095c5d7026204d43f0812509b6156c09584e10b121d3419c81e103d2237c3af89048257156c04a8bf10bae04c409a87e1024a136c177834b17ce24140f484e50a0e0ce446e88df0e9a051c09585390a5a238a05fc2830bae04bc09888cb054e04d43f080c1012a135c175812509b60bbc05f80f517e210641a58497096e2f9c482855b0a72148c0f485870eda1dc41f283390b5e093c23688e30a9a240220cc095026204d43f0841515ee007c00e88f909f2237220ac1350266105427c8032882b04d40998034817f132416e840f025e04c446580c1012a15b447480bf168d025626482dd082e02521fac135025e1f940f4894e876304bc098895101ba23ca05bc12f026202da15ec12f026204cc40080dd102d082606d847512e9030609781310266208c06d8808812b134417283a7026a04bc09884db01ea03041fa87f3012a08240f081e9057a1d7c52b4209826223bc26882e5074e296c23a828f025e253424d82b50266224409a87f30baa049426d82ef082a0b5419c87710e9a18bc2ad841914ae0d2c270820914b213cc52083b9085a0d42104c13111de134417283a714b611d4097894d093604cc44881350fe617540ff81250aba10bc52886fb0b160ee41d885a714820824524831f1789106609283390e6604cc44881350fe6135c17583bb034a0d44270842f092e296220ac12f129a126c15a8133112204d43f985d509ae0bac09282530496095c12789b1143a296450580d114ae0eec20a849707ce156c2b78a4f0c5e294420e8658882b138427c80f914821cc421686fa81a3136c17784f50695025626882e5074e04bc09880f501820fd44778a5b08ea0a3c4a6849b056a04cc44881350fe61754264812509b60bbc2958a5703d20eec2898a49073e0e9403484150a7e14c41a886410c7e02540688116882b108c2168a51063e2902060c12f026216742cc80c087eb04bc0988597016f02dc4a9405f826a04c417282ef00be06fa1f7cafb06e62d921abc04704e6114c0e285bd06ad0586191832706520fdc0b0408b870a022a1f5c32b0db50f9e132854d096d07d60fa80a68783010c00343af87d60fbc08743a98272001a1d0c0470ce50e1619283bf064d0e06071820086ff0d0c19241f1801a07c20eac3971f8907360ea81cd01fd0de602383910dea3edc0e242799f5614d44884115854e09e434d811486c709b410043598802125214bc001052d0bd61ff822b09290b9e2d384e685a3034c36b86a28533126c15a811485170a3c2d742598e6a080a11bc3db0179078e130825902c906de22883d8834f0d1c19141a583d20eec07c41a38832130c20a4187887210c41924183898213341d2416187aa3fc4182414d863e058203ec323064e10cc1ac4053843a0542027c3ff07a900860b282bf04b200aa001c0530042000c0e881cb009e07fc0b2818701fe096403e408b86b20c9203ec1a30299014e010800303a2072c02781ff02fa078a002c39707263c7a001c04f034e06cc0db8021103a07fc002813b046e0bd403e8183034a31b479f837300061b2c1b2844d1e51000e1b9813b009e06cc0db81ab004207fc00280030c1a40540298511011602342d38f3b04320a6417341a5834e08dc0ff8021009e06dc0d982f500fa060c168852903562074002813b00060a2c1c481a50a4631a41b983630d961834029808b011a058c173817d05330b0407f41a5800a0dcc1b186810a1d060e168804f036614a40dc81b7034a04ec6768ce919de148c14c818308f60e9a03ec2c300fa0ea217ac167004108de0108167009e) (q (ReplayFast.packedGroup 6 0x1d3c7d0412f831600e2096c04708e504ae1b683608253049c373862a824f011c0034125841e1d8208dc347064904364b080ca8217113c0238fc6820f0d741eb4105841e1faa047c36d011d03e6115882881eb004c09b8fd1059a023c2dc86650a8e142c0a240f387520b32078c44d1fcd03be10185a3044216ec2bd40e784e6114424a40e381e60f5a070c0450c9101fe09d807e81bf04ec08d40dd826e3f2a06bc13b0781023e009808e81a704dc37740d183a2058a060c1cb05bd02fe0cd82e9033102de02381c4812f0afc3084095887e05d203dc483024d01be24381b080db05940b3817d02f60bc2035c32b0895018e22f84c108b9017e202831a80af0e247e0402d8b7a15a200fc193029d007600f8b71003e007401684c905ca134416e83a700be105c02b8a7f0b3a2a3202fc4c905ba291420b805781de165c2cc8a42809b163427d404b840a155a00ec4d109b60df400e8131070604d402e81ab003e40745a581ff05ca0e9c0258247026a04cc096814502d2002c0198ada809708141f98556803b04c426d84d1070604d402e81ab003e2d9480e802d05ca0e8c5b58b710b4e144438d87170cca16e45b58b4b05d604d409882e502662d4c10f820f11ca283443b87ef050210442a38545003a11c2016c13502620da41f78063203a017a00fc04b026200b400f80e5026a04bc07187dd028e23341dd81e90bb604cc3fd809505ca136c268804d07462344233828303c203d41548bf10a0a231402b8429085a231c461830906f9015e097813302621fec26b81250a620d4458c824b04ae171c45f88cf0ab6097a026c04b026200b400f80e5026a04bc07187dd028e23341dd81e90bb604cc3fd8095024a14e406f88d108ce0a0c2d787650df610a4211842f118e2324467854d01e222f407a824f02ed012e0168131025e132416e848f082e03d200fc135025e136c177801f0fca012c1dd852b129d012e01682bd00960ec42178125025e04c400f88c108d202fc0f080f5091e12fc12b80e1026a1f940ff804d002e11ca026c2c901ad012e05f812f003e00b4098806b009a012c245848f129603c407a404d825e007c09888c1005a0af426b82eb0852108c21689491296250c07880f500ae0fd4026806d092e12dc1f3856f0a9224d449d80b70512093c157812880db015c1fa812f129e01ac09a87e50992136c27084f91232007404b86690e6203e42898947063e0e7a026c12f026a1f9409888c109b61344024804d042a251202bc4db05de015a035c12f026a1f9426d82ef07760ee44a7894300af13cc1a5404b805a04bc098801f118211a409a87e5057a049426d82ef0df614cc25f87650cee09d467982c90096253c1a580d109e624644a18253046d012e016812f0262007c46080e108d204d43f282bd012a135c17582e509b6134429081e9009614e41d184b7016e138407385050a0e25140368057129201ac49a824f035e08dc0248215128501ae097813111820a3c035804903bd01ae17284db09a20bbc0df838702920c2427f4057825e04d43f2813111820b9417785410c3a24d402481bf027a052448c801d04a605e2025c12f026a1f9409888c103fe0b94268828b12a60e8c2a4854b129224d41278287046e01ba00fc4d105ca0e9c09a8131005a03743ef814711e20eec0f4812f03c203d42ea804b09220af404a8125016e119c5f88bf90a462f9c00f83b104ae10bc1a886fb0b5a1d2c2c5401f826a04c43ef841515ee007c00e88ed09f2235a025c131025e0ad41f4402d8096136c177802d0a56295a016c1330096224402b8a59017e04c447781350fe604bc4a6812505ca134401683a70f4500b60f4842f04ae0a3c016810d020e0b42016c28f08ea0eec0f4842f04ae0d44082802c80af02fc0258133112204c447781350fe604bc4a6809509ae0bac09282e509a2042c03d82530496093c4d88a1d1416034420c8a5701ea0eec24d806b074611640ba87a30ab6290423a842d00ad01ae0998891026223bc097894d024a14e42a6854b149e1e8c237842900d502fe04a8ad480f7012c095810b00f604cc448813111de04d43f9812f129a025426b82eb024a0b9426882ef05aa083435186690cce03041f283531482034c4d8801d0452293c05f83a3096e1e8c27084f308ea039c0bc8a57027a0eec28380970562276a069c04b0256042c03d81350fe6025406880d30776295a095c12f129a04c415a82ad01ea106450e410b8262012c477812f129a0b942688287051e282c08587a281a704cc448813111de04d43f9812f129a135c09282d5041a199c1f280c1148205d405f8a4f08de10a406983508183199c2168236817f14e42a487a308ea16ba03dc1350fe607940f489b101a2295a025c095026a04bc0928131018202fc06d82810fce012c25884bb096610a4211842d085e25ac4b7895d12e601ec07880f50256069419c81e503d224941538970834b135c0978253049e249449c854d02e904ae26b82eb025e1dc43b385c70ab6116429c8549060103c626482dd0ad6103a03dc12f02620a94154893f083203d2025c12f017e036c09a87e705020304092813100f6249400e81e504a603c407a814712e2176c1dd812b054a24fc20c897309ca10f412981e5003a04bc09882e505de0124025806d01ae06fc31d813d051a0d3a095c2530255) (ReplayFast.packedGroup 6 0x4e400980f5059201c6200822d026e3f6c16684df1fa220a423986070bf21b94313820b0dfe1bac1ec8569092201c42ce811485c320a403f83db03d50b2608380f5045a04e409b836d05c2023c16684df1fa20f442fc82cb0c4e112c2b3832902ba15f40b4816f0a02362a07ac1070ab604e4009813706da0b84183844901ea0b2416684df07a20b2c1778303008a0ca4191832509460e741a78e70873b04dc166860b0c0e08bc3fb8829019a082c08a434f87b639bc0098d8102660a941028d8b0aaa163c2094107820e07fc7398307889a0b82083c30703fe0db4170844d1cde041c6ca430783fe0c1a19cc45104e60ba6021810305d217ba164c139002604dc164430785c2113470d8139011e0b842268e6f02720f8c1838e7105aa3984152c36d002604dc40982cd054a04fc099430786da04e409b832306522082180c20505be39c2170c36d0272004c170838906c21b2c3688fb31fca0c0c3a383d885c30c8c193832907ee1ac422542d58586163418f829f853e15c2161c58d009a14040fd870c854f1004117813b1fa2147c8028fe50dfe03941ec41eb8afa1a3a0b0cfd10c4e00b209cc1eb02720d3c16182a703fe000c0b08b69004105860f1836d02c20f8c735900f0372396c6648c4100820c020b0c36d05c2000418381610d5e0e243678361089a39ba153c2a7034300842e2818109a213240a7845703420072153c1ff00060db419c83e3054e403c0d581b910260b5466242a78006078c6218e29054e397219cc00306710b0e1b6815900060eec70d415980060562153c333054e0b0a0f1c2d303c502062918080869f0e740f58df506da04ec1a743cf889e0baa1e0c27304050e760f581ff800607fa16fc58d0aa904e61ce82df03d60db409c86d3089a36521cec39d03d60b7c1b681391c5a0eee22686d2873b0e8c1ce43b18372403a1cec1eb05be0db409c834f8da61134703427f8b1a15c2083c139045620a426f82cd0a3e09fc2fb85f9055e1b4c2268449022a03341e8810705c10b7e09c81eb03ff0db416f41eb83d60d3c0ff8e4d077637ea0ffc1eb069e0f3c1ce81ff078207dc1d841ff827607fc0108ec2873b3c941ce813b07810f3e0f5834f1d563a2473d813b07820ee462643c1801a06c21dcc3470316058c27f8037079e206a0f5c1eb1bf638841d18d88860b114c1b241eb82720d3c18281eb1bba07dc1b68047100e30aa0f5c3c103ee04e40f5800d07710f0609c83531e490c1609c834f1d5607ac023800d060a3132168c13905a10efe2e5807687772d740108e0e87730d4c63343b195d2008462c439d97a63bb40f18c8483d704e40d841e383ba20740bf883d02ca05440f582bf03c603fa182c305034d00862e2818102a200840a7438783020b0a1aec06702b900ae0f1802a824315dc2b88121064d0d3e1c3839d06ba05fc1a78e210276100c7d9875318750d3e1a783870006011c1b6839d06ba05fc1808c66869f0e1c1ce813b08063ecc1ae817f069e1d4c644434f89be3efc20190150af2148c1a7439d873a36247108e0f074704ec1a9cfe306a50e761ce8f2902760b342fc8ef106a637821cec523073a3b0c09c882708061b3c2da8579069d0e7609d840309be15e480a8fbf069f0db4023834e870f3a246fd813b09be3efc1b6804706ca0e0e229895886fb09cc2f8435d82a2053c0b281630586078c15f835c86bf16943a1435d973e00aa1a9c22b10521d740ae434f8ca60202161c151058605921a5c27310490d166c9822b1c31012e2d2804a86730b8408384de863b08ac34e4309838e244212cc22b04b10c060068300860b0e24364430186661c7a177c36d05dd06c602381b085ff0e741cd810e85e310341ce832685df0b2c7df86530895093e1278202820f000416586e5020e0c1a175c3971f8100d61de803482b3113c0ac40c5818a080a174c5b701d90b8617f83f7064a0c9c19483890c710b7e22786d285ab0104008873685a3011439b42cf8dca1cfa164c4030c9a3ecc41a42c58afe100403f42c38442081441442bd8dce1ad43a483048563100432642af8456057a153c16900b50a961ed8403202a15e47e785230026016c276814105f215f4102850d0b4a156214fc57702430b0c090429d868a0a3e2058324851b011c2278fbc826b011c09a428b87260f14314428987fe11cc26f86bf0dca072c1af83d8850f3f641014281819a0394101427d8daa203a13ac6bf037d0996255811e84bf0f8c0274257807e001a129c13b08a209cc2d8424f81da17f4346424b820a3792123c27d053908de115822982da19740a041e5865a0792112c57d09e108560b78214843f0a7c0b34033813200ca02ec09900b90856115815c841b08ec0b34209845a02d20f4c3ff1fee06fa07ac3e3041e03d20f2c48103e107860b1816704b6067a0efc27318f5027e0ef8182806b027c054809f077e00d20efc60b0eb104a61ff812881c7113c02380e280d70cac240806a83970ffc18e41c5858a047a0dfc3ff063506c61b68736835f017434a8064834b04146b7419b84ca12da0ccc5b90a8d060e2d385a0828b051428885b50cbd05ee7ef83d482f3059c34c816282ef15fc03f4175899a060c03e4147828211143304131841e04c2099c6650c1604ca098c0130e720db435a82e10c1604c209ac44f06c904ce0a0813182d2))) (q (ReplayFast.packedGroup 6 0xff4104412d808604b2170c38107ad0b2616482d3889e114c7a942c99c7a113471842a58706381c2268dfa85330a6477b84531c1d0a66226844f1c350586200816101990a2e6ff85a71c05099670285bd1c01097e0418265010d09467d086891f5e017a106c4770862127408741ff889a167a0eec62b0e5204d20ebc04505d506ce022828a806f026401b413782a604dc0a7413b827611ca0bfc26d035105ee09d833882c3258436f83d8828b182c1e0413382760c72098c19302a1047635e86c10d1602d62fc871280e70ff403940a983ba0b4c0bf883d036604c2038c523023a13aa010cbcd1d4e00847b3406f83fe01bc0388d9480e705141ea86df0dce3e9430581610ec101c60ff806f1c5a05ec1ff806f03fe000c0388e0707d639841d183871c3501c60bd83ff00de07fc001801300e2386c05482cd07d6193473881331cc20f6c1ee820500e60b7c7394073845e0ffc8058473105201fc7d789610c2e081c2c581cb019a15a43a080730c7e0a62038c1ff00de05ec1ff822b016a398400980030c9a01c441483db07c60c0473940b5865605bc05a417b841a01bc0ff8e4a80df07fc001820d00de05ec6c182c91c3d05ee0bd81ff00de08346c38001000636346c783910d9105ee037800d002607fc001820d0592000c6fc8c3903c60d4c7064161840a07f41ae414587fa05ec7e9413f847a075c0b3406f80de07fc001813f1b1a363c226836d072212e209fc003051201ba098c0d101fd02a612f80a90dcd02be28081fb0a5501be10681ff1b0e387c001806f1bf204c4706844d066a39245ad80ae826308340ff8d870746387a037c20d03fe04fc70681ff000608340b0820d03fe390c722844d06da04c4723825107b601bc1528e4080df0b7c16882050536169403783a7028a120c0d581ad00ca3302128c2510e7104c61f1813082c33924117840102c2391209fc20d03fe08ac7218e450006209c80588290d9e16d47d2815d1f4604fc226836d0de20d82164c3ff09be193435f82c884af004412b41ff800607fa168c58d0aa1012e34586250402012c2d042cf845e0d62164c2fb037d0ac61ff840883ff113c0238fe703fe3eea153c39107410a5e1c8825484b3062c179420d802a023c02b8e24830b113c27440a583f2029202bc00300ad037e22786e70daa1d442744015841a023c00a80df030a3e14117851f04e63e1a106c08f01be393a09bc20502d217b206fc20d04b204dc1538259041a037c09b801300e1096614b82c8841709cc10540df81be005404782cf05610836168825904190b4612c808f1b610b3e75c8eb71d760b0e11784010059096609b8259052f04ec02b42598586096400a808f052d0b2600a808f1ccd0b0e06f8015011e0af41618eb9045e100407342c381be023c75d42bd811e37fa158c08f1b41041e117813b020d0a5e09d8e671cca0ac4117840105c1096600983e301520af20afc22d02bd037e06f83a3026d00b6226802d059e0f6206fc13701be083600a808f1c263bfc117840101ce3c0202bc4df0dca015a0ffc2fd08e5037e00a813703c604ec04780df0802137c372862b07b2113473440df811e325c733800d01bd0756372882e836306040a740578c56113c0238056825b040c0764015825a00340098015030a023c7568c8703c60e8c777412d83aa04ec09640af8182086c0d8405d815e01720eac0150137023c7274033889e1c2409a4015802a00cc0068013000206140ea8013000204ec04781ff03c60d4c04d8f0083ab061409d808f189e32541a983cf03a9082e09d8258806700cc00a4029818600a20ffc08f1d76026e26f86e5013507565778c4f18ba308c10d80c1202e07fc1aa4033808e00ca0d8c06d202e07fa06fc44f008e082a019c44f006502a610781328137113402b83d8806704ec00380de802b061400a8013001a023c6ff809b187d005600a8185011e30fc0198e5903ee0d1c0d38dff07720b0c7098e650456213a019c015011e30fc09d8fd108063f942bc8e69089a1b4c7f383d906d20dbc17c83f7198e0c9c14f83890afa3f04278804502d2347401980990151037e06f86d50cf9026e0f181d4802b06c409e8015030a023c734829d1c262d94226820b008201146638d1d03a60d5417982f1041a08f408f80830c6e026c0cf80ff05aa06ec07d8e6500ca0da414b429d827608ac0b68374841704ec06f870f07ee1b3c31841b1811e37fc0c2808f036207561d18e128363023c80b8b65043603040ff806c830b061409bc1370276023c6f58451008e20b402bc3f700ae0c9a0c2c08f1bbd050e1f18fe6827301140ea4137811e363208ec35f0a1904560a181a881eb08bc1a2408f822a023c71083071c59023e08a81b101ea04e472b8e5106da04740478e54823b04dc11784df1fa20b2c313844b0e8e00b2047c0f506da06c409c8013026e0474707822b05a211cc4148d19059a137c0478041040a083c2fc82cb07b608540ae844b1c9a05a40b6832905be30ec01b809919f9047607a8e510272004c09b811d1c9a0b340478133054a083c729411d96ba0db409c8013026e0ee408e829d095e1cdc02280411a32330c0e982f306aa0bc40c2823d0ed2047c07d81bb0c6e01940d482ff08fe0cea0ffc23d01fd06c607a8d89022b04e40098137036103d60ff80f4820f0b8415840f5820e) (q (ReplayFast.packedGroup 6 0x1052128c3bd04a10a1e143815c894b128c087440d8726348a1e8c06f011e005479343a787a2191c02d406188220da41ed83650e52018214dc273040101ee03d83a70536054a17fc2ff0df2043a205c33d061d0b6e206840a83df3e147c585231ef904461888111061d029e1a08498810b021405381ef05b61fd2250cf190b7a3c4a24fc3dd0d66111a24ec0fd02a506ce1ff81b285af004c0068c26857f05c427740d5857e0adc16d82d701a9100e23087470805013e0df86b3009d126e0238045193d125e022835c815701141c980aa84ab0e4c12a40cd87fe0332051c01301e5016602c80a283f30b6c0fc44578646115c1924495872218f2249c32b015509e60b2816702d2070413c41f983f2097a147c33f051d0976133825c8923113c2298f2e891f034c1ba427984f219c402d448b82ce087c0f082db048512261fb837e824f002c093409181be09cc0484487889e075a240c00b185111fe1a38374857702641f182bb010511f609380de847708ec0364475889a11ea07ec0fd017911ce0b8883686070db439c830307b60ca4239445f841e10b2114c00b0451024e3208092885b05cc1e6c00b02810c16023842c81eb03d423a42b5808e117a159c343056509860238304822f0ad408b423384c208ca176c0c105d907362c6855105360b7a057c577094a15ca052c3cd005e0292026c30d039a01342c684c5015d0dae711822b1c210b961b9804105c9067e0cf836b017d11ee21083d888ef0e446b941178936045a205c40b021d10f621e84771dd20ffc77a44778802101476f44759b0208b46c9423383e608ca239c2d10cae0132098c70706e900ee1a6873b0262064c01d43c587220f1437a423d889e04e211dc23d047603fa238c3970e5a0a4a089c113064911be1b983d088d30ca402d445d870e148c8084443865a0e44055443b80de36b21f1c09904bd0dbe020836f05c507160fa831d079a0c3206cc44d01b1021604281c5010d09de2ea8276876731d40378c8484d70ecc235826a83f701041a941958b1a013428081fb0329066e10e900f00a6066c2aa43c78a760e74312859e86730cf408741cd861e01341e381cc86270dd41cc871485ef0c9419c832285670dfc22b832284a311fc087421387c603c20c0c1810026003417b844283930cac21d41b1845e09420c0c00d002211a40c08c09002a301a0c0c46903020acc006801108d203040d88c0d18160cac60782f706260724291852900f2084a159c00d002230340d58c11182a0db41734181801a0044234821d00a6086422e818102d23034605832b08de304c11e83550566300a237cc0d180a017c35b85790e0a303a234c43501820bbc58082ec88cf114c1ac44358182074417644318726011421a831086931afc7df80e0852701141494161845e0582089c4a30225069e08d873b0c02069c218847f09460d2408740ad869a02b439d44658dc61bdc1a084578946115a230c57f103e0d7a22fc45306a5117610d815102a607cc07f40b982a200e405c830e88b708b4395445984ce067222bc30d061e0ef41a243cf86da091a159c36d05650f261c8843a870b0e441e742f99f12083c75740c9864e0e14064426b884a0be415c424184d609020fac3c903e91156226835287af1a2c7f2862504020f5c2a085a08893058c0b28151029e007615f801c888f10643ad43c387860c72222c8390739110e626806f189510fe2068326887b36ac6da83fd1b5910ee20c831888730d7c7d780f306b60c6221ac36905c510ce1938385093e043a1a4c3bd06920c321d7c44d07c900ae1e78eac803b00740154113803a044a1a2c01d0689083600e820c85db007417642ff803a0bfa0e6c01d075d01b600e806c829b00740e64111803a0442097c01d0299032600e80c8821f007408740ff803a03fa056c0ad025d10be35583dc83eb01640fa442d889e0d4a0dac39303690eee20c81ca85d30e4405b41d983b20332172c44d07750b7622982e884f70ffc20a401d89920b9426882dd04f6116c00e43bb87760d92215c665059910a61078146884f3e941af4027804e03a41e04423872e0612210cfe50739107e367838088333ebc1af441588120f62209c6450d1110461a0830e881f00241ae4409800e1b9a1b3c36707771b3c1dd44038c6a0fd6313839c81570c6400386c08007000c055414b8006052a1f7c0030d8d0846001821084af000c12b40f3800603ca078c00301e1050e0018142866b000c19a41d78006075a144c0030511091e00182468217000c08540e38006038a093c003024d04a6001812887d7000c1f542e780060b9a1f6c00309cd0fa600184728273000c09c43e780063f9a13cc00304f10f960018fc080b7000c02d43dd800619321e8c003102508fe001823e85c7000c17143cf80061b221e0c0030bc90eee00185ea859b000c166439d80063f421c3c00308050e060018faa86eb000c26f435f8006402a1aec0032005001e001800686b3000c2d840d9800603621a9c0031f750ba600182e8869f000c2ca43478dca3efc423434587da0fc40874269800612e20cdc269024707cc0ce4095824602541a0819b02a10cee2de851a8673128c20941818302054218ec1f9014d0c1e0a4855686030bec7b284531c7d0bee227844d1c950bbe0dc81a885d7185c7d28faf07fa08b4353875a8413) (ReplayFast.packedGroup 6 0x38f40f88001008a096468a4271808a09be20a836684b3074c1798e3702d2045211fc06f011d089622681d683e30ebc1ba83890dca07c41934223872e0eba08ac23f070e09b47e78114832b113419a411b875e02fe33d882e8157113409c409b9bee0af46fc408f806e38c46fd8013011e393404d8e3f065602ac68c82f31ca205a402d8e4e8137026c718408f813638fc7278e5106da0e441c281e5008a30ec12c8d1880d70e44035404d86da074c73683b5072207946224037806e01346f98e1b017e023c0ca82231c2e0894000811b1c1a0a246c0411b9c220acc1668c330cca046a112ce171c22386c2268b510ab6384c2d382251c1a029c1ce835908aa0ebc2dc862507560dc41c781ff055209dc2c083df0a85089670d83750dca0fb40698c32844738442268e131c2a0e1c1f38579202a0f6c187831106520da403841959c3611947068d81056238520b5c6d907cd02fe026808f00de382a053c391075d023e0268e0e80c70884414404d814e0134047803700c602fc0ca816f02d503d6226805b0d660f9a05fce411cc2396c226839107ce0ebc13483db00020da418583290871018e04780a7009a0acc05f8063044608940b7835f1f4a03d4078844d07b6102c26589cb045208546c785231b1908a671285231c4d08966fa8c3102e217cc1158d7e844737f461e816d0be60dac6c542098b260d7a0d3c44d036506562548df882d70d7c1ce85f30b263f94110811d01e220bc1ed83f7061e06542bb411d9c9636540578e6e814f01346fd8e4d1c4205bc05385f2818f10ac22f40a784563622026c04d011e00dc10481cd014e04740d38387062a03c41ce858507b61a2c7f2882f083a089410780dd07c21ae413782710446031c1fd8745070e3f3c226845504d200041c5814102da05ac56e8ad906a1031e1ce868b0d72083c2708b591872390c06386a8844b391c1ff8d90834f029c08e8e71041e20a41158d94823b38b470f8315186a002c1448d82814f069c08e82250456029c7388229188d08960538e2c841301340478e07014e06d66fc83750dca129c417411d814e3652057c3910775013604780371bf6388408e804d1c7e069c1a080ae809b0d7c7d78e5107220c64194804c811f023c0da8df71c6638741af8fa5042a36120cac3290449023e0478037036a37dc70e81951c72083c414822b1b0907a60b683cc832b065471e41b580de023a0cac37507021b9481080f1105e0f6c1fb82d104fe16942dd81fe81eb38b4623829d1b29023e71880f51bf639347278013079e023c71f40f5806e37ec7278e21002603d408ec11d1ca503d641380f506e904961d4827c823b0e7434581051b1103d62da82cb060500de01b8e0f01ea386a08dc45f1c1103d670c839d1fca20bc2008d80814f0d041ce8fe5046900de01b80a71c0a38ac07a8e5f06be3e9410a8d9281eb39cc72a844d01ea311439d83db07cd03d671580f50955029e01b811b023a029c10482cd0c1607a40ca835f1f4a0b3430584b102de200c1ce8fe505d6360c09281b51c8d0bae6c18125105e1224621428b865208d2104c2cd0c1607a418a81951886049461a41e99c5a049473840a7814e0824145844d09320ca40f4816f059a0e1c1ce85f90af23f940ae84f10ac220ba0f4c499065239040f48d8a851738b47258e6105d60d7a104c2b3032a30f41458c34832b12dc25540a7814e065423a83fd04120c5461c420989320ca42558447045a387a0cace4b0412065462342099c5a05b410483ef865212621f6c34304690f4e22a86d901e10c561f7873a83470ff409886b307a5047601b811b023a068a145c16f093d047608e8e530966388208ece21095a065461d411b806e381c6fd811b1bfa37d408e8c31036a0acc6fc41b587fa0bac36f882e823b08b408e411b9c0e046c05381b484cb0a5c700411b9c0e0a2c1ce862504ca07fa01bc0371c7637dc7058315023638cc16685f902de112a08dce3d1c760b341ce85f91fca12e461b811b07da38ba25cc16d0897201470e4315806e38c2095c3751f7e0e747f283871f6611341b6812b08960c54417440987ee102441743ef87b603c21f6c3fd105d0dbe1af8faf0dea39ba01bc06f006d08d60f883248237046c0f8c3f7105d06d66fc807987fa11d201bce551c1e01e41108dfb1cae12ac61d83751f7e0e1c7d9835f0c2e0b342fc809b1c7e05740b48e4f06da06d42258d19065200dc661836f03f606b418a83ed0b2e15a20d1ce4d02de0b342fc88031b1101e6166835f070e0dd42fc8faf1f663efc04d8e3f1c9e0db40f881b51876346471f8d890346101411a863d0dd628941c481c11f8601e2196c32d07dd12de11682351b0511e623c866a8967083c11688288963388c0928e5c895b05b424fc22d0be50c1e1ed830681fb03f40a94417843a403c24c866d01f909d61fe849e83b709d41ba4031843a403c24c803101f9031e2d3820105be151413781db018d0b7e17385a706d21ffa0cdc21d07e60b7c0cd4195869a1262057c58d032a140416c825b015e105c2b941cd87e60c4416881cd206104760b885f280e7047403940fd87e603f4188407380e61acc3ad44ab82da17ca0d8cfd90e550436005820f045e101438181b1028e1a24011810c8453083c1144237801608da254c39d1fca129c4178e06894f0ffc6bf44158cf6)))) (q (q (ReplayFast.packedGroup 6 0xc82165c74506c90aa61fb8389064108562268270833f11340fd40118082004206ac04d00ae00da026c21508ca02dc0268c4d01aa3aac0b885f30456367a0bfc041081d035610a8465016e39ec05b80d5042a0aa40268375059a182c24b8d2f05e6074c1aa819f044207cc0bf8202855302dc01b802f1b3e3abc1c18d2f02063acc1cb837c81ab02dc06a803706923aba10ac0b7002a3a6205bc0b708ca0aa41b740b7816e0854154c00b028d08560268c85059a17e410a8c2a816f02dc7768ef1009a31640b98375018e0b2c7798eef0ea611a424c8ed2816f0e6c247804d19120134154836f06ea3efc0178c21072e013401b80b7191d0aa6154839b808e00da154c48f009a31640268c8d006e30ac64480d509160b341ba82751842070430d8fbf05510dbe026801518e50a2e11084b482970acc026814b07a238720fbc2b3009a0a2c0fb806f06dd0a2e02683d11e1907de0a58036809b0acc00a814b03ee00dc718828b197e013471e8e3506e61152145ce331c6206e471e8e35029e0e740b48e371fca0a2c02d41f783ee00da1c7c39701410e2e226826e86e301140208ca482970acc0a543499a5e3acc1a48eb082970e2c03783710716011c248814b1e4d0e2e1b880571e190dc602b837086ff0e8c6e2437186e200547698f5304e620946e24371802a0ee47a48f4b1e9a09e4110835686df078c75f40b58c1602d21a1c34301dd0dae1d18d0c86af12d47a94349872e0d5a1a1c3f7074106f602381bc83f70dcc0fd404d808e01320e7c1cf03da058a121c1710541035606a81d305e60d540f1821f04862c0416082ef01120f0c041433b808e0d72199c36d04c10cae0b4846884bb09742574323801204ca18ac1b90d490c4e2408684845b08b4185c5f306071d7441442fb85f6004c0068c4885f73a140058c6485d70bac005800f18050bae60c800919410abe21d8da8849f109c15741bd84e6114c1274137837204da099c1bd0eba04ca091c1510246054a10bc21702a10b560208ca083f30e5c0e3847902bd07ae0b38163044205a420140ef88a602dc13986d10d161894077407f845e01fc0f5882883db07b40fc40e181c237ea0cdc031033501ee241807a806300c402942bd8082126a154c04508e10a8e0068442852709cc31980b6828f051c01b427f845e12d212ac25506e909ee1cd86f884ef002c071426b889e076e1f386d906a5042e1ff81db0d660f72071c10b0db2038a132c3690609095635f8fbf04a9095e22781b484ab0e444078647063108fe12b82cc83eb070415041e1808e06d61c883e4830b0e440c241a786a60f941af83e707560e3c7d7846b04d60c6c1fc82b883130da43804147808e0fa208ec1c70d51004600883e8821b15f42ba40e180de366a038c32900e1034e199805a813b004c786408f86620f22026c041197d00de01b804d011e027401780d306ea3efc35f811d021a038418082931c89043668b8d1f1a320ac4684402f827e0bcc0e9802e81a700dc026809d05a2043415981f501a6349468f8d19182e34741ba838702e61b942bc828b0e09043601b804d013a0b440c4409d813a00dc026808f08ca02b40a381a7021a04740f080450579051e05682f306aa05a411081a7039a06d408e81e10002051c1078d911ca60ac473541e183c211340538c411b1e002c13d41e1891e30ea08ec11d1cad06d661c8e47001610a20d3ce07036a37ea04ec04d08ca38b46c18e211c3e0ac4713408f806e023c0f080d5034e027406ac2f306aa074c12d80d483c30784047804d006e0b4411f826504aa034c691426586860dfc19182f70946134c1d2425581a60b5211fce071c0a37ec6bf82c31c01034e1ba804501a6311c61d8225188107d67308c3d1a36396c726800b015506261528d0f03ae380209cc34906e90356245824305820a8c06a408f809a00dc056823f011e095404e8e491ce63954622844d001609da086cc391c8a0c0468b800b0271026e022848e811f08fc026803703c20bcc1aa8189011e39247398e551cda0ac46c9408f8442074c056826504860adc16081a9010606ac0fa841b021a023c04d8662821b0434729423f88ca01320f0c27f05d638b47158e1f1c460d7c2038e2704520e4419d41a78552392204ec1a71b0e08fc71f402f83f2097c0f0802f013202741868755061d09967038df904ca37ea175c27f009a00dc1688df506ea344c159804501a630d216acd251a12065468c42d185e6074c15981f903c10af660b8d091a32002c14442a99a4639b46c98e5507fe0c4a0d3c35f1f5e0aa47378e511b1e069c68f42a987221bd431e83fd1b1109567038e051bf2343c12a8dfa84ff01342328e2d1c56387c71382971c41043671f8d89021a30ea031c06304f109f61ff847484eb08bc28f423f85f60cd20f8c401105d026e00582751871023e13a8e46809b00dc047804d047e0b2471e809b1c5e36141588e368137026c000847e813737dc70e826f008a010468a8cbf027e0bc4179835503a6047c0b481f9044202241f18147033e083c16a8e3880f311341b3404d811e026c0f8804d1c760ff4164847a809b00dc03c8e73089a004c13b8e67079e013472f42779a461034022836680f30ff403c836e84b30ff410841f18136023c70280791c0d026e047809b03e201bc71741f1811e00dc11f8e3b0592) (q (ReplayFast.packedGroup 6 0xe8c6ed410382723c8a07ec72506d203f4392836908220f6c1ce83a305c63f946f2838906420f5207ec3411e5e10bc15482e280f70fcc24c80530836087427c807b0ab1009e004802681f70b5c18940d5827a035205bc13d016d03de10e80fc81af000473d400f8322085a000c00f0001006e00d8d2f01ae006c19c40d781ae006c69b801b08360da415a8d0e81af006c69b844d01ee006c06b801b1a6e34cc07d80471a1d03ee00d8d35089a000400d8d2716462c844138387059a0f9422a90210af217e41ca838d06d218043928c191a62056c39581710386145c1558519057e13b422281ff066e093414185a906a103de00d8d2b028634d200dc01b01db00ac1da8e9e8037000400d8e83044a39fa00dc01b01da011422a83af072e03c41f482fd1d3503b60378e9c803703b402280f51d7a071c1cb814b18a6369441383e900360efa030c44d00c21c9207ac44d008a076a076c02b1d5201141118ea28093011402440eb86d2143206bc02b1a5903163438c84808737941748de08003010c000802a8143101420987f680930e4c1e240018092051c02180010026356c6b081e11ab9000602481470086000405082551ad9028613580368093051c0218049002602840008f4d059206d2050c39300020ebc0098f59015e374204dc3ff036d012609c80438086026c74f804301363aa46fc84531d0e09cc696804901da0e5c2f881031b3901260bd8d9c8087026c0218e891d2a11346948045029609c40ed82fa8087026c1528037076a010c02381db0671010e04d80c5054a00dc1da80d70092010c6d180df0c120e6a021c04304e6046c04880df08460e5c3ab86090da2028414985a101d60f5c124846d0211035e04d8eb31a6e00547038e9d00860a940ed40c5829603d404d804d018a046c346803704e6037c101822102ce070407b80d705d60e2a06bc609006e09cc026844d01ae04b40048ca881ef30646288397189a3064618845104e60b1c61340f5813634dc66b8c531d7a002407a8eb28137026c07b8f1b1a923c8c0228005800a0eba07bc09b01f635a46b1844d006e011c0ed80f681f703ec04d8119008a113408b8013044a076c7a14117808a088c08b41199ebe0c040eb4117806e09cc16e8dd681f7026c7b280fb1ee50456215842c81eb08f401b409b81aa026c08a8465013603540a58c1d1aae352c6a681731a9e03d46a8409b81aa052c08b809b18cd045e08b814b01aa0894636800b0429045e06a814b013631c2013c03d011a009a08acd4b00de351a07fcc6700de319207dc487006d03de6b1806f1ab103be6c380651ba503b60158ea2813f3d442018f4881330fd42b44065826a113c0c4400f801e01941e8809900d701347864065801e0e64032809f1e363c34794839105e63c9c1b681e500d60de4633409f801e0e6403280370516027a056cf4d06663e0204fcf651ea63e341c8804700260a8c1798c8f0926062c7bf4065801e019401b809f1e36107c1e1409f806e0a2c032c00f1eca3e34032804704a9019672b800f801e0d5411081d3043e0bcc04f806f029600dc16480ed015a03bc178813f0706073c08f836701fe18dc0dd80fb035201941488251017903be0a582f302d2074c03780d51e260bec08a8f1681db3a1474e814501bd03862508f16815b035478c409f801e026623282d0805f011c135400f80de003c01780359e160df4789402f801e01bc0178035089a00dc6e183351e8a0d5411080e7037a0fdc080818501dd00d6037803504fa372a01ac02b00d20554158803705d200d43688207069100be007806f1eb23d1c1c8803705a609146e8400f801e00bc791844d00970f3c70f402f813e003c04c844d006e011c13982cb041e012c13b82cf01c200bc05681cd190103867ba83f304ca0c42025c2731bb20fcc188836904c2012c3684099860200dc6ed833504ee3de40708c82801f00dc0078451079d00d6023827308a20a5c17486d10b6e1a2c31280ed0406168c156811701ee08e2007c037013e074c02383df07fe04a41d4800f0016341c64d80991f860f8c14a803502320e7a1efc44f008e06d46f7409f80563a1c75480371b3a0c0413982cf1d4e00bc1aa81cd1d420884752809f04050b2e100883b0d1a0f6c7df82ca879b013479743c385d23ca2145c28b06a90d9e0e9825f07860c741b38636876b0134744439980563a7a1c1c4af048210dc090437d9e320ac46dc437983163c92098c33102610d9e262811e84a3061c128433980de34aa16ac30f102a1a4c178833884d310243714185871218da070c0ad005d031602282d480570384062806f07223a24759802b1a5e367c0e48eab030a39ec1158268830b074c1da818480570e64022802a83c3000405341859d5a31341b681e4818b0314070ceaf1b460ffc23a8ebc818b031474483911b32072c35d86cf030a37d2062c0c51d320e4407083ff074237da070c3911d320df407040c583c20e0c7598391006e0a942748273008e0de41b386d10be21a2c0624383821607861e68dfb070607821e7c04703b50d0e1c88342879b36941c8816a84d300dc139863305d105ae226816b04d10f1605083db08610ee6226804100120d9a1d5c25b0ae9043608685448753113c1e2439b84e604b21bec047089e0f921b7c3d70da10d26345829a82371b9408d432187ee) (ReplayFast.packedGroup 6 0x48c0b481c505b207d412f4005803204f4002801f000e013c226804300760814059831106d2009411583051b19009609b8fa100d205fc346401f803204f400282b3009e001c226801f079e390a00fc44d004d003e00c8003043604f4002800f0172007c6ef8f27190e08ac09b810919f5007e05c8465003e31fc78e8dd5045604dc0848cf4803f007c7cc80af1bd5007e0a680b9004a007c177826d007a36f46f38d8d00e60d0c6f4403d889a0ac417a8f34804f042c1e78d8c804b010413e8c2d1bce00241c88078803f32cc1588d008007006409e80050006001e79383a31bbd000e00c813d000a000c003801f1aea35dc6b98c231ae205ac226817104860d7c1f385170a32164c1e384ec803f001c00c813d000a000c07a8f95193201dc7cc4007803204f4002814b000e35946bb847702d5001e0a58019027a001409c8f6b044a3dba001c0030032007c09e80051ad63c9c00380bb082210c47ae4007808a321c67d80090266377a001c019003e04f400280030bfe02ec0b4831108220c3c1b48329000e35941bb8f6a800f001c2188d76800f01246b9844d0049000e00c801f027a0014001836906221c941ed80071ede35947b582bd071d001e003807b19323ce408d8d76800f329c0248d048007006400f813d000a01a40498003193235dc7cc8e69001208f2001c01f000606ac003834f0185001e6b282bd00c1000e00f8153040a053c0b480c30012000c0718d1c8007002401e8027011a000c1e08007065219bc346860d0dce0c3c41b805107b63cd41708e628187308c63f803d00c1024e034807b19323e6415e8009024901ee02484770772308a034cd0319d634146638135089a09cc1b7403b985a0e8c6354019803201a420d836909320ca401d812c80d3106c1b48305006d00961c883191f6e0d8200cc019023200940a58069104e0e74367868b1fca00dc03d82e91ec23c6c08280ee80f73e441258f2e80d33ca46f082f901f1009608f8387073a0b347e7868b023a01a4093807b004a3cac14e8c8a804b0d7c7d7839d0d160e1c7e780e906ea04145d08b9d18ce3c6c0b6800b09561aa433f839104220c640a08231044e030c0e18285065e05fc0128093076d01ee6f18c2b00f636ea093c0b71c42049c633411d827e047412781a4823b352c08e8c66823f047c794413f98560474686413b9ebe0ddc6b1410d821a1ae2096c3cd1f1a0f247b2411f99120be411b8de0823300bc01b4117841213ba07ec2f1051e0bfa075c369083501ee10781e8809f37ac1d18f3880870f3c7124019803200140158ea0803300640028465006e052c75a8e8d1b42313c139822b0362080a00ccebb000b055400280190086012e018807b0251010e025804f020603ac08b83810d9e03f41d180431b1103ae0a580eb0746378c6c4827308cd03ae1af85931e4a3cac6338f290b4e05c422e869f074d013e02580eb0206003c05c821b029a119408b80fd009e378c645822b026e33f4084c0410645013e1ba839d07460c2c34585b91856013c0bf8201062a32c207ec3751f7e3ca41748e2081d7012c1b58d4a8097012c07e844d01d604241d183cf1b2104262d383a304a60f4c0b58d8b1b1e0d6c22e40eb889a0e0407883cf0b6a0f6c7118e2904520c442d380ea81fb0e041ce86cf1fca03f41d1811881fb0194716404b8212119408f804b0173064c1a680b8809f09b40fe80fd0351012e10d800f029a012c0278073027604fc09b822b1bda37c41a18d9080971134096804a827f09f465b8059185d04ee22681fb06b20e8c0b5826d07220bbc65a404f809e37041588f3a809f11341ba81fb06b21afc372826d009e0bbc655412d825a3764640822b00b204dc67b412d83f60d641d1826d05de32ba08fc10908ca047c0968d211aa601cc6bd83431af104b62268375073a0f3c37285b90c4a344c0d1830b021a348a08fcd671a92094c68b410d84420dd437285a706b20f642cf81fd07ee16ec086410988ca042408c83a3015e3cfa08cc02f1b29045e08b8f1a82073cbc1d18de4816b0dcc15a403b856a00da00cc0190732006401d844d079e00da01dcea90216369200cc037005e0ed2002c0690036006401d8103000a011409c83d3045a3d8a002c139000900ee00c803b00d2006c0a58155025202d408f804506be0f4c7d2812d0232116c0fc8c8882333e3c08c8f8a825b3dec0fc8f7c823f0554094811f073a04647f28f3d1e5207c46df40b586be0b347d28407025a02d409d845b02be326a09dcc9d08e63e6a05ac0b51f2d04b679f8f33072e0c22094d00f00a603dc0f98458803301a400d8019020605540cd8129008a04e41e98f608253011408c813907a63d7a084c1091e45047e6378f311e7601de0e38242803301a400d8155033600ec00c80f500ee3cac1d18de280ef046479483a31bc10066159811f008a0d7c1d183e90c2a101c6f78397038e24441bb80770032324a08fcf3318e2090c0e38f3e807701a401d801a823700f4004813a82330e741bb85b902d205440a7820501fb06ac16f40bb8bfe3fcc0dc818d017606ba01dc0fd007604e400280f5022f0e8c6e9405980120b92002c045000a3c6a01dc045007601841d1872506d2011417183971bc100ee3928369008a018417183971e51007e18b801f00b200ea07ec04501fa040e08181390213))) (q (q (ReplayFast.packedGroup 6 0x96c0f5820500e215546e6406b8026019610d80c10475004e009801100fa011c0328dc300d6052c22780fb04dd0196009807700de019203ec01300ee01f400a8d8680fb00446c240138022004c03e80471b0901f600980470009004e03e808500de004c6cf4085802201dc59d8b391b3637146c2844f1ba209cc06e81a680fb0004008807d01e636a203ec06f000203cc6d64077802236e40378dba8057078c07b849908820972008c0770056000480b80a9034200440178d8b1b1e023c61240778056000c0178d808057000c008800b005601dc6d68de11bba405c04780a9185501de008800b005606846d640118022361c008802f1ba5004603e8007007e06840a5845708920cfc00882ed03a22c040d4823301020f6c03b83e7089a015c6ca40779bbe01dc6f04081893a0c42030c457067a0cfc0ab806080ff0e740b58fe5017d01f60008003007d01de0008dd31bba115c195844880cb00546e940539dba011c0538ed88087010c73b8ebf03ee094c00483b118ae016466d404380863afa019ce0d1dc601dc03e8ee71dbe01943ab900f043a014c22985a10b4a3fcc66e8373060e00ca032cfbf0dca0a340328ed080fb011c229807703061d5c7df86e506ca0db476880651dbd01de1398ec080bb017c20281d880933b0c0378ebe808b10140bb401f86d201dc769831107b63bbc1b98cdf1fe603ac1028ef7003e0022020ce0f0532011c1a9401180ba12ba004c009002201140208ee702963bcc6308049001a3b6c1e98f0880933bcc024800980123b9c020cf031c2e011c12b8ef28013052c0058e810012338c1e885ff03ce3b6c23281ed033900260208ef302963184004826f089a3c22024c0491e05003e1b4800e80f7002c03cc02b1cf101de1b68eee80db086c03640738116204417b4071832e0f2c192406982ea01f41d284c3094a022a030c433041a044200dc33109dd004603080110762006a008c0691a760044651401b8016006a030c0611a7601a669e83751f7e1b940328d1080c301846a282131a79018603080471a4101860308d6f07a635f2030cd5f00de35ba02ec26304ce0542028cef100de3b62027c031025100fe0278db1007e36da027cda907a236aa01fcdab08ca36bc0058d97007e0f6c188830f06d20ca46d983870af24054040403f81e236b2005c13d0002010c7638043007e33640208ec9009e3afc026805118aa002c76181ad08de3b141348ece807f010c0278ebf007e01340288c5500160dd424b8d3905e209ec1a282d4809f010c0274051809e0acc75f404f80de3b0a026c0431d923b0476183910776369a024c0691a85010e02480430296317c0268ef104ee3852026c0151db10126027804308ca04f4021804d0296013c02e806100160124028849900e601c469f407382e611a2028c00b00a201a4107811500e302ac77d406981563c22030cc1b044a318a02ec13d009e010c026814b007e0bc407e827b068a0c3c01b831105aa1214042831f0242090405e820500ba04540488efa80bb024463140519a7e031c6a1404f8086052c09e804d0d8604f423e803680933c041128d408087010c0248ee4809707241ad8246809336cc783827d1de1010e01f804300923b8c76f8eeb089a0b341ce860b0b721894025810d1dcd012e77580f107b60e1c80a835f0b26073477083d302d60c3c1ad8070809301246db839107763bda021c043009601bc76f404b802601246db82891ded012609e83751f7e0ba401b40439b523b4476e82b11da500fe09e8001007e3b347618da7032a3b3a01fc0d5027a000401f8f051dd23bd40578db4807f04f400082cd0c1600fc0218dab0e063b9c1f9843d00fd010e1ba86bf059a182c0218db30e06017c1f78f0280870dd435f84951b6e0a5c6d6403f827a000401f8ee51db23bf4783836d02560ad4728403f827a000401f8edf06ea1afc09e8001092a36b201fc13d000209647688ee302b200da01ec0031d0900ee788806f1e4d00d6785814b18c9009e0b483a6804b322c64382e7191d007e2d381990739003e1948080800f003c00381b91fe6017400f40078006001c012800f0296000c0038035000e000c1d18dc91ba232b405a8d84803f000c003801f004b3c34001800706fd007e0018007003e003c012814b1e1500960018f191c3a11446a381b31b71007e003800f0296000c1d18dc31a1603646e8400f8006001c10d801f076217fc0f38169004e053416482ef04da00ec012800f1b8900ee78c8f1106b23c52013c01f0bfe05a4003803b000600946a383771e2500961d88003026e08ac013401f800e007c0018cf118e600247a98f0d1c6200946e2401f8006001c00f8003074637246e88c2900b232b2013cdc91b9a36141298dd0803f319478c8ce500b23c4200cc59d07b1001e00f801907a206e40c7806f0006086c2ff8169059a0dd42fc8fbf000e040c013814d05760bba013c0270276011c1c280ac803301bc00f821b03ce3fcc10282cd0c1600ec0a683d105de0d8c00c403b859a182c7f982050bfe05a415081c105de09b41008d4b06ee3ca2013cd19106e394200fc06f003e339c11f8e20803f01bc00f4025807e082a00fc3a31962377c6f280b51b11006678d8f27065a319a007c22b050d00160378d888007055400c804b0032000c0aa800f003e00140a981511fe6) (ReplayFast.packedGroup 6 0x5e1028829001d005621a80008017002c00b80150022003400e801f05da3e4c7cb8b0103a201641778cfe803f002c0328016803b002c00b81e3002a00440328c90802f000c0088013001a01bc76a82b318b6002c0078ef91df601646708ff3040a0244708400b80060004008800b1cf9005600980030022003c00a800101aa39f200ac0150006004477d81e3002a0044649801308920054002800f045e0034200801d08ae018400f80df089e038c1d081dd0c0e0b3c0b0838906d2032c08080db002e00840588310804323a43f080970112029200fc0111cc10076008800d00de3d5a00ac00f001a0014117840101ce00b40088e5a8027003c00280150026003400880031dc2000409e801d004208bc7b4840101ce390200ec013002a004400180251dc10066002800d0802041c0074015802600540028019001a000c7758001001e0074162802b1eed007600a800300263bac0128f788033004c006806f1e8e0056009800d00de00647a180150002003c00282c300ca3d1200cc00d002a0004009800f000a01941ba86e5003e3dc4200822f0132006400e401f802a007c006800f000201941ce868b0026001401182c3040a0a6c724401f801a0004009800f000a01947b68401045e039c72140158006004c00f8009002a3b8a00fc01300060044006806f1da2007c02780788047054c0a881ab004d007e001804c803b003c13a8004802b000c009800d001e094c7064013803e004c00e8014803f0074000801f00460194008800f001a01bc0028029005e0ecc0228c76805f0014006801100de10840178e3301363d5a017c00d001e00141ff842107b208bc03780450662028402e80e51c7100a6002800d07fe00440378f55026231e2011c1e30001007e00081e3001a00141dd83ff06ea1b941ec848d07ba118c35f81bf084a0eb429c806f004a007c3508022803f0034007800507fe0dd437283d9073a1a2c2fb801100de3d5400f822f05010096032800080472b8c57282b8803f0044006806f1c65004e006806f003a014c006806f003a382a008c023001a001413e801f0026000c011801108ca00ca00fc01f00221194001801300f1008e002800d0026004423280031dd60ffc210829907b1007e001800a8023004c006806f002200141ff800300a20a9c70540118006004c006806f1da2001e76e8ed70086382a001c42706ea000c00a8007001a01bc0088e971bee113c02383468023003c002822b02ba000c003800d00de05b400f80110296077c01b40118022003a00fc003002a0034007806f000a3d1c1a58e2e802b003c002822b084e3e8c0ae837502d20704002800d07fe003c115806f0d7e17dc18d81cb019a032c1948389020201d40678023011200e460f401383420002007c00d00de00140098015001e01247428f19003e3c2c1ba85cf0dca052c01a882f046a0bec0b684ab065200a200fc375000a00341ff806f001e075478c400f801a0014085800f08ca004c0018ec0801f004c007800d00de3b140018f0e802b00140068013000e003c762804908ca00c2009c00d00de003c00081a11e1e00bc711400f801a001400f80250026000403280151e3e3c8478e8387080215e480a83dd07b60c3c0078310802b003400a801e8027009400f8013001a0014018c10b1d81009600980251c12007c017800c804b007c00680010892115c0b48329022e015c114401f802600340378005009200040f180651e2603fc78b803b06ea100435f86a11e1609e411080e101310076002810b00190056085800480270014006801307fe01bc00a84751e310056002800d0216004e006806f0026001c006806f007a0034037816f00063c641ba86e5046a3c4c234803a8027000c7854011904a0012006c00d000e00dc008800d000a000c1158357008e0034051800d000e03b2006c013001a01ec006801e8027004400a8013003a003406b801f803e010200ec00700063a62009c0b700233884023800d1d86001c7448003013a0fa2006c00100ca0044002800d1e363d8c71f827f1ec900360008065034200140069017003a0d7c2c983750d7e0bb4068816903a2078c009863d00be0e24194830d061e0da405981531fe606ac0e28025010e0cc41b8840f19f100760188416801b000403280110002001400e800d1e363d047b1822f03c620a47ae8f5f18fa081403380d2801b00040f1801d00b632347a8800d0095016e00e8005080a0fac0988c72803b004400081a1000a3d247be8f5b03c6106420283eb01890046000806500020074796801500223d4200ec0010342001400e805b07a23c347a7822f0606027a02dc00103c600740d08073030e0864038821d0aa900fe336843706490076000801180560004224816908ae0ca40d080111e4a3cb42308f2a80230004008822100d9004600081a102aa007472684b500210076000844902d2115c194801d1f06016c7c4401d800211240b48457065211847c2805b1f15006e0a48165003a058a009cf7d191a07bc00d40119dee06847bf40058022001400980071b5206846e3803f03c6372c0478c28800b018c002404b86ea012c1ae40638026001c00882af06ea004c0f18181067500fe01f80111b8601bc6e9403f8026001c01f81a100ee00440a580151b8e01ac6e7807309a6061c6e580691b920d540e982f300c6)) (q (ReplayFast.packedGroup 3 0xfc405982db019205441d58122801f000c0008013000a0a3c0068369001e10fc19386f9021e0fdc1bd81dd1c36384c0cf8cba801f004c002800900160ef40978113012a0a7a002c005003d002e0008011009e002608c800c800b000c000800b001e003400282c500320022000c021001a001420080170002004c0f1844902fa115c3368025002a05e40b382b70352006c00e80808043005c012801f8026003403f80571ce500761ed83dc802f004c012801502f2059c00081e3002201cc269844905820074041831d02fa00fc0c3801702a6015405e4017802a059c1108016803b000400981e3004a004403984d300d1) (ReplayFast.packedGroup 1 0x34037800300260004003801300160014004800f06220c3419e809500260a3c15980010022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26223 : (runProg 6 (evenMask 217) (s26223,get4 s26223 0) p26223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h69 h73 h74 h85 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s26223 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4910,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5561,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2205,(R Z6712 u125 125),Z2205,Z2205⟩,⟨Z3337,(R (R Z7407 u77 77) u119 119),Z3337,Z3337⟩⟩,⟨⟨Z346,Z4996,Z346,Z346⟩,⟨(R u32 Z1522 32),Z5810,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2387 112),Z6853,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3531,Z7498,Z3531,Z3531⟩⟩,⟨⟨Z724,Z5173,Z724,Z724⟩,⟨(R Z1734 u33 33),Z6046,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7027 u118 118) u119 119),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3765,(R (R Z7626 u118 118) u125 125),Z3765,Z3765⟩⟩,⟨⟨Z1019,Z5327,Z1019,Z1019⟩,⟨(R (R Z1973 u101 101) u118 118),Z6380,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨Z3066,(R (R Z7294 u75 75) u77 77),Z3066,Z3066⟩,⟨Z4117,(R (R (R Z7823 u105 105) u118 118) u119 119),Z4117,Z4117⟩⟩⟩,⟨⟨⟨Z160,Z4931,Z160,Z160⟩,⟨Z1360,Z5662,Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R Z6741 u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3394,(R (R (R Z7437 u77 77) u89 89) u105 105),Z3394,Z3394⟩⟩,⟨⟨Z400,Z5029,Z400,Z400⟩,⟨(R u96 Z1561 96),Z5834,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2431 112),Z6887,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3615,(R Z7534 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R Z774 u77 77),Z5201,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6113,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2840,(R Z7079 u77 77),Z2840,Z2840⟩,⟨Z3821,(R Z7703 u89 89),Z3821,Z3821⟩⟩,⟨⟨(R u85 Z1070 85),Z5357,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2025 u101 101),(R (R Z6507 u89 89) u105 105),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7315 u75 75) u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4405⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4947,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1408 u89 89),Z5712,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z6789 u77 77) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3443,(R Z7455 u77 77),Z3443,Z3443⟩⟩,⟨⟨Z519,Z5062,Z519,Z519⟩,⟨(R u96 Z1604 96),Z5867,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2472 112),(R Z6937 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3651,(R Z7579 u89 89),Z3651,Z3651⟩⟩,⟨⟨(R Z905 u50 50),Z5257,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1847,(R Z6272 u75 75),Z1847,Z1847⟩,⟨Z2965,(R Z7102 u118 118),Z2965,Z2965⟩,⟨Z3858,(R Z7734 u105 105),Z3858,Z3858⟩⟩,⟨⟨Z1148,Z5391,Z1148,Z1148⟩,⟨(R u112 Z2064 112),(R Z6576 u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3226,(R (R Z7350 u75 75) u89 89),Z3226,Z3226⟩,Z4625⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4972,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1450 96),Z5752,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2348,Z6815,Z2348,Z2348⟩,⟨Z3493,(R (R Z7478 u77 77) u125 125),Z3493,Z3493⟩⟩,⟨⟨Z627,Z5101,Z627,Z627⟩,⟨(R u96 Z1648 96),(R Z5986 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2628,Z6965,Z2628,Z2628⟩,⟨Z3701,Z7599,Z3701,Z3701⟩⟩,⟨⟨Z967,Z5275,Z967,Z967⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R Z6324 u77 77) u105 105),(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z3009,(R Z7136 u125 125),Z3009,Z3009⟩,⟨Z3876,(R Z7779 u105 105),Z3876,Z3876⟩⟩,⟨⟨(R u32 Z1215 32),Z5478,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2142,(R Z6656 u118 118),Z2142,Z2142⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7379 u75 75) u105 105) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4916,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1311,Z5597,Z1311,Z1311⟩,⟨Z2214,Z6722,Z2214,Z2214⟩,⟨Z3352,(R (R Z7412 u77 77) u89 89),Z3352,Z3352⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5001,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1532 32),Z5814,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2401,(R (R Z6865 u105 105) u119 119),Z2401,Z2401⟩,⟨Z3555,(R (R Z7515 u89 89) u105 105),Z3555,Z3555⟩⟩,⟨⟨Z738,Z5185,Z738,Z738⟩,⟨Z1749,(R Z6058 u89 89),Z1749,Z1749⟩,⟨Z2750,(R (R Z7053 u75 75) u77 77),Z2750,Z2750⟩,⟨Z3773,(R Z7631 u125 125),Z3773,Z3773⟩⟩,⟨⟨Z1024,Z5334,Z1024,Z1024⟩,⟨Z1977,(R Z6398 u125 125),Z1977,Z1977⟩,⟨Z3077,(R (R (R Z7300 u75 75) u77 77) u105 105),Z3077,Z3077⟩,⟨Z4217,(R (R Z7827 u105 105) u119 119),Z4217,Z4217⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4935,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1372,Z5681,Z1372,Z1372⟩,⟨(R u48 Z2255 48),(R Z6769 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3422,(R (R Z7441 u77 77) u89 89),Z3422,Z3422⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5034,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u32 Z1576 32),Z5845,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2435 112),(R Z6918 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3619,(R Z7538 u125 125),Z3619,Z3619⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5205,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z6136,Z1818,Z1818⟩,⟨Z2864,(R Z7084 u89 89),Z2864,Z2864⟩,⟨Z3827,(R (R (R Z7714 u89 89) u105 105) u119 119),Z3827,Z3827⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5363,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z2029 u101 101) u119 119),(R (R Z6520 u89 89) u119 119),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z3164,(R Z7322 u75 75),Z3164,Z3164⟩,Z4477⟩⟩,⟨⟨⟨Z247,Z4951,Z247,Z247⟩,⟨(R u32 Z1414 32),Z5727,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u37 Z2306 37),(R Z6795 u89 89),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3449,(R Z7459 u77 77),Z3449,Z3449⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5067,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1608 96),Z5871,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2476 112),(R (R Z6942 u77 77) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3660,(R (R Z7584 u89 89) u119 119),Z3660,Z3660⟩⟩,⟨⟨Z920,Z5261,Z920,Z920⟩,⟨Z1856,(R (R Z6292 u75 75) u125 125),Z1856,Z1856⟩,⟨Z2984,(R Z7119 u89 89),Z2984,Z2984⟩,⟨Z3862,(R Z7748 u105 105),Z3862,Z3862⟩⟩,⟨⟨(R Z1169 u21 21),Z5405,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u112 Z2071 112),(R Z6588 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3235,(R (R Z7357 u75 75) u118 118),Z3235,Z3235⟩,Z4645⟩⟩,⟨⟨⟨Z300,Z4976,Z300,Z300⟩,⟨(R u96 Z1457 96),Z5783,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2352 48),(R Z6833 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3500,(R (R (R Z7482 u77 77) u118 118) u125 125),Z3500,Z3500⟩⟩,⟨⟨(R Z640 u9 9),Z5133,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1652 96),(R Z6002 u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2648,(R Z6986 u89 89),Z2648,Z2648⟩,⟨Z3708,Z7603,Z3708,Z3708⟩⟩,⟨⟨Z989,Z5284,Z989,Z989⟩,⟨Z1924,(R (R Z6334 u77 77) u119 119),Z1924,Z1924⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7144 u125 125),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3880,(R Z7786 u125 125),Z3880,Z3880⟩⟩,⟨⟨(R u32 Z1221 32),Z5493,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2162 u10 10),(R Z6672 u125 125),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3320,(R (R Z7390 u75 75) u118 118),Z3320,Z3320⟩,Z4783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4923,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1328 u10 10),Z5643,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R Z2237 u75 75) u105 105),Z6728,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3378,(R Z7417 u77 77),Z3378,Z3378⟩⟩,⟨⟨Z360,Z5007,Z360,Z360⟩,⟨(R u96 Z1546 96),Z5824,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2405 48),Z6872,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3564,(R Z7519 u89 89),Z3564,Z3564⟩⟩,⟨⟨Z742,Z5193,Z742,Z742⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z6076 u105 105),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7069 u77 77),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3795,(R (R Z7692 u89 89) u118 118),Z3795,Z3795⟩⟩,⟨⟨Z1030,Z5342,Z1030,Z1030⟩,⟨(R u37 Z1989 37),Z6428,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z3101,(R (R Z7304 u75 75) u77 77),Z3101,Z3101⟩,⟨Z4281,(R (R Z7831 u105 105) u125 125),Z4281,Z4281⟩⟩⟩,⟨⟨⟨Z187,Z4939,Z187,Z187⟩,⟨Z1377,Z5692,Z1377,Z1377⟩,⟨(R u112 Z2269 112),(R Z6779 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3428,(R (R Z7446 u77 77) u105 105),Z3428,Z3428⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5046,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u32 Z1580 32),Z5853,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2457 48),(R (R Z6925 u75 75) u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3637,(R Z7550 u105 105),Z3637,Z3637⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5221,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1828,Z6160,Z1828,Z1828⟩,⟨(R (R Z2888 u118 118) u119 119),Z7089,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3831,(R Z7720 u89 89),Z3831,Z3831⟩⟩,⟨⟨Z1121,Z5368,Z1121,Z1121⟩,⟨(R u48 Z2039 48),(R Z6544 u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3182,(R (R Z7327 u75 75) u118 118),Z3182,Z3182⟩,Z4537⟩⟩,⟨⟨⟨Z269,Z4960,Z269,Z269⟩,⟨(R u32 Z1426 32),Z5738,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2314,(R Z6802 u119 119),Z2314,Z2314⟩,⟨Z3455,(R (R (R Z7470 u77 77) u105 105) u119 119),Z3455,Z3455⟩⟩,⟨⟨Z573,Z5071,Z573,Z573⟩,⟨(R u32 Z1632 32),Z5942,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2480 112),Z6949,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3666,Z7588,Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5265,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1866,(R Z6297 u77 77),Z1866,Z1866⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7124 u89 89) u119 119),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z3868,(R Z7752 u105 105),Z3868,Z3868⟩⟩,⟨⟨(R u85 Z1185 85),Z5414,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2084,(R Z6600 u125 125),Z2084,Z2084⟩,⟨(R (R Z3261 u119 119) u125 125),(R (R Z7361 u75 75) u125 125),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩,Z4701⟩⟩,⟨⟨⟨Z314,Z4981,Z314,Z314⟩,⟨Z1479,Z5794,Z1479,Z1479⟩,⟨(R u48 Z2362 48),(R (R Z6838 u89 89) u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3506,(R (R Z7487 u77 77) u125 125),Z3506,Z3506⟩⟩,⟨⟨(R Z692 u10 10),Z5144,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1656 96),(R Z6012 u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6994 u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3756,(R (R Z7614 u105 105) u119 119),Z3756,Z3756⟩⟩,⟨⟨Z999,Z5303,Z999,Z999⟩,⟨(R u37 Z1932 37),(R (R Z6346 u77 77) u125 125),(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7158 u118 118),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,⟨Z3886,(R Z7792 u119 119),Z3886,Z3886⟩⟩,⟨⟨(R u96 Z1236 96),Z5500,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2180 74),(R (R Z6686 u118 118) u125 125),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3324,(R Z7395 u75 75),Z3324,Z3324⟩,Z4848⟩⟩⟩,⟨⟨⟨⟨Z153,Z4927,Z153,Z153⟩,⟨Z1348,Z5649,Z1348,Z1348⟩,⟨(R (R Z2241 u75 75) u105 105),Z6734,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3388,(R Z7421 u77 77),Z3388,Z3388⟩⟩,⟨⟨Z380,Z5018,Z380,Z380⟩,⟨(R u96 Z1557 96),Z5828,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2410 48),(R (R Z6877 u118 118) u125 125),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3589,(R Z7524 u105 105),Z3589,Z3589⟩⟩,⟨⟨Z770,Z5197,Z770,Z770⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6090,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2807,(R (R Z7075 u77 77) u105 105),Z2807,Z2807⟩,⟨Z3816,(R (R Z7696 u89 89) u125 125),Z3816,Z3816⟩⟩,⟨⟨Z1038,Z5347,Z1038,Z1038⟩,⟨Z1996,(R Z6448 u125 125),Z1996,Z1996⟩,⟨Z3109,(R (R Z7309 u75 75) u89 89),Z3109,Z3109⟩,⟨Z4353,(R (R (R Z7845 u118 118) u119 119) u125 125),Z4353,Z4353⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4943,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1385,Z5700,Z1385,Z1385⟩,⟨(R u112 Z2279 112),(R Z6784 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3434,(R Z7450 u77 77),Z3434,Z3434⟩⟩,⟨⟨(R u74 Z501 74),Z5057,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1600 96),Z5863,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2465 48),(R Z6932 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3644,(R Z7559 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5242,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1843,(R Z6253 u75 75),Z1843,Z1843⟩,⟨Z2946,(R Z7096 u89 89),Z2946,Z2946⟩,⟨Z3852,(R (R (R Z7726 u89 89) u118 118) u125 125),Z3852,Z3852⟩⟩,⟨⟨(R u85 Z1127 85),Z5380,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2048 48),Z6560,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3210 u118 118),(R (R Z7343 u75 75) u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z4605⟩⟩,⟨⟨⟨Z289,Z4968,Z289,Z289⟩,⟨(R u96 Z1440 96),Z5744,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R (R Z2344 u77 77) u105 105) u125 125),(R Z6811 u105 105),(R (R (R Z2344 u77 77) u105 105) u125 125),(R (R (R Z2344 u77 77) u105 105) u125 125)⟩,⟨Z3467,(R (R Z7474 u77 77) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R Z616 u75 75),Z5078,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1644 96),(R Z5969 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2484 112),(R Z6960 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3675,(R Z7593 u119 119),Z3675,Z3675⟩⟩,⟨⟨(R Z958 u51 51),Z5270,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1870,(R Z6313 u77 77),Z1870,Z1870⟩,⟨(R Z2998 u114 114),Z7128,(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3872,(R (R Z7765 u119 119) u125 125),Z3872,Z3872⟩⟩,⟨⟨(R Z1199 u119 119),Z5453,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6640 u105 105) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7367 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4725⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4991,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1490 u21 21),Z5806,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2376 112),Z6846,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3515,Z7492,Z3515,Z3515⟩⟩,⟨⟨(R Z697 u10 10),Z5152,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1723,(R Z6028 u125 125),Z1723,Z1723⟩,⟨Z2674,(R Z7016 u105 105),Z2674,Z2674⟩,⟨Z3761,(R Z7618 u118 118),Z3761,Z3761⟩⟩,⟨⟨Z1015,Z5309,Z1015,Z1015⟩,⟨Z1963,(R Z6359 u89 89),Z1963,Z1963⟩,⟨(R Z3050 u115 115),(R Z7167 u119 119),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4045,(R Z7796 u125 125),Z4045,Z4045⟩⟩,⟨⟨(R u96 Z1244 96),Z5508,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2191,(R (R Z6698 u119 119) u125 125),Z2191,Z2191⟩,⟨Z3328,(R Z7402 u77 77),Z3328,Z3328⟩,Z4903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4911,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5580,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2208,Z6713,Z2208,Z2208⟩,⟨Z3339,(R Z7408 u77 77),Z3339,Z3339⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4997,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),Z5811,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2388 112),(R Z6855 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3533,(R Z7500 u125 125),Z3533,Z3533⟩⟩,⟨⟨Z735,Z5177,Z735,Z735⟩,⟨(R (R Z1735 u33 33) u50 50),Z6047,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R Z2680 u114 114),(R Z7028 u118 118),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3767,(R Z7627 u119 119),Z3767,Z3767⟩⟩,⟨⟨Z1021,Z5328,Z1021,Z1021⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z6384 u118 118),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z3068,(R (R (R Z7296 u75 75) u77 77) u89 89),Z3068,Z3068⟩,⟨Z4133,(R (R Z7824 u105 105) u118 118),Z4133,Z4133⟩⟩⟩,⟨⟨⟨Z161,Z4932,Z161,Z161⟩,⟨Z1362,Z5671,Z1362,Z1362⟩,⟨(R u48 Z2249 48),(R Z6743 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3395,(R (R Z7438 u77 77) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z403,Z5030,Z403,Z403⟩,⟨Z1572,Z5836,Z1572,Z1572⟩,⟨(R u112 Z2432 112),Z6888,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3616,(R Z7535 u119 119),Z3616,Z3616⟩⟩,⟨⟨(R Z775 u75 75),Z5202,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6115,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2841,(R Z7080 u77 77),Z2841,Z2841⟩,⟨Z3822,(R (R Z7704 u89 89) u125 125),Z3822,Z3822⟩⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),Z5358,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R (R Z2026 u101 101) u119 119),(R (R Z6508 u89 89) u105 105),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7316 u75 75) u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4409⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4948,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5720,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2287 112),(R Z6790 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3445,(R (R Z7456 u77 77) u118 118),Z3445,Z3445⟩⟩,⟨⟨Z522,Z5063,Z522,Z522⟩,⟨(R u96 Z1605 96),Z5868,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2473 112),(R (R Z6939 u77 77) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3654,(R (R Z7581 u89 89) u105 105),Z3654,Z3654⟩⟩,⟨⟨(R Z906 u50 50),Z5258,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1848,(R Z6284 u75 75),Z1848,Z1848⟩,⟨(R (R Z2967 u50 50) u57 57),Z7104,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3859,(R Z7737 u119 119),Z3859,Z3859⟩⟩,⟨⟨Z1155,Z5394,Z1155,Z1155⟩,⟨(R u112 Z2065 112),Z6580,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3228,(R Z7353 u75 75),Z3228,Z3228⟩,Z4629⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4973,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1451 96),Z5757,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2349 48),(R Z6817 u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3495,(R (R (R Z7479 u77 77) u118 118) u119 119),Z3495,Z3495⟩⟩,⟨⟨Z628,Z5122,Z628,Z628⟩,⟨(R u96 Z1649 96),Z5989,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2645,Z6968,Z2645,Z2645⟩,⟨Z3703,(R Z7600 u118 118),Z3703,Z3703⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5276,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),(R Z6328 u77 77),(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨Z3018,(R Z7138 u105 105),Z3018,Z3018⟩,⟨Z3877,(R Z7780 u105 105),Z3877,Z3877⟩⟩,⟨⟨(R u32 Z1216 32),Z5480,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2144,Z6664,Z2144,Z2144⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7380 u75 75) u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4920,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1312,Z5603,Z1312,Z1312⟩,⟨Z2223,Z6725,Z2223,Z2223⟩,⟨Z3357,(R Z7413 u77 77),Z3357,Z3357⟩⟩,⟨⟨Z353,Z5002,Z353,Z353⟩,⟨(R u32 Z1533 32),Z5815,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2402 48),(R Z6866 u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3559,(R Z7516 u89 89),Z3559,Z3559⟩⟩,⟨⟨Z739,Z5186,Z739,Z739⟩,⟨(R (R Z1759 u97 97) u114 114),Z6062,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2754,(R Z7058 u75 75),Z2754,Z2754⟩,⟨Z3774,(R Z7688 u89 89),Z3774,Z3774⟩⟩,⟨⟨Z1025,Z5336,Z1025,Z1025⟩,⟨(R u37 Z1978 37),(R Z6400 u125 125),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z3078,(R (R Z7301 u75 75) u77 77),Z3078,Z3078⟩,⟨Z4221,(R (R Z7828 u105 105) u119 119),Z4221,Z4221⟩⟩⟩,⟨⟨⟨Z184,Z4936,Z184,Z184⟩,⟨Z1374,Z5683,Z1374,Z1374⟩,⟨(R u48 Z2259 48),(R (R Z6772 u75 75) u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3424,(R (R Z7442 u77 77) u89 89),Z3424,Z3424⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5035,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u32 Z1577 32),Z5846,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2436 112),(R (R Z6921 u75 75) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3620,(R Z7546 u105 105),Z3620,Z3620⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5211,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1821,(R Z6144 u105 105),Z1821,Z1821⟩,⟨Z2865,Z7085,Z2865,Z2865⟩,⟨Z3828,(R (R Z7715 u89 89) u105 105),Z3828,Z3828⟩⟩,⟨⟨Z1095,Z5365,Z1095,Z1095⟩,⟨(R u48 Z2032 48),(R Z6524 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3175,(R Z7323 u75 75),Z3175,Z3175⟩,Z4481⟩⟩,⟨⟨⟨Z261,Z4952,Z261,Z261⟩,⟨(R u32 Z1419 32),Z5730,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2307,Z6796,Z2307,Z2307⟩,⟨Z3451,(R (R Z7460 u77 77) u125 125),Z3451,Z3451⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5068,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1624,Z5872,Z1624,Z1624⟩,⟨(R u112 Z2477 112),(R Z6943 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3661,(R Z7585 u89 89),Z3661,Z3661⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5262,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1858,(R Z6294 u77 77),Z1858,Z1858⟩,⟨Z2985,(R (R Z7121 u89 89) u105 105),Z2985,Z2985⟩,⟨Z3863,(R (R Z7749 u105 105) u118 118),Z3863,Z3863⟩⟩,⟨⟨(R u85 Z1175 85),Z5408,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2073 112),Z6592,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3236,(R (R Z7358 u75 75) u119 119),Z3236,Z3236⟩,Z4677⟩⟩,⟨⟨⟨Z308,Z4977,Z308,Z308⟩,⟨(R u96 Z1458 96),Z5784,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2359 48),(R (R Z6834 u89 89) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3501,(R (R Z7483 u77 77) u119 119),Z3501,Z3501⟩⟩,⟨⟨(R Z643 u9 9),Z5137,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1653 96),(R Z6004 u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6987 u89 89) u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3710,(R Z7604 u125 125),Z3710,Z3710⟩⟩,⟨⟨Z990,Z5293,Z990,Z990⟩,⟨(R u37 Z1925 37),(R Z6338 u77 77),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z3031,(R (R Z7153 u105 105) u118 118),Z3031,Z3031⟩,⟨Z3881,(R (R Z7787 u118 118) u119 119),Z3881,Z3881⟩⟩,⟨⟨(R u96 Z1229 96),Z5494,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2176,(R (R Z6676 u118 118) u119 119),Z2176,Z2176⟩,⟨Z3321,(R (R (R Z7391 u75 75) u118 118) u125 125),Z3321,Z3321⟩,Z4795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4924,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1330 u10 10),Z5644,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2238 u75 75) u105 105),Z6729,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3382,(R (R Z7418 u77 77) u118 118),Z3382,Z3382⟩⟩,⟨⟨Z377,Z5013,Z377,Z377⟩,⟨(R u96 Z1547 96),Z5825,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2407 48),(R Z6873 u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3566,(R Z7520 u89 89),Z3566,Z3566⟩⟩,⟨⟨Z743,Z5194,Z743,Z743⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,⟨Z2795,(R (R Z7071 u77 77) u89 89),Z2795,Z2795⟩,⟨Z3810,(R (R Z7693 u89 89) u119 119),Z3810,Z3810⟩⟩,⟨⟨Z1031,Z5344,Z1031,Z1031⟩,⟨(R u37 Z1990 37),(R Z6432 u118 118),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z3103,(R (R Z7305 u75 75) u77 77),Z3103,Z3103⟩,⟨Z4313,(R Z7835 u118 118),Z4313,Z4313⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4940,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1379,Z5693,Z1379,Z1379⟩,⟨(R u112 Z2273 112),(R Z6780 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3430,(R Z7447 u77 77),Z3430,Z3430⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5050,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u32 Z1581 32),Z5855,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2461 48),(R (R Z6927 u75 75) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3639,(R (R Z7551 u105 105) u125 125),Z3639,Z3639⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5225,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1834,(R Z6244 u75 75),Z1834,Z1834⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7091 u119 119),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3832,(R (R Z7722 u89 89) u125 125),Z3832,Z3832⟩⟩,⟨⟨(R u85 Z1122 85),Z5374,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2041 48),Z6548,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3184,(R (R Z7328 u75 75) u119 119),Z3184,Z3184⟩,Z4585⟩⟩,⟨⟨⟨Z270,Z4965,Z270,Z270⟩,⟨(R u32 Z1430 32),Z5741,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u37 Z2315 37),(R Z6805 u125 125),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3456,(R (R Z7471 u77 77) u105 105),Z3456,Z3456⟩⟩,⟨⟨(R Z588 u10 10),Z5072,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1635 32),(R Z5950 u125 125),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2481 112),(R Z6952 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3668,(R Z7590 u105 105),Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5266,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1867,(R (R Z6306 u77 77) u89 89),Z1867,Z1867⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7125 u89 89),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z3869,(R (R Z7753 u105 105) u125 125),Z3869,Z3869⟩⟩,⟨⟨(R u85 Z1186 85),Z5415,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6630 u105 105),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3264,(R (R Z7363 u75 75) u105 105),Z3264,Z3264⟩,Z4709⟩⟩,⟨⟨⟨Z315,Z4983,Z315,Z315⟩,⟨Z1485,Z5797,Z1485,Z1485⟩,⟨(R u48 Z2363 48),(R Z6841 u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3510,(R (R Z7488 u77 77) u125 125),Z3510,Z3510⟩⟩,⟨⟨(R Z693 u10 10),Z5145,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1657 96),(R Z6016 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2671,(R Z7000 u125 125),Z2671,Z2671⟩,⟨Z3758,(R Z7615 u105 105),Z3758,Z3758⟩⟩,⟨⟨Z1005,Z5304,Z1005,Z1005⟩,⟨(R u37 Z1934 37),(R (R Z6348 u77 77) u125 125),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7163 u118 118) u119 119),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,⟨Z3981,(R (R Z7793 u119 119) u125 125),Z3981,Z3981⟩⟩,⟨⟨(R u96 Z1238 96),Z5501,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2182 74),(R (R Z6688 u118 118) u125 125),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3325,(R Z7398 u77 77),Z3325,Z3325⟩,Z4854⟩⟩⟩,⟨⟨⟨⟨Z154,Z4928,Z154,Z154⟩,⟨(R u74 Z1350 74),Z5652,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2242,Z6735,Z2242,Z2242⟩,⟨Z3390,(R (R Z7422 u77 77) u125 125),Z3390,Z3390⟩⟩,⟨⟨Z382,Z5019,Z382,Z382⟩,⟨(R u96 Z1558 96),Z5830,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2411 48),(R (R Z6880 u119 119) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3595,(R Z7527 u119 119),Z3595,Z3595⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5198,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6092,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7076 u77 77),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3817,(R (R Z7698 u89 89) u105 105),Z3817,Z3817⟩⟩,⟨⟨Z1039,Z5353,Z1039,Z1039⟩,⟨Z2010,(R Z6496 u89 89),Z2010,Z2010⟩,⟨Z3115,(R Z7310 u75 75),Z3115,Z3115⟩,⟨Z4361,(R (R Z7851 u119 119) u125 125),Z4361,Z4361⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4944,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1395,Z5704,Z1395,Z1395⟩,⟨(R u112 Z2280 112),(R (R Z6786 u77 77) u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3436,(R Z7451 u77 77),Z3436,Z3436⟩⟩,⟨⟨(R u74 Z504 74),Z5058,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1601 96),Z5864,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2466 48),(R Z6933 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3645,(R (R Z7560 u118 118) u125 125),Z3645,Z3645⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5247,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1844,(R Z6255 u75 75),Z1844,Z1844⟩,⟨Z2958,Z7097,Z2958,Z2958⟩,⟨Z3854,(R (R Z7727 u89 89) u119 119),Z3854,Z3854⟩⟩,⟨⟨(R u85 Z1129 85),Z5386,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2050 48),Z6564,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3211,(R (R (R Z7346 u75 75) u89 89) u105 105),Z3211,Z3211⟩,Z4609⟩⟩,⟨⟨⟨Z293,Z4969,Z293,Z293⟩,⟨(R u96 Z1444 96),Z5745,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R (R Z2345 u77 77) u101 101) u125 125),Z6812,(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R (R Z2345 u77 77) u101 101) u125 125)⟩,⟨Z3488,(R (R Z7475 u77 77) u119 119),Z3488,Z3488⟩⟩,⟨⟨Z621,Z5080,Z621,Z621⟩,⟨(R u96 Z1645 96),(R Z5970 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2485 112),Z6961,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3677,Z7594,Z3677,Z3677⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5271,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u37 Z1875 37),(R Z6314 u77 77),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2999,(R Z7130 u105 105),Z2999,Z2999⟩,⟨Z3873,(R Z7776 u105 105),Z3873,Z3873⟩⟩,⟨⟨(R u32 Z1203 32),Z5459,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2136,(R Z6644 u105 105),Z2136,Z2136⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7369 u75 75) u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4750⟩⟩,⟨⟨⟨Z334,Z4992,Z334,Z334⟩,⟨(R (R (R Z1515 u77 77) u89 89) u125 125),Z5807,(R (R (R Z1515 u77 77) u89 89) u125 125),(R (R (R Z1515 u77 77) u89 89) u125 125)⟩,⟨(R u112 Z2377 112),(R Z6847 u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3527,(R Z7494 u105 105),Z3527,Z3527⟩⟩,⟨⟨(R u74 Z714 74),Z5156,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1727,(R Z6042 u77 77),Z1727,Z1727⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7017 u105 105) u118 118),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3762,(R Z7622 u125 125),Z3762,Z3762⟩⟩,⟨⟨Z1016,Z5312,Z1016,Z1016⟩,⟨Z1968,(R Z6360 u89 89),Z1968,Z1968⟩,⟨(R (R Z3051 u115 115) u121 121),Z7170,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,⟨Z4081,(R (R Z7819 u105 105) u119 119),Z4081,Z4081⟩⟩,⟨⟨(R u96 Z1245 96),Z5554,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2200,(R (R Z6700 u119 119) u125 125),Z2200,Z2200⟩,⟨Z3331,(R (R Z7404 u77 77) u105 105),Z3331,Z3331⟩,Z4904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4913,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1307,Z5583,Z1307,Z1307⟩,⟨Z2209,(R Z6715 u75 75),Z2209,Z2209⟩,⟨Z3341,(R Z7409 u77 77),Z3341,Z3341⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4999,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1530 32),Z5812,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2389 112),(R Z6863 u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3536,(R Z7512 u89 89),Z3536,Z3536⟩⟩,⟨⟨Z736,Z5183,Z736,Z736⟩,⟨(R (R Z1736 u33 33) u50 50),Z6048,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2748,(R (R Z7030 u118 118) u125 125),Z2748,Z2748⟩,⟨Z3769,(R Z7628 u119 119),Z3769,Z3769⟩⟩,⟨⟨Z1022,Z5330,Z1022,Z1022⟩,⟨(R (R Z1975 u101 101) u118 118),(R Z6388 u119 119),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z3074,(R (R Z7297 u75 75) u77 77),Z3074,Z3074⟩,⟨Z4173,(R (R Z7825 u105 105) u118 118),Z4173,Z4173⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4933,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1363,Z5674,Z1363,Z1363⟩,⟨(R u48 Z2253 48),(R (R Z6764 u75 75) u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3397,(R (R (R Z7439 u77 77) u89 89) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z404,Z5031,Z404,Z404⟩,⟨(R u32 Z1573 32),Z5837,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2433 112),(R Z6894 u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3617,Z7536,Z3617,Z3617⟩⟩,⟨⟨Z777,Z5203,Z777,Z777⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6126 u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2843,(R (R Z7081 u77 77) u125 125),Z2843,Z2843⟩,⟨Z3823,(R (R Z7712 u89 89) u105 105),Z3823,Z3823⟩⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),Z5360,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z6512 u89 89),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z3158,(R (R Z7319 u75 75) u125 125),Z3158,Z3158⟩,Z4413⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4949,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1411 u75 75),Z5723,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u37 Z2300 37),(R Z6791 u77 77),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3446,(R (R Z7457 u77 77) u119 119),Z3446,Z3446⟩⟩,⟨⟨Z531,Z5064,Z531,Z531⟩,⟨(R u96 Z1606 96),Z5869,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2474 112),(R Z6940 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3656,(R Z7582 u89 89),Z3656,Z3656⟩⟩,⟨⟨(R Z907 u50 50),Z5259,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1852,(R Z6288 u75 75),Z1852,Z1852⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7106 u125 125),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3860,Z7739,Z3860,Z3860⟩⟩,⟨⟨Z1165,Z5397,Z1165,Z1165⟩,⟨(R u112 Z2067 112),(R Z6582 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3233,(R (R Z7355 u75 75) u105 105),Z3233,Z3233⟩,Z4633⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4974,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1452 96),Z5758,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2350 48),(R Z6829 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3496,(R (R Z7480 u77 77) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z634,Z5125,Z634,Z634⟩,⟨(R u96 Z1650 96),Z5991,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2646,(R Z6982 u89 89),Z2646,Z2646⟩,⟨Z3704,(R Z7601 u119 119),Z3704,Z3704⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5280,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R Z6330 u77 77) u118 118),(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7140 u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3878,(R (R Z7781 u105 105) u125 125),Z3878,Z3878⟩⟩,⟨⟨(R u32 Z1218 32),Z5487,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2158 u10 10),Z6668,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3317,(R (R (R Z7382 u75 75) u105 105) u125 125),Z3317,Z3317⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4921,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1314,Z5606,Z1314,Z1314⟩,⟨Z2232,(R Z6726 u118 118),Z2232,Z2232⟩,⟨Z3372,(R Z7414 u77 77),Z3372,Z3372⟩⟩,⟨⟨Z354,Z5004,Z354,Z354⟩,⟨(R u32 Z1534 32),Z5816,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2403 48),(R Z6867 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3560,(R (R Z7517 u89 89) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z740,Z5189,Z740,Z740⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6064,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7061 u75 75) u105 105),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3793,(R (R Z7690 u89 89) u105 105),Z3793,Z3793⟩⟩,⟨⟨Z1028,Z5337,Z1028,Z1028⟩,⟨(R u37 Z1980 37),(R Z6406 u89 89),(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨Z3080,(R (R (R Z7302 u75 75) u77 77) u118 118),Z3080,Z3080⟩,⟨Z4237,(R (R (R Z7829 u105 105) u119 119) u125 125),Z4237,Z4237⟩⟩⟩,⟨⟨⟨Z185,Z4937,Z185,Z185⟩,⟨Z1375,Z5684,Z1375,Z1375⟩,⟨(R u48 Z2260 48),(R (R Z6774 u75 75) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3425,(R (R (R Z7443 u77 77) u89 89) u125 125),Z3425,Z3425⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5036,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u32 Z1578 32),Z5849,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2437 112),(R Z6922 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3632,(R (R Z7547 u105 105) u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5212,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1822,Z6148,Z1822,Z1822⟩,⟨Z2866,Z7086,Z2866,Z2866⟩,⟨Z3829,(R (R Z7716 u89 89) u105 105),Z3829,Z3829⟩⟩,⟨⟨Z1114,Z5366,Z1114,Z1114⟩,⟨(R u48 Z2035 48),(R (R Z6532 u89 89) u125 125),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3176,(R (R Z7325 u75 75) u105 105),Z3176,Z3176⟩,Z4509⟩⟩,⟨⟨⟨Z262,Z4956,Z262,Z262⟩,⟨(R u32 Z1420 32),Z5731,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u37 Z2312 37),(R Z6799 u105 105),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3452,(R (R Z7468 u77 77) u105 105),Z3452,Z3452⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5069,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1627 32),Z5930,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2478 112),(R Z6944 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3663,(R Z7586 u89 89),Z3663,Z3663⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5263,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1860,(R Z6295 u77 77),Z1860,Z1860⟩,⟨Z2988,(R Z7122 u89 89),Z2988,Z2988⟩,⟨Z3864,(R (R Z7750 u105 105) u119 119),Z3864,Z3864⟩⟩,⟨⟨(R u85 Z1177 85),Z5412,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2074 112),Z6594,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3259 u119 119) u125 125),(R Z7359 u75 75),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩,Z4689⟩⟩,⟨⟨⟨Z309,Z4978,Z309,Z309⟩,⟨Z1466,Z5785,Z1466,Z1466⟩,⟨(R u48 Z2360 48),(R (R Z6835 u89 89) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3503,(R (R Z7484 u77 77) u119 119),Z3503,Z3503⟩⟩,⟨⟨(R Z644 u9 9),Z5138,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1654 96),Z6008,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6988 u89 89) u119 119),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3715,(R Z7612 u105 105),Z3715,Z3715⟩⟩,⟨⟨Z992,Z5297,Z992,Z992⟩,⟨(R u37 Z1930 37),(R Z6340 u77 77),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z3032,(R (R Z7154 u105 105) u119 119),Z3032,Z3032⟩,⟨Z3882,(R Z7789 u118 118),Z3882,Z3882⟩⟩,⟨⟨(R u96 Z1232 96),Z5498,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u74 Z2177 74),(R Z6680 u118 118),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3322,(R (R Z7392 u75 75) u119 119),Z3322,Z3322⟩,Z4812⟩⟩⟩,⟨⟨⟨⟨Z141,Z4925,Z141,Z141⟩,⟨(R Z1333 u10 10),Z5645,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z6730 u125 125),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3384,(R (R Z7419 u77 77) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z378,Z5014,Z378,Z378⟩,⟨(R u96 Z1548 96),Z5826,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2408 48),(R (R Z6874 u118 118) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3575,(R (R Z7521 u89 89) u125 125),Z3575,Z3575⟩⟩,⟨⟨Z748,Z5195,Z748,Z748⟩,⟨Z1770,(R Z6084 u118 118),Z1770,Z1770⟩,⟨Z2796,(R Z7072 u77 77),Z2796,Z2796⟩,⟨Z3813,(R Z7694 u89 89),Z3813,Z3813⟩⟩,⟨⟨Z1036,Z5345,Z1036,Z1036⟩,⟨(R u37 Z1991 37),(R Z6436 u119 119),(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨Z3104,(R (R (R Z7306 u75 75) u77 77) u125 125),Z3104,Z3104⟩,⟨Z4333,(R (R Z7836 u118 118) u125 125),Z4333,Z4333⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4941,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1380,Z5696,Z1380,Z1380⟩,⟨(R u112 Z2274 112),(R (R Z6782 u77 77) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3432,(R (R Z7448 u77 77) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u74 Z497 74),Z5053,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1582 32),Z5856,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2462 48),(R (R Z6928 u75 75) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3641,(R Z7552 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5236,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1837,(R (R Z6250 u75 75) u89 89),Z1837,Z1837⟩,⟨(R Z2891 u119 119),Z7092,(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3842,(R (R (R Z7723 u89 89) u118 118) u119 119),Z3842,Z3842⟩⟩,⟨⟨(R u85 Z1124 85),Z5375,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2044 48),(R Z6552 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3207 u125 125),(R Z7330 u75 75),(R Z3207 u125 125),(R Z3207 u125 125)⟩,Z4589⟩⟩,⟨⟨⟨Z287,Z4966,Z287,Z287⟩,⟨(R u32 Z1431 32),Z5742,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R (R Z2342 u101 101) u105 105) u125 125),(R Z6807 u89 89),(R (R (R Z2342 u101 101) u105 105) u125 125),(R (R (R Z2342 u101 101) u105 105) u125 125)⟩,⟨Z3460,(R (R Z7472 u77 77) u105 105),Z3460,Z3460⟩⟩,⟨⟨Z590,Z5074,Z590,Z590⟩,⟨(R u32 Z1642 32),(R Z5951 u125 125),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2482 112),Z6956,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3670,Z7591,Z3670,Z3670⟩⟩,⟨⟨Z936,Z5267,Z936,Z936⟩,⟨Z1868,(R Z6310 u77 77),Z1868,Z1868⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7126 u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z3870,Z7757,Z3870,Z3870⟩⟩,⟨⟨(R u85 Z1188 85),Z5417,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6632 u105 105),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7365 u75 75) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4713⟩⟩,⟨⟨⟨Z320,Z4985,Z320,Z320⟩,⟨(R Z1488 u21 21),Z5801,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2364 48),Z6842,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3512,(R Z7490 u89 89),Z3512,Z3512⟩⟩,⟨⟨(R Z694 u10 10),Z5146,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1658 96),Z6020,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2672,(R Z7004 u118 118),Z2672,Z2672⟩,⟨Z3759,(R Z7616 u105 105),Z3759,Z3759⟩⟩,⟨⟨Z1010,Z5305,Z1010,Z1010⟩,⟨Z1943,(R Z6357 u89 89),Z1943,Z1943⟩,⟨(R Z3048 u121 121),(R Z7164 u118 118),(R Z3048 u121 121),(R Z3048 u121 121)⟩,⟨Z4001,Z7794,Z4001,Z4001⟩⟩,⟨⟨(R u96 Z1241 96),Z5502,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2183 u105 105),(R Z6692 u119 119),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3326,(R (R Z7400 u77 77) u89 89),Z3326,Z3326⟩,Z4875⟩⟩⟩,⟨⟨⟨⟨Z158,Z4929,Z158,Z158⟩,⟨(R u74 Z1353 74),Z5658,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2243 48),(R Z6737 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3392,(R (R Z7434 u77 77) u89 89),Z3392,Z3392⟩⟩,⟨⟨Z386,Z5020,Z386,Z386⟩,⟨(R u96 Z1559 96),Z5831,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2428 112),(R Z6883 u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3613,(R Z7530 u125 125),Z3613,Z3613⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5199,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6100 u125 125),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7077 u77 77) u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3818,(R (R Z7700 u89 89) u118 118),Z3818,Z3818⟩⟩,⟨⟨Z1040,Z5355,Z1040,Z1040⟩,⟨Z2021,(R (R Z6505 u89 89) u105 105),Z2021,Z2021⟩,⟨Z3121,(R Z7311 u75 75),Z3121,Z3121⟩,Z4377⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4945,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1404,Z5706,Z1404,Z1404⟩,⟨(R u112 Z2281 112),(R Z6787 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3437,(R (R Z7452 u77 77) u125 125),Z3437,Z3437⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5060,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1602 96),Z5865,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2467 48),(R (R Z6935 u77 77) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3647,(R (R Z7563 u119 119) u125 125),Z3647,Z3647⟩⟩,⟨⟨Z883,Z5252,Z883,Z883⟩,⟨Z1845,(R Z6260 u75 75),Z1845,Z1845⟩,⟨Z2959,(R Z7100 u105 105),Z2959,Z2959⟩,⟨Z3855,(R (R Z7728 u89 89) u119 119),Z3855,Z3855⟩⟩,⟨⟨Z1138,Z5389,Z1138,Z1138⟩,⟨(R u112 Z2058 112),(R Z6566 u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3222,(R (R (R Z7348 u75 75) u89 89) u118 118),Z3222,Z3222⟩,Z4613⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4970,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1445 96),Z5746,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R (R (R Z2346 u77 77) u101 101) u105 105) u125 125),(R Z6813 u118 118),(R (R (R (R Z2346 u77 77) u101 101) u105 105) u125 125),(R (R (R (R Z2346 u77 77) u101 101) u105 105) u125 125)⟩,⟨Z3489,(R Z7476 u77 77),Z3489,Z3489⟩⟩,⟨⟨Z622,Z5083,Z622,Z622⟩,⟨(R u96 Z1646 96),(R Z5971 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2487 112),Z6962,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3697,(R Z7596 u125 125),Z3697,Z3697⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5272,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u37 Z1880 37),(R (R Z6322 u77 77) u105 105),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z3005,(R Z7133 u119 119),Z3005,Z3005⟩,⟨Z3874,(R (R Z7777 u105 105) u118 118),Z3874,Z3874⟩⟩,⟨⟨(R u32 Z1210 32),Z5472,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2138,(R Z6648 u105 105),Z2138,Z2138⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7377 u75 75) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4751⟩⟩,⟨⟨⟨Z335,Z4994,Z335,Z335⟩,⟨Z1519,Z5808,Z1519,Z1519⟩,⟨(R u112 Z2378 112),(R Z6849 u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3528,Z7495,Z3528,Z3528⟩⟩,⟨⟨(R u74 Z715 74),Z5160,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1730,(R Z6043 u77 77),Z1730,Z1730⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7019 u105 105),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3763,(R (R Z7623 u118 118) u119 119),Z3763,Z3763⟩⟩,⟨⟨Z1017,Z5317,Z1017,Z1017⟩,⟨(R (R Z1971 u101 101) u118 118),Z6362,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z3052,(R Z7171 u125 125),Z3052,Z3052⟩,⟨Z4085,(R Z7821 u105 105),Z4085,Z4085⟩⟩,⟨⟨Z1255,Z5557,Z1255,Z1255⟩,⟨Z2203,(R Z6708 u125 125),Z2203,Z2203⟩,⟨Z3333,(R Z7405 u77 77),Z3333,Z3333⟩,Z4905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z4915,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z1309,Z5586,Z1309,Z1309⟩,⟨Z2210,(R Z6720 u89 89),Z2210,Z2210⟩,⟨Z3351,(R (R Z7410 u77 77) u125 125),Z3351,Z3351⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5000,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1531 32),Z5813,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2390 112),(R (R Z6864 u105 105) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3553,(R Z7513 u89 89),Z3553,Z3553⟩⟩,⟨⟨Z737,Z5184,Z737,Z737⟩,⟨(R (R Z1737 u33 33) u50 50),Z6050,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2749,(R (R Z7033 u119 119) u125 125),Z2749,Z2749⟩,⟨Z3771,(R (R Z7629 u119 119) u125 125),Z3771,Z3771⟩⟩,⟨⟨Z1023,Z5332,Z1023,Z1023⟩,⟨(R Z1976 u118 118),Z6392,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3075,(R (R Z7298 u75 75) u77 77),Z3075,Z3075⟩,⟨Z4185,(R (R (R Z7826 u105 105) u118 118) u125 125),Z4185,Z4185⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4934,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1368,Z5679,Z1368,Z1368⟩,⟨(R u48 Z2254 48),(R Z6765 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3399,(R (R (R Z7440 u77 77) u89 89) u119 119),Z3399,Z3399⟩⟩,⟨⟨Z405,Z5033,Z405,Z405⟩,⟨(R u32 Z1575 32),Z5843,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2434 112),(R Z6896 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3618,Z7537,Z3618,Z3618⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5204,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6132,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2856,Z7082,Z2856,Z2856⟩,⟨Z3824,(R (R (R Z7713 u89 89) u105 105) u118 118),Z3824,Z3824⟩⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),Z5362,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R Z2028 u119 119),(R (R Z6516 u89 89) u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3163,(R (R Z7321 u75 75) u89 89),Z3163,Z3163⟩,Z4417⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4950,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1413,Z5724,Z1413,Z1413⟩,⟨(R u37 Z2303 37),(R (R Z6792 u77 77) u125 125),(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3447,(R Z7458 u77 77),Z3447,Z3447⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5066,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1607 96),Z5870,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2475 112),(R (R Z6941 u77 77) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3658,(R (R Z7583 u89 89) u118 118),Z3658,Z3658⟩⟩,⟨⟨(R Z908 u50 50),Z5260,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1854,(R (R Z6290 u75 75) u125 125),Z1854,Z1854⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7118 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3861,(R Z7740 u125 125),Z3861,Z3861⟩⟩,⟨⟨Z1167,Z5403,Z1167,Z1167⟩,⟨(R u112 Z2070 112),(R Z6584 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3234,(R Z7356 u75 75),Z3234,Z3234⟩,Z4641⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4975,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1456 96),Z5760,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2351 48),(R (R Z6832 u89 89) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3498,(R (R Z7481 u77 77) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R Z639 u9 9),Z5132,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1651 96),Z5992,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2647,(R (R Z6985 u89 89) u105 105),Z2647,Z2647⟩,⟨Z3706,Z7602,Z3706,Z3706⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5283,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R Z6332 u77 77) u118 118),(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7142,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3879,Z7785,Z3879,Z3879⟩⟩,⟨⟨(R u32 Z1219 32),Z5489,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2161 u10 10),(R Z6670 u125 125),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3318,(R (R (R Z7388 u75 75) u118 118) u119 119),Z3318,Z3318⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4922,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1316,Z5624,Z1316,Z1316⟩,⟨(R Z2236 u105 105),(R Z6727 u119 119),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3375,(R (R Z7416 u77 77) u105 105),Z3375,Z3375⟩⟩,⟨⟨Z359,Z5006,Z359,Z359⟩,⟨(R u32 Z1535 32),Z5823,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2404 48),(R (R Z6868 u105 105) u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3561,(R (R Z7518 u89 89) u119 119),Z3561,Z3561⟩⟩,⟨⟨Z741,Z5192,Z741,Z741⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z6074 u105 105),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7068 u77 77),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3794,(R Z7691 u89 89),Z3794,Z3794⟩⟩,⟨⟨Z1029,Z5340,Z1029,Z1029⟩,⟨(R u37 Z1988 37),Z6416,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z3092,(R (R (R Z7303 u75 75) u77 77) u119 119),Z3092,Z3092⟩,⟨Z4277,(R Z7830 u105 105),Z4277,Z4277⟩⟩⟩,⟨⟨⟨Z186,Z4938,Z186,Z186⟩,⟨Z1376,Z5686,Z1376,Z1376⟩,⟨(R u48 Z2261 48),(R Z6776 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3427,(R Z7444 u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5044,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u32 Z1579 32),Z5852,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2456 48),(R Z6923 u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3635,(R (R Z7548 u105 105) u119 119),Z3635,Z3635⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5217,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1825,(R Z6156 u119 119),Z1825,Z1825⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7088 u105 105),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3830,(R (R (R Z7717 u89 89) u105 105) u125 125),Z3830,Z3830⟩⟩,⟨⟨(R Z1116 u21 21),Z5367,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2038 48),Z6536,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3181,(R Z7326 u75 75),Z3181,Z3181⟩,Z4521⟩⟩,⟨⟨⟨Z263,Z4958,Z263,Z263⟩,⟨(R u32 Z1425 32),Z5733,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u37 Z2313 37),(R Z6801 u118 118),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3454,(R (R (R Z7469 u77 77) u105 105) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z565,Z5070,Z565,Z565⟩,⟨(R u32 Z1628 32),(R Z5934 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2479 112),(R Z6948 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3665,(R (R Z7587 u89 89) u125 125),Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5264,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1865,(R Z6296 u77 77),Z1865,Z1865⟩,⟨Z2991,(R (R Z7123 u89 89) u118 118),Z2991,Z2991⟩,⟨Z3866,(R Z7751 u105 105),Z3866,Z3866⟩⟩,⟨⟨Z1180,Z5413,Z1180,Z1180⟩,⟨(R u112 Z2076 112),Z6596,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3260 u125 125),(R Z7360 u75 75),(R Z3260 u125 125),(R Z3260 u125 125)⟩,Z4693⟩⟩,⟨⟨⟨Z310,Z4979,Z310,Z310⟩,⟨Z1473,Z5788,Z1473,Z1473⟩,⟨(R u48 Z2361 48),(R Z6836 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3505,(R (R (R Z7485 u77 77) u119 119) u125 125),Z3505,Z3505⟩⟩,⟨⟨Z671,Z5143,Z671,Z671⟩,⟨(R u96 Z1655 96),(R Z6010 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6991 u89 89) u125 125),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3716,(R (R Z7613 u105 105) u118 118),Z3716,Z3716⟩⟩,⟨⟨Z993,Z5298,Z993,Z993⟩,⟨(R u37 Z1931 37),(R Z6344 u77 77),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z3035,(R Z7155 u105 105),Z3035,Z3035⟩,⟨Z3885,(R (R Z7790 u118 118) u125 125),Z3885,Z3885⟩⟩,⟨⟨(R u96 Z1235 96),Z5499,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2179,(R Z6684 u118 118),Z2179,Z2179⟩,⟨Z3323,(R (R (R Z7394 u75 75) u119 119) u125 125),Z3323,Z3323⟩,Z4836⟩⟩⟩,⟨⟨⟨⟨Z152,Z4926,Z152,Z152⟩,⟨(R u74 Z1347 74),Z5646,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2240 u75 75),(R Z6733 u77 77),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3385,(R Z7420 u77 77),Z3385,Z3385⟩⟩,⟨⟨Z379,Z5015,Z379,Z379⟩,⟨(R u96 Z1556 96),Z5827,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2409 48),(R Z6876 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3578,Z7522,Z3578,Z3578⟩⟩,⟨⟨Z749,Z5196,Z749,Z749⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6088 u119 119),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2797,(R Z7073 u77 77),Z2797,Z2797⟩,⟨Z3814,(R Z7695 u89 89),Z3814,Z3814⟩⟩,⟨⟨Z1037,Z5346,Z1037,Z1037⟩,⟨(R u37 Z1993 37),Z6440,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z3108,(R Z7307 u75 75),Z3108,Z3108⟩,⟨Z4337,(R Z7842 u125 125),Z4337,Z4337⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4942,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1384,Z5697,Z1384,Z1384⟩,⟨(R u112 Z2275 112),(R Z6783 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3433,(R (R Z7449 u77 77) u119 119),Z3433,Z3433⟩⟩,⟨⟨(R u74 Z498 74),Z5056,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1599 96),Z5862,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2463 48),(R Z6929 u75 75),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3642,(R (R Z7557 u118 118) u119 119),Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5237,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1838,(R (R Z6252 u75 75) u89 89),Z1838,Z1838⟩,⟨(R Z2892 u118 118),(R Z7094 u125 125),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3847,(R (R Z7725 u89 89) u118 118),Z3847,Z3847⟩⟩,⟨⟨(R u85 Z1126 85),Z5379,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2047 48),(R Z6556 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3208 u118 118) u125 125),(R (R Z7331 u75 75) u125 125),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩,Z4601⟩⟩,⟨⟨⟨Z288,Z4967,Z288,Z288⟩,⟨(R u32 Z1432 32),Z5743,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R (R Z2343 u77 77) u101 101) u105 105),Z6808,(R (R (R Z2343 u77 77) u101 101) u105 105),(R (R (R Z2343 u77 77) u101 101) u105 105)⟩,⟨Z3465,(R (R (R Z7473 u77 77) u105 105) u125 125),Z3465,Z3465⟩⟩,⟨⟨(R Z591 u10 10),Z5077,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1643 96),Z5956,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2483 112),(R Z6958 u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3672,(R Z7592 u118 118),Z3672,Z3672⟩⟩,⟨⟨(R Z957 u3 3),Z5268,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1869,(R Z6312 u77 77),Z1869,Z1869⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7127 u89 89) u125 125),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z3871,(R Z7758 u125 125),Z3871,Z3871⟩⟩,⟨⟨Z1191,Z5442,Z1191,Z1191⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6636 u105 105) u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7366 u75 75) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4717⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4989,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1489,Z5805,Z1489,Z1489⟩,⟨(R u112 Z2375 112),Z6845,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3514,Z7491,Z3514,Z3514⟩⟩,⟨⟨Z695,Z5147,Z695,Z695⟩,⟨Z1712,(R Z6026 u125 125),Z1712,Z1712⟩,⟨Z2673,Z7006,Z2673,Z2673⟩,⟨Z3760,(R (R Z7617 u105 105) u125 125),Z3760,Z3760⟩⟩,⟨⟨Z1014,Z5306,Z1014,Z1014⟩,⟨Z1950,(R Z6358 u89 89),Z1950,Z1950⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7166 u118 118) u125 125),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,⟨Z4033,(R Z7795 u125 125),Z4033,Z4033⟩⟩,⟨⟨(R u96 Z1242 96),Z5505,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2189,(R Z6696 u119 119),Z2189,Z2189⟩,⟨Z3327,(R Z7401 u77 77),Z3327,Z3327⟩,Z4900⟩⟩⟩,⟨⟨⟨⟨Z159,Z4930,Z159,Z159⟩,⟨(R Z1355 u89 89),Z5661,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2247 48),Z6738,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3393,(R (R Z7435 u77 77) u89 89),Z3393,Z3393⟩⟩,⟨⟨Z392,Z5028,Z392,Z392⟩,⟨(R u96 Z1560 96),Z5833,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2429 112),(R Z6886 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3614,(R Z7532 u105 105),Z3614,Z3614⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5200,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1796,(R Z6108 u75 75),Z1796,Z1796⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7078 u77 77) u119 119),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3820,(R (R Z7701 u89 89) u119 119),Z3820,Z3820⟩⟩,⟨⟨Z1041,Z5356,Z1041,Z1041⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z6506 u89 89) u105 105),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7313 u75 75) u105 105),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4389⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4946,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5707,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2285 112),(R (R Z6788 u77 77) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3439,(R (R Z7454 u77 77) u105 105),Z3439,Z3439⟩⟩,⟨⟨Z518,Z5061,Z518,Z518⟩,⟨(R u96 Z1603 96),Z5866,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2471 48),(R Z6936 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3649,(R Z7578 u89 89),Z3649,Z3649⟩⟩,⟨⟨Z894,Z5253,Z894,Z894⟩,⟨Z1846,(R (R Z6268 u75 75) u105 105),Z1846,Z1846⟩,⟨Z2962,Z7101,Z2962,Z2962⟩,⟨Z3856,(R (R (R Z7729 u89 89) u119 119) u125 125),Z3856,Z3856⟩⟩,⟨⟨(R Z1147 u118 118),Z5390,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2061 112),(R Z6568 u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3225,(R (R (R Z7349 u75 75) u89 89) u119 119),Z3225,Z3225⟩,Z4617⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4971,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1446 96),Z5749,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R (R (R Z2347 u77 77) u101 101) u105 105) u125 125),(R Z6814 u119 119),(R (R (R (R Z2347 u77 77) u101 101) u105 105) u125 125),(R (R (R (R Z2347 u77 77) u101 101) u105 105) u125 125)⟩,⟨Z3491,(R Z7477 u77 77),Z3491,Z3491⟩⟩,⟨⟨Z626,Z5097,Z626,Z626⟩,⟨(R u96 Z1647 96),Z5976,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z6964 u105 105),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3699,(R Z7598 u105 105),Z3699,Z3699⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5274,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u37 Z1886 37),(R (R Z6323 u77 77) u105 105),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z3006,Z7134,Z3006,Z3006⟩,⟨Z3875,(R (R Z7778 u105 105) u119 119),Z3875,Z3875⟩⟩,⟨⟨(R u32 Z1212 32),Z5476,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2139,(R (R Z6652 u105 105) u125 125),Z2139,Z2139⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7378 u75 75) u105 105) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4757⟩⟩,⟨⟨⟨Z336,Z4995,Z336,Z336⟩,⟨(R u32 Z1520 32),Z5809,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2385 112),(R Z6851 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3530,(R Z7497 u119 119),Z3530,Z3530⟩⟩,⟨⟨(R Z721 u77 77),Z5164,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6044 u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7025,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3764,(R Z7625 u118 118),Z3764,Z3764⟩⟩,⟨⟨Z1018,Z5319,Z1018,Z1018⟩,⟨(R Z1972 u101 101),Z6364,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z3054,(R (R Z7293 u75 75) u77 77),Z3054,Z3054⟩,⟨Z4093,(R (R Z7822 u105 105) u125 125),Z4093,Z4093⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5560,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2204,(R Z6710 u125 125),Z2204,Z2204⟩,⟨Z3335,(R (R Z7406 u77 77) u118 118),Z3335,Z3335⟩,Z4907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26223 ok26223)
