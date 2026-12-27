import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s30840 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (node (lf 1324087980348211239) (lf 9150548923247225389096) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107132035271) (lf 882795697723179044) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 7305658333195195957270) (lf 15638257831) (lf 15638257831))) (node (node (lf 918820095555379332) (lf 5829873768000938803216) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 61026049777679) (lf 9371909859828724056118) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 1157555959674814538) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 1071946878650040356) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136316053) (lf 8043492070646436053020) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639529) (lf 9372063014101892137072) (lf 8120639529) (lf 8120639529)) (node (lf 1745093) (lf 7305793433487435923464) (lf 1745093) (lf 1745093)) (node (lf 16712016089) (lf 891820486278299716) (lf 16712016089) (lf 16712016089))) (node (node (lf 981886983952621714) (lf 8043591150937750011934) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 466993) (lf 1157536164438687758) (lf 466993) (lf 466993)) (node (lf 14832803997) (lf 738668412133474318) (lf 14832803997) (lf 14832803997)) (lf 3457297))) (node (node (node (lf 581641) (lf 3375457) (lf 581641) (lf 581641)) (node (lf 89464347826477860678565896) (lf 7600869301964008489006) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1663051) (lf 1157536166049300518) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 8707745990788493377558) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95668115996815) (lf 8855220860888101011472) (lf 95668115996815) (lf 95668115996815)) (node (lf 3288703017) (lf 9150566947541339553850) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491847) (lf 141303217045614) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773452495) (lf 882796790993535014) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 47832447049751) (lf 6862999529118679597084) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107355) (lf 725164211529007112) (lf 12685107355) (lf 12685107355)) (node (lf 8120901719) (lf 6051207673089068548108) (lf 8120901719) (lf 8120901719)) (node (lf 1135045110511911098) (lf 1126030756914577518) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 17044242358287) (lf 7600959365160463040542) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105521) (lf 747686058761961492) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 8707754993589701623822) (lf 14967070879) (lf 14967070879)) (lf 3490077))) (node (node (node (lf 110510650499205) (lf 3342703) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118005452542083208) (lf 9150548926545760272430) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 42336231399437) (lf 141300532297778) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 738675004639838234) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849055752) (lf 6862891440528599253016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 32439284441139) (lf 9372026963314640552008) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 6051207670890045292552) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107241) (lf 909818392113397798) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13745439023113) (lf 9371783744745506291740) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 1157506477490077708) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 747674511876603916) (lf 16711884953) (lf 16711884953)) (lf 115457138711704186634616894)) (node (node (lf 8191210140627843104918) (lf 9150666011339979096094) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 747686058896179222) (lf 117111747289221) (lf 117111747289221)) (node (lf 106390194915959185433296928) (lf 675621315885056020) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457321))) (node (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068316686594672459788) (lf 9372080995515052818484) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130306155323589) (lf 1071964474259128388) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 909811795043631130) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 8043618169236979400728) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 9150548944137946316878) (lf 65424633258007) (lf 65424633258007)) (node (lf 14631485652) (lf 747672308289945608) (lf 14631485652) (lf 14631485652)) (node (lf 138555109966036) (lf 1062958370958917682) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 50031738724379) (lf 9372062967922403770396) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341855) (lf 1125988426924900364) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029609626) (lf 666610818095415310) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3252619)) (node (node (lf 160532187643941) (lf 8855274917277769089064) (lf 160532187643941) (lf 160532187643941)) (node (lf 126458200129735) (lf 1157515274522755098) (lf 126458200129735) (lf 126458200129735)) (node (lf 1892581) (lf 9224443974938138624020) (lf 1892581) (lf 1892581)) (lf 3522871)))) (node (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 9372026945722454507560) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1157554857613033508) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071984270166769830) (lf 8781397859094644441110) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 7527046286980976582788) (lf 9371648630159615164432) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702671) (lf 9372026953419035902006) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300615) (lf 1157562556744679498) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648379043718479918) (lf 8707745998485074772004) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 117110136283269) (lf 9371657643955939688476) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639129) (lf 88520082333708) (lf 12416639129) (lf 12416639129)) (node (lf 14295802005) (lf 891787500929466376) (lf 14295802005) (lf 14295802005)) (node (lf 69827377979483) (lf 909835984299442246) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 51129237069845) (lf 8043600158137004769310) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564857) (lf 1157554856136638478) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 882783596854001678) (lf 6376087639) (lf 6376087639)) (lf 3277077))) (node (node (node (lf 319511) (lf 3490145) (lf 319511) (lf 319511)) (node (lf 128104447402149) (lf 9371765740242601426990) (lf 128104447402149) (lf 128104447402149)) (node (lf 181425459019851) (lf 1157552658723962918) (lf 181425459019851) (lf 181425459019851)) (node (lf 136904835670185) (lf 7453376400973216923670) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113261375897743) (lf 7600959357463881646096) (lf 113261375897743) (lf 113261375897743)) (node (lf 7583703081) (lf 9372026955618059157562) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297862) (lf 141304022384758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762366017742) (lf 1062940778772709414) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 100615985504407) (lf 7527091322972686172188) (lf 100615985504407) (lf 100615985504407)) (node (lf 1126004373065261210) (lf 88519813251080) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901705) (lf 675616917838544908) (lf 8120901705) (lf 8120901705)) (lf 14020102025499227553852)) (node (node (lf 52228882915343) (lf 8043699237328807100446) (lf 52228882915343) (lf 52228882915343)) (node (lf 46734412161093) (lf 891801246838079508) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587343) (lf 1044913186795225102) (lf 17114587343) (lf 17114587343)) (lf 3490079))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (node (lf 15772016813) (lf 9298276001523035996206) (lf 15772016813) (lf 15772016813)) (node (lf 100344237589254090412032012) (lf 141302814277682) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925323) (lf 747682208457998362) (lf 1925323) (lf 1925323))) (node (node (lf 114908697059465) (lf 6862900447727854010392) (lf 114908697059465) (lf 114908697059465)) (node (lf 29140480991253) (lf 9298086866831360507980) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448465) (lf 7305586267904576503816) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464106941382832) (lf 1071947978699030566) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84628054252200188107194376) (lf 8043699236229295472668) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 738678858970333196) (lf 16980091061) (lf 16980091061)) (node (lf 52232909840411) (lf 1044912086343630860) (lf 52232909840411) (lf 52232909840411)) (lf 1153061708313116862)) (node (node (lf 270367) (lf 7527046293573482151976) (lf 270367) (lf 270367)) (node (lf 954875284611965060) (lf 882794047717539862) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2105567) (lf 747678905359712276) (lf 2105567) (lf 2105567)) (lf 3506477))) (node (node (node (lf 1207006484530167821) (lf 3441021) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879686285) (lf 8855337975369133785142) (lf 11879686285) (lf 11879686285)) (node (lf 8707854109071898132676) (lf 1126007669787672644) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 1125984577426210842) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801187861) (lf 9372062965723380514840) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 9372026966613175435342) (lf 105015642742935) (lf 105015642742935)) (node (lf 14631485586) (lf 8707610875103090622472) (lf 14631485586) (lf 14631485586)) (node (lf 138553767657652) (lf 1044946171204288562) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 102815008792731) (lf 6862963501421172195358) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 725162012908371982) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 675618012786769934) (lf 6241869853) (lf 6241869853)) (lf 3449251)) (node (node (lf 125905692598437) (lf 7896107275837910876200) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 1157532866709061658) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 693636809342795798) (lf 15906709733) (lf 15906709733)) (lf 3408193)))) (node (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 126456052433063) (lf 9371765739143089799212) (lf 126456052433063) (lf 126456052433063)) (node (lf 119310502109321) (lf 1157562554194542628) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 891795194289471510) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789811215) (lf 7379409277394614468624) (lf 43432789811215) (lf 43432789811215)) (node (lf 11745419407) (lf 8043681238323460374586) (lf 11745419407) (lf 11745419407)) (node (lf 114912858267791) (lf 1126027460996972648) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735783) (lf 891802894092255268) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230220957683957892) (lf 6862963500321660567580) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 141303082745889) (lf 16711622837) (lf 16711622837)) (node (lf 65426780905495) (lf 1071931486024613896) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243499579) (lf 1126008766682021958) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280084) (lf 7600896314765679738910) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548473) (lf 88520216461326) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 1062927584633176078) (lf 8523604055) (lf 8523604055)) (lf 3408153))) (node (node (node (lf 1677860873) (lf 3178861) (lf 1677860873) (lf 1677860873)) (node (lf 128104447402121) (lf 9150485876150976970798) (lf 128104447402121) (lf 128104447402121)) (node (lf 129207314800843) (lf 1157555957258895398) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150634525732254580904) (lf 891795197510860822) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44531361898509) (lf 9371864802941729341456) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879702673) (lf 9371864833728054919240) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125265038) (lf 5534662808028219293704) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762097385646) (lf 882796794349125670) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 118208171532435) (lf 7379535384781250838556) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107771) (lf 1044923633363648520) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 738667308058443788) (lf 14564384969) (lf 14564384969)) (lf 16980599021)) (node (node (lf 86440483642843358226989070) (lf 9150512888952648220702) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 178126521466949) (lf 1071945231933227028) (lf 178126521466949) (lf 178126521466949)) (node (lf 778329) (lf 6051207677487115059220) (lf 778329) (lf 778329)) (lf 3260709))) (node (node (node (lf 756688309946753156) (lf 3375481) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 128655344124076) (lf 7896026217641687826484) (lf 128655344124076) (lf 128655344124076)) (node (lf 130306155323595) (lf 141303216980018) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722466349) (lf 1044919782925025306) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252850312) (lf 7527046284777389129752) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12148056213) (lf 9371927886321861476428) (lf 12148056213) (lf 12148056213)) (node (lf 16174948553) (lf 693629117324804104) (lf 16174948553) (lf 16174948553)) (node (lf 1007667) (lf 909834881834975282) (lf 1007667) (lf 1007667))) (node (node (lf 119307280507017) (lf 9371873816738053865500) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341815) (lf 88520081686540) (lf 4228341815) (lf 4228341815)) (node (lf 14832853147) (lf 882782500697964556) (lf 14832853147) (lf 14832853147)) (lf 1056889)) (node (node (lf 1319071) (lf 7527082322370501181480) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 1044923634303172630) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 1071938082557018132) (lf 2105565) (lf 2105565)) (lf 3195187))) (node (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218149) (lf 9150503894947532996662) (lf 15906218149) (lf 15906218149)) (node (lf 8707854107422429315212) (lf 1157554859894734918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 8707610890496253411364) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86321931657363) (lf 6420178592157042720796) (lf 86321931657363) (lf 86321931657363)) (node (lf 101167352037526) (lf 9372081013107238862932) (lf 101167352037526) (lf 101167352037526)) (node (lf 1531274456747122708) (lf 882780298319118344) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 69827109511255) (lf 1126010965704917042) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073885339) (lf 6862972508620426952734) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226783) (lf 747686058359308302) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 8559964868217642598414) (lf 6241755165) (lf 6241755165)) (lf 3383707)) (node (node (lf 125906229502117) (lf 8855355982071061905448) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 1071945232335880218) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941733) (lf 6125057705276382412822) (lf 1941733) (lf 1941733)) (lf 3522881)))) (node (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 9298077842039919706156) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 1157532867514368038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 1071939182068645910) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43433863667727) (lf 6715371526736136437776) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105872015) (lf 8043708259921224646714) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 141303082827884) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735727) (lf 1044925281423130660) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 30238650343447) (lf 6862972507520915324956) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 725157614459142152) (lf 1531963) (lf 1531963)) (node (lf 14967038151) (lf 7305550241306580729868) (lf 14967038151) (lf 14967038151)) (node (lf 1144052860663447770) (lf 9224444004624952574026) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 8117288054694580748428) (lf 8855274911780210950174) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1515697) (lf 725162013311025172) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 7305793436785970806798) (lf 8523603999) (lf 8523603999)) (lf 3522841))) (node (node (node (lf 40134926016521) (lf 3162479) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 7896134300734210031662) (lf 128104447385737) (lf 128104447385737)) (node (lf 128657491853515) (lf 1157562554328760358) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846266603) (lf 1044917584841736214) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361882121) (lf 9298275985030361579536) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174686381) (lf 9371900862525073948744) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 639585921796259848) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991999184944) (lf 891803993603883046) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 963857191877664914) (lf 8043618171436002656284) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107757) (lf 88519813808136) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 7305658327697637818380) (lf 16711885013) (lf 16711885013)) (lf 9445872513899808129212)) (node (node (lf 87421577519247) (lf 8855419026968287068190) (lf 87421577519247) (lf 87421577519247)) (node (lf 125908377215173) (lf 725164212468531222) (lf 125908377215173) (lf 125908377215173)) (node (lf 729169) (lf 7453160227091591118868) (lf 729169) (lf 729169)) (lf 3211559))) (node (node (node (lf 900812294652559497) (lf 3473785) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1417261) (lf 8043618184630142189620) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1157533969039278148) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639378441399271468) (lf 1125984577425653786) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1220755) (lf 7379517368183718068248) (lf 1220755) (lf 1220755)) (node (lf 34638307680279) (lf 9298276018015710412876) (lf 34638307680279) (lf 34638307680279)) (node (lf 14698602709) (lf 8560027915313891016712) (lf 14698602709) (lf 14698602709)) (node (lf 16980418773) (lf 107760058925106) (lf 16980418773) (lf 16980418773))) (node (node (lf 7969822190145161560200) (lf 9150566931048665137180) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228309023) (lf 909815644810723340) (lf 4228309023) (lf 4228309023)) (node (lf 16846119115) (lf 1125976880844816396) (lf 16846119115) (lf 16846119115)) (lf 2105593)) (node (node (lf 1351717) (lf 9150404808059149271080) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 88520753332246) (lf 127008023060679) (lf 127008023060679)) (node (lf 1777825) (lf 891794097999233044) (lf 1777825) (lf 1777825)) (lf 3326259))) (node (node (node (lf 112710479093893) (lf 3473791) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 9371873831031705026614) (lf 130304007577741) (lf 130304007577741)) (node (lf 43435743043599) (lf 1126008769299300422) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007367613317292) (lf 891802890870865956) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108525670547) (lf 7526983236581629083676) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639543) (lf 9372081014206750490710) (lf 8120639543) (lf 8120639543)) (node (lf 14564368533) (lf 1062924286098292744) (lf 14564368533) (lf 14564368533)) (node (lf 2039929) (lf 129750291808306) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 8855220868584682405918) (lf 120409073868947) (lf 120409073868947)) (node (lf 516153) (lf 882794047180668942) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 9224047654872394416142) (lf 16980353243) (lf 16980353243)) (lf 3326221)) (node (node (lf 1026919682631049348) (lf 8855364989270316662824) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912455614661) (lf 1157562553523453978) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876133) (lf 8560027923010472411158) (lf 1876133) (lf 1876133)) (lf 3227973))))) (node (node (node (node (node (lf 1196164) (lf 3162443) (lf 1196164) (lf 1196164)) (node (lf 100617059377319) (lf 9150566937645734903848) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 891802896977936420) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 7453232285785140805654) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401540) (lf 6641530507245635469328) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61027123585039) (lf 9298140897932261146678) (lf 61027123585039) (lf 61027123585039)) (node (lf 61029271330831) (lf 111061479899210) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826438094895) (lf 90167872733220) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99516339626117) (lf 8855148809891132719132) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639513) (lf 9372081028500401651824) (lf 8120639513) (lf 8120639513)) (node (lf 14295802005) (lf 882780301674709000) (lf 14295802005) (lf 14295802005)) (node (lf 1153058409375531192) (lf 909834884787814468) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1286173) (lf 8855247890182446678046) (lf 1286173) (lf 1286173)) (node (lf 1056825) (lf 1044923633766301710) (lf 1056825) (lf 1056825)) (node (lf 16980353229) (lf 747675606824828942) (lf 16980353229) (lf 16980353229)) (lf 3490065))) (node (node (node (lf 188431) (lf 3408225) (lf 188431) (lf 188431)) (node (lf 97318121824421) (lf 7600878309163263246382) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486237360290627659) (lf 1044926379994693665) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136905372803273) (lf 8781532967083465801750) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113260302041231) (lf 7379517363785671557136) (lf 113260302041231) (lf 113260302041231)) (node (lf 3288702993) (lf 9298140900131284402234) (lf 3288702993) (lf 3288702993)) (node (lf 122609439662223) (lf 1126030759531855982) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773452463) (lf 891803990382493734) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87421443301523) (lf 7527082315773431414812) (lf 87421443301523) (lf 87421443301523)) (node (lf 16845873339) (lf 1157509775756574728) (lf 16845873339) (lf 16845873339)) (node (lf 5973401625) (lf 6124994649384040972300) (lf 5973401625) (lf 5973401625)) (lf 1144052309766652090)) (node (node (lf 34636696870935) (lf 8043681222930297585694) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105505) (lf 1157516373631746068) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 891790799464349710) (lf 14967038159) (lf 14967038159)) (lf 3359007))) (node (node (node (lf 92919001325701) (lf 3408241) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034123400) (lf 9371909855430677545006) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551710733) (lf 111061479538738) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958123) (lf 738675009203240986) (lf 1958123) (lf 1958123))) (node (node (lf 79724190736521) (lf 8043483061248158040088) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691421747) (lf 9298276015816687157320) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 6124994647185017716744) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107210014928) (lf 8707908129171172032550) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 84626873552489231146975240) (lf 8043681221830785957916) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091067) (lf 725162012774154252) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 882782497342373900) (lf 1794139) (lf 1794139)) (lf 115457138711704186097745982)) (node (node (lf 8191210140627843104910) (lf 9298239963929923944478) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840311429) (lf 1157516373765963798) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827037) (lf 693635714394570772) (lf 1827037) (lf 1827037)) (lf 3375405))) (node (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532865974057410572) (lf 8043618185729653817398) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912724033677) (lf 1157555959272161348) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091597) (lf 1044919783864991770) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 29139004497941) (lf 9371846792941266337816) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633159703) (lf 9371909873022863589454) (lf 65424633159703) (lf 65424633159703)) (node (lf 119861130461330) (lf 7231871349203642138632) (lf 119861130461330) (lf 119861130461330)) (node (lf 138555109966004) (lf 1071965570347876402) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 50031738740763) (lf 9372080982320913285148) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325111) (lf 1157562552583929868) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 5682272792713718054926) (lf 6241869909) (lf 6241869909)) (lf 3318163)) (node (node (lf 160532187676709) (lf 9150422822457658785832) (lf 160532187676709) (lf 160532187676709)) (node (lf 126458200178887) (lf 1157516374034399258) (lf 126458200178887) (lf 126458200178887)) (node (lf 1925349) (lf 1125981278891327508) (lf 1925349) (lf 1925349)) (lf 3359035)))) (node (node (node (node (lf 13221568645) (lf 3293515) (lf 13221568645) (lf 13221568645)) (node (lf 100067236446375) (lf 9298275998224501112872) (lf 100067236446375) (lf 100067236446375)) (node (lf 128107132035269) (lf 90170758971428) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 747680009434742806) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 6198817656675055681552) (lf 1171471) (lf 1171471)) (node (lf 16040468655) (lf 9298276005921082507318) (lf 16040468655) (lf 16040468655)) (node (lf 131405666967755) (lf 1157554862176436328) (lf 131405666967755) (lf 131405666967755)) (node (lf 1648386740299874350) (lf 8781532974780047196196) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7822122132367603810436) (lf 6862945485923151052828) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622839) (lf 88520216551438) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 909801899438981128) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 1044943973120802886) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 33537051025421) (lf 9371765731446508404766) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 1071945231530573838) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 891790796242960398) (lf 6376087631) (lf 6376087631)) (lf 3293461))) (node (node (node (lf 581655) (lf 3514795) (lf 581655) (lf 581655)) (node (lf 97318121824393) (lf 8043618181331607306286) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410416455883) (lf 1062940782329954342) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579048063176) (lf 8560181045397803286550) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187857) (lf 8043681215233716191248) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 9372062984415078187066) (lf 7583703057) (lf 7583703057)) (node (lf 8191291231262545068174) (lf 6124949611188743929864) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017710) (lf 1071947978161668134) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118208171548823) (lf 8043600157037493141532) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124085) (lf 1157532865501102088) (lf 4094124085) (lf 4094124085)) (node (lf 5973286937) (lf 693631311784656908) (lf 5973286937) (lf 5973286937)) (lf 14020102025499227422780)) (node (node (lf 52231030431771) (lf 9371864810638310735902) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463857270853) (lf 909815645347594260) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14966972575) (lf 1062927585304739854) (lf 14966972575) (lf 14966972575)) (lf 3178789))) (node (node (node (lf 110511187435657) (lf 3506545) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772115117) (lf 9372062977818008420398) (lf 15772115117) (lf 15772115117)) (node (lf 100344827939109294114947084) (lf 129753177489458) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 882790193923768346) (lf 1941613) (lf 1941613))) (node (node (lf 114908697043081) (lf 8043492068447412797464) (lf 114908697043081) (lf 114908697043081)) (node (lf 11363464596172608667668) (lf 8855392030659290234956) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027432137) (lf 675614718815289352) (lf 14027432137) (lf 14027432137)) (node (lf 9445818463007429755056) (lf 9224443984833743274022) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84122774184073) (lf 8855355975473992138780) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 1157515273583230988) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1071933684510507020) (lf 67626072629275) (lf 67626072629275)) (lf 2105473)) (node (node (lf 270365) (lf 7379481348182792060968) (lf 270365) (lf 270365)) (node (lf 1026932878649892996) (lf 1157532866440626198) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1826977) (lf 8560036929110215540756) (lf 1826977) (lf 1826977)) (lf 3522861))) (node (node (node (lf 86321394720901) (lf 3473789) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906250925) (lf 9150485880549023481910) (lf 15906250925) (lf 15906250925)) (node (lf 8117504253868195217548) (lf 1157562556342026308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 747687701452734500) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1243022086335823893) (lf 9372080980121890029592) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 855785096552431766) (lf 9298276019115222040654) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1744981) (lf 8781397851398063046664) (lf 1744981) (lf 1744981)) (node (lf 1135043460841767092) (lf 1062960569982206002) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 120407194837147) (lf 7527046288075924013086) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 725164211931660302) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 7231799294908138962958) (lf 8389369941) (lf 8389369941)) (lf 3482023)) (node (node (lf 99517145063557) (lf 8043681228427855724584) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 1157536165243994138) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908965) (lf 7305604289999667413014) (lf 1908965) (lf 1908965)) (lf 3440961)))) (node (node (node (node (lf 11074183301) (lf 3490125) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 8043618180232095678508) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 91270270042150) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 909809593067388950) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863553039) (lf 8043492064049366286352) (lf 43433863553039) (lf 43433863553039)) (node (lf 16040452263) (lf 8855337977568157040698) (lf 16040452263) (lf 16040452263)) (node (lf 131405666967695) (lf 1157562558757945448) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 9224263839749136498724) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7822230220957885309060) (lf 8043555121041219354652) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416524441) (lf 137449759055994) (lf 12416524441) (lf 12416524441)) (node (lf 14564384967) (lf 1125974681821560840) (lf 14564384967) (lf 14564384967)) (node (lf 140204713140459) (lf 1044946172144058442) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 85837127663781805736280076) (lf 7822257243650597011486) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 141296774594574) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 1071934784022134798) (lf 6376054815) (lf 6376054815)) (lf 3424537))) (node (node (node (lf 4899086345) (lf 3244397) (lf 4899086345) (lf 4899086345)) (node (lf 97318121808009) (lf 8855355985369596788782) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053962173398221003) (lf 91270270599206) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9150666052579047833768) (lf 9224263832052555104278) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 26939175854089) (lf 8855364976076177129488) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686383) (lf 8855365006862502707272) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092016033906830) (lf 6124958618387998687240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372022478413690945710) (lf 7453376409769309945894) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 118209782145171) (lf 7527109337371195686940) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 1157552656710696968) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 738667312621846540) (lf 16711885015) (lf 16711885015)) (lf 16980599005)) (node (node (lf 86441664234464075638292494) (lf 9371873817837565493278) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 117111747322053) (lf 1157555956050935828) (lf 117111747322053) (lf 117111747322053)) (node (lf 778321) (lf 6124994653782087483412) (lf 778321) (lf 778321)) (lf 3309861))) (node (node (node (lf 900803498022609028) (lf 3408249) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 15704899756) (lf 8855256909476329340980) (lf 15704899756) (lf 15704899756)) (node (lf 114912724082829) (lf 17247944754) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 1062934181702942746) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674638256168252833928) (lf 7600842268271616311320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846777897163456660) (lf 9150666036628746534988) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027399313) (lf 6125057697579801018376) (lf 14027399313) (lf 14027399313)) (node (lf 16980582613) (lf 1044942872669356082) (lf 16980582613) (lf 16980582613))) (node (node (lf 6789122479188201341064) (lf 8043735265026314502172) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228341807) (lf 141296639819788) (lf 4228341807) (lf 4228341807)) (node (lf 14967070923) (lf 891789699952721932) (lf 14967070923) (lf 14967070923)) (lf 1056881)) (node (node (lf 1319069) (lf 7379517376979811090472) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 1157552657650221078) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810593) (lf 81371779710996) (lf 1810593) (lf 1810593)) (lf 3227955))) (node (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (node (lf 12684992653) (lf 9371864823832450269238) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898083468) (lf 1157555959406379078) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 8781397866791225835556) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516071190675) (lf 6641539521041959993372) (lf 99516071190675) (lf 99516071190675)) (node (lf 855785096552431766) (lf 9150666042126304673878) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12544200349672429617172) (lf 891787497708077064) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 69827109511223) (lf 1071984262045827122) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 102815008776339) (lf 7379481342685233922078) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325167) (lf 1157516373229092878) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 8707538820807587446798) (lf 8389369885) (lf 8389369885)) (lf 3178765)) (node (node (lf 1026919682631073957) (lf 9298077839840896450600) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259970569) (lf 88521021767706) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 738672805616582678) (lf 15906676933) (lf 15906676933)) (lf 3547567)))) (node (node (node (node (lf 122889) (lf 3424597) (lf 122889) (lf 122889)) (node (lf 57728185999397) (lf 9371864818334892130348) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 891803996489564198) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 82471291338774) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96217938927759) (lf 9371720687753653223440) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 8043735281518988918842) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491851) (lf 1126029660020228204) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191861423) (lf 1062939679932645412) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 47830836387863) (lf 7600842270470639566876) (lf 47830836387863) (lf 47830836387863)) (node (lf 33539064487963) (lf 725160912994074632) (lf 33539064487963) (lf 33539064487963)) (node (lf 14967038103) (lf 8559928838321111941132) (lf 14967038103) (lf 14967038103)) (node (lf 1144052860663447738) (lf 1126010965705277514) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 8117414157133615939732) (lf 9150422816960100646942) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515681) (lf 1157507577538592788) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 882783600209592334) (lf 14967070935) (lf 14967070935)) (lf 3277083))) (node (node (node (lf 40134926082057) (lf 3211631) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 8855364992568851546158) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128657491869899) (lf 107762944606258) (lf 128657491869899) (lf 128657491869899)) (node (lf 15906726091) (lf 1062931983351250966) (lf 15906726091) (lf 15906726091))) (node (node (lf 82208726765350394861289480) (lf 9372080975723843518480) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879653521) (lf 8855401035659521736776) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 6124985639985762959368) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991998988336) (lf 9224263840848648126502) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 963870386017198226) (lf 8855274910680699322396) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107741) (lf 1125988426656464904) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 8560036924712169029644) (lf 14564368537) (lf 14564368537)) (lf 2089087)) (node (node (lf 122606218043535) (lf 9150566932148176764958) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111478853765) (lf 1157509776696098838) (lf 117111478853765) (lf 117111478853765)) (node (lf 1056857) (lf 8559964871516177481748) (lf 1056857) (lf 1056857)) (lf 3309863))) (node (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 8855355988668131672116) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629963) (lf 909834887673495620) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057873101) (lf 882790197279359002) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10403111059) (lf 7527091320773662916632) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161715) (lf 9372062994310682837068) (lf 65425170161715) (lf 65425170161715)) (node (lf 14430150803) (lf 8707601867903835865096) (lf 14430150803) (lf 14430150803)) (node (lf 16980418741) (lf 1126007667169984562) (lf 16980418741) (lf 16980418741))) (node (node (lf 1269787) (lf 9298140883638609985564) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 1157552656979132428) (lf 8523341879) (lf 8523341879)) (node (lf 14698504347) (lf 5534689832924518449166) (lf 14698504347) (lf 14698504347)) (lf 2105585)) (node (node (lf 29140078370853) (lf 9371765736944066543656) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 141297311465494) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105553) (lf 909808496508747796) (lf 2105553) (lf 2105553)) (lf 3391797))) (node (node (node (lf 112711552835717) (lf 3506559) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 9371900852629469298742) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271330891) (lf 1157562556476244038) (lf 61029271330891) (lf 61029271330891)) (node (lf 1957999) (lf 909817289648783396) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 7600770212876601507868) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639449) (lf 9372026973210245202010) (lf 3825639449) (lf 3825639449)) (node (lf 14832804037) (lf 1071931485487251464) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259286072) (lf 1126029657402867762) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 981871590655615122) (lf 6715425577628246376478) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516145) (lf 1157532865903755278) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 693632411296284686) (lf 14832853149) (lf 14832853149)) (lf 3375377)) (node (node (lf 1368103) (lf 9150512894450206359592) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 747687708901818404) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 738672810179985430) (lf 15369543845) (lf 15369543845)) (lf 3293509))))) (node (node (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (node (lf 127005338443943) (lf 9150666016837537234984) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906183) (lf 1044925284308811812) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 8560036930209727168534) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453732493) (lf 6862891436130552741904) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 91277957943850287122137102) (lf 9371927874227233570870) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100948774286038799349235726) (lf 141300801126474) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648386740367253582) (lf 1125990074983792676) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 117108525670533) (lf 9150296715071022415900) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639157) (lf 9372081032898448162936) (lf 12416639157) (lf 12416639157)) (node (lf 1745045) (lf 7453376393276635529224) (lf 1745045) (lf 1745045)) (node (lf 2056315) (lf 1044942873609175108) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 7527091324072197799966) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788214909369626001440) (lf 1157552657113350158) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 7453232281387094294542) (lf 14832738461) (lf 14832738461)) (lf 3522833))) (node (node (node (lf 319503) (lf 3440993) (lf 319503) (lf 319503)) (node (lf 101716168335525) (lf 7896026214343152943150) (lf 101716168335525) (lf 101716168335525)) (node (lf 181424653697099) (lf 1044926383820439590) (lf 181424653697099) (lf 181424653697099)) (node (lf 136905372803241) (lf 882787998256103446) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113261375783055) (lf 9371765723749927010320) (lf 113261375783055) (lf 113261375783055)) (node (lf 7583703085) (lf 9371927876426256826426) (lf 7583703085) (lf 7583703085)) (node (lf 131405532684431) (lf 1157562559160598638) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407143362735) (lf 909818389160411174) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 100615582834835) (lf 8043591149838238384156) (lf 100615582834835) (lf 100615582834835)) (node (lf 16845889723) (lf 738678858701897736) (lf 16845889723) (lf 16845889723)) (node (lf 8120901717) (lf 675616913275142156) (lf 8120901717) (lf 8120901717)) (lf 2072701)) (node (node (lf 52228882915351) (lf 9150485867354883948574) (lf 52228882915351) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 141297176690708) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 909805197973864462) (lf 17114587351) (lf 17114587351)) (lf 3408159))) (node (node (node (lf 110511187370117) (lf 3441009) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034107016) (lf 9150666020136072118318) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928820162629) (lf 141300800766002) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250187) (lf 747682203894595610) (lf 16846250187) (lf 16846250187))) (node (node (lf 97316511015053) (lf 9371648634557661675544) (lf 97316511015053) (lf 97316511015053)) (node (lf 1378133375436881971) (lf 9372062992111659581512) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448521) (lf 675614714251886600) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107210014896) (lf 1044926380934758438) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84628054252200188107210772) (lf 8855337961075482624028) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058221) (lf 1157507577001721868) (lf 12685058221) (lf 12685058221)) (node (lf 51133398212635) (lf 891789696731332620) (lf 51133398212635) (lf 51133398212635)) (lf 1153061709118423230)) (node (node (lf 8191210140627843072142) (lf 9372026940224896368670) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377182341) (lf 88520752775190) (lf 125908377182341) (lf 125908377182341)) (node (lf 1827033) (lf 6125057704176870785044) (lf 1827033) (lf 1827033)) (lf 3391789))) (node (node (node (lf 1207006483456327693) (lf 3391869) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 90673421238059478307602444) (lf 9297996782744185028662) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 107762945015876) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 1062934182374506522) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46731190542357) (lf 9371864807339775852568) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 9150666037728258162766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14363033746) (lf 7305658325498614562824) (lf 14363033746) (lf 14363033746)) (node (lf 138555109834932) (lf 108859570569266) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 1270046982769180699) (lf 6862945487022662680606) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325103) (lf 725160913396727822) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 6051207674188580175886) (lf 6241869901) (lf 6241869901)) (lf 3350935)) (node (node (lf 99517413531813) (lf 9371783751342576058408) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 88521021210650) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 6051225692985136201750) (lf 1925351) (lf 1925351)) (lf 3350935)))) (node (node (node (node (lf 10000375941) (lf 3342667) (lf 10000375941) (lf 10000375941)) (node (lf 126455515512999) (lf 9372062974519473537064) (lf 126455515512999) (lf 126455515512999)) (node (lf 114912455598217) (lf 141298250989604) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 9224119716864478986262) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2080514063) (lf 6346391609265000529936) (lf 2080514063) (lf 2080514063)) (node (lf 97318524477583) (lf 9372062982216054931510) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 1157555961688080488) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090831) (lf 882795694837497892) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7822230220957885309074) (lf 8043537106642709839900) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622761) (lf 88520619204628) (lf 12416622761) (lf 12416622761)) (node (lf 52232641372183) (lf 1044909888260341768) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727731871803) (lf 1062958371630317638) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 51129237069837) (lf 7379535385880762466334) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564833) (lf 1071934785297694734) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 909805195020877838) (lf 8523604059) (lf 8523604059)) (lf 3326229))) (node (node (node (lf 581671) (lf 3539297) (lf 581671) (lf 581671)) (node (lf 101716168335497) (lf 7600959373956556062766) (lf 101716168335497) (lf 101716168335497)) (node (lf 129206509478091) (lf 1157554857747251238) (lf 129206509478091) (lf 129206509478091)) (node (lf 9150666052579048063144) (lf 8707754997987748134934) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9346855575561) (lf 9150485859658302554128) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702701) (lf 9372080998813587701818) (lf 11879702701) (lf 11879702701)) (node (lf 8781587041621250719886) (lf 630578717978099720) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8855513644349823500462) (lf 91267384360998) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118209782161559) (lf 8855256896282189807644) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124077) (lf 891801246032773128) (lf 4094124077) (lf 4094124077)) (node (lf 8120901657) (lf 693631316348059660) (lf 8120901657) (lf 8120901657)) (lf 114852675792889672121417788)) (node (node (lf 52228882882575) (lf 8043708244528061857822) (lf 52228882882575) (lf 52228882882575)) (node (lf 178125984563269) (lf 1157552657516003348) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587295) (lf 1071934784559497230) (lf 17114587295) (lf 17114587295)) (lf 3195173))) (node (node (node (lf 110512261177481) (lf 3539313) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772115119) (lf 9372080992216517935150) (lf 15772115119) (lf 15772115119)) (node (lf 100344827939109294114897932) (lf 141303082745906) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 891797393312727066) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6493974569610265067656) (lf 6641584554839210524696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416622757) (lf 9371900864724097204300) (lf 12416622757) (lf 12416622757)) (node (lf 16174948557) (lf 6125012661583527231496) (lf 16174948557) (lf 16174948557)) (node (lf 1007735) (lf 1125991174495977510) (lf 1007735) (lf 1007735))) (node (node (lf 101715094462613) (lf 9371864809538799108124) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091053) (lf 747686058225090572) (lf 16980091053) (lf 16980091053)) (node (lf 14832853195) (lf 76973733199884) (lf 14832853195) (lf 14832853195)) (lf 1056895)) (node (node (lf 270361) (lf 8855220874082240544808) (lf 270361) (lf 270361)) (node (lf 1026937276696404100) (lf 891801246972297238) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1810649) (lf 747678909923115028) (lf 1810649) (lf 1810649)) (lf 3359023))) (node (node (node (lf 95117487743109) (lf 3506557) (lf 95117487743109) (lf 95117487743109)) (node (lf 12684992677) (lf 9371846809433940754486) (lf 12684992677) (lf 12684992677)) (node (lf 8707800064226900869260) (lf 1157536168196784198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 7231871364596804927524) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1243039680132481045) (lf 6198817663272125448220) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 104465954168998) (lf 9372062995410194464846) (lf 104465954168998) (lf 104465954168998)) (node (lf 48933972254741) (lf 747672312853348360) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 1071967769371164722) (lf 8523817079) (lf 8523817079))) (node (node (lf 102814874558611) (lf 8043555122140730982430) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292319) (lf 1157509776159227918) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 7305586271203111387150) (lf 6241820701) (lf 6241820701)) (lf 3514795)) (node (node (lf 125905424130181) (lf 8855337967672552390696) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259986953) (lf 1157552657918656538) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 8559982887014198624278) (lf 15638241477) (lf 15638241477)) (lf 3473729)))) (node (node (node (node (lf 13221666949) (lf 3359055) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 8855355984270085161004) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 141298384650278) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621357445551554600) (lf 1044917583901769750) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 3154370575) (lf 8855148803294062952464) (lf 3154370575) (lf 3154370575)) (node (lf 12819226767) (lf 8043699252721969889338) (lf 12819226767) (lf 12819226767)) (node (lf 122609439695047) (lf 1071986464491683948) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192058031) (lf 8560199067492894195748) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 9297933718055750565916) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 725156514947497992) (lf 16711622825) (lf 16711622825)) (node (lf 14564384919) (lf 5534662810227242549260) (lf 14564384919) (lf 14564384919)) (node (lf 139105067163867) (lf 1062960570653573194) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 85837127663781805736230924) (lf 7896044219945569435678) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548449) (lf 1125988427059118094) (lf 1548449) (lf 1548449)) (node (lf 8523604047) (lf 78073244827662) (lf 8523604047) (lf 8523604047)) (lf 3473689))) (node (node (node (lf 22541666230281) (lf 3309933) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168319113) (lf 9298077843139431333934) (lf 101716168319113) (lf 101716168319113)) (node (lf 119860593524939) (lf 141298385207334) (lf 119860593524939) (lf 119860593524939)) (node (lf 9150666052578913616040) (lf 909809596020375574) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44531361898505) (lf 9150512881256066826256) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879686313) (lf 9150512912042392404040) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 639585917232857096) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 8707755006783841157158) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782210711) (lf 7600896313666168111132) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 1157554855733985288) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 747674507313201164) (lf 14564384921) (lf 14564384921)) (lf 16980598973)) (node (node (lf 86441664369572614550798358) (lf 8043735266125826129950) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125907840344261) (lf 141297177247764) (lf 125907840344261) (lf 125907840344261)) (node (lf 761945) (lf 675621311321653268) (lf 761945) (lf 761945)) (lf 3326245))) (node (node (node (lf 900812294115631236) (lf 3424633) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 15704998060) (lf 9297978767246163886132) (lf 15704998060) (lf 15704998060)) (node (lf 121509793849541) (lf 137449758998578) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639378441600868428) (lf 1071941381091901466) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 10134659219) (lf 6715425574329711493144) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9298239989218691383372) (lf 1499191) (lf 1499191)) (node (lf 16174948497) (lf 738665109035188232) (lf 16174948497) (lf 16174948497)) (node (lf 16980582581) (lf 1062957271447273522) (lf 16980582581) (lf 16980582581))) (node (node (lf 7969822190145161576596) (lf 8043744272225569259548) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341791) (lf 882794047046451212) (lf 4228341791) (lf 4228341791)) (node (lf 16846151899) (lf 909804098462236684) (lf 16846151899) (lf 16846151899)) (lf 2105599)) (node (node (lf 1319065) (lf 7896026211044618059816) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 1157554856673509398) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 1125981278890770452) (lf 1777873) (lf 1777873)) (lf 3277107))) (node (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906349229) (lf 7896134305132256542774) (lf 15906349229) (lf 15906349229)) (node (lf 1695823) (lf 108862456643654) (lf 1695823) (lf 1695823)) (node (lf 9298240007368015970476) (lf 747687706016137252) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117108257235091) (lf 6862900449926877265948) (lf 117108257235091) (lf 117108257235091)) (node (lf 104465886920854) (lf 9298239994716249522262) (lf 104465886920854) (lf 104465886920854)) (node (lf 14564368581) (lf 909801896485994504) (lf 14564368581) (lf 14564368581)) (node (lf 66528440148023) (lf 127551268519986) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120407194820755) (lf 7600842271570151194654) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325151) (lf 88520215904270) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 8781325797102559870990) (lf 14832853205) (lf 14832853205)) (lf 3244301)) (node (node (lf 1026915284316102788) (lf 9371864816135868874792) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 99135754527527676485877828) (lf 141297579900954) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 7305649325995941199894) (lf 15906676901) (lf 15906676901)) (lf 3178821)))) (node (node (node (node (lf 188425) (lf 3539285) (lf 188425) (lf 188425)) (node (lf 57727112224777) (lf 9372026947921477763116) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 1157533967026012198) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 1125982378402398230) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113811198713999) (lf 7379481334988652527632) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 9371909862027747311674) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 1157562559026380908) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773485263) (lf 1071946879187402788) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 47832447000599) (lf 8043564128240474112028) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624193450011) (lf 1157506477221642248) (lf 67624193450011) (lf 67624193450011)) (node (lf 14430036119) (lf 639588120819515404) (lf 14430036119) (lf 14430036119)) (node (lf 1144052860663316666) (lf 1071984262582747240) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8117414157133615939724) (lf 9297996769550045495326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105529) (lf 738678859507204116) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 7453376396575170412558) (lf 14967070927) (lf 14967070927)) (lf 3391773))) (node (node (node (lf 84122371432581) (lf 3285391) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118009301034123428) (lf 9150512897748741242926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 141300398063666) (lf 1679437) (lf 1679437)) (node (lf 1941739) (lf 1071939182606008342) (lf 1941739) (lf 1941739))) (node (node (lf 82209907429036952849072140) (lf 5829873772398985314328) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686377) (lf 9150548940839411433544) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 7305577260705321746440) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991730552880) (lf 8560199068592405823526) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 963870386419851410) (lf 9150422815860589019164) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107381) (lf 725157614727577612) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 8707610877302113878028) (lf 16711885001) (lf 16711885001)) (lf 69827243729007)) (node (node (lf 7010483411371519295630) (lf 9298140884738121613342) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 125907571875973) (lf 738678859641421846) (lf 125907571875973) (lf 125907571875973)) (node (lf 729121) (lf 8707538824106122330132) (lf 729121) (lf 729121)) (lf 3408169))) (node (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723173) (lf 9371864822732938641460) (lf 59927477723173) (lf 59927477723173)) (node (lf 121509793849485) (lf 1157552660737228868) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057873069) (lf 9224254827052323602458) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237139) (lf 7600878297068635340824) (lf 1237139) (lf 1237139)) (node (lf 30239992635415) (lf 9372081008709192351820) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698586259) (lf 8781388844198808289288) (lf 14698586259) (lf 14698586259)) (node (lf 16980287669) (lf 909835981346619442) (lf 16980287669) (lf 16980287669))) (node (node (lf 32437673631771) (lf 9371927859933582409756) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 1157554856002420748) (lf 4228243487) (lf 4228243487)) (node (lf 16846119067) (lf 666610813532012558) (lf 16846119067) (lf 16846119067)) (lf 3187075)) (node (node (lf 1315079681447624741) (lf 7379535391378320605224) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117661570236615) (lf 1125988427595989014) (lf 117661570236615) (lf 117661570236615)) (node (lf 1712289) (lf 1044916485330108436) (lf 1712289) (lf 1712289)) (lf 3424565))) (node (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 8855401025763917086774) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104534031) (lf 1044946175029739594) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574799) (lf 1044925280483164196) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516071190661) (lf 7822131141761518780444) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639541) (lf 9372081016405773746266) (lf 8120639541) (lf 8120639541)) (node (lf 1810645) (lf 74774709944328) (lf 1810645) (lf 1810645)) (node (lf 113643749955258445145505848) (lf 130849803452466) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 981886983952629915) (lf 6862999530218191224862) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 499769) (lf 891801246435426318) (lf 499769) (lf 499769)) (node (lf 14832804045) (lf 693632415859687438) (lf 14832804045) (lf 14832804045)) (lf 3408145)) (node (node (lf 30239724216359) (lf 9371873823335123632168) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 1157516374705487908) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 747680004871340054) (lf 16040927463) (lf 16040927463)) (lf 3342661))))) (node (node (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 9298239969427482083368) (lf 127005875314855) (lf 127005875314855)) (node (lf 119310502125705) (lf 1157552658589745188) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 8707610882799672016918) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453707908) (lf 8043483056850111528976) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702695) (lf 9150666024534118629430) (lf 11879702695) (lf 11879702695)) (node (lf 100949364644900102929432590) (lf 1126010968322555978) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740367253550) (lf 8560172045895129923620) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 117110136348821) (lf 9297870667660967264284) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639145) (lf 141296371245064) (lf 12416639145) (lf 12416639145)) (node (lf 14564368533) (lf 8707754990291166740488) (lf 14564368533) (lf 14564368533)) (node (lf 8523849851) (lf 1126007667170394180) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537051025429) (lf 7600878300367170224158) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564861) (lf 1062938032275816462) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 747675611388231694) (lf 16980353181) (lf 16980353181)) (lf 3178773))) (node (node (node (lf 581647) (lf 3473761) (lf 581647) (lf 581647)) (node (lf 92919941079177) (lf 9150404811357684154414) (lf 92919941079177) (lf 92919941079177)) (node (lf 181425459003467) (lf 1044926381672955942) (lf 181425459003467) (lf 181425459003467)) (node (lf 132506789159081) (lf 9224254824853300346902) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837191354318991) (lf 8043618164838932889616) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3288670225) (lf 9150666026733141884986) (lf 3288670225) (lf 3288670225)) (node (lf 131406606491791) (lf 137449758998646) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773255855) (lf 1044926379994791974) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118207768879251) (lf 6863008536317934354460) (lf 118207768879251) (lf 118207768879251)) (node (lf 16845856923) (lf 747686057956655112) (lf 16845856923) (lf 16845856923)) (node (lf 5973385241) (lf 7305586270103599759372) (lf 5973385241) (lf 5973385241)) (lf 14020102025499227553884)) (node (node (lf 34636696870927) (lf 7600977379558972555294) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 1157532866306408468) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 9224281842053018107918) (lf 14967038111) (lf 14967038111)) (lf 3473695))) (node (node (node (lf 110512261111941) (lf 3457393) (lf 110512261111941) (lf 110512261111941)) (node (lf 12550791341) (lf 9372026949020989390894) (lf 12550791341) (lf 12550791341)) (node (lf 59928551661581) (lf 127554154201138) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056427) (lf 7305658335394219212826) (lf 2056427) (lf 2056427))) (node (node (lf 97316511015049) (lf 6641539518842936737816) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482805) (lf 9372081006510169096264) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 7231799291609604079624) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107209818288) (lf 1062940779444273190) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84628054252200188107210760) (lf 9371846795140289593372) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 1157509776025010188) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978075) (lf 909804095509250060) (lf 67626206978075) (lf 67626206978075)) (lf 9445881521099197104318)) (node (node (lf 1318945) (lf 9372080983420424912926) (lf 1318945) (lf 1318945)) (node (lf 1026937276964864197) (lf 141297310908438) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1827025) (lf 738671710668357652) (lf 1827025) (lf 1827025)) (lf 3457325))) (node (node (node (lf 1207006484530069517) (lf 3416479) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879686309) (lf 9371783759039157452854) (lf 11879686309) (lf 11879686309)) (node (lf 121509793800333) (lf 141300398473284) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 1071941381629263898) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801155093) (lf 9372026936926361485336) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 9298239990318203011150) (lf 101717107859607) (lf 101717107859607)) (node (lf 14631469202) (lf 8560036922513145774088) (lf 14631469202) (lf 14631469202)) (node (lf 136354744402100) (lf 1126008766681628722) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 87421711769747) (lf 8043537107742221467678) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325087) (lf 1157506477624295438) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 6124994650483552600078) (lf 8389369947) (lf 8389369947)) (lf 3416479)) (node (node (lf 95119098552453) (lf 7600959370658021179432) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453701) (lf 141297579343898) (lf 44535120453701) (lf 44535120453701)) (node (lf 15705358564) (lf 6125012669280108625942) (lf 15705358564) (lf 15705358564)) (lf 3375425)))) (node (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 126456052383911) (lf 9372080988917983051816) (lf 126456052383911) (lf 126456052383911)) (node (lf 128107668906181) (lf 1125990077601628196) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 882787994900512790) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 25840603766799) (lf 6862900443329807499280) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226791) (lf 9372080996614564446262) (lf 12819226791) (lf 12819226791)) (node (lf 131405666967751) (lf 141302814392424) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090799) (lf 8781541981979301953572) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230218758660702340) (lf 9371702679952213475356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 141302814277665) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907479) (lf 1062924286769856520) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523833403) (lf 1071965570885075014) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129237020685) (lf 7527109338470707314718) (lf 51129237020685) (lf 51129237020685)) (node (lf 2105535) (lf 1157555955648282638) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 1044913185855258638) (lf 6376087583) (lf 6376087583)) (lf 3375385))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 8855337970971087274030) (lf 128105521160359) (lf 128105521160359)) (node (lf 129207314784459) (lf 1071947981584711718) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855486620552901755048) (lf 8781541974282720559126) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 26939175854093) (lf 9298077826646756917264) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879702697) (lf 9298077857433082495048) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125297806) (lf 630578722541502472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762365821102) (lf 1125991174495420454) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 100615985488019) (lf 9371765730346996776988) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094124061) (lf 1157533965012746248) (lf 4094124061) (lf 4094124061)) (node (lf 14564384981) (lf 6125057699778824273932) (lf 14564384981) (lf 14564384981)) (lf 14020102025498287898684)) (node (node (lf 52231030431767) (lf 8855364983772758523934) (lf 52231030431767) (lf 52231030431767)) (node (lf 178126521434181) (lf 1157554856539291668) (lf 178126521434181) (lf 178126521434181)) (node (lf 778333) (lf 1125977980356444174) (lf 778333) (lf 778333)) (lf 3227941))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (node (lf 12483674284) (lf 7527091336166825705524) (lf 12483674284) (lf 12483674284)) (node (lf 114912724082885) (lf 130852689133618) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 909811792090644506) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674638256168252850316) (lf 6715371531134182948888) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058213) (lf 9298122895628379537484) (lf 12685058213) (lf 12685058213)) (node (lf 14027432081) (lf 693629112761401352) (lf 14027432081) (lf 14027432081)) (node (lf 974899) (lf 891820483057057842) (lf 974899) (lf 974899))) (node (node (lf 101715094462601) (lf 8043708243428550230044) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091037) (lf 1157516373094875148) (lf 16980091037) (lf 16980091037)) (node (lf 16846135515) (lf 1125976880844259340) (lf 16846135515) (lf 16846135515)) (lf 1056893)) (node (node (lf 270353) (lf 9150368779262130241576) (lf 270353) (lf 270353)) (node (lf 1026937276964839556) (lf 909815645481811990) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1810641) (lf 891794094777843732) (lf 1810641) (lf 1810641)) (lf 3162419))) (node (node (node (lf 112709673787525) (lf 3539325) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611185293) (lf 8855355989767643299894) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898132620) (lf 1157552660871446598) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 7305658340891777351716) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1243039680132513813) (lf 6346391615862070296604) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 104465954168982) (lf 9372026969911710318676) (lf 104465954168982) (lf 104465954168982)) (node (lf 51132995510293) (lf 9224119709167897591816) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 111058593857586) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 9371720695450234617886) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325175) (lf 738678859104550926) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 7453160223793056235534) (lf 8389369933) (lf 8389369933)) (lf 3547567)) (node (node (lf 99517413499013) (lf 9371846801737359360040) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 1157554856941944858) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 693636813906198550) (lf 15638241445) (lf 15638241445)) (lf 3506497)))) (node (node (node (node (lf 13221798021) (lf 3457359) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 9150503889449974857772) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 882796797234806822) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 1062931982679687190) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5301854223) (lf 6641584550441164013584) (lf 5301854223) (lf 5301854223)) (node (lf 16040452239) (lf 9371864826031473524794) (lf 16040452239) (lf 16040452239)) (node (lf 131405532717255) (lf 1157555961956515948) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735759) (lf 909817292601770020) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080579607) (lf 9371720694350722990108) (lf 2080579607) (lf 2080579607)) (node (lf 16711622809) (lf 1157502079175065608) (lf 16711622809) (lf 16711622809)) (node (lf 119311441649815) (lf 639588116256112652) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067032763) (lf 1071967769908330570) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 6936696433977169445004) (lf 8043618172535514284062) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 2105533) (lf 1157562552718147598) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 1125977980355887118) (lf 6375989279) (lf 6375989279)) (lf 3490073))) (node (node (node (lf 40133852274697) (lf 3342701) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160357) (lf 9371864819434403758126) (lf 128105521160357) (lf 128105521160357)) (node (lf 128656686547147) (lf 1125991177113255974) (lf 128656686547147) (lf 128656686547147)) (node (lf 16040960235) (lf 9224281846451064619030) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175837705) (lf 9372026932528314974224) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879686289) (lf 9371873840927309676616) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 7305550239107557474312) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946257) (lf 8781541983078813581350) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 819742003801809042) (lf 7822257242551085383708) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094009373) (lf 1071945231127920648) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 7231871351402665394188) (lf 14564368585) (lf 14564368585)) (lf 16980484285)) (node (node (lf 86441664369572614550765582) (lf 8043744273325080887326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 112713432342661) (lf 1125988427461771284) (lf 112713432342661) (lf 112713432342661)) (node (lf 761937) (lf 7305586274501646270484) (lf 761937) (lf 761937)) (lf 3162407))) (node (node (node (lf 900812294652502148) (lf 3449251) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15704998062) (lf 9371765743541136310324) (lf 15704998062) (lf 15704998062)) (node (lf 130305886871749) (lf 141304022384690) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639371844329504812) (lf 84670314594330) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 10403094675) (lf 7896017195049270280216) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796951) (lf 9372026965513663807564) (lf 31339772796951) (lf 31339772796951)) (node (lf 8855378520966094717072) (lf 7231862342004387381256) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16711852213) (lf 1071964470836232242) (lf 16711852213) (lf 16711852213))) (node (node (lf 7969822190145161576584) (lf 8855419025868775440412) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341883) (lf 1157532865769537548) (lf 8523341883) (lf 8523341883)) (node (lf 14967070875) (lf 1044912087283597324) (lf 14967070875) (lf 14967070875)) (lf 2105597)) (node (node (lf 1319057) (lf 8855256902879259574312) (lf 1319057) (lf 1319057)) (node (lf 127007486189767) (lf 1157555956185153558) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105561) (lf 882786898744475668) (lf 2105561) (lf 2105561)) (lf 3309875))) (node (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906218125) (lf 9150512902146787754038) (lf 15906218125) (lf 15906218125)) (node (lf 61028197556295) (lf 141300532691014) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298226494919463764140) (lf 882795691481907236) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626131) (lf 7379409283991684235292) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655833) (lf 9372026971011221946454) (lf 3825655833) (lf 3825655833)) (node (lf 1777877) (lf 1044909887320375304) (lf 1777877) (lf 1777877)) (node (lf 69826975031351) (lf 1126027458379579442) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120409073901723) (lf 8043564129339985739806) (lf 120409073901723) (lf 120409073901723)) (node (lf 516157) (lf 141296774037518) (lf 516157) (lf 516157)) (node (lf 14832853197) (lf 675618017350172686) (lf 14832853197) (lf 14832853197)) (lf 3293453)) (node (node (lf 1026919682362613892) (lf 7896134297435675148328) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99135754527527676485877768) (lf 1125988427864424474) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876165) (lf 7453223278585886048278) (lf 1876165) (lf 1876165)) (lf 3195205)))) (node (node (node (node (lf 319497) (lf 3318163) (lf 319497) (lf 319497)) (node (lf 89464347826477860678582280) (lf 9372080991117006307372) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443753096) (lf 909818394999078950) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 7305793441184017317910) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113811198828687) (lf 7600842263873569800208) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288719377) (lf 8855419042361449857082) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717199) (lf 130852689199214) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485231) (lf 1125990074984349732) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691241495) (lf 6715425576528734748700) (lf 3691241495) (lf 3691241495)) (node (lf 11585104750433446281242) (lf 725162012505718792) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 999917878962077846) (lf 666609718583787532) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 9372081034554964132026) (lf 1126027458379694184) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8117414157133615890572) (lf 9371783745845017919518) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1450145) (lf 1157515274120101908) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 8560181040999756775438) (lf 17114587355) (lf 17114587355)) (lf 3440925))) (node (node (node (lf 92918464454789) (lf 3309935) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560081976655523119240) (lf 9371873826633658515502) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710789) (lf 108862456250418) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 1125982378402955286) (lf 16846282987) (lf 16846282987))) (node (node (lf 82209907429036952849072136) (lf 6198808653873847435288) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16174686353) (lf 9298239987019668127816) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 666607519560531976) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279994892218925104) (lf 8781559997477323096102) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1253401) (lf 9297996768450533867548) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 725160913262510092) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 8781397853597086302220) (lf 14564270233) (lf 14564270233)) (lf 69826975227999)) (node (node (lf 8191075032088930599054) (lf 9371927861033094037534) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377247941) (lf 1157515274254319638) (lf 125908377247941) (lf 125908377247941)) (node (lf 1056849) (lf 8781325800401094754324) (lf 1056849) (lf 1056849)) (lf 3424553))) (node (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 9372026952319524274228) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 1157554859760517188) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 891797396534116378) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1269907) (lf 9371765728147973521432) (lf 1269907) (lf 1269907)) (node (lf 65424633258023) (lf 8855401038958056620110) (lf 65424633258023) (lf 65424633258023)) (node (lf 14698602643) (lf 738665113598590984) (lf 14698602643) (lf 14698602643)) (node (lf 15369674933) (lf 1044943972181000242) (lf 15369674933) (lf 15369674933))) (node (node (lf 50029859676187) (lf 9372026939125384740892) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 1071945231396356108) (lf 8523341871) (lf 8523341871)) (node (lf 138003407790235) (lf 7305577264003856629774) (lf 138003407790235) (lf 138003407790235)) (lf 3219847)) (node (node (lf 160531650773029) (lf 8043618178033072422952) (lf 160531650773029) (lf 160531650773029)) (node (lf 126457663258823) (lf 1157562553255018518) (lf 126457663258823) (lf 126457663258823)) (node (lf 9445732885817342951584) (lf 1071938083094380564) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359031))) (node (node (node (lf 774704907479523460) (lf 9371630615761105649680) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433647) (lf 9150548930943806783542) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 1157554860163170378) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 1062939679261081636) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108257235077) (lf 7895918118056491204636) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825541145) (lf 9298276037806919712880) (lf 3825541145) (lf 3825541145)) (node (lf 14832803989) (lf 1125974681821003784) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070709319761976) (lf 1126030756914511922) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 981886983818403986) (lf 7896017198347805163550) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 499761) (lf 909815644944941070) (lf 499761) (lf 499761)) (node (lf 16980353237) (lf 738668407570071566) (lf 16980353237) (lf 16980353237)) (lf 3440913)) (node (node (lf 3691323431) (lf 8855401018067335692328) (lf 3691323431) (lf 3691323431)) (node (lf 110514274869385) (lf 90170758414372) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 7231871356900223533078) (lf 15638257863) (lf 15638257863)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p30840 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b34607476383ba1ecc3b187fb076230640168c588ecb301c62e876503b940263d987b5903e1fea3b2c7b50eca0ec2803c63d0eaa1d64546875b15121d5c2ed85d70c16183c30689db14da17c433986710dc240141d984148f331dbc3cc50058eb21d5c1d0839d0bce1b8c30381e50479400e0238002a0030b443714fff8a121b827feca790b2e262a358c57303291abe35885e50d5d3fc62e883a3072e067c06b819c9fcf0e5c1c7875d0651325e7f38ff1192d3fee30183e29ff306e40bd49c98c1e27227fbc5db0bae0044002841e9fe700042e883a3072e139c0bd806b020a067a7f8c75b0eae3fcc2f286050ce230b47f88ff58eae1d5438c855d0eb93fce3ad87550d5218dc31f8ff1993a3fae3688c4c992f3f9c7f58c969fdf14741f14fed81be000a7f5c75b0eae19c431c8fe9994a1b446284fe78eb61d542f085e30d5217c464b4fe58be23f8e3ad87570c7a19c27f0c2b503ca08ea48acfe106620cb448a4fe192220ce449f4fdf9f761faa7eac4cb1fa93ee67dc819494cf1bd4378892f14ce05845424fdd871e17240e1416d82da000a334c6690bcd3f6e1a381d301ee05bc0cd4fd98bf607da7ebc5ef03ed3f561d984169fa701fc7e0c1e505a52e7e262859d173e3f042ef842b0a6e0f3a365c75b09a21b2a5aacb5516ae0e927e8c3b30afa11aa7e7c61f0c42179a7e6c75b0d952e7e2ba8577079d2e765cf8b9d07493f2e21584aa9f931fa41c24fc78d6a1a227e0c4c51f82177a7e2c42b08dd25ce7e28093012225ca7e2c9a1011e28b27d6cfad07093f0e0f282449f830fec2554fbf8ede20b27dec20305d53eee3b488549f7317043ce886710453ede43387c49f6b19042f34fb383a6161403e819c9f63219c40c48298eda20a42e04faf8ade194c132844d0f92204e41588129f5b1f9c438c87310e13eae43387da9f530d8c1b28f8a9f4f17b41e64fa58c0e179a7d1c6390ced2d2e323832504ad2d265a58b490749303e6078c1107493e860ea81570bae0e927cfc6290dc13e760ca82cb0f3e3e6e42b87dc9f33191c2f34f978c02179a7cac5e90bcd3e4e1a282b507493e462fa85fb08d1054e0ea8152837b07440de4ba38c72179a5d0cba117460e927c7c63f1f093e3628084e69f17181c1084f898bee179a0abc1d502ad3e1e0e8836703793e1630185e69efb0cec7be4f838bf6179a7c0c64908751ffe28284e68ebf1ffc3af880508493dfe31f85e69efb1d3c2b98385032a1fa47bdc8670f393de63a986bd1eef0e1442388490fd93dd643388429ee709bc03f485f8bf2179a40ac873102920c642f8830949b0b440fc4a478eb61d5c3aa8a4d148e193451b4f718bb61744001800b1edf00142394af387420e5c00b801104f927862ed83a3074201d406749dd8eb61d644f189dd0c1a27823dbc7ab0f6d29563ad875915e51d963b287fc8ebb1d7431f875b0eaa2954012802d16ee310414b86030d5529563ae863f0eaa1d6c3678f6f052e1aac3018a549edf1b3c0128b929edb176c2e4855901ba12ac7b5c51d02793da600580029ecf004c0014f658eb61d643088613150d2bce308861315e53d6e06e8002900f213c403475d8eae1d54323875d0e313d5e3b287b494a71d6c3ab8a529e73004422c83ce97cf1d6c3ab82710ce52d4e06a800294a7115c338475d8c8e07ec3ad85db0ba20e741c785590eba179c1768a5316a63ce47b086cf194232142f585f10bee323c64c846918ce1ad421f8a6e96a71b3c52ac02d18ed294e0fd838f073a0bb45298f39005a3102529c029178d1d8600880028ebb191c3ab85590eb617843b0875d1eb631323aecbe70bc2150c325875d1eae1f4a3c3c4dd00051d7662285e10eb21d5c5a98443084e200c3ae87870dc21b8c7a984eb058e03bc5d247618c8e15643ab87550ec21c6a527c75b0eae293c529864d14a92c8e2f0875b0eb2176c2eb85ff082e18d23b0c5430ec2192c18c87f51eae17843ac87570bae0e8c1ce86e10dc63d4c27584d909ba0b1c001800902b23d9416287cf003e1d7458b8b1d16461e1c077c18501dd3d9616a82df05ba04ec5ed4f6383d6000a7b0c6cf1ebf0b745ed4f578bc21d643ab85db0ba23d5c2348f5d8a021b823b0c5e10eb61d5c3b08c7f1eb719cc13887d29eb31f3c3d5c85f0f551d862f083190eb61d5c3b0843d0ce21fd47ab8b5d0882317c00b8f3e9eaf17441d18397001e09bc0fc8087033603dc00147f58bc21f4e3ac8757073a0e5c3718f5305a51d862f0875b0eb21d5c2138803100e1d743b087ab0fea1f4c7ab86710dc213ac28083b118bd3d5e2f08f5303f6176c2e883a307420e5c1c7819b1eae11bc2348baf00223d64129807f053a030c00f8b349eb309641378c09059207740ff82c49eaf1d6c3ac8757073a0e5c33982711eab0b4c371477390be1dca7a9c7590eae3d4628286e08fab20f43ea4f4f81860292525c6f714953d3637a8aec9e973d0c1d6480b903e202a7a4c43f1e8f109c7a2c3b11e87200c7a0c85f0fe93cfe28083ce9e7b13743704f3b876611a279cc5d707460e7406e851d09ca0f8409d8003008a03fc0ac4f37873a0e3c1764f35990a3cce3678c449e63097c2218f2f830a01a2796c43f07613cae3ac87570dc53ca628e84e88f7321843dc4f278eb61d5414986aa98c70fa46314f258bb6175c791c3d50829) (q (ReplayFast.packedGroup 6 0x105c3aa875b15121d5c547842d14e619342dc83a3073a2ebc0ac88df02822f5406e851d0275187e0d7802f0bae176c20f860b0eaa1d6c5448757151e10b4539864d14f110b60d7802f0eb61d642ed85d7085a187c1d9841f16472c8c808c5eb0c59187e3aa875b15121d64546842d13b6183c18081af005e16e43ab8a8f0e96176c2eb85d107460e7453d85250ad61bfc42987671032187c3278a112026229401a88df02b2055c07080d509e60e9c23986eb80f6000a30fc7550eb22a343ad8a89085a276c30785b9191611ee2f5861e885b06bc01785b90eaa1d643ab85db0bae17441d183a1073a0e5c23d842d0c16107c12283b3076a0edc53d86eb05a22ebc0ac88df01ca05044978bd503362a0606d8002885b11ec2dc85db0ba2322c310861f076610b4239461f8eb21d5c370442d8b7211ec64586210c3e06bc01787550bb6175c2e883a3073a0ecc7ea846914f22ebc0ac88df0282179c5ea842d1fdd29e63aa8759151a1d5c547874b001a262c00180fb01f2295c49782fd201911ee0d7802f0b721d543ad8a890eae2a3c2ed85d70ba2193c8168a112026229423d8473083e016c03d807d0c1624bc35c8a7b0a1e262e0d7802f0eaa1d6454685d707460e7429688df20420562287c7570eaa2a3c19d85730eb62a2426082ab039e1d64546874b0746143a35cc7570eaa2a3c19d85730eb62a2426082ab039e1d64546874b07461494287c6ff10a621543b387690f3a1dfc4128193017a17040ad81a901163f744c5447b8eaa1d6c5448757151e193c508902d035e00bc3ac8a8d0e96175c2e883a3073a0e5c1d383b314f614942b5847b0c161bfc4298767103213cc070815911be0394808447b8eae1d5454783b30eb20ed43ad8a89035e00bc3278a1107420e7480e8244835f16e43aa8759151a1d6c5448757151e176c2eb83a1073a1ae4305860f13b606bc59a841f048a193c32685fb142229cc0f283b30dd506be3aa875b15121d6454686b90c1e276c30585b90eae2a3c3a590252052013c026804711be22940e6852d098206bc539856f0c9a406402d80c10efa1dfc3c087830ece1da43b5876d101e1e4c413884b089a112c0a385c10d760e9c23d8a791e4a2a042878c98a0331d543ad8a890eae2a3c32685b916ba017c81341af8eaa1d6c5448759151a1ae430789db009a229402788df008e40a481285b90bb617440d7847307660ed480c901f14220174813c92f20473fc4001501f8eaa1d6c5448759151a183c4ed85b90eae0e841cb827d203b079437550198eae1d5454787590b721d6c54483a1072e2d7432786eb1422079413e41af8eaa1d6c54484c10eb22a3429681cd0eae2a3c02d80c10efa1dfc3c087670ed21dac3ce87c50f261fb44138147035e24bc03e8a110c9e0ce413141af822a1d5c3aa8a8f0e9617241d1838f0ae60cec2e08193070a06bc0ad81c113151ae62dc87550eb22a343ad8a890eae2a3c2ed85d10d72193c3268a1114e640b4813901f08e6016c03a807d114a24bc0e782ab0ae60cec80c877d0ece1e740c98195203a14842968a8111be136c7b89022a05b1d543ac8a8d0bae0e8c1ce830305fa40a446f8a5702b2055c07e8b52a04f1d643ab9027166640ae2f586e0a04f1d543ac8a8d14f614943ab8a8f0e961bfc42c876b0f8221543b4877f0eb62a2435c864d14e6193c50885b90bb617441d08397204a4064239827d076a076411086eb03ca276a80cc05b00ea22940e790188d731d543ac8a8d0b722cd48148c8b0812104c3ad8a89204a1ae442287690f7e31c4813852d11be013c4ed802d043d40a6180830313b6013c46f50278b722cd4645840908261d543ad8a89204a1ae4422876910aa1d64546874b0dfd1ae62dc87550eb62a243a585db0ba2172435f86b9097212d4260867b14e629e44528473018612c2812c2a90556276c02688a4a047175c1d1839d02b203fc810c0f50005407e2dc87550eb62a243ab8a8f076629cc3268b350826322a80ec15b0b721d543ac8a8d0eb62a243ab8a8f0e96176c2e883a3072e03840cd892f0dfe40340c288550c9e19343b48a1114e61dfc2398075114a406e1559019898203022dcc5f10b71405e15584c10d7d405619a872ea02324bc03e819ea01b0cec2b986ff0e5e401e429876390ce21922dcc5b903b21f4a2dcd00d01c21d543ad8a890ec6276c1548759151a0c04803864b0e96175c1d1839d202a1bfc2dc852d0d7e237c42281590ed200bc3df8220a01b1d543ac8a8d0ec6276c1808757200e2a3c3a59011201a405480b86fea027176c1d183a12025405e3a587570eaa2a3c3ac8a8d200e1d8c4ed83012022403453d875b15120aa431e86710c96176c2eb85b90a4214a435f8a8114da21141d987690bce1efc1ec8221005e105a80ac7550eb62a241548759151a0c043ab863d0ce219cc803864b0e96176c1d183a110aa21643b4876b108a1f0435f8221098200bc452901380ea034a808c5250ad61bfc2788fb110a540363b1875b0eae18f4338867304b2401c3aa8a7b201a14145d6500d8eaa29ec3ac843d0eae1d6c31a83e507664034807c2c70dc540361d58f53174d0eae1d5900b8ffa1fee7ab81e28ec71d6c3ab863d0ce210f43398259200e1d6410986e10dc6179c2758501058e07943b286010bfe1d8c1d0839d072e0e3c5fe8c0d1fea) (ReplayFast.packedGroup 6 0xe3c026804f1162020447281cf05561304060852d06061dec3bf87710ed21f8c3c98149028e038408a819b02b605b40b782d305de2a5c5688a5d020e0cc4160870d063d1ef61418fe50eaa1d6456d875715ba1d6c56b83a1073a286c3278c8b0c1a183c55889f5048a013402388b101122534041902285073f943aa875915b61d5c56e875b15ae0a0c00787bd13ea183c4c58a1b03ea193c2f78c8a931709bc141492f986a21663678c148f8b31243678c8e8f8717e40fb47bd8506016c0ec87550eb22b6c3ab8add0eb62b5c3a587bd156212f430687c3143607940f48f2a8f870a94327833904ca1afc7ba87c48f7b1d543de804d10b222c23dec283001e016c0ec87590eaa2b6c3ab8add0bae0e8c1ce885911621f0c4a680870ae60cec0f28a5d05fa24bc07080e30f7924be0e58f9c8f87176c1d083a301a2022c141800f00b607647f287550eae2b743ad8ad70e96175c2e8839d072e01c450d82a50c9e0ce45888b3504ca17e43e187c703f21dc43b582d10f4621ac0ac8baf03361cbc472814102b616bc5ea81b3037226aa42cc0ab0506003c80c47db85de041a141c1d91fca1d643aa8adb0eae2b743ad8ad70bb6175c2e883a307420e741cb82830c1618343078ab113ea1ae445881cf10b2079c0f281e914ba0cd43ed819f129a24bc20e824302b2181c47288a501c62ecc35a8bae925f0bf4017804f11ca14b4071814905963eac3c847db8eb21d5456d82fd0eae2b7419a875b15ae183c4fa860d1562038416587db0ece1e44497802f009e23942968148925f182c2ed85d7083e14241e748a58c863c9a42cc7550eb22b6c3ad8ad705061834558860f13ea1ae44588fe50eae2b742e883a3072e286c3278b5d00ba17e44a6819f05a2004c0fc46b98bb60e8c1d0804d01a50a0e35c88df0eaa229452e85ef03b21d6456d875b0ba20e8c1cb82d1033e253449789f5085a18b42fe83010eaa1d5c56e83970ba20e8c0cf894d067615cc0e585d7073a21644588283005e00d43dec15911c90a0e3ad875515ae1304154875715ba1d2c1d0838f04421ef43df87670ed221943bf87eb108a1cbc05f83850d7a022c141829d148d21663ad875515ae0aa43ac8adb0e96176c1d183a101a600bc025822111ca1f04296876b10b21bfa497c755114a297435c8fe50eae2b743ad8ad70bb60e8c1d081e503d608e450d80d3011222c246fc5ef0eb61d6430082290c59211e4238c2c914b1d643ab82c70d7217bc37148678d9a1caa423c2ed0ecb0b7c08346b98bf20e5c7f287550eb62b5c3ab8add1916193c50d8b5b0eb217441d186e303de0b440cf8bad129a06147f68bec8cf3148437f4675875a40240ef46358f3a219c3c846338ed6211a2dcc6790bc619d2287c3a1072e000c0f7847b800a09f2044c18304b2193c02e808916b910b631a85e10c650ea65978b2b07d22cca0f8c00f000506be3ad875903e2079431a410787521d543ad8a890eb22a340d78a6d0c1a14a425e85b90eae2a3c3a585d70ba20e8c1ce842d0bd61b8c23d8a11054a193c19c86bf108621143b3876910ca215439786ff0ae6159c2b78303125e2a1453988df020e3f6c7b8815888f710b42f587590eae1d6c0d7862b0dc6180431a83a90b721d541d0839d072e3f840f2802f04fa11ec46f810105a511ee02d87550eb62a243ac8a8d035e29b43068529097a1d2c18186ff10aa1da423d81cd0efe24bc03888a50556030223dc05b0eaa1d6c5448759151a06bc536860d0a521d5c547874b201a143c32688a500ea29ca216c3a909d61d543ad8a890eb22a340d78a6d0c1a14a42dc8757151e176c2e88c8b0c9e19345088a73085a11cc02d807500fa2294497850f06020bf44ed8a5703ca1d92216c7550eb62a243ab8a8f0b721d6454681af14da1834645864d14e6193c50883a90a520e741cb85090bee10b402d807500fa2294497850f0dc60c047e089da885b1d543ad8a890eb22a340d78a6d0c1a2eb43ab8a8f0b72322c3268a730c9e28442eb85d107460e841ce839704fa2d6c0cf892f030a2fb421688df02b2055406d8f70885b07643aa875b15121d6454681af14da1834294874b0606038c37f8a5710b207943b589db0f820aa401d822087531d543ad8a890eb22a340d78a6d0c1a16e43ab8a8f075210b45798a1108f6193c645442d8bee0f321d4c75514f611ec2e885db0b721d543ab8a8f0eb62a240d78a6d075229cc239805b0eb22a34306839d072e322c3278a1100ea01ec03e88a5125e1ae4180830305fa276c46f8a5703ca000c07982d2875319341d48c5e835f1d643ab85db0bae06bc017842d0c3e40ac20f461f8eb21d5c2fb86e0885b176c0d7802f0bae262c20e860b0c3e0eec1d387550eb62a242168a7309721d5c547864d0ade1d2c53c805b089a203c40887670ed6210c43586bf06fe1cba4c5c61f07760e9c2dc87550eb62a243ab8a8f085a29cc3268b11097215bc0d7802f0eb22a343a583a1073a0ff4645860f13b609141218607042229e402d844d1316203c3b388230b823ff480cc26f01053ff63aa85db07460e84068809d01363ff253cc755085a29cc0d7802f0bb60e8c1d080d32032229230fc7550eb62a243ab8a8f085a29cc32681af005e16e42ed83a3074229e430f80d316ba229402f9019020a24ba30fc61f14f306bc01785d70bb6))) (q (q (ReplayFast.packedGroup 6 0x35c7af4fc38eb61f843ac85db0bae0e841ce800f000a004411d8fc193b63fdc20b85ff20213c9e7b087550eb61f8447385c907460e741c7808b038a3c9a7dcc60b0dfd3eae37f8fdf07093d865e1839d071e0bac5e38f61020d3e760e6814901823df63c988570efd3d7e0e08f27938a04641758106990b176c2e882831ea617c4604c5f708d12f562a58afa8fc33024642876f822a1d6c3aa875916021d2c0918bd5024e049406d89c512be2bdc08385210dea0be41ac8bf502ba2aa437d8fe710ba0b943b787e0990b000c62cc5d707460e74006800502b130261d0839d072e0e3c6048fa097ab17441d1839701e22f5406d819a981300140018bd587460e742eb81550eae1d6407a80f30dc92ece325872e966b1d2c2ed85d10f3a2194539872f00b6192c2394b0790b62ae6415879694af184452b4a738676065250dc0d909c927d63ac87570be23ffc50d8a73075327d41d48c5907da3172539cb070eaa175c2ed84170a0a2ae252ec75b0eaa29743068a7294bb1d6c3aa8a5d15812cbe1d0839d1f852cae3ad8757164717c43394b118b822c3e3c9885710491e0607b80028ed71dac3c04b078eb213ac3ab85f10dc1194643987a285070a0c3288adb800e2b5e06c800295a31d6c3ab8755138e19344e24acd844e1f0a558cbd5189a0e741c782ef19322a5e1708106951b001c0014a8987420e5c040827c93eb0ea41f989f49437175c2ed84170eb61d643ab85eb085a40044d546519512286a07cc75b0eae1d5407c865116052a262f58f528213042407d800283bb077480483ae908f313464c839d071e211a53dc0d3116d286e03883a1073a0e5c1c78fe514363e8406a8a7b150b03f40014a7b8eb21d5c3728a7981fe000a539c6131411286e3ac875707420e745398a1b048929ce2ed85d7083e1d643ab875513b629cc3268b05158e23ac358ca0f0c1a1ac2539c5db0bae107c3ac87551916317c59a83f314ba2b12536cc67087e321252ec60f13dd295e01c8b32948f1d643ab8755160a1bd457c4a378b821bfc7dd88248ca3194450f4a1b85a228462fc86e281f31d6c3aa80f893eb0fac63749db8eb61d6421687551602239c5048ac10c261ac601d8b328ca7314c7af8c3481f319343298a1c80e31ac400180d900e103de3ac875701f203dc37249ab8eb61d642ed85d707420e7411d84170c0218aa141c5090c3d01c603885eb0506262e3ab83970eb20e747aa494d873a0e5c1c782ef0406036c194825691cb1ef41d648b1873a0e5c28482d28fc70ec43ded00903c10c7e3ad87590c0208c431640898d620a0c7f287550eae2b743ad8ad707420e5c13e8a1b063e22c4044902312990c7e1418fe50eb61d5456b875715ba0e5c1d0827d1436193c35880710bb617241d1838f01a6033c0018ff1129a0c7c06b80d517de07044d5815d152e3f9c616860104621e16148820c863f1d547f2875b15ae1d5c56e839707420a0c13e8a1b0c9e30241ce8baf063e3132358c07105063f943aa875715ba1d6c56b87590ba20e8c1d083970d621e1413e8a1b0c9e2d7459a8007033e253402e88b1007e010421647858d6201c43058fe50eb21d5456d875715ba1d6c56b874b0bae0e8c1ce805b000a003459a8b0702b2193c4728a1b0a5a0c0c03686ff1162217415584c101821dee3b787848d6301c430587590eaa2b6c3ab8add0eb62b5c3a585d707460e74017877b001a0564472852d06061ac4458806d00d6286c4a6864f20191ac63ac875515b60e8c1ce802f0bae1dec006815911ca0c0c29681cd00e20e8414186b113ea08ec300860b0eae2b743ad8ad70556130401b8ab10c421ef450d8077129a0cec038860b0eaa1d6456d874b0dfe179c42a824904961da451b8a970fd60d4c1c247bd8e96193c35f88450ed2215437f477b805e0e741d082830eaa1ac44fa823b1fca1d5c56e875b15ae176c2e883a3072e09f40698a1b1162193c5ae805d015a25345c4819d0522093c0b480a08d6300bc1418fe50eaa1d5c56e875b15ae176c2eb83a307420e741cb86b104fa034c50d88b10c9e00d46048b5d11ca076c02e815914ba040c4a646b18eb2084c01780710eb6004459140718d6201c41418fe50f7a0e5c1d0827d035b003400140718eb21d5456d875b15ae06b44fa860f161e0aa41808fe5072e0e8414187bd04fa016c3ab8add0b920e8c1c780010d62038406b80d517da2f4c0e089ab03463df44a6807101e222c402888e5006a2cca358c7590eaa2b6c3ad8ad7035a27d43078c490506301c1ce8397175a0c7e169877a835b0a0c3de83a10eaa1d6456d875b15ae0e74122831f1562183462487e30eb21d5456d875b15ae1ef414183a1073a091418f8ab10c1a2c3c25e85291fca0e5c13e80050006016c3ab8add0e9617241d1838f0d620b4c07980e101f603dc06a8053159a25345e981c1018615b419d8fb9135606b45c246b185063f941cb83a10f7a09f402d839d048a1d643aa8adb0eb62b5c18f8ab10c1a2c3c6038529000a000c3ab8add0e962974372833505fa0b2437f8bad10a603e43b3894d0f3a1ac23f1c2830eb21d5456d875b15ae1ef41d0839d048a0c7c558860d180e3f941cb827d000a000c06b8bad05a631243bdc2c914b90c7e7f2839707420a0c13e80050eaa000c02d802f0eb22b6c3ab8add0eb62b5c2e883a3073a) (ReplayFast.packedGroup 6 0x34c57788b7006a00dc5048ac1016207640f28a1d00ba02d47dc841e816b0a8c1d383b300e212ec7d740b18e960e841ce8fb9048901263aa875b015e297c2eb83a307420e741cb838f009205547d080f31519012642981330eaa1d643ad8b010e96176c1d183a101ea2bdc29080b1116e034c16d814b0092012c504842d06022d6c5d686fd030a06ca058c7550eb21d6c58080f515ee148441187a50eae2c0c2b981cb02661d2c092837906020be45048107024604a40a589c50b2617040db80b501622c5a092c7550eb602bc52f80f515ee04940798a84824b1d543ad874b10a61d6458085210bae0e8c1ce8159024a0b0437f41258eaa1d643ad8b010a421d2c00181250df5048e1d1839d0bae05643aa87590eb62c0429088230eae2c0c2b981cb0e96013c0218ac1097e17042c989c50246000a07ac7550eb602bc52f88530fd21d5c581833b039604cc3ac8b010e96176c1d183a10256049c09689c5020e0be41ac838501ea052c08080d315de22dc29282a705461bfc5048a1d0c162cba07ac7550eb61e940e581330eb22c042ed85d707460e841ce815901ea05a445b8049019e0b6c216808b175a2d6c0c281b082d31d6c3aa82a71412055e021800281eb1d6c3aa804b009e22dc1538a08815f1fa43d287910eae1d543ad8b030676072c099875916021d2c2ed83a307420bf40b488e7036a16c429085250a522bdc5778ac101ea055c095812d138a041c1ac8385036e022c06788b7015e1dc20abc5d707460e7453c815481eb175c1d1839d024e03d40aa40af8eb61d542eb839d06f60a9c0578a09036e013c4e2812b02ad1dc63aa875b0eb22c040da85291582148457b85b10f2205a447382fd0fd21e943ab8b030676072c099874b168a04ac09689c5020e0d641c281b7054e02cc504804f162d0b6e024804b14b906ce41187a50eae1d543ad8b030ae6072c099875916021d2c2ed83a307421bd40838129138a164c2e081b3011602c406788b6824b1d543ac875b024a2c020dac7550eb21d6c58082fd0e96214c37d86ff0f2205a447385d707460e740da815902aa0b040018125824e049457b86f5020d0b06022804314b906d63ab8759058e1414372416985fa072c29680e3028904ce3ab87550eb62c0c3ac8b0100b61f8447381cd0a5a0c0c0998a5f0fb60b043ed82db0eaa1d6c0b489c50fc2239c0e685d107460e5c3c0819b02b605b43f180031552218c0b783550ee22bec3d1858f03691e0616d87808fc71d5c3aa875b160604cc52f833505b61d2c0b68003155205bc57d85670e1a1caa3edc7550eb605a44e287e111ce0e741c781150fb51f7e0e6857301c629ca099ca670eb61d6409987df0c0240423e0c8490f811f7e3ef8bb50bee04cc16d8f5c8fbf04cc3f182db14ce176c2eb839d072e1054303820f0fbe0b4c2fc8f5d84de07d23efc39d071e1f7c17747e385b61f8402b89da826704cc0708213058e1d543ad8169138a1f84473839d071e0b44141843d0fbe2ed43f187db82321f6a5e5c33b16691f8e3aa87590eb62c04181852d039a1d5c5818145177e2f2c3c887e30ece15ac40c84f0976b1d643ab85f711621b823efc2db16a504ce533839d072e0b4c46f85f9044e079409983a98eb21d5c7ae41338eaa1d6c50e82db14ce176c2eb839d071e107c56083a90c0e0f7c1f087df05de04cc00147df8eae1d543ad8b03067205a44e28a670eb22c043f088e7060614b40e6874b020e084408c83590fbe22dc1518037174b0e140a387eb16cf215c3c947df8bb60e8c1d0809d01a10b6e1d0839d072e003c006800505b609142f582e585a63caa16dc011000a1f843ad87590bb6175c7e041698fc20e841ce8397071e05a4177812f0006003c006800505a63cac2f58ff7048a276a0b4c10714ce1d543ac875b16021f8447383030a5a073402d8757160617441d1839d072e0b94001800f001a00143ef82d30dea297c57b8bb5022a05a40cd82c192be15cc0718a730c6a05120b4c1150eae1d543ad8b03072e0b94001800d073a003c1698a5f066a1f7c002875916021f8447383030a5a07343a585db07460e840dc80d1116e05a40a28ba516ce2c743c982db01661da40b5c7eb070905a63ad875505ca000c1cb800d073a003c1698a5f0fc2239c3ab8b0301c6257c03b807902d205ac03885b915522bec38e80f90e1a0b0477d4bb58bae17241d183a1073a0e3c0e2851f0c0e083c1088245013e0f7c3108f2a85cb1d543ac875b160217241d1838f05ca1bd457b813101be0702172c0df0b920e8c1c782e5038121462e883a3072e059c0cd47df98a61d6c3aa839d072e003c00682d3181a2ed41648a5e85cb045453381fb0eaa1d643ad8b010fc2239c181852d0eae2c0c3a585d107460e5c1c780d50336257c37d85730676214442987710ece1f7c43282e50e560d443828f2786522aa2533ca671f863d6a533cfc30eaa1d6c3f088e71ec2000c5338b6d8eb61d643ab8755073a0e3c2fc82eb0dc2041c08e84db15ed299e3f08f610eaa1d6c4738f271f86000c7af8fdb1fbe1d6458087570ba20e8c1d0839d072e0e3c37286e30bc617ac11e805109ba037c26d80c30e32066c1948af705d62db45338b929fbf1d5c3ac85db0bae0e841ce823b13b61b9437185eb0772107a7edc39d072e0b4a7afc75b0eaa17241d1839d071e)) (q (ReplayFast.packedGroup 6 0xf7c3708771876611ca3b7c0dd1e511db65f78b5d030a2eba37ec75b0eae17c431e86728c6b183c18085b19eee1afa224c9610c1e243a17cc0490eb21d54555860f13c90b6e0b0815d137d06c62ed85d104e211bc03888470ba20e5c1d1819d00921d5c3aa864d03662b444b1815d1559064e0f28f2a82670e841cb8fe504f90496081888900c6226a081c05f00c2245a058cc29191e0b7c62440498eaa1d6c024895f072e04cc2e883a3033e408c044c7590eae040c08286e4809304cc3aa875b0bb60e8c1d0839d072e0e3c02481150112034c7d088b711ce02c4038805f162e05041418b4081eb16e407c8b5c816b3f8c13e40b18bb604cc05885d108d611bc2f983a8811302c43aa875b0266176c2e8802f03622bbc05a80890a0211aa05ac1cb0eae1d543ad8b030ae60cec01781b115de02d416d819301ea239c3ac8b010a5a0c0c09280e314be012408a81330bb60e8c1d0839700be018c45b8a1d019e0be413e800903ca000c5b6829105fb06d410542f9887a3f9216dc7a10eda21b43ce876710a61d543ad802f03622bbc07a88e70eae2c0c2b9833b0eb22c0429683030e96219c37d41b397d6110c5a34125839606ca07ac0b50162012408a87570eaa1d6c581833b0ae6072c099875916021d2c2ed85d70ba20e8c1d0839d072e055408080e114be06443cf87a10ed21db43ee886d01ea1cbc0ec864b04fa049205ac0b1009204543ad87550bae17241d1839d071e056c0e089c502be2bec05a88e7190a05520d8c0b1009204543ab87550eb62c0c19d85730eb22c043a585d70ba217241d1839d071e149416d815b038227140af8afb0ac21c1439588690ed2206c27880e101ca06c216dc7550eb21d6c58085250eae2c0c0588049022a0cec2b981cb0266176c2eb85d107460e7416d88e702aa03840c8879f0ed2206c27983a708d60a0a16dc52503960c0c07281b3829218d40c840b18eaa1d6c05881b30ab62bea0d9c049022a1d543ad85d70b920e8c1c781b30b16163c2c48ae9138a2bdc0e284990a3d06ce2a180b102b6012408a8183026617241d183a1072e0e3c3248f8108720b6c0d980d702f6071404f849904a6000c009800713ea09f20d9c049022a04cc3ad87550bae0e8c1ce8155168206cc47342db80920454099875b0eaa176c2eb85d107460e741cb80e102aa239c07180e514be2bbc16985f917ce0b062808472836b0e741c782ee8363055447340b1809204543ad87570eaa17241d1838f038227140588afb02be06c45fc86450e3106c63ab87550eb62c0c1cb838f036106ce3aa87590eb62c04181852d0eae2c0c19d8573039604cc3a585db07460e840c8879d0ece1e4441181490b8200bc05c8a7a83631c143868f268163012408a87570eaa1d6c581833b0ae6072c099874b0bb6175c2e883a3073a06c40d988e702aa03840c887a105061db443680b10e5d06ce3aa875b0eb22c0429681b10eae2c0c19d8573039602d457780e503221e7c3b4881b09e102d63aa875b071e172402481150746070405a89c483631d543ad838f0b92012408a83a3038227140ae8aa9072e156419441698be211ca05ac11b09b22bda058c64b08e602be2fb83a880931d5c3aa875b16060cec2b9874b00921d9c4328bb302d201243b3879d02661d6c3aa85db0ba211cc0d880af1ee202c405a8aef07662b02057c1cb0eae1d543ad8b03067615cc02487670f3a06540708133168a02bc1ce83970ede239c16987df14bd06c60d887550eb604cc1cb83a1015e09f450e85d10bb605a423783a300ba097c45b8bbf019e034c3248f7104a6095406d82911fce2ff20d8c7550eb601243b388650eae2c0c19d85730e961cba0b4c0af02661d6c3aa83a1072e01c47f2827d143a03e40318b5c815f02bc00481690006036406e80df173606145dd4169815e00240998f5b168904ae2fd83cc824b11bc091c0f900e103d617e82ca815f1d6c3aa80490ece02c457785db07420e8c09980d3116e21943ce875716060cec2b9874b0bae0e74397864b01ea03840ac88e701c6297c09180af083e0ecc038805f01f22c5c0f280351411048e3aa875b07460e742eb80e102b2239c0718a5f0bb60e8409980d3116e2b044ed80b503ca017450e40f58eaa1d6c2ed83a1074604cc06988b70eae2c0c2b981cb0ba229cc02f808908e60ecc56085090eaa1d6c2ed83a1074604cc06988b70bae0e740ac8b1d006e239a058c7550eb6176c1d083a30266034c45b886510321e743ab8b03067615cc0e5875916021d2c2e885250e5e192c0588a7309e6017c1d38473011102c63ad87550bae0e8c1ce80e101ca02c205ac7550eb6176c1d083a30266034c45b875716060cec2b981cb0bae0e740ca8b1701c200dc058c15911cd02be46f87550eb6176c1d083a30266034c45b80490ece203c3ce875716060cec2b981cb0ba2172405783a7076601c402f84bb03262d3c224815b0eba10845b1856117a902be2f788df0eaa1d6c2ed83a1074604cc06988b700921d9c432879d0eae2c0c19d85730eb21d2c2eb85d1082e17fc31680af00ba017c50e808903ca11cc52f864b202902be0e585d707460e745a2819501c2056406e851d1e6e04ea024c7570eaa1d6c581833b039604cc3ac8b010e96176c2eb83a307421e4442980af14be0124473852d0606051c0a2802f01ca) (ReplayFast.packedGroup 6 0x1d5c3aa8759160a01241d185d70ba20e741cb804f0336067c0d7815911d60a94563860d175a2ccc01b814111762f4c0358a80854b175c0d785db015e107a0d7c397050617441d1804f033e066c0028fec831f175c0abc0af0829013e3aa8757035e29841418759160a01241d185db0bae0e841ce80af009e056420f88eb158e18345d68b33007605045078bd3048a03747b1404f815e1d543ab81af14c20a0c3ac8b050092176c2eb804f0c1a183c5638a0f082a011c0268089073a0e5c7e9404f8eae1d543ac8b05009e14b4181802f12c6072c141874b074617241c78bad0dfe039442d8af110561e5c0a3811502ae001400180df09ba07045f68afd02be271a0abc7570eaa1d64582804f0a5a0c0c017896303961d2c37f885b10561e5c0a3811510aa215c4128283015e31745d685db0bae17240448b5b082a31bc0c78ac707ce170428680f98a3e2be2027c02f015e1d5c3aa896303960a0c3ac8b0500921d2c1d185db0bae0e74475815501f21054025804f011222ec507805b05561304307830101821e0c28e882b15f2216c33c40f987460e7414185d70eaa1d5c4758155035e29843ac8b0500921d2c56384bd0c1a14a406e8157141e0aa418086ff10aa215c42286bf0c96143c07c8f7115b9055e3aa875702ae23aa0d7c0630eb21d5c807406385061d5c3aa83a30bae0e741c785f90bd6018c22482a50006037426d815511d60bbc25a40f58ab610e2031c5f705061d5c3aa83a30ba20e5c17c81af033e287c56e80f500c6258a224c7570eaa1d64582804907420e747fb8c59000a2b1c47582450d610a961cb8283073a17e43ab875908910a0e14185b91ea617842f18125054916e63ac8757024a0be47a844b9836a12d60918a8e832317e45264125801a2b5a081c57314e612e439740898eb21d5c0448103050606bc2fb8ffe8207022408187550bb617441d183a1072e067c0c880db096a01c407a8125019e034c0dc80030eaa049401e85218a3a04e225ac4b5035d03d63ad875701ea01c225ac7590eae0e741cb80030782005c224c2d30dc906ce00583ff0795064604480af035e01c407c87570eb606440d7c5db0ba211ac239863b165506462dc8ab082471d5c3aa8a47035e2be207ec4eb0dc10226081815b0eb21d5c3aa874b0bb6175c2e883a307420e5c09180e10506035c00180130112001c00a827d01a611ac32581b3022a03f425a841f0c1611240e68521160a06444b04521839a0c0c2968145160e1bfa25ac0490eb21d5425a844911d2183447140fd8eb21d5c07f80fd0dc912d602487590eae1d543a581cd0a42064458288bb096a2b1a290c0490eb21d543a58961128e222425ac3030c1a12d480b41918ae60cec3978191097321b441587a0896b07343ac87570eaa210c42287670ed21e4c0a285b50a5a2c145e58960889301243ab87550e9621fc46288eb039e1304155857306761afc7ba8b34836706cc2ad8f808753176c2eb82db87c60f742ff841e836717241d1838f093210ac0e2817a82470be408181231fda07bc79541af823a2f6a099c6490bcd048e17c898a82070e5c1c78133065204cc024875d0206048c0d781b2854b176c2e88b2b0bce17dc23941af8eb61d5c2f085e50c0e17fc30186730549048e099875d0362181c2ff8c290c160124099875d020606bc31c87590eae0be437086e3024617441cb83a3033a1d541d0839d071e181c8028b4f02122e840c28448835f1d643ab82f90dc21b8c2ed85d107420e5c239827d076606c40d786070c060a966188c290d6a30b2081c75d0e0a0124141810305f206c47f186070bfe180c4238c310d6a30a2081c04900e212e42e88397074606743ad87590eae1d543a585b901f21db45ae896112c6245c081856f0e4e0a9444488650ece210c35f860f0c1a243c35c89468247176c2e882db0eba2f8c30386470bce17dc2f882f908e6048c5f742db826607761cb838f065106ce2ed85d103621bf423784730c923e220d8c2f90496179a0b4c16912ba25040b1890882d30b6c4cf815f154904ce0ee81690ba20e5c1d1819d0eaa176c099863d0c9211bc0388283036203e45f7876d193a31fc2a5895c836304cc324863d0eb21d5c2f186e30bca07740b483970742092413e81e5041a06c2099c1dd02d217441cb83a3033a01243ac87570eaa176c1d0838f04aa095c17c86e30dc2179c3038603053a1e04099827108de211c038864d0366258c57e8161155904ce2e885db026622c423541b185f2176c2e885c907460e3c3b781c1075211ac0d8813285f30e841cb85f90be209f20eec7570eaa191c38d41698bb617442e485610c92095412b879d03ba17dc0b441dd8ba217242b0864904aa095c3ce842b087a09641cb83a3033a01243ac87570eaa1d2c2ed85d707420e7437186e107523d4c2f382c709d6136426e84730c0e17fc1ee80030c9609c411e83e5083e011417c81dd12c2258c4a8890f118a0cc425a82a90c1e07345f68c93063a18d20eec7a30a421e7c5f08be317d2085c0ee47a387420e741cb838f16ae0eac5a4479f87420e741cb838f030a2e741d58ba68a432d6c5f6818517590be63ac87570eaa1d2c5568aab12822a7417c89e50a420c04806479d87420e3c09984370bf2126424b85e70c0e0a723c0c7590eae176c2e88499086a10ec2f185e50c76)))) (q (q (q (ReplayFast.packedGroup 6 0x1d6443287dc91370bb43ff488981ae022c303838f0742180c14e85ff073a0f5c1ed879d18523234647828105da143243fc6050c021d6c3ac875515be2b8c57086f519423234379860f14ea081c4fb48658fbe21943d2486791362b8a021c043048920663ac881890cb19fc45d47df8eb61d643ef47e38eb61d643f1484587420e7411e824310770024001481b8bb6175c20a8f6908391fa660e848118611bf63f486fd18e5206643f8889139e18344e547f5940618344f5479d8eb21e7445b47e988fe120463647d38e16282a3cec759103229543ce46fd88f2320206bc0d716ee1b3c5c940d78fa6035c00185e50522094c3ab85e10eb21fd40f786e281af1f4c14880d70eaa17943ab871b064e1c641d185c9071e156406e86fd038202a20dac8451941035e3e986070c0a17942ed85c9073a0e5c1c787e90522035c129825700060ca40da82ef03721e840508867095106d600186070c0a175c2e4820b1076079c28f886511cd05e609c881b0141035e3e986070c0a17942f087590eae176c2e4839d072e0e3c148825304ae0ca40bc80d701b605cc0da80a90142082c25484392026089c7aa48e980da09f245bc819157a183c4f447d38bca1d5c3aa88e90f2d0ea62f083d707761f4c1d447a3871e0e7417685ff0c060f6428e8653116e1ffc3d149098372028c40d813691d71cf408387dd18520b8c5e948558ba2172406f85608edb21545cb47698eda1da43ab81070eda1c2c54148e98e360c9c3ae892e91cf17942f0875b0eae0e8c2ed85d10b920e841cb84a9014a01b4069827d001611ac33848e38eb61d5435848c58c9a01c245dc61315c9206e62c83a30bb60e8440d47e18fc231ea43fc75b0eb221fa45bcc3919261ffc62b82dd17bd1f4e00487d28ecb0e3c1ce82ed18e631ec63b8c1d0eca3102288cc73194214445eb483b8746176c1d081b9026e000c41d80a0916319fc57246f58eb61d5437a8a38913729d43798ae090331d6c44d465390322f0c32982e1182902c63ee80b091431f743ad87590f061c2c4ee8aa70c262a4a3c1c75b0eb21d5c3c1489b93fe295455d47dd8eb21d540248a5d0fba184456248898c1e1844518487f948a27343098a2e90cf156c7f948658ab613a242ac38f073a0bb45c78b7317262ddc3b2c73d0ec91e8e3d18c8e908f036c0dc813c8303036c0dc8180908b1b3c628483b98b2206e01e80d28fff1d6c3ac87ff1eca29a43078a6a9033194c16f82e3178d203e3c08c928fff1d6c3ac89d713b218344e947e9972e1b345c947e394fa27543078a7e8fc31b4462047df93f227ec30689e68fbb1d643aa8a5d141914363ac87550a191f6e3c08ca88f4b1d6c3ac8a3d1476183451647a3991a2f4c624873d152d1bd6571867f15bd143628686f50de61bc451246f58eaa1d6428681070dea290a3d0c1b901511e7e430883a81630e741c782ed0162041a3cec60d14011e5e3c0879399521b3c62b478395fe281c3098abe8f031b343688c528edb1d5c0838a630e1229923b4c7110e1a013a3b3c70715451d2e33e88a1012225e237ec5db0b92181430384a88dcb0fa41d646818d061a0402446bd8122024c4bb46b98eb61d544d989af0cfe25d2358ca2d156e19fc559468992e622a233cc1cb01ca0bfc0a446358db2179a30fc1050696067a2dcc2b7019d167e3448425101620fa287c59f0e9114365138a4b1481106e0c084e90b4e071220cc4190baa106a25ec4c31f9512e626585770bbd12d63a986bc8893134c067419f83a6067a089c33b0e590436089800102190f9e2f983ca85f3170c2e3846e85cb14c42d184c50bbd0aa60098fd6832b072c19b805d03290a9606c87fe85070c0c29685c1161e05120d7c53502a9048e148825681f317d45f3408986020882035c82b0f05018e15584c10179013e027860b00c60a0c3ab87550eb22c143a583a30bae17442e4839d072e0e3c035802f063e048c20480f9033e258c0e5808911d60c0c29686ff10b620ac3cb8147022a147c17984b481130a0c1d180890bae0e740d740f981120a0c3ab87550746175c1ce80f911d606be7ad815481f3016c035802f009e182c3ab87550eb22c14024874b039a0c0c29686ff10aa215c3bf80f9203622ea07cc7570eaa1d64582852d060601ac01781cd009e182c3a586ff10b620ac3cb8147022a048c20483a30bae17241c780c3038a271c08d80f88247018c027806b05061d5c3ac875b073a0e5c21682391ea90226035802f009e182c03182830eae1d543ac8b0500921d6c3a583a30ba20e5c00080051e56067c4b181cb01122b1c21684bd0a52010c01f88eb11760c0c15586ff10aa215c3bf88450182405c02e864b0a1e287a044c7570eaa0e5c14185d1074600140cf896303960024017804f0c161d6458280490e960e84022804111d622ec181852d0556130437f885510ae1dfc42280c1202e0174325827d143d01ae03182830bb6175c1ce839700d6048c0578f2b082e02247ad800f05a5048e03585db0bae048c0d784170776187a0d7c123073a0a0c03183970112003c17241238eae1d6403181230dc2136c00141238eaa1d5c1d1839d0506175c0ac88eb0eae1d5425c406b8eae1d543ac83a3073a0a0c2eb815911d6013c031875b0b920e841c7842d0c5617fc30086e3047607ac1768a8f1eb6147c091404f8506) (ReplayFast.packedGroup 6 0xe3c61c81790652095c1488027172d010e3c080d7019e02c43ab87550746176c2eb85c9071e12a449786b905fa14343c986470bce1c6438d855d03860ee405a851f09be010c3fa80b10bce176c2eb80030362080c1d583bd082906c6058820d0162179c1d0839d0006094c0f68245000a06c2021c0b107420e7410781370086000a1dcc027172502d61ce838f031e0bbc06e84e5016a1fd40c7875b0eb20eac35282030dea1e9437888b085fb02c41cb838f05fa0ee419486470d5e179a35cc0cf03691abe05883a1073a0e3c14881fd01520294129820d05de04bc0f48003007e09120c7c18f0eb21d54433404383da010a352c7590eaa0124576860d156d0ee6058839d071e0a440fe80a9077204bc17745118c7a09dc12a450d8dfa11dc5c041798c92033c05885db0b920e841ce838f01be1e8c258829103fa05e4129820d00060bbc09a81e709550bf6058839d071e07f417e82ee8957091401f80a0877302c41d185db07420a44052824f041a000c036803f01a505e6058839d071e0a440fe820d05de25340dc817900050bf614887a083fb0a4410840d78f02035c2f18ff50f25064e193825681af033c06b86470c7a00b46398c7718de31ec17e873d0091035e05885e6819f02c4452892f0c86176c3aa80b10eb61aa42e486ab052e12ac06b80cf0eae1d5419388b70e3d055e2f585e681af176c3aa80b10eb6190c35485c90d560a5c25588a501ae30d43ab8755122e243a06bc75d019f00b43f040b58bb6175c1dc8414816302d430380b1074217fc1c780d70116180c14e85e50bc2401412940b58b92176c06b808b0326181425880b1040a18042f285e10ba20e841ce839704a6095c06780df0f46000c0f382450016001423580b4819f17242ed80d70116064c30284b1016208142f2875b0eb21d5c3aa83a3072e0e3c7ee850d06521c644a386fd0a22000c0ab80cf0f4a1abc0fe45118b92176c06b808b0326181425880b1040e081406e84df10fe1ae428841938bca035c045838f0742064c14e82570d4a0c9c01387648d4b0e3c2f280d701160e840c9829d04ae3f9c0138c1c832702c41d0839d0bfa08f412180091fda17f405888450d4a17942f087590eae064c79e843a832717f4352879d0dee0e741d080b1047a035c2f287d31fce064c12a47d3983a11e46104193816217840c9479d8162035c04588bb10891bde1d080b1073a08f4121800900060e3c1ce82ed0746175c2e480dd01b2194c28f8155130e237453a811b031e2f6a352c5fd0162035c04585e50bb617241cb838f09561a944a382570652037c42246b98746022c7ee86b9031e2fd40d08bda8d5f1abc04788a90c1a22ca357c9af0c1a26820fec9b1011e22d20c7c7590eaa063c7a68106831f1bc437b8a76819f0e8c2ed83a101a2001406740b181ae02c43008607031e07f2286c6010c0e035c0fec02718dd063e058860701ae063c0138c76831f02c40fe82090c0e17242ed80d70116181425885e50eb20e8c1cb838f031e1f741d587ff0dfa1bdc37984370876251c3d1879d06523f7426f825500062784473850d0d5e31cc39e8c7a8d5f1204631418f8162181c2ed8601031d0bf663986b518e107f605881fd02ae037417e41fd8746035c04585e50162181c2e485db0c0a12c41d586fd0f463f7421b875b04a620644f080930132225444886111115055e3038601103502c649781fd0bca3fd406b808b071e0e840ab829d0bfa203c06b808b071e0e840ab829d073a0bb42f28ff50c0617f435287590eae0e8c1cb86af01620eac3ff86f305be315c6208479188a10dc3d183291fba095445089e10a1a18443e989e28d5f035c045838f0742055c14e86030bfa176c2eb8415083a002c00185d701ae022c1c783a102ae0a7430185fd0bb6105420e800b073a0bb433d86a50bca1d6c3ac8757074617241cb80dd01b2037c28f865302aa0ca43f1810700a2095437889e1150e2a2c64b864d14e114364d2809111590eae3ad87df0756184c3078ab287571d6c3ac8ae50c222ad20abc157186a055c0fec5e51fea1f6a0abc5e503fa055c2ff8f370a1a0eac1ec8ff5103230a21d5c5ff0c0614341ec851d103232344758c9282af07f406b808b0bb617241ce838f0d5e055c2fe84b10fd20bb41d541578d5e07f42ed85d71852055c40c46af83fa179412b80d70116176c2e4839d071e0bb47f380df0d5e17f425883ab0dfa1e8e2ad843a8d5f206c40c802d18dd0eae51187590eaa28fc3798a3c83fb07f442c85fd01ae17947fa82810d9a32921d4d00f075503e62ed85d101f209bc23941fd8bca095c06b808b07460e741c781fd0c060bb41d48c3118521a0435788e310ca0c9c1ec8fdd17c61ae40d08bc301ba04f2357c3d7113622221d4c38f073a0bb430180d70bca3fd41408fe70f46323462880df09ca0b7c3ff83a9000507f62f2825701ae022c3ad87550bb6172430486af095607f442c49478bca25063ab8755122f156438c41fd871e0e7417685e51fea3f9c06f855b103602c40fe87f58d9e31220fec75b0eb21d5c3ff81fd05be1bcc5058a050fea1c2462b490f8d9a30e2473c5e50bc2294c57948e38eb21d543408281185230d461c873d00922bb430789fc91370e741c78c29186a1f7437b889a91770e8c2e4838f0386036c0e248b78abe1d72432c8e30eb6)) (q (ReplayFast.packedGroup 6 0x273c07c842b01be139c1df8473078a0e8c2e4838f038a106c0bd807902d9267e384899e81f3178c4a08397071e1e8c19480f8941317ac7fb40f98bee178c058804304aa10dc07c83e30bc6273c1d083971f02095421b84df0dd609f2503c4df07c50f1605883c51fde010a502c459086d0f161e2851d00850f1606e84e500060f1406e84e90162000c2ad85db0bae17241c785eb008612641f081c3083e011409c4a0384de003c0fa4a01939e32643678c4c93ff1bb43a049fd8fd21d124fdc5db0b920eec14884ae93f30024113805693ef00244f049f581620f7a4f5cc89087e31aa4f4c0b11f31279e383804893cb273c7f549e3877608f23d3c76b0f4d278611381f493bb09dc23549db872e0e3c0b6832893b318f42f3487990f21aea4ebd00b07592756058875b0eaa125c35449cf8162273631e89c4939702c4106821101620e741c782ef0a3a037480183e0938f18f413b8252938b17c42f349b3825e07024d8c7630e8926964d28c9290f318cc43c49ab844e08324d2c73d191d268631d845f086d262e2fa85e690a30e841ce8245000a030c0298081000602840788850930f18ec21b416782ce07024bcc86d0e5d258e35386ae833b0c2c352410f833206741a3810e92c315d42b0495f802e0f2a4aec2b30d8925465bc8b7b0bbd25362ae80df09cd0ac615880d2928f11dc212492f97a62f441d249178ef22032487c72b0ec63f22484c43f0762109c475c4eb0a86139a422c5ef0472102444481f507be0ae442248e781ba3862471c5fd0bcd237e2ae80df09d11fd612c87f491bb070405448bb868a0ab41d248b78c060f7a45ac01f19e50b7e16f82009167174c2ee81d303ae11a404048b1888610fc6a148ad888610fc69b48a985721b1244dc601113522967dd86fe9143131c1ef489b8452083244acfad039d1f9e1f987e68f870b343e1488b899e16e2444c5ef04721024317487f800a000a40dc413103521ce28e8fef07c213141f084e9080a215a433c4e709ca144c42b4865891e208a17ac7210e360dbc28742f185ea0e2417848618e4a1cec38c44018802101442b84e909ce146427e85de89ff036427f84e690b317dc79f47db87ca1f6a424c84909cd215e2a785550bbd214e280884f89ca212600083ce908b131c362483d87160e6417748338d6a1852417c3ad00ce20b63bc87fc90570f8c1f0847507ca209e7a58424904b002c1ff83cc90470fe41ef48218bfe0ff41ef481f842a077a40dc00b1f4d205e2ff88169033008466143d388ee0f4a40bc3fd07c120462f685e6901f3d0c21248018e4a19523fac21303e91fce16a8213041d1c0e3818227059e0834107836b07491fc618382ee8fdf0b3411287c28fb317ec3ec47ed8a82043a3f5c8530fd31d8c395446788ce0f3a3f3c43f075902b605680668fb71f6c1ef47e5843a077a3f1c63f0c06217a3f0c82910f51f7e2fd83ce8fbb17ec00b83ce8fb711d421247d9802e07e23e9c3ff00a51f3622184248e971aec31987488837037c20d46838d061d2a141c1cd0505040e0e581028f971d3c80646798a4e19e2089c74f02251d0e1868f928dff1d4437f47418e9a1d020e7c74d0e8502ee0e780ba8df71d4437d47298e9e1ca2060c1cf018102f60e780bc8d7f1d4c35f4149839a05220a2c1cd0289050e0e68142828f07340a3472b8e9e1caa397c74f0e5d1c9e3a787268e5b1d3c39646bb8ea61aea3e3c7f30f951efe41588008f5320ac3d447a58fca1f623c6c7e50f191de63f287788f17207c3c54777903e1dda3cec849102d1e6e42488108f2721243e34789907a1e6a3c0c83d0f111dd642788328edb213c3ba476590c220ba2e0c82d0b811d2641385c08e8f20942e047459046170239cc8210b810e163f783848c3f1fb41c240bf839e02fa0dbc1c9036d01de03b861e897b167425e450f8eaa143a2dcc1d70b7111260eb8448835f07540d7412b802e04aa0c8c0130321018e0e780628e3f1d4c80b470380122b3237ec5371fa91bde1868fe08deb132c7e846c9801e3dca069c1d701a503360eb80cc81a3075c068419b83a6066a0ccc1d30331065e0e98196833b074c0ce41c583a207120e0c1d103811b1e3ad86c88d8b1d6c36346c38eb61b1235cc75b0d8505660ea815882ab07540aa46af8eaa1d22352c7590e0506fe0e881be838707440e1450d8eaa1d1a259c7550e8912b63ab8738877b0d2c7d943bb8c0a229210fc21f070a1fac1dcc8570f7d0eae1c285c11f7e1fc218fc7e707090bf61c287f30fe107b60dc80a28363180c25283e282f3030c04141078186028a067c0c3014102be25985c70959010e021864702f1010e02180cf11be02c43ad875902f2178c316831f015e26aa067c0cf0eca041c3248178820f033c08380270ed9041e2e885c90362158442a838f073a0bb42ed80cf0952175c08341b1871e0e7417681790bb6033c2e484a90bae0e5c0d886b901ba037c0f6851f0fb60ca417e41b181621d64021875b0bc618b431585db0bae139c80180030776105a083c1b10a3e041c7f4418f90e61f32083c38f073a0bb442387db0ca6063c08384770e7a322217ec18f08ee322461082df0ed107b60168c14836324240014179808602c40ab4043808631043678c7681af005400140b5852202a2021c7570eaa010c3248917008619243c080d7072e) (ReplayFast.packedGroup 6 0x18fc2fe81568b7b16d42dd85bd0e160d5c48745df9f6e098a1b7c5a506de12ca2edc457130d175e1a6866f095915062a0831702b117462a081548b93197434786c48a533f3436284ad0c3218fc0ab45258bde07ca25cc3490bce18fc256442384a60d9412a441b8af6160427344018aee15f427343f7810e020415b80d087eb18e47ca4039807222ea1e2c03908010f0e01c8872877f00e438143bd8072219a1ddc03910ad0e9601c84b885cb00e417243a180722e7a1cec0390e850e5e01c85de871f00e41d243018d8e1ae415981e984d6094a0eec00f13c2089c03a805483b7010c4de41b582be24fa0c9c7bd075d05b630a87f50cad059e24c843a807300e43cb40f988de004423440f786c2073a058c59906c20eaa03cc9491352057454a407181be15740bd4039807227a2027c8ef12da05844b4404d8186014a024c647064e0952023c6470325010e551815d12b500e60b685e30eb61d5405880390d560eec14b8043008e012461c8025172d011e2f187550eae1c6c02185e30eb61d5405880390d560a5c5cb83bb004a30e2021c04700f2178c2ed85d10e0a010c7c8800f04de01c412a40438086013c023804d016217ac7fb851d07c1013e1d0803907760e74023804d000a08ec006804f01ee1d542f180b10eb600e4354804307aa0eec1ce838f05e61d6c3ac842d139e0e5c32982d30ffe322c6038bad18920b2452740f7808e013402180b114120f82026c0030e0a0134027807100720eec1ce838f05da1da406e865280e3011c2f1875b0eaa02c401c86ab048e276c043404f80f2273c2ed85d11811013603c88550005011e2f18755008e1d5c38d8049864e1d543ab85e30e3217243ae875b016200e435586a9073a0e3c1dd829716e6070c17680231eda2f0a023c0490bee011a024c079139e176c2e8846f00e20e5c1d085f904fa1d5c02483bd0bd6322c6038b5b04be1c1c50c4049939e0e5c1d085f904fa01e42ed85d108de00e43ad8759073a0e3c305804d009232746078b6304be0eec50a8a17047a2722026c60b07420e744f180f8809301e44e785db0ba211bc3838070808f0e841ce8397071e011c2218b55087e011a01cc5f90071011e4e78c5f08822d7201cc049007218841d0839d047a0914023804d008601e42f180b10eae1d541cb838f04a6095400189fb01be0f8c0ed8328809b00e40248621139e0e741d08245009a011c18085d1072e000c54480f71fda066a024c03900f2273c2ed85d1009e07a402484690bd6059a024c039009e07a42f68048809f010c03c80390bc602c42fc81b5009e0f7a0dac3a1073a17ac11e4179800a05e20b3c03900f2176c2e48167008612bc4fa4167939e0e5c1d0827d073a08f41488850809f27ec129404980720e841ce823d048a01e402189f513f6272a01cca0103ba00e40da86b502da10fc2f585f718b900e60da8049009e077450086b502ce010c3ac875700720c045648ad907aa2b3c37885eb191d0c0603c89cf0bb617441da84688073012402781b503ba19fc0b38079139e1d6c3ac87570bb617442e4842d00722bac56c8a0b14922b0c25784690786027402a8a57117100e60248079139e1d5c2ed85d1007230245574039836a28040ee86b50092013c33f86b702ce010c1e880790a5200e43df885b0bee01e44e787570bb6174423489f306021bfa01cc9cf0eae176c2e885c907ea0fdc1d38469159228d44f984af013a00e445741dd8bb601e43ab875b0092059c573875915fe013c50089cf0ba217dc2f5846915aa29b43788af503ba3c9421f878318b9076e26f8718809328040da85eb00921ad43e240498bd6076c3aa87570bc61c642a1816d0bb601e42e889cf0bee11a40b38a01009210fc53686cf18790126024875b0eb22b4c4f8842310063d043768c8f077e319a0edc0490bd6176c03c85d1139e17dc2348a010bf206d43ad8759134a1c1c63589eb18222b4c4f881db077f184c1d641dd80f23cca0b3c5f7036a01e44e7875b0eae176c2e8846902ce01c40ee867d15a9059e2f585db00f217444e78469036a05b423f8475008628042fc80b10bae17241d0839d072e0e3c21f844312a22d544fa8ff707c6107c00180c30106028c544813102cd07760da8a010bb601e42e889cf08d2077402485f90bd605b423f868108ea010c058875b0eb227c45698a3307be0f941df83c50dda30321e2c5db00f217444e784690eb61d6456980490bae172410b81db075a25441488c1883b70c043fc87750cae1c1c376833903b6296c36f8acb0ad6149439590070df50efe2ed80790ba2273c234875b0eb22b4c02486ed191d0e8e7dd874683bb19f4462416d80f23cd207cc75b0eb21d5c56a89f30c1e2b6207ac7750cad01e60b680f9078a178c4a0875b0eb217241c78043093207141d1807901ea2f7c6548bf9034207741df86ed13810efe4e78c9d0d6a0ef62f58c9283bb178c4a0816d008603e424c83a3078a03d45ef807917f206844e78c9d0b920e3c0e287550092013c568864f00e225bc21583bd03ba05a207ac9e50d9a178c4a0816d008603e424c83a3078a2f6c03c8bf5034217241c781c50eb61d5c2f583bf191e1ad44e140798bc601e407a43bf82da17ac3668c8f0d6a279a1d1c9cf17122e5c5c9873d00921ad42f58b8482db178c4a0804313aa3fa203cc5db0ba2))) (q (q (ReplayFast.packedGroup 6 0x1aba575c86f0e4a1c743b3872903a60e7c2ee8fcd12ae18344a1886f03a21d9c32680790e5617642e581d30bba174c1c6856b12a60ecc3578469082a125c5524ae58e9e074c0eb888703a224043b385cb038e17741cf838d193612cc0b4859915ca182c7e6895705561ad444a4ae583a61d3c0eb8887038e2b944ab82ab1f552b960e881d3120216642ee839f0d8a19ec0e788a510ed11ee39288cb0bb20e6c572871d08f61a92574c6d712a511ee3b38c9b03a6075c44381d115d2255c326864f00f2244c2098b3b006e00d44a186291219104e0eb85dd0ba6075423d862908263dbc028447b83ae0e541cf81d500b2014c11c847a95d3074c0eb888703aa2b64311890d15cf016401a8b3a95cb1c942e5838d0d5e12cc31f87208ecf172c1c6870509661d9a37dc1c70df52b8e0eb81d1111e0aac4cc493d83a2074c4cd815f127906d60e881d3036923060e881d303aa23040af88c88df720a442d86fa95c3018c0c2814495bf25640ae89ba95bb05742b989bc919707440e981d5119605744614ad98bba0e7c3128fcc8ecf07440e9876702d12b5e05f876b0c3d1d9e2e983950e0a12b43af87090ecd1d7e0e881d30e221c2c0ed470983a2074c38481b5836a26721d0c4590022281421c88a107420f2a1e9c477079a0f3c1f2843d0ebe0f4a56ac6450ab21a04270857d14820e5a074c0e907612b4e1b986a30d5d2b46156827c959f15ec0cd4acd861e0404565c53b02b12b2632186ac958f12cc30986ae826b04d4562c5a703812b0e15b80d29583190c14b8256957f3fec47488b6957b0f8426283e295770d141694ab78872130c21d4ab58c721cc43904ab38aee11ba30ac3f3043a1f9430a87650f591a4e34984c70d8d2ac60008ff8955f0a54144838e88cf00442334aad88b210d216dc5c50b8e0b6a555c25906320952554c64704ae1c8c14a82970d5d2a9e1fd83cc8d6f130c20084e90d6e139a552c64108751e063c087b08a1f191c39885f10e421c6c7cc83730d46143a54ec25f03bd2a5e1cd81d1071a07541768136952b0164549c053001208f2547c60505261ab2545c1d703aa00140294a898bba174c40885e70bd211ca543c1d703a2028a542c5d903ae17740ea805100b2002c20a4a8383ae074424c80a294ff156453ecbf70d9a2fca3dbc7b703bd29ee10a867494f32c7c10a8bbc8a4307440ea80dd0a4129de1cd81d7073e0754002805100a629d67e7823c94e7321c3688c4294e32d843688b5094db1b4461b4a6b96ce05aa534c33b0e55274e61d86cf18c9236607280e30325228e0eb81d513a6236401a88a294cf0c34182820e94cb10241ef4a6180a2015c26985b894bf307c1718bce94bb17a4471482f888220ba52dc05700a214c4269839694af0aac26084b494ab1a643574a53860614b40a38f7d017d293e047835d036d29362e2841494970c1c15782030485292618186fa948f16b40e24a45804a006c6724a439f0e0d9c0e1851b0b4213a2520c5370a5e0f8251ec5c30b9e12ba14cc607053202841b682109143126421b46cb8d9622847e64a398c0e1d5c1f18531083d28d6320849f086d1e363c687fc945f167425849f9841e0dac1828038939728bc6c74449801211241878309139607da224c051089227e2124c5e3049207ca519c3750b5a070a518c579095907ae0f5820c945f1ad46c84a2d895a1ba2292c287048e1492513c25504ae09b4133828f071d289630082290616083a4fdc24711351496114825304aa2754292828f060a27ea50ec26f14391d66263875904a6099c1388fcc943f17fc2f78009047207d41388844943b094c12a842313cd2866137827108e5285e2e18472941f19241b9836904ad283629e853902551ef6324836b0f79258e1b989628fbf10dc00b85fb0fbe10e44af85370b3a15d426283969417192421b8f8114130f7c1f188e98b3623a2500c6b50cad27ae13885f50ced279e007826f1406279c4f581f893f70cf41c749f584fe094a4f8c25504a607d40fc89e9067a27c24f5c33d13d527ce3218252901f110440783b093e30d944f5c2af071d27a60fc830d03e9279e137800f14060c340fc49db8012089c4ed49e58c0a0a6c10849e39dbe0fac76949e18afa0e5a4edc1f5068a07da4eac2290c02083a4e7c63d04da09524e5c5e1041d11c626184ae88db11c42e7846c868f09b4364800f068e07e24e4c34100fd258e2d48962938708b410549c18c5209124d2c5a309d1261e14886430c0a215e42b812292df18040ab496d8ab213a24b4c257067e094a4a8c4e512c213a215cc2870572094a4a0c29304a5243e118820c8d67190c30286b291d314c41d248c5864e1c8a45dc27511730c8c12a417184ee14440428083068205c4006819a915f11541fd839690e71924433c60704ae215e106825306c60c1c3fa485584ae1fd412948518b5616b435947ff8c9209523fac2b5067e0e3a3e2c2290c0218c23dfc20d041617943dec36304ad088e1118267041a17941294797977a2c7c3c1c1d703aa002411380508ed3075c0e8875d852202823adc55b02f51d66263869b05661b1a3abc60707bd1d562f285e10cee1d0e3398703899a1b1a36fc4d10d711ade297868f8b460e5a340c559087119fe1b385a102ee0702329c2b711d105e6061800502f20204310c34b0335186629986a48c27) (ReplayFast.packedGroup 6 0xd662e5838d0d5d051602185cb071a051435741a780862304296830303ae074c0af888509821d4c2c786fa828b075c0e9815f110a163c460867b0d3e1a8c35389350122063c0a28af7127905162968144831f074c2b38563127e18d449b414583ae074c44284c105561d4c2ec81c70bba20a439c85c1109620543bd84b5090e02fc305860d07a200bc20e89308113075c0e9804302be221446081d106f60d840d381a306ba0d640b48919124e165457b893b127a1304529803515de242a021c1d103a602244cb8145153e010c1b0835d02d21654515404383a6022449c81d1132e17741cf8145153e1b147e681ab00860cec2b9867b03aa23840c78aa10a5a0c0c2dd81d7114e1d9c0e3859702d216640e7887b10fa20a417e84b7053e2a6434d8a2a8b2f17741cf86c503ae229c0e88997038e165434b8a2b15320a7c2cb84b7075503de2cc80f685071fac37f41ab872a174c30984ac828b075404488e1031e2a8429683030b76074c49c81d7114e07444cb839b038e0e542e9839f055613041418043095a05140318333066e061c0c58a5914263e7436d802f006a277c0f286f7048a18047cc414583aa23840eb88a703a2265c0e98361034e068c1ae835902d2294c5158a6315ca00bc01a8a4b13bd018e0d584c105560eac1c28189031a01ac55c8063034205120d5c2ab03550a0e155852d06060cec14181ab835606a40d2838500d62ae45704283867615cc26082ab0a5a0c0c1d585c1034e068c3bd8063030a0a0a0c7c5bb0112075447081d303ae229c0e889970ece26ec0c782ff05f6277c52c8ad915ee2a7c0b484c10b32075447081d3127207444cb81c70dae1b5454d80430ada149c4fe45bb811207444cb876703a617741cf87530e9a1d3c5898a9f02d2010c38986c51f9a1a440ab418f811227044dd818f03aa23840e9893903ae229c0e889970ece071c1c28fc915721d8c4ad89df006a19e42dd8a9a92b702244e089bb031e075c453876715b2256c2608a9e938307444cb81d306c20c6a4ddc1d3011224e40e8899706660cec52c86d50085256e0ea88e103a624e40e88997038e0e147e48ab90ec616ec54d856d0a4e03941d581a50289229655c806b0a5625622ddc6d3008615cc395418f83ae229c15382ab13be2b6454f40898ece075c0e881c71196063c0ae832f112602242dd85b50a4e14ac29689b5134626ec23d85930f820bf415382ab12ce256c4dc47c183a20bec36b89808b27074443786d3138111ee0e881d306ae0c6e57b8168811307440c7815d03ae224c19788cb0ece074c18d8967006a0a9c17f847b02d22b5c4dc84c115ee26ec3078089018222943bf408985fe0a9c01a81d103a60e541cf805b00ba0614027814904fa1e540ec87c101110a1617f82a7006a0e14142806b0b252b5e0eb81d11126071c2ee839f0d8a1a5c2ca89ad014e25dc25b86bd06a62c2c56b447b91960bfc0eb81d102ba224c1538035065e071c2ee839f0e9a0d5c14282fd070a061443e806b018216cc26081cf137219ec362431b83a2063c0ae88cb0ece11ec18d830305f626ec4c08ad913721cfe0e881d302ba2bdc0b481d71126130419785d90736071c36a86a515ba26f438e860b194e1cac435886d0c6620a439f8a5695ef17642e5839b071a2bd656386a48637063c0ae81d103a60c6c1a9835106ae25dc4c4816915df2bbc3f0869f0b960e3439084b28fc3172c1c687e095df172c1ca85d3071a12b43898ae515ea1aba3f0c50d0b93191c39045958bba0e7c34c86c48637063c0ae847b03ae07444498767038e074c1ca85dd0ba60e7c18d82a3053e0aac027897713721724362895b0cf61a6c34c89a3135a05a439184bf0b2a12b40e78add0fc10c6e0c7815d03a20c6c4c088cb03ae224c0e3847b065e05ac5b382fd10de2bbc36e8af113690c6e0e3818f02ba11ec197816b16ce232c071831b02912bc6072803102912bbe0c7832f02ba1d9c0e88add13831cac4de495b8bba0e7c3138fcc92b300dc25f86ef8292164e0c280c088f707443a9875113722b644dd431b831e07440ae88cb03ae00c444942cb8c8a179a0c7c8cb0736075c0e881c703a60e7c0ea8901110e0d5423d895b031e1b543698925021a254c19582fb01ce149c5868285121a2b644ab82ab02d62d9c7cd8149059600bc01b81d91382250a142c035054e29ac0a4418f8ba60e540e9847b12b612b40e8890106aa232c2ee839f12b22bbc7e6895715e21c4c0c7832d06560c6c48989250db6179c142890d0c1e311a142c39b073e079411e820504ad063e0e981d7110e1304155852d06061d440e382fd063e0e1442e8651031e01ac37f8a490c1a183c4a1828503a6075c44381d1120217642ee85970b2606a44a78955017e0f54017841c850b172c1c686af0cf6074c48681d7110e0aac0e8890107361bbc4958af5123a293c0478285022a07ec1794af587360e7c351820315e7217c11e4af183a611ec4ad85d3072a2bac2564aef8ba60e542568ae515d7191c3914ae58b960e34563447b83a2074c480835503ae221c46585dd0e4a0cc423d8959060614b4572871d15d6182c57782a3053e0aac489891d12ae1a644544aef8a5a0c0c3a781c71f552bae39283030a5a2b9438e874f03a6075c44385cb038e17741cf838d1f9a255c15584c105fa2bac7bc8aed8cf6)) (q (ReplayFast.packedGroup 6 0x1ec0b18161028a063c33d808902d20d741ab84ad039e241c43a856706621fa2044c18f0cf605140e9804300f6058c0eb81d102c22204044890309821d4c0e383950ba6069c04981ab14ae212c41485670ac6241c47e84ad0e2618d20d5c04300f6058c0b0818f028a074c0e880891206182c04981a703a6075c0e8888109820aac3a981d5117a17642e5839b071a12cc352863f120a0c0c306860f11ee23b411081ab0506159c2b189070c6a23f2141c1a703a6075c0e8888109820aac3a981c70e921dac01180be844317641cd85dd073e0e8a0d5c1d303ae074444081d5117a071c2ee85d3028e1e545b3876b0e8e03042b2856300b623e43b888fc8127074c0eb81d11102180c30286a30d4223c405388fb01262df40168b70834f074c0e881d5117a14b457b8904831f05140e9804300f6058c0eb81d102c22204044890309820aac3a981d5117a1d9c0e3818f120e159c198872b10da20a4293852d11fa241436b8af711e605a417d85bc831f174c1ca84ad06b22baa0a2c04303a607442e5838d0b1a05a435781d3008601ec0b0816303a2162c47d858d02d2174c350814506620cac48388f30db612e20a2c07b0086058c0b081d103a616340b4858b11f61a9c47883530d421a7433d81d5117a162447f8af7120a0c0c0eb88810112240c26082ab0ece071c7bc860d11ee0f54141836f18f208440168c368113010c03d816102c607440e985dd073e1b14044858d0b1605a434b88fa8113010c03d816302c2051404481d103a617741cf86c51f9a06ac48383310ace1d3c3b381c713f905160e881d503a622f4295852d11ee063c482408980f60744021816302c2074c2ee839f0d8a3f340d5890706621d3c33d81d71102075445e8767038e16cc25b84bf11f623dc0a2869b031e05a4478890506ae0a7c181889480f7010c3b381d703a2071c0e983950bba174c1cf88c1011223d4447822100f624f418181a70b66130425b84bf133226444c686c5028a1a6c294867b02d225c40da835f053e0cec44a41a783a2022402188c103a623d403d893d0a5a08842b481c7034e05a42c6831b9052216c3768a48834f172c1c686af0442010c460807b127a14b40e881d3011223d42b481c7063620a442d83030bba0e7c0d38fcd0c161bfa0d3c1d101120ee44c8867b0442010c460807b127a14b40e988f50ad2071c18d85c10f321dec39c88151052212c18181d7111e17641cd85dd073e266457181a7096a256419a860f131a00bc4b28245083e10742fd83d10c06121c04989710d3e179a1dcc67b0442010c460807b127a14b40e881d3011223d42b481c7063617043cc877b1052212c18181d7111e17641cd85dd073e051434e86a113322b8c0d384b512b2183c4c68965066a0e8e01782451f06107a19ac7990ef61bba18dc04303a202242c5899106b21a743538256850717642e5851f01ba1c8431a84e6834f182c04481d10086230403d893d0a5a0c0c0e988f50ad21d9c0d581b506760a0a0a2c5dd073e1a5c362407b84420744044804303a6069c03d81450b1a0c6a110c1d10112074c2ee839f0ea61d344cc816915ca3f3203dc1d10112074c02188c10ece17641cd85270a4614ac4c98995131a2bdc0b483350d4a063c57181d113322bdc0d381d7111e172c1ca85dd073e0754305862912ca00d417f80c10efe01ac1dc884b044212d40ec867b0cfa26441ea84a90c921ffc391843904fa2cec03d8050866b07440eb888f03a623d42ee85d300b6017c3b8898e831f17741cf818e834f07440eb888f0bba0e7c26084bf133226340c7c6231f99051602181d103a6022447a8569038e20a42e0886d0f32010c0e881d3011223d42b488c10ece07440eb888f03a623d4534899d0da61b544c9897d05f62bc2044c0431182075c0e881c703a6057c2c78885028a05a43a6818f1276130404481a7127a1b4c36a89371242158c29380e70e8a3ec427841a78ba60e5404484ad028a1c8c32285e30bca075c0e9804302be22140c7893b098207440b4874d0b1e23042ee83030a5a104c1d1860d12620cd40e9804302be063c49d81d1028a05a437681a68747071c63e86ff0a8a0e8a209c6f903ae074c442893b0982071c2ee85d30c1618ac37f885b10520cd62b2856312663cec49b40898112075c0e9804302be22140c7893b098207440a281690e9a163c4608767038e06d438e85671936328c327864d0d6a24444998c91066a24f4181852d146d0cd60eb81d3110a104c59d8037006a24c4314890a8113075c0e9804302be22140c7893b098207440a281690e9a02242c788c10ece071c1ca85d30cf6073c43d835d095a06d42b388290a5a0cd449e435d8c7e1c8a19ac8750ec621ec0e381d30ace1cac41483350a4e248436b8936831f07440e9814502d202240eb804302be22142c788c10ece17741cf81d50d8a3f3433d860b0356073c38e88771f76063c49e8ad90c462b9c485418f860614b437f414583ae074c021815f110a1d9c0e885dd073e051449d86c51f9a165434b8919014e023c3098b94828b010c2ec85cb07360e340a28359031e2bd449e418f83ae074c0af88851232023c26087530b1e23040e3852d031e1ce43288117149d063e0e985d903ae07441ca85dd0ba6159c2b1893f126e12b40d58713031e180c35080a71706183428084151261) (ReplayFast.packedGroup 6 0x230c0be80430c96071c396886d10de0bf418182fb06be249457b81690b3220a42938ae880c7074c01d893903a224041aa81d51186075c443817d0086192c0e3839f0b7e16dc25d84c1096e01e41b7894f0cce196c33181db122a018c396886f05fa0bfc181890d06be189434989c480c705f42e581d103a60e34382870b02d21a5c286403b82fa010c32581d703a2018c465815d112601ec0c4803b06f20c7423d835f0a5a03040ed8add022621a44358b670ed6062c0a48147030a008c05d418b82fa018c0ae81d103ae224c465807b031200ec1bc80430c960c740608add03b6044c43688a5134621ac319835312ee0d444c4802f006a259c525860b0c4e1c7c1b740c182fa018c465815d00f6062401d847b06be14b40e881d306ae05a41a9897706a226240eb8893065e010c32585cb038e17740c5836f09820304027866f1352017c2b8818d109601ac4098829017a112c23e808b084226b435384ae831b075c0e888930982172c1c68aed034d0306260805d04c61f247db806b1086030435f802f006a182c52589668317172c1c68a548313075c0e8817d00c60574449804303a61d4c3a7836f137a198c33289a9010a017c584407b83ae07440be806302ba224c02185cb03a60e34151829f0556013c4bb836f0cba199403d81038d321c84286407b83ae07440be806302ba224c155836f0086074c151804f0cce26a402f866503b61c7403d851116c100ee0e8817d00c6057419788cb038e074c01d85b50a4e14b44da835f15ee1f040b482fd0b261b4c3af403b83a205f4031815d1196074c081830305f60d7c4c08af702d21b5438e875f00761cfc1b7410383ae07440be806302ba224c19788cb0086192c2ec81c703a6177430f82fd1f920e143c9879b0c6621bc7bd8ab9114a268c0818285031606341d58add0ae206242b68079029226d4331802f07660dbc20f860b096906360be806302ba07444b389a303ae224c19780430c9617741cf85af031a1aec1b786270d8e06540ed872d00f61a5c34c86bd135906560eb81d102fa018c0ae8893065e232c021864b03a61994331804f13520174132819511b211320c6c5af011607440be806302ba075c44980430c96172c0e985dd071a19ec24189ad095e12c4210863b07aa0f5c4db859102d2143439082831352017c225418b838e018c1978fc902060bf4437861f0c661dac0eb81d102fa057444980430c96172c0e9838d031a02f42d7805d00be013c03c866f0cce076c1b7872d034e1c1403d867b0a19040e0eb81d102fa018c0ae8893065e010c32581d30976130403c836f0cce013c02e85de80c705f402181d703a2071c0e985dd073e07544cb88e1114e062c081833706be1d4429685f1156a02240b4836100c62a7c1c1860b0d8e18dc1dc8a990d26179a1dcc1c702fa07444cb81d7114e0754470833706be1d4429681030316074c0218ab5011205a41b08063153e166432584b7012206341518a130cca076c2b9882912f1063630f83ab0ed6063405e43838ea2192c3e586ff1546217433282fd0546284a19bc17d1382040c0c581d7114e075447081d1132e010c32581c703a62ad404481690e9a0cdc54f82ab00c60bf42da852710de2a6c39786d315450cde0e881d302fa010c55a8089077205a2081c18b03ae229c0ea88e103a2265c0be80430c96071c0e9838306060bec1af8a5915ee05a42cc86d50dae076c54d85730a4e0394397810310da017402f8829142601e42608667153d062e0be804306fa0dfc19b818b0666061c19d8a1314b22a8c3328a9f0a46075c45384c103aa23847ce85270a5a2a6c36b835e8a47284c021866114b2075c45381d511c20e6c1cf802f006a00dc4ef8a9109e307947e7824489731cbc25d89b0896b0aac26085b0890f074c0eb8887127205f402182a30556244c332836e8747198c38440b983a2074c0be8043156a121c073815f011205a42c6874d03ae223c2b488c1038e075436986d5021a264c4be852701ca0bec05c40e782fa121c4608043156a192c0eb81d1038e074c0ea888511ea02242c781690e9a0e8c36986d5021a24dc49085630a4e0bec07380b9976e152c5d584f10c76024c40e8fb1167e1e643a280b902910e8e0e881d311ea0d842c781d7110a23042ec839b03aa06d438485670e4e218c43588710c66073c33d86a50c161c7c49d86250c460e8c485448780862ad40be864b0bb20e6c0eb81d103a607540b08163110222f404481690e2216341ab8487120e0cc4394886310d621c431981cf0cf61a94305871f1206189431183a311d9121e0e881d503a622f436986d5021a23f4479845f81ce2eda1b7c1d103a6255c0ae89b8807707440e9817d0b960e3425981690bb20e6c35288cb0086075c0ea86c10c4a188c02c841306de00d401d88aa882707440e9890d02ba259a1dcc5d907361a940eb88a703aa238402186c10c4a188c4ef83a380b200d41b7cb3b16721cf459b435f82fa0d7c55041db82fa07440e981da84a309c4128435f83a2074c56f435d882a014a141c6390cd105f60218ab503a2074c0be8a7c844318dc52e41ab893e2a920d3c2ab0d75063e15584c10e95051631d809388be10e2044c5cb071a12ca021c1d103a605f40218bf30d9e2f9203dc07b0e1a1c2c4df407b933e265a021c1d103a60e542e987670086))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7440ea81d302c622f418181d711021d44021864b0bb2071c2ee80630aca158c47c88fd0cc619bc481804f05560cb425a82fd0c16183443e88f7039e1d041d9867d0de2105447d83d511fd018e021817d007600c40b0816300ba0d5c2c68711006a07440ea81d3117a14b43a881c70e7221c44ff405d83a6075c0e888810976130447c8663120500c601a8751007605f4021864b03ae07440e381d3118214b41818ab500f2057c2b4888f011205a42c68031006e12fc035806310520dfc151886d0e5e013c33281b4806300ec0e881d302fa010c55a807902be02240b4858d03ae223c2b48035118214b43a881c7006212ec18d4031807605f403c815f03a226340e980430be22ad404481690b1a15a401a88c1060614b43a8864b0bb217741cf898f006201741d380630cb6198c0da87cb0c1610547c286c680c707440eb888f038e266457184c100c501760e881d302fa010c55a803b00f2057c044816903ae223c2b4803511820c0c296839b072a0e7c1c6807b13260ecc634854b0e12316c32f866f0126013c02e8b5480f703940a484f31f621e42018c1d103ae00c4447407982fa00ec46081d703a6221401881d103a605f40218ab5011205a401d88f50b1e075c442803511820c0c29687510c96071c0478091127601e41bf82a31222199c3328933097206d203cc1d3038e23040eb888503a223d42c7809112760d8403c84bb00f60e8c49940918556130403c408f83a605f40218ab50076159c2b285450a8e06d44998c870cde1ffa03cc0790b821dec05f407b83ae074c442864b038e16dc25d89330cce198c48a81b505fa21bc396406b806e12fc031c3350b8100d601a803b02fa018c0af81d102c2266c2b480430c96074c2ee839f156a022405c8169036a1634384833b0e5e218c438806b06f62b8c0e786250cf61b1a035c06302fa00ec0b0815f03a2266c05c81b5067615a4021864b0e5e21ac319803503ae223c2ec839b0d4a182c312806b0d7e266201ac03b02fa018c0af81d102c2266c0ea88c903ae223c2b480430c96074c4b28035156a022405c8169036a1c2419d872f10d22d9c33c89930dae25f407182a5176d01ae26084bf1332188c4c64063807605f407381d103a624f40b18904807705f42ec839b03ae074c01d8939110e018c15382ab121a0dbc035835f0c4a1a92035c0430076018c0be81d31272075c44382ab06de01ac153890d053e24741c081d112020754461839b071a14b403d8147022a04647de892a80f700ec031848703b6074c0eb88870546244c021817d12720aac1b78667129215bc1bf864b0f221d8c05d872c80f306840d48b11028d01ae0e981d7110e0a9c486829f123a0a8c48981d511860e6c2ee839f005e00dc05b80b31286189c12282430d8e09ec14d8b3c80c707440e9803b1202075446181d7110e24e40be804307360e7c03c806b034201ec1be832d0656244c49286610daa0d7c2968063028e00bc01a8037121a13c44a140638086074c01d807900d6022c0e8890103ae221c047891d0122253c060893900f60cac49286d506be05f419689130cca0dbc0b480f70352018c1aa864b0f1e1e544388633021a1afc307841280f707440e9817d008600ec03c806b011624040eb8887011e2474048894f018205a43a681a112720d540ea88c3038e02f4089835f00f605ac5b381470a4e1b4c4a941138a5a0c0c5d240c18b9617741c686a715a6143425782830c7210e205ec0f703a600ec0e8890103ae221c035808f123a05f40d4808b00f224e41aa81d51186010c2e5839b038e0e7c0178035006e24344a180bd06be1d44181831f02d621c47dd80c10c7204340b48ad31f9e262c122410d83a60e7c1c68741039e1bcc33d892b04060a7207bc1d3007607440be80f7127101ae0e9803b127205f40e8806b01ef1c14044870f02d101ae0e9803b03aa230c0eb8887006201aa060c1d503a600ec46180bd06be14b40e8817d011229243768168817b07540e9803b1186010c55a86d50da624944a9810d08bd01ae03c806303a600ec49c81d112020d540eb88870086071c05f806b017a0d7c03d86d5156a2494589832b070902f60e981d70076221c03181d112020754461839b071a294c08a811905de24aa03dc1d503a600ec46182fb0daa249203cc06303a600ec0eb888700f202f403d80be817b07540e988c303ae00c4443407b8176074c01d893903b60cc4021864b00f61df203cc0790e3a07440e9817d017600ec48081d7110e172c2ee808b034202445ee894f017a148425840bd8076074c0e8890103ae221c048894f011e24740be807902d202ec03189390086192c33d869b01ee21e41b7407b8ec61ca203cc1d303a200ec48081d7110e02f44a78079011e247435387e080f300ec0e980bd129e076c03d856b12a607440be856f00f216bc49c83310e9e018c480835503aa230c0eb8887038e2bdc1af83030c3e0e143b587a9017e06dc01780370236250c4aa83d50df902f60e9803b03b601ec2b5895303a205f42b780790b5e24e4198874f00c624041aa81d51186075c44381c701222bdc1af83030c3e1dac3ce80bf017a00bc01b805b12861bd437e842107a2121203dc1db00f602ee38285cb071a07440e9817d03b600ec49c870b096605a203dc1d3007624e4198874f00c60744480835503aa) (ReplayFast.packedGroup 6 0x127422e85f914ee0dde0e384f709c214d41bb42ff804e1122065c001097a12c406582fe84c70f44013826308f9120e0108482897f39f41aec6cf1d3106d62f181b50bd617e42f0800106360a4c0ea81d70bb20d7425a435f89ee1382131c5e304c60d7a18dc5e106360a4c25dc211060e0832242c485087512e6061807e896f1da42f185e10522215c0fe435f893e0d7a242cac1052e19fc05440c588fa02762f585e3086e178424280dd01b201f404e80c5096a0084016802b198512d61068211060e0912242c5e30909122e36786d11d3d121e73e82191cd5121606180d900f9120e0158cc488fb112423dcd8b08bf1b3c6d1431d80a601441f282130ce905be32b861103bd034618e865680e7000421c843700fa132406883f7072605bc039444d9b12112e3678d9a88930e8c367802b01ba35da209c6cf1b510f0e12a820f06320b5416243b9805635921d1c0dd01e300ac6b440cb8002032c1d180f101010ed604183838d9e1b446d740839b2e1b346ca407d80020e0c0418081069601f21d1c0010196131402943858f0203b21c1c001087205bc040438188560de21bfc3570b86171c2e2817906fa0ed420a85e908d10df6061800106f90cc619885ab03820d9c04f825686fb0134031c06300a90cc606180a1052e0dec198817886f7170c2e784a882a7054c02840f581ea1fe21bcc0c306ae1684051437785ca01321bac3ed043a27b21b8c6b50d0a1cec1b7c5e308721c6421e880086bf17c42f585e30bc20a5c0da8fcd0d590d661d887f70ff21e7c3ba868510c219521abc0c31e9e028c1aac37103810d4e149821080fb066c03e835280e7066c03983538af610e20a9c15302aa14fc02a435180fe020c2c2819a867716744b04337867a095219ac1c7072e122421b4331898611a2197c0010812015a196c1d303ae01fa195c345067a1ffa18fc1e30cb20c763ba87ae810f095418e82fd08d2021a18ec25505fa021c267807e8637178c2f0828b052606d41088257062f0d8c1c741c788a6071a181c4950a320b6a17fc453086e1324040862101050a0e26f843b156e0a0a17dc5e105f50bf61a0819a85f7144c52084e4825b052c0a6812d041e08441578244854f10ec55b868e823729444bd811b11a90a8e2d081be823b04744bf811911ad04861848154823b048408e88c6853f10ac270428b852625a2142c4c909610a0e2d184b084f70a4c1064273892e10ec55f843684d315d42be843884cb037406c8d5a84c7122c229843684a31454272424d8ab2039c120c6b7087508fe2ba8396844710241f041db9ade10fc6b941cf84e6013a0e3c45d072d06d6134828b04a502c63a680b0835317fc42241a78bfe0f0a0cac2270891063e1268524831b0d944f3418b87f222ba0c4c8671f1505f606a8a8c82d70a3c3df416990e63e2a0b1c28704450136002804c82c317dc429415f8c7a09420a4c57314d1051e2fb80150a120f3209ac241073208fa089c027148904363218a8e8207261c4f240f78c8e22ea073c6450d0103962f787c481830a4c35940bd8bfe222205dc649087102e61b68134816f181c1f140b38bfe2992049c375148d024630383e0811f0c5c2e840898b06175a03dc64904ad01e62fd895e80ef160403b406386260552030c34d00bb15fc256404f8c8e22e2021c50109ca00041e6403b87320e4c1694035898a10da018c5cb03a2074c1c680430c9605f401d803102c2058c031816900ba00d42d785b30b1623ec027890706621cb4435863300c2143431c872080c3074c0eb81d1110219ec34b81a71205013e0e881d302fa018c0b4803b0062058c0b0804300ba00d42c588fb00f215240eb8881011218e414185e711f219ac027808500c21ffc5ac40798b960e34035c6a10d5d01763828088806b07440e9817d00c605a401a803b006205840ea8163117a14b40eb88810ea2010c32585cb038e0e34035837706a623c403c805d120e1cb443688290976130447c89030cb6040a02ec043006a1d440be803b006205840b181d103aa074c45e852d00d60ddc031816906a623c403c805d0f8e0dec0eb88810c96172c0e3838d011e23e4048807b009d02460308262811f197c337825480f307440e985670aca158c48388f911fa197c1ac86a30c6901ae0e881d302fa018c0b48035007600c40b081d502c622f429681d711021d44021864b0b960e34035884d00f2013c19682a300ba16dc2b38565120e23e4331890315da1aea02ec86f0c9607440e381d30b821cb402e890680f3074c0eb81d11102071c03c85c10976130447c8667120501e60e881d3011d01ae01a817d007600c40b081d103aa074c0b188bd0606075c44087510086071c03c804f00d6023e2b38565120e19bc47c406b82fa074c0e8803b0062058c0e380350ea205840eb888103aa22f41818079009e018c0b4852d0086192c2e5838d00d6241c03dc66512062bb40c74079865a0a8c17e406b806a05f401d803102c207440ea81d302c622f4181852d03ae22043a880430c96071c198872d05fa21b415582a31052240c02784bb0cce23e2031c03502fa00ec018816103a207540e98163117a0c0c29681d711021d44021864b038e1c442c6835700c6241c2b383310e5a21b4437882905fa12ec26082a311f2240c333804e80c700c41ab803b0b1a1c4401a817d02c2)) (q (ReplayFast.packedGroup 6 0xe9c2f18523096e09843c587b50bd60ae420983f107de032c35a80ed030e02c44c141878bc6178453382d315760cda065c4b7074e07643258261019503ae2ca802301d6164c0aec6cf1b0d03ae2ca83750046177c06c81d90bc2047c07540ed83a206f4147818881d7148c3da878b0b26192c0ec85eb021a183415c83f107de02c42c982c902b60454076821302d603ac0de86b51305047e1958a6705a503b62c983810f5a1ebc3cf877501d61b3c368809d1b5d03ae2c980cb8d9e36b2058c2c90396178c0d181a5023e045c07680eb09de061c0ae82c501961f443e7825904b61e7c3d58253070209fc10d83ab01621d4c3438b8c87df0fbc22283ac8c1b164c20945df81b2177c3678dcc8bbf036425b85d78d9e35822e8c6cf1bb5173e0c2894a8a97000412989690a9609f41cc82b5056e054a2cac02300e61b3c2ca8eb88b83128c248839682df1ad421f85e30b3e109413f880304a609640b7437580520dd406f85bf9c8a1b3c72445b58bc216d41f1437581be008c1ba86cf096e35f22dec7b5101613b63ed83ac87e30fc427683ae8b77097c50a45b7804635ea2dacabd092a2b522d9ce4d0d9e397a2d8c475085116be4b1855f118916ae2f88ee08b2f111c0c282630761165603984b71b45164e2f185e10add05be7a083ad10621eac0b7459184c215cc6c1458f8ada0df22b8c5e30bc2304c2b88d828b1b12dc0118d8c8b17345c12f86568b1317ac76f417395820a5c2528173015115be4508499150615ba2bdc4991506282a18dc1b10536279425280b901510986000831b11660982086c5e10636125c1cf86cb021915ce2528ac103620a5c05483671589121624f8484836b0c6c13085dd036915c645084990adf282421d456d8b9a175423481788ad7037470b45698056159e06e8df28acb1b0c36f82bf057a01522b1c0dd1c29152e0618f4f0142095c2d5854986ce0702049c5e3012501ce01580728a8f0374707437181be03746f4407380e600b401380dd06e1151606e85eb1c2914fe06e80d91b6914b606e8e1285ff17ac17f452b8bd63af2294c0df1c9d149e06f80dd1bc914963678e8c88a7037406c8db28547037406c8dba80e717dc15180dd005601cc0168dfe854717dc0158073096e009c06e8d6a81270a8c7c380930e450ae62f182b90d850c6e18d826086ff17e414242fd9e861b920e6c0df01ba37b20e5c1cb039a03aa0edc5f103b50a864e48350850b036406e8db083b7036406e8dbc80e717c4039802b005a0374013845280e717e429280e10542076c21f802702b601cc1e8802d004200ac14286e50ff21ed43b68807084a11d406e82fd0a463cc46b38cc306fe348a292c027005a00ac132448781de1e341d841db8bf20a14367848700e63a5c0ed802d00e63b020edc0dd0c9601cc25b85230f6a1b94015802703b5148e16485e10f660d2c3f98380890f036403980dd005636e2198c5e306610dde3678e4286630cc41bf434b8bc61ecc3eb81e315560b12150c0df004e00b401580dd06ed0a1606e8027005a00ac2f5828480e717e406e8073004e00b401582fc84c720b403440738056037424380dd00e600ac013802d0bd617dc2f8845304be0a1413282c903c61ecc3da82630541099606c80dd06960992279c25f0ff50a0e06e8d2480e701cc01580dd004e00b414144f18b56070225ec43d01cd0a86013802d0541121e013802d06e111f66c884b71d51114e6b984b71c0d112673584b71afd0dde6b184b71bcd0dd672284b71af50dc66fe84b71ad10bfe17f8d8e869712dc6d943399a6a12dc68b42ff896e3a9a0cbc19706820d2c12a42618bc6178413042fd9be212dc6b242a19bfe12dc6b542859c0a12dc6b842839a2a12dc6914263888e1b92130c2930516094c10682b504f901ce2fb807282930de421d4135805637c203fc25900fd032e16481e31eb20b1204ec5e30ab210ec23a837080fb157c21d407380e6098c2f885eb0bf20f4406f807d08a61ae40658e8718023a2474586b5013a12dc1bb8e6d083204d466b83ed043227b204ec26300e617e40658e8b0be23a242f58e871cee01f422980dd01be0f442f1844905060272065c2630bd617c42fc807d08a61ae422e843d01b2037c039805b07a2032c1f4802708fa12dc25e84190dca1fdc3fc87650eea0a140a48e7f19aa121c41941498be217e40a4802d1ce105262f186b51066195c32a86d104b20a8419c825504c20bf43c9894510d60522142c02d1ce5032e2fc80dd0bd603160158df880e7098c2fc807300fb03641e885e3087210dc062807d0aa6022c142407380e6037406f84f104c617c42f585f907a2114c35c82ff096e12f409a841901960dd40158e2086eb1ad41ba802b198d032e0158e22813b12042f585f10d720f4435a86cf0da202742ac82a30856389c72e81a1135d02762f1843b09c212c436c85a90e323c1a039c0d901be098c2fc83d10bc613cc21c8437013a01cc2a9854d019513ce06e83d1005a13cc013847d096e14260158dfc89e713c421e86e5005a1fdc3b282630be20fa406e80df07a2009c23e84b7097a13cc2848833043a14363678cec8a1300ac70344f3805638221c0c2c903c10dde22e80dd0bc60e0421d849d06ed13c606f85f907a20bfc04584b7018a12f406e84830d9e00842f58d0c897b03741c085e30876) (ReplayFast.packedGroup 6 0x7fe05886070c06179430586b5087e192c04a83a701be037417882c306e22f9472b8e4505c628740da81fe8587037406f843f0c9602541d382c3178a038450e81b50506065c23685ce8587037c21f864b012a0e9c01482c285af037406f858e8587304c0708a1d036a065c23685cf1a690ae670d82b38d9a3872151ceaf0d9a3ab2058c0950bce3e6432180b104b5099672b82618d9a396212dcefd0d9a3bfa058c43f1056136c305809500021ad405883e507be11d421288031062195c32a82590e4a27a430c86e083b702742b381db0c0e00a473541db813a02542f38e830d9a191c742416f813a025473d816f0bca180c30385290c16192c06e852d1dda3a9477782f10d6a0b8c621815b01c228740da81971a8e061e0c2892c82df02540b6c5e71dde1b343238ef0813b05b404e40b1812a0004058416d8da21b3c04a83a702da05bc21f81870bca180c30380df03b507fe2368a6e83b7192c30581b517e6399c7248a1d0d6a037423682f11bde0b745374187812a3e6406f8e6882df037c730416d8da21b3c04a83a702da10fc0b785e50c06061c06e864b0c1606d40ad80e11c7a2f6435a8a1d032e11b42e78d28836b1b0c13382b304a5061e36786d102b610fc0b786070c061794070860b0c96025400083a7005200746198ec919da287435a819708da35040c28565129505be04a80011f32329c06e8e3f005200747668d1302c61fbc1df416d82b61b4436780e10c9602541d381690bca181c6418ec101ba38d417882dd143a065c2368d55030a111c4944169812a3e6478d40b1875a1fdc3fc87650eea05b204ec0dd0d9e027473a80291bf5027636886cf012a181c7cc8e9e812b01cc0588095013a037406c8db6813b01cc0588095013a037406f8dea813b01cc04e8095016203b606e8e10813b037404a80b100e602742f58e2a813b0254058807302d203b40ad80e1012a02c403983a70c9617e46fa82c9013a38040da8377096e061c7178d6d0da238cc04983aa813b01cc2f18217004a0e046b687ad0f5e12143cf87751c5e1b4404e8e3281db0254058807301da05a62f88e2c81db01cc05880951c520e9c32585f91bea03b470081b5096e38bc6b6847f02dd03b603980b1012a38a42fc8df50c96056c07083a7042e00941c08d6d0f661ddc3da8f310fce349c1988cc8812b0254058837101ba025405880ed0be2385a076c095016215142f185e101da05a4503843a82d302c404a85e3178a09cc47386b50b2635a423a81db107220c40128dfd1c3605a436689631c3a15641b741db978a3f1c13f8281031237f2076c15b01da025405885e30bc2384c21f821b04b61ecc41a8e1b0a32137c3668e1d03b6239c0ff8dfd042e009400f81df1ad2331412f84a506ae34920ffc64b01da07641d3826083b719ec35a86550e4a1c84098c719064a1aba076c095016217e42b3409581ba037c3678095016237ba04ac1ff03b204c404a8421016217841d381db01da192c10d87b30f760ae42298261054605bc23f82648573178c10b81e103be0b0c12c89f5040107fe09880b106fd04c62f880dd026202c43678e3a826304c406e80950bc2086c05887b307020b24291834b0d9e07fc705413181ba02c436785f91bf5025604a80b10d9e17c406e8e3a812b025409842a381b203746df41318162043606e86cf01b23702076c5eb0545025e2528297036204c405440958bf20ce419b80dd0b260384325815b0162178c2f086cf05ae0bfc1648375023e03b41bb85eb021a0ae41e18095012d0f0e06e8e388757192c30582b90129025e06e8e3c812b1ad44c18097012a3f1a1bbc2c90bc6178441c88410f561e941c081e3042609641e1437581ba382a19cc0b105b10cde05880250d9e0b6417fc0dd0b2635da16cc6cf01ba38d216bc0dd1bf502c601485f90162008c2248029016217e401186cf1cea12dc6c0425d86ee390212dc5e11055087e73d81c18d9e3a5a0dece79034b1b3c74841a38d9e36020b9c1730ae504862208486822b00040618299022a080c02a8051080e048208ac0c31e9e028425181c0816300a405880230be211f408a83a7034a0dd40ad81d90162008c2f881a3043e16442f081bd087e16f400e883504b612dc6708eab0d6a05bc32b847504be0f8c19c851906ad096e2f0843f0b7a20fc41a860b0bc6360c5ba8d930312272c0b7827f0caa11d4343872507c61cec38384df0e32365a0dec0b10346069401181bd043f17c430581d90bc617842b88593021a2dd46c88d930312282c4e5827f08ea3f1c41c8831043e16d4041421f8b26137c6ca89630d9a0dbc6cb41bd8b1a3a920d2c0b100e63a8c25b80231b15068e058802305fd02c601480b1034617c43678ec6834702c401185f1096e03ae3678daa81970e5c1dd84fd09c102c61ba85950046056c2ef82c901d602c4065815d03460b2400e80d90bc206940de81cb043710fc2de41cb8d9e3b020dec1150bc617843d9883f0696078c170825904be094c13f8fc708ea0f8c28c8d4106ae33b20d2c5e100023afc675843f0b7a1ecc0f186d104b2097c7658d3f009e030c1a841a38bc214ac21f801d0b7a17ac6118c2705921ecc1a5838103c60b6416b825b04ba087a065c15b022a17842b98d85087e16f41a582e11b0d02c6075811506ea165401185df0592192c06c815b03b2))) (q (q (ReplayFast.packedGroup 6 0x3ca23ec7310e31114e26888a8869717bc1a544498c0219140ab422f8c8e18041174445907633b2211c00903ed0fde24c83e287e31cc47d143ef8c8e1cc413b867683b7191c0ed422f8ed20a44091878504a60c9411787f487870b9c4e1437593b61e0c11389f704ce0dd203ec64500f90dfe75c86011e150dd60b5838e869718041bf432f8b5e011a190c7310ce109d631e82750642095217fc5e504a60a243aa42398a1e095a098c73102622ad20c3c40707b905b639886e8824f110469e408f811e088c11c8127065d05a631b82711281027631e800104e227c2043c087013a05b40c380290bfe181c3018eab1d4e05a4151418782da027404386d10d9e00a42ff86070c063b1476481691d9905b606e809d0bfe180c043816d11ce158c70d86b50d9a0bfc70e416d8bfe180c36886cf1c7e38f471c81698d6a0bfa058ce0b0d9e37f204ec0b1010f0374043809d02d200a429641698d9e00a471a409d810e0274303811583963a9204ec087012a05b40b48087813a10fc08a818706ea179430185ff0052036406e80df0c960e9c0008e1b1c32158c36682170d6a009470e80d11ad2096412f825305060a5404385c30a9e1ccc1a543ab80520dc21bac187022a037404a802907dd061e08a809d0da21b3c0c386030bfe00a421f80d901ba037c0008e3d067238fc71c82170d6a00941c080d11aee1ecc12c825f0f6a013c69487e706a2030c66542d7805237ba0c3c11500520f0a08ac43f01b2037c04e864b074e000408a85e50c06181c2ff81871d560a8c75386b505ae195c32a825904be1c9469a80870846170c2a7834b8d5e1c6216bc0df1c8a03646e48835106e1ed41d54187822a181c06e86cf1c16061c0118d86830f1b3c08a860701ba382c06f8e49087e02742ff8ec5003a33b43018ec90d6a30cc06c8dcd0da23b342f281d90c960e9c2a5827f0b3e11d40c383dd07ca100c20383ad01961fe42e1876d08d23cc40bc8d40830f192c30185ff01ba037c06c85e503b2152c14486c30c0e3b2476286b507b2137c28c82d71552350423682470b75045604e809507e2008c0c38375069600743bc81151f320a8a08ac0d901ba037c7cc83f70d9a37546cb8cff1e6207f408a8d4e87ef036406e80df1ba6365467e8f3103fa04546a6437581be0dd20c3c3f10046036404e80950da21b3c1a58f571f323b346d781870f0a084c1c043f181ba02541e183ef9f320ae21e1c0dd012a1b443678f991c7d034606881de870b0e140f043ab8ef20374070864b074e3a946fe8ea7087e3cc401187e7075a34d46c18ce107ca0b5a1a5c7fd101a0eaa19cc0d901ba3702198c58107ed0c6e322843a855b1e0c15641898526190c0c440f38c8e095a047c239081203cc047832e81e708e415480f3065d018637380610dc5023e0478630855b276c4d5822713ee083c0fb82ad06d6299c1c7427b8d9e37720d4c6cf0da23c8205ec6cf1d39027604e834b017a180c2ff8ef30d9e3c7205ec34b01ba027404a83390352159c70c8e1504f637f400f85e7017a33120d4c3390696027404a83310bce0c6c321864b000206a400e8cfa863702542f38ef3063618fc3668ef686730d2c06e809506721b3c36885e71c7a18fc71f43bf8d9e38e205ec0b30d1a02f213dc22904f50eae21f84ec8637037c78e8023005236a418d8ec486730d2c06e809d012a000419886cf0da2179c1d583bf0c7e329c1bf8338877f192c00081a9003a34421d5cf1d0fc63c7a1bfc89b045207dc4fc81f484cb099436786d11cd10dde3678e6286eb3e64132434b813a0d2c19843598c8e217a1a5c0dd06b2181c2ff834b1c2a00a4753434b8cf6037432586cf06950d6633d864b012a179c1ac864701ba0dd400e82b886eb00041ba86cd19fe06a477b437580023bd40d48cfc86df3bc43668eee86b302542f3867b01ba1b3c3688359003a191c71f43599f323c7c50f8d12869700041a58e0b1c72007c0d48cca8697000400e802919da06a476243399c7e00a476641698da21b3c0b44331813a0cc42ff84be866302547cc82c3012a3e64245427386d21aba0ffc58308e5076e50e826f065905ce1488188812f025c0b941b58dd21b841888618832f1904139416f887e20aa04ec16f013a025406c8197036a179c3018dd10d9e377a0dac6410c8a37443688de0832f05bc04e86b5032e03640da8dd30d9a0bfc6ea41b581b20bfc0c3419781b202542f3864503b6061e36786d11bc505be0ff809d066217943018187189e05bc12d418781ba181c17886030bca037c305864b012a1ad417f82a305860cdc3668e1d05c6315472c80e1036a28740cb81871a9d0cde0148e1a85ff039c21e82fe866302c404e42c39d061b3474241ff813a1b4436780b10bca180c0ff82c3193e05bc79042c381ba181c17886030bca037c070860b0c96025435a82c3087a0bfc7668e3f1cd2329c16e81b5143a065c0c38d5885ff17942ac843b08ea0f6c27084eb06b10b0e07388a11c7e008c6d741ff8bca1b443678e9f181605be2ac843b156e0f6c24a84e109ee032a058c0950265027604e80b10a7e03640b78607005237220edcdd50d9a374a0b7c0d9012a374c3668f991ba902c604e86cf01b2037405886071b9a00a46e040b1812a036436886cf1f32378a04ec09d02de076c05886070c0607fc755802911cd) (ReplayFast.packedGroup 6 0x8f6098823d179a00b45e0423d805200ac60d416f81d204640eb81d10eba191c1cd81d30bba174c1cf8f9902de2a141f5823d01ce1b244c585fb08e505be7cc81d101d2046454381d70eba0e6c1cf81d50a462a0c30e8637001208f402c83d50be230ec621816f1895187654181d50232075c2918f9901d207443ae813107360e542ee85d3073e0e3430e8bc1179e24bc5e4809510762a3443f823d05a62ef45cc846b1686085c164844113a118760eb81d10eba2a0c08c8f9901d2028414b827f150e11d4323864f10fe17c4014861c8c9f0e6c0eb839f03aa000457980508c6f000c04a8c3a81d3046430d83eb0c8e04c42ec85cb01d2000428f896c81d3075c074455f864e157c018461b8c8e0cba08cc1d703a21d7408c801f0c3518766178c25169a307c61586b50886167a08dc1310235186e59486cf1671148663c86cd18e90f063668c7886b7002c7ad408183ae074c00280808263037429081d102620f0460981d70eba0d6c5ba43eb8b96075c0e885dd150e028414b84a8878307ec54b43a98bfa3dfa10ac2150c9e309210ac215043230121adc027187d0cce1e084e685e72d941648b6e8497180440840998bba0e7c363839b04860e3414e809916e22e2c58c8b830d6208644f6867d13dd08ee2fb8f9882631b3c09880dd0d9e0e6c0eb81d1071a075409b82ed004e1d745c841318a4231d208dcbc50d9e2f6208ccc130d9e30ca07ecc3f0d9e31d2071c39b071a0bcc2e5867b0d5e177404584af03ae07440e981d501fa288451d88d3113e246c4ba8a3f1446038c199875305560d6c08c40fd87360e3417981d703a211fc3418c8314be28a2074c1d500a63f3c028406b8c7204c2019c43d0bba174c1d38a19049600cc06e82590c9201ac1d385d9073617741cf838d075208ec17580e9164a2ef45ff80fd17f60b74541841718060fac45140e9873e0e6c11d81d7072a0364169811b163e2f0453c8bc5173229ec07482c9006e225a08dc39b072a0e7c1c682d302362c6c5d08a7b063a0fac31b411b823610ae0148b2682370e6c1c682eb073e08ec2ec85cb03a207540a080e918260c741648a830a3e046a074c1d303aa085440f88bf119a1ecc3da80e88753075c0e8875d07522c7c00d8b688753075c0e8875d063b008c00e8b1881fb1944592406b8002075c0e881d500a6014418e80dd177a01ac3ae802316dd01ae1cd839f14e900ce12583a70bba174c50c85cb03ae07441ca839f03aa00cc03580fd00623e0412383a902720284001800504fa19b421584b10caa2762215c3db13b10ea60eb81d101420ea45b8802916d10ea60128023178103f6001842b0066092c03583a70bba174c50c8259087a0e541cf800504fa19b433786490bce075c0ea83a90c360164109861d03be1ecc3da80fd0761186e1f2861b075a1ff47ab900f03c50ea62ec839b03ae0e7c0ea823d00b22a141f283d90d4a139427583a88cab0e6c1cf86030bfa08f4542442b874e17742e98a19049610ac0358bfb150e00945b7406b874e17742e98a19072a0e7c019824b0006001413e866d0c9201ac0eb81d10eba172c2ee89d91f4a1814258406b8c9210ec1ca839f0006001413e806b0f4629fa035c15b0c9210ec1ca838d0ab20ca412b89d91f4a18041028a84806709641d385dd0ba62864125806b08561bac0eb81d10066028c58c864d074e177432a8a39004e2cb232ac6490cb900ce324843d0caa2a1c01987b30fca207c32c865b0cbb1804544465b80362e0a32cc01b16e119560eb81d10036028c5b7465180362dba019c7770f6a0eb400d803300ce2cf2125c3a70bba174c4ee846880d71bac018824b074e17742e98a19072a0e7c13e866d0cde01aa327c21d04322fea035c06b071a0e5401881d103a605ec194406b9f02172c1c6813300d61c62326c01b004a2c9a04cc1d703a2026231bca83175102664b98637113a0264448463783ae0744344431d83ae075418e42b5856a090a0d7c313035d18d650686a48c6711047a346198d4a186429c84e48c3f14d429d84e48223141408842f78a76187a154c229055107262988f2282870aec06941198392046417b8a6b028515fe297857f072d06fe1b6813b037d18c62f085e50ce118ae1c582ee8c4f133c235462584de093a119c267046607d2156c6070559188e27e84e6862f0c1418b4621812e000a08ec5ff0bcd046e08e811a8c3f04040aa460f802e3f62153c269054d131e263869b12b9183631e89ea8bbf15dc21585608b9f192412945bd8aee15822ddc5cd0a3d13c605084f1014916d613e863d04ad135626a86c68b5f1ba4370853d06221a922cac50109c909062f2824108710a9e29782a68b2715d4297859b072d15ce2b983cc8b231fb437344278882109a2c7c30506161b8a2c6c8e908aa0b9421d4573879e23a427345718b3a0e5a2b2c3cd079614bc4f0454b88b20f2a197c5ff02ad01f6197807c8a8b28c4374452b8bfe3a62197c647065d08e6323823887df17c41f7408f8bfe023a12dc1a904b50936322824c832b0e640ca45298be22e8a04ec5f501390d4e30283528517190c14540438bee010a291c00b0fa5088e2ff822282071da40814055800a030c02a450f8526181410644ef83fa1e1409183630fe113b63ac86aa89bf00fc25a44db8c72121e2f88fa482e71da40b9448584fe)) (q (ReplayFast.packedGroup 6 0x17dc42443c98792000427343ed8a62046a0eac36303a90fae1a18118867f0cfc1ebc32502310f162828a1a85b7105c25182da878316840e141c586ce07121decab115010eee2be83a58996046a07ec4cf01f902fe26080be8743130c7e2439f8a3203743b785a102710e7619e83650231034612f84430d6a03421cdc4f502350bae79c82eb1559074e22c81d2828713240a1439787260e1c12a824f0c860a721cac9e307da0fcc767438f9d620e363678ea08557123c08d41bf837e070a05fc2ab017d005606c80150a0600ba1a7c59d05b50d2e30380b7157a167408d40a7827204f429d80a6867706e409c433580e6179a116c0d5029604e2115c22b045a04620cdc587069e066a199c4c308160f2a196c4e5067613a218ec501005f13940178572862f00bc2b242f3805e15fa153c02f054d0906017824085d700bc2c942e5805e0c5a170c02f0b190b76017834a831300bc0c4409d805e0272140c02f1439032e01780ca849b00bc2e04243805e09320e3c02f038d08fe0178334832f00bc0cb423d805e0e8211dc02f144d08660178a5a842b00bc557420f805e23a20c7c02f031d075e017885483ab00bc3fa418d805e06320c5c02f0315074e01787de807300bc01c41d1805e0f120d3c02f034d068601783bc82df00bc1dd4141805e0e92098c02f05c9047e017839c823700bc1cb4119805e0e3a08bc02f0bc20f8c2ce8abd09ca0bec11f4109889e10da07ec075158503a609c80a786120562038c36b014d00ce01780dd00160ffc28e83dd07c2178401883cd0ede100426184f50ae100be08d802b005d00c62f083d7079500be01781d100e2148401981d503ae148c08c402f8062046c017802b18e900c60178031023e0f02018c11b01d200ac017810916f900be07e838d072a00c4194802f00660e541c6803104760ca207ec5cb0ba603f42b08131005e3e2401940fd81fa00bc07e823b006503f6098838d0b9612cc07e8603092e1aa401985dd073e176c08b8fcc81fb0e341ca832915060e7c03d829d0c0e03f409941318bca178c09985cb0ba615842f285e31f31045e2ff881081fb17dc019405f80020cca01bc00109ba0f3a019c11b00be00cc31d80fd1506008c014848716e100ce02f80fd150600dc4e985dd0ba611cc019811681fb03f408fc02b0235017e02f81198236075c0e88029003a045c3ae8b26822f0c7408d405f8ba6177401b846b0066274a01bc11b00be00dc074802316f10426011811a80bf00dc073805e81f70c64242407183a601c2040c5f107e1017e01b80e90236008c5bf811b004600a45b8801d16321e0c5b7802b16fa00dc1ca839f03aa020459e844109b609f45c3825f11a2045c0eb81d103a625ac477805f11190266003810a806f03ec04c803714e5026608c8099021210fc53881d703a6021413b8c4b0da2326a084c1d703a2042208cc1d703a20264220810982121d7408f81190235047e08d86d100462e52084c13107360e341758109023e046c0148c12823f046c16e8a6c8213046c0e881d5130a045c46d4099813230ea07dc38d072a0ca42e585d30062158408d81d703a203ec0118b750eba2a0c1f540fb8da2046c0eb81d100462e543ae8029186d038e2758f4681331b44634403781be00da03cc29313e500ce00280330101011e2f489d8806f07440e9875a806700cc196402f873e0e3430380e90c060a7432382530b961abc2ec85ff07361a942f08395005e1b8c370871902120b4c0f78786805f191c1cf838d0c0e03a4301829d04ae011c129803707b20f5c2ff87310e2e13a47c082590bba0e7c363838d053a17642e982a509c213ac36e8501083e11a4017808100f2038c04c8b79010e2e1a071cb5f18c22fc464a859717610266098828101c501e660b8087185500de323832f02620e6c1c682ef006e181c7cc875701d204c42e5839b03ae07440e985dd073e07541a9820f095e157c04c8141048a00bc0298007023e01e43cb8b69178a2ee45a18b9905920614441808d11e501e607480fb00f1050630387830bf60e6c1cf82450bba174c7cc85f508e6039a07dc0fb0233008c5ba40fb85c2008c5c840998736075c0e9839f0d922a2c12240798b96177401b875701d20d4c257855f0c0e191c42f8607041e172c2ee875706a612bc1cd81d703a60e7c0ea824500a62a2c003811f00462dd45b58b3d16ca0bcc0c2891e806f04c40eb81d50232016401b842b163d00de03c81d703aa046402c864d042a03a4098839b03ae0e340ea8b7116d20bac5ba82dd1146226401b88ce80f3075c0e986c903aa046402c80e9026207442ee85d3073e0264001816f0bf601e4095860f03ea03ec1388fcd08de157c11e8141163e2c645988b1516362c840d08185120623b430888f68283075c0e986c90262075400d8b6917062cf45b28b6b043205040c288be847b1964593416f823205bc0128c17012a021c0fa8271185505be5bc8095010e07d41388b868133191c42f801703ae075408c805901d2191c2e585dd0ba60e7c1c68603053a1abc1298a1901ce12bc04c816f047a00a460b423d88560fcc6128025170505be098839b072a0e7c1c68b1f125e0fcc5e441198736075c1cf81d51526090a074c39b03ae07441cf81d50eba046454380e902de08f41eb8a94847b075c0e8875d04790fae61f802d1825) (ReplayFast.packedGroup 6 0xf7a1b0c55b086a1dbc1b0411780e6045a27dc0dd1ed5105e2a684168797000403983ca886713d41fd864d05f60f1a084c4fb021210cc2a584950c2113ee1e485e50bc6213c27a84fb0cbe0fe408d849507c5197e2f283e0827b197c45040e981d204f2332c0dd014d0e6e2be839a862319743528391062228b232ec3170cba1b82037c00b1fd900fe15d84cf00de00fc069466182ce197e2f283f68693022425683490fb119761a484ac8cb714042704415899610522afc1d704a625a41c5827c87ab3e7c0da43c98cb61464289855f09120f54250854b0791196e28c85130abe10cc2f288230a32144c2af854b086910ce084854b086500c60188760875b037c1d6436189320d822bcc35509260f7a1f8c5f7036a160c2bc83f0874b00442fb850110b2119c1d283cc88cf13ec23346598c8e19562e482730e3119461fc83c70986208a327c40d023519360008073079918de06e851e8c570ff402f461d8a02051c373461795a203ca1a0c3f10682017a170c3f105c2017a2b3c35501a60ac41c588dc8abf11542af445b88b618ec2b384370912152a309c5ff07e9184620b811a806b00d41e343e788c2103400583e68b6b22842bb81668aeb14040b644658be6119427d854f1091111e08d816f0a3613a2175c80d05d50d2e30384e5069613a2202c5ff157a10141f043ad8ab6090207ac44701ea0eb22a5c5530ae9116e22d84510235106e0c2826384c60eb2202c40502350d8e1b5836307160e1c2da824e852b181c144c4b713b100e6144829500720e7412a43eb823208541a9c0c709e102660a58098866301cc41d419988360662175c7fd121109a61b283ea847b01d444541b386a61234134403180e6000422c8f390a9608f421a81b3006229041fc8499092a0cc408d423d80e608f42f2843105d5159e55b843908b6046a295c021005a334a134c0731e72152c50282690a6e127408d44bf8a5612fc30085671d2200b473a45678d9e159c0158e788a57184c29586110c2e18ec30e80870d9e39fa30ec6cf1ced185e2ff80730bcd14ae309852b00e6179c31d8e8d010e3a6a309c5d31d32174c308c6cf1cf9183e1fd851307c101ce2fb8072896b12d4014860e896b12d46b3801f196112d601280230c21084610884bb0c5612d2308c01b1985183e011801d196502563678e6080e7184436780730c26025401180dd1c4901ce30786cf012a01cc78084871c4a00a425b8eb08c2702542258611812a151c30780231b11183e04a84b71d4200a42a3428f851e0462150c001054117c6061859306ce02822cbc6491f0202d433f81228b23107c12a45758a9a046a29cc4eb02d9067637186e90a7206721ddc36d13650ece2bb82f90ac10b6e1dd83b305b50d2e2ba8a4106950b6e2e382da8a0f141c2c845878c86165a1b0c0df0b0d06de1b081b687e314041f8448f81b2123a156c00905590cee06d833a874315dc1d045df8c0621920e4c4c50391152e008854a8b3b16742ef4233801208ca0edc00f03b5023e2f7808e834f03740d341d58c0a07522f4c4a5116d15ce1a18572896715dc25942a781be0a9a243c0dd090d0eee29b83ba8bbb18044874287850e07a22ecc09d0005174e000819f8bfe067a2d0c53302350d4e3248a0483ab0d4c14980790c86083425d81d504ad16662ce80df0bbd11a6267846f08d201bc1e6452981d6364226acd350d9e3502253c1370a3d06de2cc81b6892714c4269811a85eb1b3c68640a38146129c17a43738d9e32e215fc2bf09a90d163678f00860305bc27442f58926046a0e1ccb90d9e32d20bbc5a106ce05dc0e142738b4a09ca135c2f506c60bb20b6c73102da17c4370831106020d1431c826b02320c9438d80f306e600e2180c6390be21cc433986e10602185c1fa44cd8d9e332a180c3010a51051e0a3812b05a50c0604086390be21cc433984cd06021a5412945cb8a46155c08d42f7861e0bda2e0c16f09c106362fa8511031a271a2cbc29704a603f40524593818613c22c6c6070419161e2ad8435092a122427384e902f614bc2c0811a8aff1cc4399846e833f0ff40cf44438e622c8a1aac0a306aa029218ec5f7063901260248002815b097c22180ac8ae71c5c5184571802e0b722b2c49107f20f722afc44f023505b62f8816c88fb18e423e410989120422291c4e909ce128628c84fb02350d06265846e807700ec17243338bc61b9a18bc5e10dcd067e2f683e107be0ccc2f6831680bf17dc28083c700be0f320c0c3bd03020d040cf42ab89420aaa290c57d0235140e65786cf19590d462cd8560868f0d1c1a842eb87c6208c17544f989d2130627283e3157a16742ba8a4102350cf67e686130d8907a631e81e885cb0cf417244b38b3a130c08d42af855e0e641c5864703ad0c5e2d18316844717b40058223103606cc059852f0afa168c199811a895f17bc7cb44a38882209a24bc0870005123e27c8250864f11fc2208424838b0c1403d87ff0f7a00e20bfc0a1028602a202bc05700a2134c20a417b82f607140bf40e389ca01de2a180e2809325342ae8049064e01dc0bf43f387e6087447241e1842e0782153c55b054e13a2243c51d022d121636886cf1e0d043e71a851d1e11042e087810a854f178c2ad82a709cd045e08b84e888d71564273442b8b3a12ba20fc32906ca094a20bc4fb07e3)))) (q (q (q (ReplayFast.packedGroup 6 0xb413c458980fe1742110c02d04410a7e275812083a317fc2d081d1053d088630d822104f3007c13c42218c360882197c5ff0b7d088611083451d9d0886323832f00fe01dc2db858910fe2a3411085f28bfb3d5c17545f385a61b3c78685f31bb1088611085d708820b4a2c4c60b10fe2a346a28dcf088216241d485d71dc217ce17585ed8ef23cc22ebc16d0e6213ac7a385430cb213a22dfc5a1053d16de32385b700fe0cbc25f45b780fe191c1978edc8b6733d443f8d4681c701fc071807701be117216fc2170f6e0b7a2aec55d1f1915fe2ae88df08f72ad4139847c88bb01fc07183e7809201da071c0e308ba0f9a232c6cf1bb1117606e80250b650f9e07180dd004a15fa1c2cd8d00fe10ea071c02d01c500be00585f307ce1194017831789ea111a071c01f01c5070e3b7851d0aaa13940bc80a715960e241e040e3804a038c0e141e18a3a0f12071ca8d01c504fe6b486cf1aed038e7b48025089a11ec012845d03c221fc18b80e30b660b240ad876f0a3a1554272817909d604fc0908d1b042e0e12071c57f01c6345a18bc025062d07866c58d5f1b3e0b240f08f5710fe0bac68c8da10a7204822d9c6cf005235da2bfc0291ad111ee0128647065e11ea22ec02500fe1172259c6cf1b1908b62ff85ed096506fe3b7851d029608b42aa81be845b147411645359aa221fc681452199e221fc6a145178bda0f1a26fc6cf1e2512fe3678f08896b1b3c786449b99ea1b3c685445d9b1a10ee3678da4867b1564322800100e6039c21d833d08aa138409883cc87b7168c1ed84b087d7090c0398145059507a607b8119042a07a21f1c6cf1bf505062038140875712fc19a435f8c8a0d7a1b4c0d904850d7e2ac82e0867b113c2be8457058101fe016807e82a3145c0a88178862f175c6ae42d38d9e354a13cccf304bb1b3c68442198d9e38c20e3c3eb042a2d2a040c731010218c413c869280ff097403f81458ab20514322843b156e0f6c24a80ca828b144c1af407f848603740a2807f038e00a471741c78c8a156417083690872117421d824301ba000415281ab0d42126c3918719038e0d0c27b84e10a6a14cc18b82d3061a08640fd84b4828b19142ac82e106d210e422e8ab70876051419e83ab038d0cf615285e109ee1c0427086e1062e04c439a82d307320c3419e842c87571274012847a85c30b8432d43698ab207ec32280e708760da430486a10e3211f40ff43698c8a2adc21d85fd0b5207fc23987210e32170c1b48ac686ef290c391431f81ba090a183c5210a3e1702130c25f1401097616580730485025614b89f280ff19ec0fd860880ef099404a826100ee0c1c12e83770756178426f85b307c61b3c72d80150a0215d46e18e65059216dc000864d10b2132c2d7843d0042009c2bf872503360c7c6688d7d018601fa2dbc0030016008466843e39c960f8c06e866887c7000c0058021199d0eae1d586050b7d0eae2d983e307d211dc1f084a3087a10fc1d586cf1a5a0fbc73244df87a216ca03bc261012a0c1c12e837700ee180c30886cf09bd0eae21f862e85af14140b6407783f61784304807705ae1b3c72d84ef003e334216bc5e11c9613bc00f8cce80ef01dc06e83ab0d9e0b5a03bc1fb0c1201dc367801f005216dc6f780e388821dbc28e80e28b3b04fc1c2407783f6182410b801f0052193c2ce8de9088205b403b876e8c5f199c7294377860e0dda315c0dd0ec1111e06e84468b6716fc30385b28b7b1b3c6f745b78c9e1b3c696887f19a10dde1bb8e50801b00345a944ef8a022092183c2610c0216fc13085ff060e137e0168e5e898f13ac407430784c217fc32f4211805a008466640cf8f0a07f4148830704220bbc1b680cf06c50ba605c81bb12a1075e3c284ef03fa0a4417382e903ad08c62fb8014816708c42ee8409016617ac263862e87c31b943fc8807128d09861f082610cd50aee3ae82910f0a0aec26f800284c309841f0c3e10b6e16f472f80271afa12dc7cc45bd87be37bc7cc84b7004635f227fc54f09fd16de1f08f99096e16dc3678d7b004e39322dbcf99096e16da155c293055608422dbc3df0d9e16dc6f4459d9caa394c068864e81af035406b44c18a02017c02183c70b3616f21fec3fd0bda140431588210b3a0f1a1a8c5010b2a3e341f883508967140432881a082c313040b043e189660f84335ce690da2395a334ce4d005637a2308c02d1c990f8625982618d9e098214fc29f07c112ce30884b31cbe00b472444b38c22197c2594667887a11041f78d2a8cbf00b43678e4c8c9f333c43f8d2a8c23184472482d707bf14741ef461189663e643678487005237a2259c6cf1c890f8e73386cf1ca9058632d81610c1e12cc1f144c18a32144c2fb850107e2194408d43df81ba130214fc29f07bd1306260876e812b025472745a18a9e188a155c11b0556100c45b453b8822193a0ffc439156e07fa1c2c2c90709018e03180528a43130c29044e388d6138c2ad841e87db166c2d043578b360fb20d7c1af1d590a7e289824c835f1b447664179837e04e202ac4e5037e029a026c0df01b203741be8055009a17342e281af0a7605e414f83568b5311f42d4806a885710ac274434d869a28c405d439387f21224308429d87260a7202ec34300b910ce2fb850102c204c41e3410988660422308c4370bca) (ReplayFast.packedGroup 6 0x64c0758d7f1b22362421f80870b4213e428985190556364c10d86b500fe20d443f858a81d7064c303816109b60f7c13580eb0d9e35dc6c08dad1b361ad421f80870436007441a8cb90cae21fc12f8d1c8327181c0b084db07be064c13582df004637cc7078e19043610fc043807f106a280443f825f1a490b7e30383df0046385a0c9c60702c2136c1ef826b0d9e008c71e8e3b1bf63894043821b087e064c41a8a0110fe097c694426b8c0e0f7c7bf8581022e09ac2d08519055506867bf85df00e6045c16f81a082ef00cc30383df008e05dc6c780231c2905de209860707be008c1df415d876a00cc0ae8176869f0f7c15c41778c0e0f7c01182b882bb008c01981518c0e0f7c0c04081801e3fb2019c08101c1005628e80dd090e00cc46f80150385020604081511d420a8400d8ce082a31b3c75882a1003633b2040c08101c305746c140cb8a3a1dbc27d88df146605dc38d40818402011c1a780e10036147406e83df0ede338446f84e50a8615540a884eb0196100c1ee8f470c6610f421f8d3501023aa21a7c201069e147401180b0869f011c46f802300361b3c0588ced01ba0f7c3b7815109ca0c042a184eb08063d1c31983dd087a10fc6a080811d8d0d3636782a2811f023c41d40478c36011a0a8c5c502a10d262fb84c0865f02241a642fb8bc2197217ac50107e108b62e9822c806b113c01a42df89ea128216dc58306910b6629b82da85ab166c1a742c586620dd2150c5f709dd02ce30080b2853f115420b427b8c72110a01bc073006d09ae03982fa8473113c1c9400d83b20032110c30504d5078606f81e08083190c02042178c0e0582023c047040308040828eae84031b4415140478bfe0f7c02341df834635fa023c2010bfe011c059821703be365a10bc13f0d9a007465c42018bfe011c059811d8402085c011811c842f008c70e420180461b3400d8cca83c3172c2a8852283bf1b3c6d741cd8da21b3c78f41939996006c6bb41818da204763678e3e821b1b44082c6cf1d9903be06f85510c45038e76c86cd1db503866c180231bf901fe03f8cb50046331203fc01b003a35a2036c8171042146451e8471086501063018621094a17a414b8ac9014a094c268804100da2b0a024c49110450036070811d00fe03bc070811d005200340ad81cd00910036014801f01c2003408e81050006038c00382f481c7047400680e1005a007c014807f00ee041413d82c901c61b3c6868f691e1617cc782851d053e1392082c0dd077d03ee06f804881df137c00640e380520efa070c02d01c6038403f810501de007c0f08a8d1a0903be07180ef0b120032071c02d020a043428e83c501c60414086876f0a3a0384272831709d6150c00f80ef001a1b3c07d86331bad043600f80e1001a0434546825c821b03bc232800c820b03bc0708029001a007c19786cf151a332a07dccbf10fe347a063c0c7014103be0708029042e003403f82c907021b3c3d687b10f721f540778105005a043c08682d5058a03ec100410d89ca04ec275859c820b0034367807f1c6903be00686cf01c200a410b80e300fe00b400f83e707021ecc405878b0eee0b24082810d0ede14742a184e509d60c5c077853503260f942d883dc821b0e043d9878b0eee0b24684887f1aa63cc407785391e190416665887f1a523cc407785391c75038601480e1021a0032070c029001a01fc16c807f0b6e0034367821707021ecc3bb800100520474071815b003e03740828621099a06040ef80e0830303740c041df84b2037403981cf04ee071c1c4859304fe0b7c71d84ef010e3892070c64701ba056c070825501361b3c0c0cd291e6200bc71d4105805200b406e82190019026e06182a0801b00a4016800c812f04140c0400d823a038c00680ed01ba01cc04b801f198a13bc0178547010e15aa017c0731f3208e4398816d05fe1374123806b0b5211f42d680a8801b14b4071800d005e026c70c81b1094a1464024829715821524054409b81c60f7c28e876f0c06139427583171dae180c04d8d4b10fe007c67d402f8a5a00347718e1101c618fc08e8edf00fe012414b807704a60964308821703be1ecc3bb85651b9e3cbc798801f08823b84679802f1d9d026e2a18632801b088429680e3001a182c04d8d2510fe05c600f8cc48137184428e876f09ca150c2a784eb062e007c2908f47087a10fc2e88cad0cca33e44e3809b02e1174628e84e50ede153c2e846119a8a21fc45a460b8a5a088400682170cf603443088e17003e33147b4860b1c1d184602d80e30c2214743b784e50a9e0c5c00185d10031184610b80d10cf63b8400f8cf3005e3b3c305c4410bad0036305800d035a3492006c00d03c23512305c21701a2182c16b8e168c1707842b2ca8d11690c5e3b7854f0a3a159418b45d189ee174422342218a5a047411045f39a1a21fc6ab42219c2a3b7c28e876f09ca150c275801f044233dc01986331da514b603f80e30a5a384c76e851d0ede13942a78555003e33d427b80cb0ba309342dfc40307b916060398f8e8443352443f8cf6823b00b41108581005201cc32386cf023a03747184581805a160411045b781be01da2c0c0730c8e047401480ec877b3bac0438ed0844301241104105950204141de432f8d9e37020c0c3bd0b02060213cc409065d08861108f69045a)) (q (ReplayFast.packedGroup 6 0x43624b83871f520a64329824e81670504043c01d19c101b60238015010e01b40598ea507d60d32036c01510fe01b406f84990c920522043c015008e108403680870167181c0a640878542108456d8e6b1d523a846e48d35054622c4043825f01f601dc17587791e5d01b600a8adb0542011c43f80df0ada0df420481411d52021c75040478d9e011c036802901661764004810c816738ec059810d803e332a059c2a10012125c7124083801209bc061834680631924084803080db011c367806d1bf600340c0406d8052011e3678015008e01fc705806d0bb2002408b406d9c163b1c036808f022d00c600a84990c9215ec45081670b6a00c2036c10d00da3ac4043801d0889011e3678015008e382c0b986470301011e00a8083027e0a5400a822f0d9e02cc3688046827f020c367813f0219020e36780150282054424c86490f46020a0a8c1510542045a0a8cec11cea00540208eb102a23b1c086857f05ae2734398816d00ee373417f84eb059209dc0908d4082a33ac47608e75010e043407d8077003a0bac676877915b621fc6e68f311a81053614881fd09760d8c1774049845a0122018c5530bc20eb41aa82810062133c239414180fe0502084c01509321e8c084407f80fe05ca0a2cec31ce21f9467441418c0e033a03fc5e30bca0a443c281fd055a12ec1778fa906da18940bf4049802a01fc2ff804903c20ff209fc0150c2608b47638eb1010e09e408bc01d19d901b62fd850102c2005c0958aa707f20aaa018c015093208e41e4806d0cc200c42a98566821310dc0b389a108a2154c2a585670a26061a07fc0d91ecd020e07f8082820b11ec27440ff8bca005424c81670b6a10dc0a2855306aa133c2a5851309ee0f74203853d0ace268417d4083802a12642b783f70bc614642bc854d09fa020c21a40eb810e0742041c5830369011e00e8d12806711047a58426802b005407f83b4802b00cc02383c9021211640a68457002a005c0cf845502b9011e0198197002a03fc041851d01ba121c023883b06063d9c0bc83df0a82181c272861f022e2b3422d832f0dc5020e04180ff04ca00cc32480150ab60d841d680df054e1e8c55b8281092a05ec2c284731432046c13a87ff0a2629042714083802a00cc0cb80ff02b603ac08b82710106041436886cd1df2021c41d801b19f9045e32485cf0ffe0d9414e841e820b03ac07f8105004a3aba082c0ff0209020e07f8082821f0f742a9814081ff0fac01940eb8066192400a860710bd011e2ad876e8067011c0198da5008e00cc2594047804a011c07580331e361b4477740eb808e00cc760860706b20052023c10f002a00cc3678ea50c0e0d6200ac0eb002a011c1e4810908b205341da404781d6011c0198015027e03fa023c22d008d01b608483c90472002c1ff83dd022e0f3424a839a802b009400a4047808e01b200ac0eb002a05dc1e4810908b205440a681ae82ef005407580331d8204fc111801b1a15005607580150792042422c814d02a20d320aec5f702c2140402183fb0621054604880b7092a062a0a6c33d12d904fe10b80ea821f00cc09f4015802a03ac2e98033042e068a00ac0150066043c09fc6cd0d9e3bc2087c55d01d5005636680eb0066005408780471e31043e07580330346181c0d086cf1dd90056075867b00da03ac1a880eb0066005408781bf0299043e075867b0c0e05da07fcda502ba1b346d340eb806603ac0cb80ff1dde03fc0758197006639ec0878ea5001a072a087c18901d503fe0758197006610ec368802301d600cc08780ff032e180c1ef814c821f065c01983d10d9e03fc0878581069503fe0cb860307be38da075c13f00020544075803304423632075c13f000203ac121802302a203fc1d6834e81ff03ac0a8813f0002090c01182b900020f7c2f280fe81d7008c0a8813f000200cc7778e131cf603ac30381c303971b3477840ff8482154c2a680010a3a05e4272861f01fe152c11f8019091216fa0a8c151027e00040e5822184860ed20e5c151006610ea0a8c025027e072c0a880010441054609f80010396090c01181508397008c019826b0395070e09f8001038509ae01986070d9e0f7c71a42218486043209fc13f076a09ac110813f004a0a8a135c13f0706088409f86d1020b009408242218442000c03986070265088609f803304370dbc36886cf1e35070e019845d022906fe011815c827f0fac001813f0066057406e80230299068e3678ea482bb0e146c2414d9bee0034701413f8006040603986071f31038e3678e248197076c03980028107121407140338066086c0ae81a303f6020c09f851d01ba0054065876f11be13942a1855509d605e430f83010202070c20183dd08ea10a44018f410a523cb422641018a3a237c06e876f0aaa05e42728487034e040209fc15d027e00a401940cb8bea18e430987310442032a080c013037e0534080826a844308840ce42ab87b21702135c1f7056a07e2075c51d01d5011e301804702c1086e0d186030c86217a0d1c033010600340ae8d7f0066020c006815d0345064e1f18df2808f17fc023408383260574041404787fa183c023419382ba0e0a0bbc06d02c10576012803281d72af42158fee80ff17342e285130809011e2ef81e0806700cc303815d06b200cc303815d07be011c0bb84db02c2) (ReplayFast.packedGroup 6 0x48c1928021010233d2054c099009a037c06e86cf1c6a191c148825312d2048c1928081003a126a038c099009a005403880a91dba3bac05b8ed10206191c117829104a63bb4774825907d21ad430a80f50b6502de00a8edd1ed2008424d40a98132013400a86cf1e123c540548f030c8e08bc14882531e2609641f480b702061ad478b40b78c2a03d46aa887f093502a600a8f091ed2008468540718132087c026c0150c8a1564025824301ce112418d8ab701ba127418385cd09ee11cc27081c9009a01c201fc0a9007d026604c821a80eb191c091832503d20a4425b873100ea163c4e140818456082c04085f1017e09f2040c2e7025e020408c403b80ea191c1488123064a25a425b822f0e6200ea03ac2910c8e048c19281e9016e12dc11787310b1e1b8c03a820a807708ac546820b0076067205fc28d06a502f621f83e081530a6c30289e50356127c32080a902ea21441dd403f807e000a03fc291016a1d74264807e816f0c54185820a81430a442f28601024625a405040b385221924001807b03ae25a430080a186520e241c5816b06ce12aa042cd530ec23c02040c28d018d0016061800502a50146061800500a100fe302849f053628d4052803f041901fe050814301a620f4105406d8cf601b203ac30d048a047c15e827a80e3191c148825302460c9407d824301ce037407e84f080db010400a81bc8097090c32281b30679012604c83ad0511011e3688e92807b00f43d0404180da0204042804901f6191c02080dd066a00840238601018a0fa40158cc10096009c6b2404b8c8e048c148832504a613c412c80ab105e17c469040418082012c0168e6a80970104025887f1a6211044a388031e821b9473e822f004e35fa020c0fb084201dc23b86470042009c016802b008214ac0388a8d088237144a38185100a200c404879f0ee61e24797806504b2094c12a827f0632167c3458165017e1e9c0db4041804e077c07d842100ee00ac01086470522094c12c807507d21b3c0208cdf00fe027e0c2844104c501d6117835c8093021404080b30ad2037402380dd0092191c19a8601013e037407d812305220c9412984f1038209641f480dd01ce00ac21e80750a4e0a1420d8d20816702141218e7b0486070204fc3ab1d290206040809f0056064a04fc0dd1ed2012c36780b281371924022809b013d02ce0108cde813f19241e885f70a020b8404f829f0c9a00d419a8553023614f417d409f8bee027a053c0df0ab61e8c55b89a50961027e2808f8d0b2a0a7c09985530a3e14cc17d409b81ba17dc2808f8d0b2a0a7c01a85530a2a046a04cc64902460a440eb85cf12d20eb4300832907120e2c0b58367048a09f4061875c812f02ec7c08ab7142e12c202cc1bb025212a426280588123191c0918291064a0f0c0f4408f89ee0942043c60107e9021624582c28107025c27340818a4a39da03fc87f1a6501c643f8d2e80db02f4740404b80423352024c0270771011e0168134808b115c14f80448083010466f40458866176a020cdfb02fa371a01ec2b103d900ce2ad80df1f1900be10a80f28033060c04c4015805e037428e8015003200cc24c813d07ba0b642724033805e037428e8595006600660228015005e147406e8041007a0062022c02f0a3a005424c8661021e04f200cc0190ede1394196896107ba06ec1cf84fb029e012c03882ec807b06e4540833b108e053c01e82ed06d60282020c02f0a3a024405b80dd002a000c80180450b1a027c09c4033803200bc06e851d002a1dbc1e284e505aa25840dc80a6803300cc00a802f01ba0fac28e84e5003213a42a784f7088e09341ee8403003e126a019c02f01ba006428e834b07d6045200cc047008200bc06e801500061474272831709d613a42a7854307be179446f81a70362121c1e284f7088e09341ee83e50806134426984cb064200640f88033003e140a00cc00d00320ebc0e787f9159e1dd4042801f04b2336c66e8cd9087e2802023c015005e147406e834b034e010400184e5062e13ac274854f0a860f7c2f288df090e0f1427b8447049a0f741f2840309a2134c26583af06421ff47ab804703e200c47a340478a8600640e78acf010a09647a48144808300bc06e80150a3a139418b84e90a9e0d2c27b8447049a0f74201838f0082007c68140418d9e026a018c8ad024d00be00a8047005e01fc036802f002a01fc0238031054201040438dfc80630054017804700fe0bc40248081006201060148170806300c400a8041011e002441d85d900e60ef423682330d8602cc7078ed51dae3b4c17188b10d6a29ba040cdfd1d42021c00484970bb23aa2024c01501fe0634040800f03e201cc0418049013602ce24b80291c2d026e00f8cf080933a8424b8ea8805f011c017804900db0cdc7564049805e011c00a860705220a540fe814109763be402482ef021a3b62017c02f008e01b46f9800d056501b6014802f808e00540178dfd052a050402480b2805f011c00a806d052a18f4084809b010e005414a8d35005e184c151402f802a0a541508ea11d4a110402082a3005e175a04dc047002a01b414a851104ee0494043801510fe037c04d40b38d9a045a036c06d008e00540758049016503ae00a806d008e1b3405981171d523a8407582a2822f17fc14881fd045e12ec76d8efb05de))) (q (q (ReplayFast.packedGroup 6 0x362402d80190c8e07546c980631b1a01b468b83a310fd01b622083e112de363a031c31f01e100fe0ea8019007e013402c844b00da1804031807508261b3c1f48dad1b4a347423b84a280db00fc026805908963e644e6801900b217ac031c4130d9e14a46d680bd1b4900fe00c805b009a016422586450ab20f441218369063e00fc7c080bb000202a43008ab708ea10f425883db0b8a138420a84eb00c60ec411e87f70b9e1e7c13f86cf0a5236b47e38da8809b016c026805900320d6c078404d83aa016402d806d0da2006400585f70a020c741e680dd082200ac6bc804d1ae901b602c80190d9e01b46d2405b80b6006402c8021196901be3028fb480db0d7c04d4067804232c202dc059003200841b94059804e006201fc647066a090a00cc015007e006405040538f9a245c05640238da2008a01fc6d1002a0064011c6cf1e2100660298019007e362c01180ec807f040400cc053002a362c73c80591d9e090c0348edd003633cc43f8d4500323b8c038850f0b56084c01f4019864e019c00c880309d6373c3b9816d1e623b8200cc01900463842029c05302021b3c6d180dd004638c2029c053002a0692029c01500a6016618e80110c8e092c2fb8f8d0b2a14042ba81b50e6a1c5c30b825480a7090c02c805b00a6366400d8d0080a7016402d806d00de014c1648647010232dc68c896f1b3e0fcc21e843f07de3682040c01b04b901d604383ef04ee0a1c381827a80df016c037406d80b601bc034806d00a7014c6ce406d85920484275806500da05b400d8d0680df357c00d8cbc80b7016c43f82d280b70d14121806900b60b1c25f806508ca0484275816d096901b66af8d9d0592048403284eb02da368202dc24300d212fc02d82c908c9016e22080fb00b60664121846502420614275892302da11b2032c4f305d5014e00d8d048033052c003844108fe0c9c251880307ca1dcc7a08053076202ac275801900c901a607d824300ed016602c8015048612fa033c4411e8a0c9a02cc23100b207ec033860500d200541a24069802a110416b82a50a86109c367880306fe3c3c786883104c1019e03382930c8e016c28784bb139a157a033c01500ce117c00a864701f6016c27f801b0a0a0f140ab812d02161b3c0038d0880cf03ec7cc809300b6108400a80af00d235b47178e1f08fe0c9c22088030ee627342368e2d134e097c046806680d3273400a806d000e008c6cc8da10882097c17587791eae01a40f18183058e0442036c01500d7008c00e8cb680b300540d682d280af1b44719404d80e60004280885907a6193428584cb0b8100fe2fe8a9c8077013403a8015009a00ec02b803f01da00740368cf2807f013401d807300e2015c00a805900de03640248081007e108406f80770d9e376478082c901b200546ec863902da1cc427584dd0e3204842d4806b0b5a041c6a9405980b20202037c04d007601bc040c03b00ae02043678015003a3422040c0dd00ff005410c4059809a01b401d4057807e013401d807300e20164037842101be0374000801500fe021c14880f301ee0c940e384f10456270c064830900ae17142a484a9016901fe026803b00da0162037c57500db037c323829101e625a412983250101016601d80dd090600ec06e80df009a191c14880f304a60c9427882b700b2271c069807f0b8e152202cc03b009a08bc14880dd01be03cc19284f10c8e094c07e805900e601c401f86cf00da008405f405980e6000400a83cf079613d4269841c8077013401f8421002a040c323822f0522000c4b4825304b20164042806f1cf23b8c76f8cf30fca08743d687af0eca1dd401d85a11dc2194c5008833014a10f4219839480df013403a80910206021401f8421009a0164117806f016e00840598cf6812301342ba804d096e1d84081803f08420a44323825301f6000c079832512d208bc00a865304fa1d7427880a5073206ec2548619098a1872042c03f0842013402c82910c8e094c12c822f0206005406286cf1d2234247878f0b007608743f28f0d01a23d5c175808480b30a4407983250c8e094c4b48003020603ec00a822b04160244329875d09e2016405240919ed221fc14880f3064a12dc7cc822f020603ec048810509e2153c38b82bf0c4e18c2062c03f009a0314367807500d9031621080fb00060a44079864704a60c944b4822f0206005432586530eba13c405286cf03760dec25484c3004210cc05fcd111a1a02f468140b7804233ea059c0bd19e101be0108cf880db0084687404d802a0134050804d00da0374059406d82060a44026803f04b601b443f8f690bba01ba036c04d00d902ce05986cd017d028677380998d9a3b92037c0990d9a3bd476c806f1a99026677b8d4f1db601be22083e080db01b4366802119f901b60108cfe809b005402680dd01310136081803f002a1b3c36881a91e2211dc036804d039a0084689806f10fe12146ac83e9094501b600a86cf0da23c4414885dd0042344a026c003007e108405080cf05760ba40fe404980da3a3a01fc04d00ea013410d803f009202a62ac85a90635012600a804901ba02a405b8ee5017f00ac70d40b78d9a3b9c059c02b1c3902a602480dd002a026636781810da200ac7884049809202ca038c6051efd013600a8099009a01c406f80a91dba191c148825312d2) (ReplayFast.packedGroup 6 0x6401d8025899617dc2b887ef083a27dc04480248033140432680df0032002c2e680928033004400585f70a02011401a80190002216421784e100760b6c2b881b48033002c01a8033053e00bc00885f70a023e342728091085e154c2188019078e124c1aa402f8022037400ec091007500460058011002a3aec00e80dd1ed20084677401d8022002c706801500563aea005c0110bee08c400e800b1ed2216406e802f009600644fb82270fde0322025c011003a00bc02a800b0a0217dc00a80271d460354057402f8a0217dc00583cd081a10442e08f6901ba005428f80bb0b4e168c083401d802a007402a85f7005e006400b8075013500be00a8112803b00bc03a802f0c56005400e403f9d721b3c751401d807600fc672801d018900fe0158818805f15d428085f7002a026c00080171f1a13942d08555005e04c41ab8493014a102c0da87350e2e1c545688254805f17dc00a809b0002005c0258501078e16842ba84691f1a0e8405280c1002a161c02440118bee140400a801f007e016400680490752004405780011f1a139406181b4802300bc2fb8015003e003402483a900b214040088859079a132c2d7841d0a621384061c717158100be00a801f001a012402c85f70a02002c05d8859079a119c0618463082200bc29d403f802a00b4773802d007d023e2fb840f0e02145c370808f0dcd00de06f83b3006d02ee7b4800b017503562fb800b079a10342088f6901ba0e9423380d50197005406540d581aa170409885a7020e009c07040d580563832065c6cf1d71030614b8006817f090c04e80d4816f17ac05b40bb80e602ba046c08d1d6611fc75b408d890211e475f4085800e01060208e6e80a30c3c1868050810708a4124889a80fb18ec076407b844a299c0f9407180aa0ed2036c22902c609c431e825513aa0b940f9405580aa0064079405580b203842fc807100aa1914046855900fa0b2c03680dd08d625b4297865500f6089c112820701060a940ac408381ba00540428377026d01ee36e81f680db015432284490ab2020c2fc8071002a019c11389f7019e01b421c8ab70636077452684b080db02340368a6101760bdc06c846a80ab17e400a81db00aa005c04d405581f617e432380cb002a019c02a81db02c603342578071083203d4060827100f602fa07ac0150832019c06e80cd01ea168422340bf81ba191c25780fb02c6005405f851b01ee139c32c810501ea0bca07bc0fb017e191c2578163002a05bc26c816d01eb11b404340bf81ba02fc274405581ba171424785150c3e0152033c06b00ce35b2079c0e100b3007c0068058819f089c21140c182c6033c0b1815f139e0a3a05ec29104a502b6140803a80f70c3c05e406988e601a203cc293051601e403d8a0f0651020e041804b0031020e0468083015901e601d80790526095c4fd860509da0302078c22706620b1400481f700da0c14148820a81db058c0b482710bea173c3ff818f01ae03ae13480db844a0b340f940d78bea09c43a1860c81ab01d403140d18476033e19183d681970cc416281db00d9032611e81528177054c53080bb0b71031e0168015001a007c0d240c5802a3802031c24306be01cc03140bf8aaa05e2034c439145e10da032c64906be00d2003c01503b200ec0328ea30a12076401d80651d4603147528eab000e3aa40ec803b017e031c23b80dd004233840b6887f0191001e0ec803b00ca3a8c0628eab00d2001c06b8ea0800f076401d80bf00423384003814b01aa076401d8ea508ee13fc07d8125021603262638d3480d3076401d8065018a3a947518dc9017e01a4063cea101ba00847b48ce080d3076401080dd00d2338443f82eb0bda34d205fc1d900760802032c01503b200ec3678eb900ca3ac410085010c8e3e24304881b004233b2032c1d9007601946e680d900422a34676406583b200ec76480c51d8211dc1648201004233b405f80dd10fe3504407806509d605b476340c583b200ec06280c7018a076401d8201063e1422063c0151d45031600a81d900761b3c75c8201063e02fe0158e0a81470844723408f8e6e198c0a3830d0859020607780810372155c047811b0192028a054c1ef00c100e62fc82cd046e07ca00fc015003d00be2e085a70145009631a86e080470c7442c850108ce037c23180a90799007e011802f005a1b3c2fc801f004a342400480bf0072368a011c02f005a008a017c02d01323b9c2fc801f19e6002411980bf005e00946c54039805e099c15781f4805f191c01c826d005d00e601c81f8817f08d43e140638c92039c2ac8f991f022adc0ff85c900c6138438c86a104e502f618981f2817717540aa40b78c86238a059c6d1007f1b3c01f40af802a026a056c33d0639026e2ba809a8153024c20e409b8a020c7442c83cd01ba0cf417c84cb156611bc2dd865a8127171429885610cb5024600b831c811b0004121403d807a133c0f640878d8602bc26b40858b4a28cc253402f867e00ba041c64503a500e601c82528103036c0414031874e00c203ac00f019501ae015806a80930104024406d832a006201dc03b0031018e2be82c080b71784188405980b2077a01ac0450bee140417085e7006a0a7c2a582fb0a7a0fb40214059802a009c0de404d802a37d201fc0151e21006600c8059076900660268059007e)) (q (ReplayFast.packedGroup 6 0x160008003001a0072001c001005a000400f80151cf2031c02340018006000400480048003001c000800b02c600da004c0250bca001c000800b02c607ac167828e800b00940058001000e020c0258007001600240098027005205640008163000a0754012808303e6006c00a8017001e00441998a1109fa017412782910406008408d80190a360102012c00b0002001c00d8005004e058c4b78025009602a41298269073a2842003c005002a00040ea800b0012005c00780270026058c0088391000e00ac0f7802f10be00a40188291041200840198035088e046c030851b0a82010201ac05100a613f42a24033802a0062018c027001600ac0f7802f0052000400a800500120894105825705ce0c2c2c780610ae603ec01e851f0172168c05a8018805f002c00082250bca092425d402b8002002c01380da800b00040ea800b004e058c002863d04e200bc12980eb04a9001e300800700f5009e2fc800a8027000400580270552004c2ec85f903221fbc00d8061009a1a92013c2d10015008623680cd0832021a005c03b0001001e2f7800b144a114c07240018002005401f400180420004003805500023ac4000805507190006010800115b614346704001800202dc01a4001804e038401a809504b20044019847500620084673804500560002018c0210022045401380e1006a0a5c04a825907d200e401884d504de010c65d8cd313ae0b246704039905e02ac0524031812a004408a8441006209dc26a4033804e038401a809500220454010803919ce0fa401984a3006209dc65540398056009c0708035012a09640088115008a010c00083e909461352019c2fd0849000602181151a76372c702844100661de4797800100ed00c621f8031008633a201ac03501f6080201ac05700b200d400a8045014500d60248011022a008401380e1008a00d407f8cbb0882251c40187731e823cbc372825919ce00e41008647009e0854129405980ae01140108cea80af0054042404980420114001801719c500d6010804919550046008803480030004040405580023da2029c0010b4101460008622809b0004283404b80021862024c00103e10116000883a8087000443f4041800204ea01ec00109d1000e0008002806b000412182008053000427b86e70a661392008c03b00fa00f4037803d0c9202b4099806300220eb401a83b48023192401d808b0052004201ac0010c9200ec0788163006900f62fc803a806f079c136816b0231002e1128601001500d600180bd0522079c136816b04160464173859709e2123406940338002110440687fd084e23ac1d8402f8c7a035a014c015014d009611d803a800b17d40364001800a00a40004023801a02ca003c00719c500060118025002a00bc75180011cf1007600a80a0800300540008ee50d9a0074773402f8196005400081d500921b3c368801d1e21008e0ec803b00460054751802580560012011c015000a1b3c0158eb8800b0374002401d8fde006e0b1864701a10016003800501c60072002c023004a007c0588025006600bc039800105ba006c0108ccb13ee096419c8e3901b20fa4013809f1aee0014694401b803638d2019c6cf003900be00a821900390096012801d002a0134017803b018900be0068056804b00ec01680b0803b00746f9803b1bfa003415c401d800e383c00d8e13003a000400f85d91bfa385c0ea82dd087e38641f08e148037001c00d40198032019a00dc01b00470dc406f85bc8037006c03f801d802a384200dc02d0162006c71286cf1c1d006e01d80730036009c06c801d000a01c200dc4830d9e006a002c0cf044e0144002401d800200ec16e8073003a14fc2b1848305060fa44fb818504b20ae425e8262803b000401d82dd00e61b3c71c83e9003627dc12c8181067234a40738185087a098a00dc0211995004605f80108033022c013806b00363322008c0070116004432485f9050201e40768019044a08ec00a80970ae6153403485d510be1a941028a1103ca173a00cc6490bf200640fb816b002600040768079050203c4003808b0022005404b83c10a9a01a42ea85e700b61364074811c80330064324816303de007401187ef0475008e123820a803b0b940e240198bf219242c8832b03e5004632484ae80172894316400780161c142fb8501002a007401180650032010c2ca865b109e0edc06e80df0aee001c0498049004a027416d801107661b843148a02803300bc011801d00161c142fb8501002a006401985c30b8e166c273805f000e012404e82db08de0f5450140198046002c38285010a621454095834900760062019c02f0066008c00e800b0e0a005428f83a5023603747b4846109863e3404883b3007a00ec02080e1022a009c0468d391d6a014c6724033802a173431b8400805f008c00e8501002a1f7401d808480470074005870503aa080200ec02d002a002c36880988023006400587050bee140400a8609026627341a8834900022164008865b0b3200dc01183790b5e02245188573072d0046005870506920d440008859099617dc2808231002a06d417a8531033612b40088089083a0d0c25c8396803317dc280801501be03bc019831d1f1a13942cd851f0baa14c41e380f9011e18244e64011841e160c1a0400b80220074008800b0a020054000864d10b2) (ReplayFast.packedGroup 0 0x1005a000c00280230001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30840 : (runProg 6 (evenMask 217) (s30840,get4 s30840 0) p30840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h69 h85 h89 h105 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s30840 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5405,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1850,Z6362,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z7323,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u69 69),Z4751,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1167,Z5697,Z1167,Z1167⟩,⟨Z1996,Z6616,Z1996,Z1996⟩,⟨Z2797,(R Z7518 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z501,Z5068,Z501,Z501⟩,⟨(R u32 Z1431 32),Z5870,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z6839,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨(R u122 Z3092 122),(R Z7739 u123 123),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R Z670 u69 69),Z5242,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1636 32),Z6140,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2387 112),(R Z7093 u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3395⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3758,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1015,Z5513,Z1015,Z1015⟩,⟨Z1871,Z6420,Z1871,Z1871⟩,⟨Z2670,Z7357,Z2670,Z2670⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4822,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1212 32),Z5744,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2020,(R Z6696 u123 123),Z2020,Z2020⟩,⟨Z2830,(R Z7578 u89 89),Z2830,Z2830⟩⟩,⟨⟨Z531,Z5116,Z531,Z531⟩,⟨(R u85 Z1500 85),Z5970,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2248 48),Z6918,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3156 u121 121),(R Z7851 u123 123),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z735,Z5269,Z735,Z735⟩,⟨(R u96 Z1656 96),Z6182,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),Z7140,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3456⟩⟩,⟨⟨⟨Z180,Z3825,Z180,Z180⟩,⟨Z1039,Z5574,Z1039,Z1039⟩,⟨Z1931,(R Z6500 u89 89),Z1931,Z1931⟩,⟨(R u113 Z2719 113),(R Z7400 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z379,Z4910,Z379,Z379⟩,⟨Z1255,Z5785,Z1255,Z1255⟩,⟨(R u48 Z2050 48),Z6765,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2867,(R Z7610 u123 123),Z2867,Z2867⟩⟩,⟨⟨Z567,Z5147,Z567,Z567⟩,⟨(R u96 Z1548 96),Z6036,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),(R Z6969 u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3234⟩,⟨⟨Z773,Z5307,Z773,Z773⟩,⟨Z1756,Z6242,Z1756,Z1756⟩,⟨(R u48 Z2471 48),(R Z7186 u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3512⟩⟩,⟨⟨⟨Z263,Z3868,Z263,Z263⟩,⟨(R Z1116 u21 21),Z5652,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1962,Z6554,Z1962,Z1962⟩,⟨Z2769,(R Z7466 u123 123),Z2769,Z2769⟩⟩,⟨⟨Z459,Z5007,Z459,Z459⟩,⟨Z1376,Z5825,Z1376,Z1376⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z6807 u89 89),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z7700 u89 89),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z628,Z5191,Z628,Z628⟩,⟨(R u32 Z1582 32),Z6098,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2345,(R Z7051 u123 123),Z2345,Z2345⟩,Z3322⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5369,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6296,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2506 113),Z7289,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,Z5414,Z980,Z980⟩,⟨Z1854,Z6384,Z1854,Z1854⟩,⟨(R Z2626 u123 123),Z7328,(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z299,Z4767,Z299,Z299⟩,⟨(R u85 Z1177 85),Z5704,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2004,Z6628,Z2004,Z2004⟩,⟨(R (R Z2810 u51 51) u53 53),Z7526,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z505,Z5072,Z505,Z505⟩,⟨(R u96 Z1445 96),Z5879,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u122 Z2182 122),(R Z6854 u123 123),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3108,(R Z7774 u123 123),Z3108,Z3108⟩⟩,⟨⟨Z678,Z5253,Z678,Z678⟩,⟨(R u96 Z1644 96),Z6152,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),(R Z7118 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3417⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3762,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1019,Z5531,Z1019,Z1019⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6428,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2674,Z7362,Z2674,Z2674⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4860,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1219 32),Z5749,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2024,(R Z6712 u123 123),Z2024,Z2024⟩,⟨Z2834,(R Z7583 u89 89),Z2834,Z2834⟩⟩,⟨⟨Z544,Z5129,Z544,Z544⟩,⟨(R Z1515 u89 89),(R Z5986 u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2259 48),(R Z6930 u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3180 u58 58)⟩,⟨⟨Z739,Z5280,Z739,Z739⟩,⟨Z1723,Z6198,Z1723,Z1723⟩,⟨(R u112 Z2435 112),(R Z7161 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3465⟩⟩,⟨⟨⟨Z184,Z3830,Z184,Z184⟩,⟨(R u85 Z1072 85),Z5584,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1946,(R Z6512 u89 89),Z1946,Z1946⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z7421 u123 123),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z386,Z4926,Z386,Z386⟩,⟨Z1315,Z5794,Z1315,Z1315⟩,⟨(R u112 Z2065 112),Z6770,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2891,(R Z7628 u123 123),Z2891,Z2891⟩⟩,⟨⟨Z591,Z5160,Z591,Z591⟩,⟨(R u96 Z1558 96),Z6046,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2310,(R Z6986 u89 89),Z2310,Z2310⟩,(R Z3262 u123 123)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5318,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1760 u97 97),Z6254,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2475 112),(R Z7216 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3533⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3876,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u85 Z1124 85),Z5668,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1971,Z6566,Z1971,Z1971⟩,⟨Z2777,(R Z7488 u123 123),Z2777,Z2777⟩⟩,⟨⟨Z478,Z5055,Z478,Z478⟩,⟨Z1403,Z5834,Z1403,Z1403⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z6813,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7706 u89 89),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z647,Z5211,Z647,Z647⟩,⟨(R u96 Z1602 96),Z6106,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),(R Z7057 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3333⟩,⟨⟨Z922,Z5376,Z922,Z922⟩,⟨Z1821,Z6312,Z1821,Z1821⟩,⟨(R u113 Z2549 113),(R Z7296 u89 89),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z988 u67 67) u81 81),Z5453,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1859,Z6400,Z1859,Z1859⟩,⟨Z2647,(R Z7344 u89 89),Z2647,Z2647⟩⟩,⟨⟨Z309,Z4774,Z309,Z309⟩,⟨(R u85 Z1186 85),Z5712,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2010,Z6670,Z2010,Z2010⟩,⟨Z2818,(R Z7537 u123 123),Z2818,Z2818⟩⟩,⟨⟨Z510,Z5091,Z510,Z510⟩,⟨(R u96 Z1452 96),Z5934,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2209,(R Z6879 u123 123),Z2209,Z2209⟩,⟨Z3121,(R Z7796 u123 123),Z3121,Z3121⟩⟩,⟨⟨Z694,Z5260,Z694,Z694⟩,⟨(R u96 Z1648 96),(R Z6162 u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),(R Z7123 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3433⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3810,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1025,Z5548,Z1025,Z1025⟩,⟨Z1911,Z6436,Z1911,Z1911⟩,⟨Z2678,(R Z7368 u123 123),Z2678,Z2678⟩⟩,⟨⟨Z357,Z4875,Z357,Z357⟩,⟨(R u96 Z1235 96),Z5760,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2028,Z6732,Z2028,Z2028⟩,⟨Z2838,(R Z7595 u123 123),Z2838,Z2838⟩⟩,⟨⟨Z551,Z5138,Z551,Z551⟩,⟨(R u32 Z1523 32),Z6006,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2273 112),(R Z6948 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u122 Z3189 122)⟩,⟨⟨Z745,Z5289,Z745,Z745⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6218,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z7174,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3493⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3858,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5592,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1953,(R Z6520 u89 89),Z1953,Z1953⟩,⟨Z2750,(R Z7438 u89 89),Z2750,Z2750⟩⟩,⟨⟨Z404,Z4957,Z404,Z404⟩,⟨(R u122 Z1353 122),Z5810,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2073 112),(R Z6791 u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7689 u89 89),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z600,Z5171,Z600,Z600⟩,⟨(R u32 Z1573 32),(R Z6058 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u105 Z2328 105),(R Z6999 u123 123),(R u105 Z2328 105),(R u105 Z2328 105)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5343,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z6270,Z1765,Z1765⟩,⟨(R u112 Z2479 112),(R Z7244 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3555⟩⟩,⟨⟨⟨Z287,Z3880,Z287,Z287⟩,⟨(R u85 Z1128 85),Z5677,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1975,Z6584,Z1975,Z1975⟩,⟨Z2781,Z7496,Z2781,Z2781⟩⟩,⟨⟨Z486,Z5059,Z486,Z486⟩,⟨(R (R Z1410 u89 89) u123 123),Z5852,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R (R Z2159 u41 41) u58 58),(R Z6829 u89 89),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨Z3005,(R Z7711 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z654,Z5224,Z654,Z654⟩,⟨(R u96 Z1606 96),Z6118,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),Z7062,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3341⟩,⟨⟨Z927,Z5386,Z927,Z927⟩,⟨Z1832,Z6334,Z1832,Z1832⟩,⟨(R u122 (R u113 Z2553 113) 122),Z7307,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨Z999,Z5479,Z999,Z999⟩,⟨Z1867,Z6412,Z1867,Z1867⟩,⟨Z2660,(R Z7349 u89 89),Z2660,Z2660⟩⟩,⟨⟨Z320,Z4787,Z320,Z320⟩,⟨Z1191,Z5727,Z1191,Z1191⟩,⟨Z2016,(R Z6684 u123 123),Z2016,Z2016⟩,⟨Z2822,(R Z7555 u123 123),Z2822,Z2822⟩⟩,⟨⟨Z518,Z5104,Z518,Z518⟩,⟨Z1466,Z5958,Z1466,Z1466⟩,⟨(R u105 Z2226 105),Z6892,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R Z3152 u121 121),Z7814,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z719,Z5264,Z719,Z719⟩,⟨(R u96 Z1652 96),Z6170,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),Z7128,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3439⟩⟩,⟨⟨⟨Z160,Z3818,Z160,Z160⟩,⟨Z1031,Z5560,Z1031,Z1031⟩,⟨(R (R Z1922 u69 69) u97 97),Z6448,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2712 113),(R Z7386 u123 123),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z366,Z4901,Z366,Z366⟩,⟨(R u96 Z1242 96),Z5773,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),(R Z6746 u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2862,(R Z7603 u123 123),Z2862,Z2862⟩⟩,⟨⟨(R Z560 u67 67),Z5143,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1534 32),(R Z6022 u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),Z6962,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3208⟩,⟨⟨Z761,Z5303,Z761,Z761⟩,⟨Z1752,Z6234,Z1752,Z1752⟩,⟨(R u48 Z2465 48),Z7180,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3500⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3862,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1095,Z5603,Z1095,Z1095⟩,⟨Z1957,Z6536,Z1957,Z1957⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7443 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z4992,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨Z1372,Z5814,Z1372,Z1372⟩,⟨(R u105 Z2110 105),Z6800,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u122 Z2989 122),(R (R Z7695 u89 89) u123 123),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z617,Z5184,Z617,Z617⟩,⟨(R u32 Z1578 32),Z6070,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u105 Z2338 105),(R Z7036 u123 123),(R u105 Z2338 105),(R u105 Z2338 105)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z883,Z5360,Z883,Z883⟩,⟨Z1799,(R Z6286 u123 123),Z1799,Z1799⟩,⟨(R u112 Z2483 112),(R Z7263 u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3561⟩⟩,⟨⟨⟨Z291,Z3884,Z291,Z291⟩,⟨Z1137,Z5686,Z1137,Z1137⟩,⟨Z1990,Z6598,Z1990,Z1990⟩,⟨Z2786,(R Z7513 u89 89),Z2786,Z2786⟩⟩,⟨⟨Z492,Z5064,Z492,Z492⟩,⟨(R u32 Z1420 32),Z5862,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2166 105),(R Z6834 u89 89),(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3052,(R (R Z7725 u89 89) u123 123),Z3052,Z3052⟩⟩,⟨⟨Z663,Z5231,Z663,Z663⟩,⟨(R u32 Z1628 32),Z6130,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),Z7067,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3380⟩,⟨⟨(R Z934 u81 81),Z5393,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1845,Z6348,Z1845,Z1845⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7314,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3661,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z967,Z5409,Z967,Z967⟩,⟨Z1851,Z6366,Z1851,Z1851⟩,⟨(R u113 Z2613 113),Z7324,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u69 69),Z4755,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1168,Z5700,Z1168,Z1168⟩,⟨Z1997,(R Z6622 u123 123),Z1997,Z1997⟩,⟨Z2807,(R (R Z7520 u89 89) u123 123),Z2807,Z2807⟩⟩,⟨⟨Z502,Z5069,Z502,Z502⟩,⟨(R u32 Z1432 32),Z5871,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2171 105),(R Z6846 u123 123),(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R Z3103 u123 123),(R Z7746 u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z671,Z5243,Z671,Z671⟩,⟨(R u32 Z1638 32),Z6146,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2388 112),(R Z7096 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3397⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3759,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1016,Z5524,Z1016,Z1016⟩,⟨(R (R Z1892 u33 33) u53 53),Z6425,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2671,Z7358,Z2671,Z2671⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4839,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1215 32),Z5745,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2021,Z6698,Z2021,Z2021⟩,⟨Z2831,(R Z7579 u89 89),Z2831,Z2831⟩⟩,⟨⟨Z539,Z5118,Z539,Z539⟩,⟨(R u85 Z1501 85),Z5972,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2249 48),Z6919,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3157 u121 121)⟩,⟨⟨Z736,Z5272,Z736,Z736⟩,⟨(R u96 Z1657 96),Z6184,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),(R Z7143 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3460⟩⟩,⟨⟨⟨Z181,Z3827,Z181,Z181⟩,⟨Z1040,Z5576,Z1040,Z1040⟩,⟨Z1934,(R Z6502 u89 89),Z1934,Z1934⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7409 u123 123),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z380,Z4916,Z380,Z380⟩,⟨(R u57 Z1258 57),Z5786,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u112 Z2058 112),Z6766,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2887,Z7618,Z2887,Z2887⟩⟩,⟨⟨Z586,Z5152,Z586,Z586⟩,⟨(R u96 Z1549 96),Z6038,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,(R Z6982 u89 89),Z2295,Z2295⟩,Z3235⟩,⟨⟨Z774,Z5308,Z774,Z774⟩,⟨Z1757,Z6244,Z1757,Z1757⟩,⟨(R u112 Z2472 112),(R Z7200 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3527⟩⟩,⟨⟨⟨Z267,Z3873,Z267,Z267⟩,⟨(R Z1119 u21 21),Z5658,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1963,Z6556,Z1963,Z1963⟩,⟨Z2774,(R Z7477 u123 123),Z2774,Z2774⟩⟩,⟨⟨Z471,Z5020,Z471,Z471⟩,⟨Z1380,Z5827,Z1380,Z1380⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6808,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7701 u89 89),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z634,Z5192,Z634,Z634⟩,⟨(R u96 Z1599 96),Z6100,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),Z7053,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3326⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5370,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6300,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2507 113),(R Z7292 u123 123),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3668,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z983 u67 67) u81 81),Z5415,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1856,(R Z6394 u123 123),Z1856,Z1856⟩,⟨Z2628,(R Z7330 u123 123),Z2628,Z2628⟩⟩,⟨⟨Z300,Z4768,Z300,Z300⟩,⟨(R u85 Z1178 85),Z5705,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2006,Z6656,Z2006,Z2006⟩,⟨(R (R Z2813 u51 51) u53 53),Z7527,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z507,Z5077,Z507,Z507⟩,⟨(R u96 Z1446 96),Z5883,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,(R Z6861 u123 123),Z2189,Z2189⟩,⟨Z3109,(R Z7785 u123 123),Z3109,Z3109⟩⟩,⟨⟨Z679,Z5257,Z679,Z679⟩,⟨(R u96 Z1645 96),Z6154,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),(R Z7119 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3418⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3763,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1021,Z5537,Z1021,Z1021⟩,⟨Z1899,Z6430,Z1899,Z1899⟩,⟨Z2675,Z7364,Z2675,Z2675⟩⟩,⟨⟨Z353,Z4863,Z353,Z353⟩,⟨(R u32 Z1221 32),Z5751,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2025,Z6718,Z2025,Z2025⟩,⟨Z2835,(R Z7584 u89 89),Z2835,Z2835⟩⟩,⟨⟨Z545,Z5133,Z545,Z545⟩,⟨(R u32 Z1520 32),Z5992,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2260 48),(R Z6935 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3181 u58 58)⟩,⟨⟨Z740,Z5284,Z740,Z740⟩,⟨(R (R Z1733 u33 33) u50 50),Z6202,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z7165 u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3488⟩⟩,⟨⟨⟨Z185,Z3831,Z185,Z185⟩,⟨(R u85 Z1077 85),Z5585,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1948,(R Z6514 u89 89),Z1948,Z1948⟩,⟨Z2734,(R Z7434 u89 89),Z2734,Z2734⟩⟩,⟨⟨Z392,Z4932,Z392,Z392⟩,⟨(R Z1333 u58 58),Z5798,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2067 112),(R Z6777 u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2892,Z7629,Z2892,Z2892⟩⟩,⟨⟨Z593,Z5161,Z593,Z593⟩,⟨(R u96 Z1559 96),Z6048,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,(R Z6988 u89 89),Z2315,Z2315⟩,Z3264⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5330,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1761 u97 97),Z6256,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2476 112),Z7221,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3534⟩⟩,⟨⟨⟨Z284,Z3877,Z284,Z284⟩,⟨(R u85 Z1125 85),Z5669,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1972,Z6568,Z1972,Z1972⟩,⟨Z2778,(R Z7490 u89 89),Z2778,Z2778⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5056,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1407 u89 89),Z5835,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2136,Z6814,Z2136,Z2136⟩,⟨(R u122 Z2998 122),(R Z7707 u89 89),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z648,Z5213,Z648,Z648⟩,⟨(R u96 Z1603 96),Z6110,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),Z7058,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3335⟩,⟨⟨Z923,Z5377,Z923,Z923⟩,⟨Z1822,Z6320,Z1822,Z1822⟩,⟨(R u122 (R u113 Z2550 113) 122),Z7298,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3677,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z5459,Z989,Z989⟩,⟨Z1860,(R Z6406 u89 89),Z1860,Z1860⟩,⟨Z2648,(R Z7345 u89 89),Z2648,Z2648⟩⟩,⟨⟨Z310,Z4779,Z310,Z310⟩,⟨(R u85 Z1187 85),Z5713,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2013,Z6672,Z2013,Z2013⟩,⟨Z2819,Z7538,Z2819,Z2819⟩⟩,⟨⟨Z511,Z5097,Z511,Z511⟩,⟨(R u96 Z1456 96),Z5951,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2217 105),(R Z6883 u123 123),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3133,(R Z7806 u123 123),Z3133,Z3133⟩⟩,⟨⟨Z695,Z5261,Z695,Z695⟩,⟨(R u96 Z1649 96),(R Z6164 u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),(R Z7124 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3434⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3813,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1027,Z5555,Z1027,Z1027⟩,⟨(R Z1918 u97 97),(R Z6442 u123 123),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2679,Z7369,Z2679,Z2679⟩⟩,⟨⟨Z359,Z4879,Z359,Z359⟩,⟨(R u96 Z1236 96),Z5764,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2029,Z6735,Z2029,Z2029⟩,⟨Z2839,Z7597,Z2839,Z2839⟩⟩,⟨⟨Z554,Z5139,Z554,Z554⟩,⟨(R u32 Z1531 32),Z6008,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),(R Z6957 u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u122 Z3190 122)⟩,⟨⟨Z746,Z5291,Z746,Z746⟩,⟨Z1749,Z6220,Z1749,Z1749⟩,⟨(R u48 Z2458 48),Z7175,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3495⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3859,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5594,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1954,(R (R Z6528 u89 89) u123 123),Z1954,Z1954⟩,⟨Z2754,(R Z7439 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z405,Z4971,Z405,Z405⟩,⟨(R Z1354 u89 89),Z5811,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2074 112),Z6793,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z2984 122),(R Z7691 u89 89),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z612,Z5173,Z612,Z612⟩,⟨(R u32 Z1574 32),(R Z6060 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u105 Z2332 105),(R Z7007 u123 123),(R u105 Z2332 105),(R u105 Z2332 105)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5353,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6272,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R (R Z7246 u89 89) u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3557⟩⟩,⟨⟨⟨Z288,Z3881,Z288,Z288⟩,⟨(R u85 Z1129 85),Z5679,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1976,Z6588,Z1976,Z1976⟩,⟨Z2782,Z7497,Z2782,Z2782⟩⟩,⟨⟨Z488,Z5060,Z488,Z488⟩,⟨(R Z1411 u123 123),Z5857,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R Z2162 u58 58),(R Z6830 u89 89),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3006,(R Z7719 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z656,Z5225,Z656,Z656⟩,⟨(R u96 Z1607 96),Z6120,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),Z7063,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3372⟩,⟨⟨(R Z931 u81 81),Z5388,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1834,(R Z6342 u123 123),Z1834,Z1834⟩,⟨(R u113 Z2554 113),(R Z7309 u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3710,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1004,Z5480,Z1004,Z1004⟩,⟨Z1868,Z6414,Z1868,Z1868⟩,⟨Z2662,(R (R Z7351 u89 89) u123 123),Z2662,Z2662⟩⟩,⟨⟨Z334,Z4812,Z334,Z334⟩,⟨Z1193,Z5733,Z1193,Z1193⟩,⟨Z2017,Z6686,Z2017,Z2017⟩,⟨Z2823,(R Z7559 u123 123),Z2823,Z2823⟩⟩,⟨⟨Z519,Z5107,Z519,Z519⟩,⟨Z1472,Z5962,Z1472,Z1472⟩,⟨(R u105 Z2228 105),Z6895,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R Z3153 u121 121),(R Z7817 u123 123),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z720,Z5265,Z720,Z720⟩,⟨(R u96 Z1653 96),Z6172,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),(R Z7135 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3446⟩⟩,⟨⟨⟨Z161,Z3820,Z161,Z161⟩,⟨Z1036,Z5562,Z1036,Z1036⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6494 u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2713 113),(R Z7390 u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z374,Z4903,Z374,Z374⟩,⟨(R u96 Z1244 96),Z5775,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z6751,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2864,Z7604,Z2864,Z2864⟩⟩,⟨⟨(R Z562 u67 67),Z5144,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1535 32),Z6026,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),Z6965,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3211⟩,⟨⟨Z768,Z5304,Z768,Z768⟩,⟨Z1753,Z6236,Z1753,Z1753⟩,⟨(R u48 Z2466 48),Z7182,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3505⟩⟩,⟨⟨⟨Z247,Z3863,Z247,Z247⟩,⟨Z1108,Z5621,Z1108,Z1108⟩,⟨Z1958,Z6538,Z1958,Z1958⟩,⟨Z2763,(R Z7451 u123 123),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z443 65),Z4993,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1373,Z5815,Z1373,Z1373⟩,⟨(R u105 Z2113 105),Z6801,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u122 Z2990 122),(R Z7696 u89 89),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z618,Z5185,Z618,Z618⟩,⟨(R u32 Z1579 32),Z6080,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u105 Z2339 105),Z7037,(R u105 Z2339 105),(R u105 Z2339 105)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z894,Z5362,Z894,Z894⟩,⟨Z1808,(R Z6288 u123 123),Z1808,Z1808⟩,⟨(R u112 Z2484 112),(R Z7270 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3564⟩⟩,⟨⟨⟨Z292,Z3885,Z292,Z292⟩,⟨Z1140,Z5692,Z1140,Z1140⟩,⟨Z1991,Z6600,Z1991,Z1991⟩,⟨Z2787,(R Z7514 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z495,Z5065,Z495,Z495⟩,⟨(R u32 Z1425 32),Z5865,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2167 105),(R Z6835 u89 89),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R Z3075 u58 58),(R Z7726 u89 89),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R Z666 u69 69),Z5235,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1629 32),Z6132,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),(R Z7071 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3392⟩,⟨⟨Z936,Z5394,Z936,Z936⟩,⟨Z1846,Z6350,Z1846,Z1846⟩,⟨(R u113 Z2558 113),(R Z7318 u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z5412,Z969,Z969⟩,⟨Z1852,Z6378,Z1852,Z1852⟩,⟨(R u113 Z2614 113),Z7326,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u69 69),Z4757,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1173,Z5701,Z1173,Z1173⟩,⟨Z1999,(R Z6624 u123 123),Z1999,Z1999⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7521 u89 89),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z503,Z5070,Z503,Z503⟩,⟨(R u96 Z1440 96),Z5872,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 (R u105 Z2172 105) 122),Z6848,(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,⟨Z3105,(R Z7757 u123 123),Z3105,Z3105⟩⟩,⟨⟨Z676,Z5249,Z676,Z676⟩,⟨(R u32 Z1642 32),Z6148,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z7099,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3399⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3760,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1017,Z5526,Z1017,Z1017⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6426,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2672,(R Z7360 u123 123),Z2672,Z2672⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4848,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1216 32),Z5746,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2022,Z6700,Z2022,Z2022⟩,⟨Z2832,(R Z7580 u89 89),Z2832,Z2832⟩⟩,⟨⟨Z541,Z5122,Z541,Z541⟩,⟨(R u85 Z1507 85),Z5974,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2254 48),(R Z6921 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3158⟩,⟨⟨Z737,Z5274,Z737,Z737⟩,⟨(R u96 Z1658 96),(R Z6192 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),(R Z7150 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3462⟩⟩,⟨⟨⟨Z182,Z3828,Z182,Z182⟩,⟨Z1041,Z5581,Z1041,Z1041⟩,⟨Z1936,(R Z6504 u89 89),Z1936,Z1936⟩,⟨(R u113 Z2724 113),(R Z7412 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z382,Z4920,Z382,Z382⟩,⟨(R (R Z1275 u9 9) u17 17),Z5787,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2061 112),(R Z6768 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2888,(R Z7621 u123 123),Z2888,Z2888⟩⟩,⟨⟨Z588,Z5153,Z588,Z588⟩,⟨(R u96 Z1556 96),Z6040,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2304,(R Z6983 u89 89),Z2304,Z2304⟩,(R Z3260 u123 123)⟩,⟨⟨Z775,Z5309,Z775,Z775⟩,⟨Z1758,(R Z6250 u89 89),Z1758,Z1758⟩,⟨(R u112 Z2473 112),Z7202,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3874,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1121,Z5661,Z1121,Z1121⟩,⟨Z1967,(R Z6562 u123 123),Z1967,Z1967⟩,⟨Z2775,(R Z7481 u123 123),Z2775,Z2775⟩⟩,⟨⟨Z472,Z5028,Z472,Z472⟩,⟨Z1385,Z5832,Z1385,Z1385⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6809,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z7703 u89 89) u123 123),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5197,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z6102,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),Z7054,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3328⟩,⟨⟨Z920,Z5372,Z920,Z920⟩,⟨Z1818,(R Z6306 u89 89),Z1818,Z1818⟩,⟨(R u113 Z2511 113),Z7293,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3670,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z985 u67 67) u81 81),Z5416,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1857,(R Z6396 u123 123),Z1857,Z1857⟩,⟨Z2645,Z7331,Z2645,Z2645⟩⟩,⟨⟨(R u3 Z305 3),Z4769,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1180,Z5706,Z1180,Z1180⟩,⟨Z2007,Z6660,Z2007,Z2007⟩,⟨Z2816,(R Z7529 u123 123),Z2816,Z2816⟩⟩,⟨⟨Z508,Z5083,Z508,Z508⟩,⟨(R u96 Z1450 96),Z5887,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2207,(R Z6872 u123 123),Z2207,Z2207⟩,⟨Z3115,(R Z7789 u123 123),Z3115,Z3115⟩⟩,⟨⟨Z680,Z5258,Z680,Z680⟩,⟨(R u96 Z1646 96),Z6155,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),(R Z7120 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3420⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3764,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1023,Z5543,Z1023,Z1023⟩,⟨Z1900,Z6432,Z1900,Z1900⟩,⟨Z2676,Z7365,Z2676,Z2676⟩⟩,⟨⟨Z354,Z4865,Z354,Z354⟩,⟨(R u96 Z1229 96),Z5752,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2026,(R Z6720 u89 89),Z2026,Z2026⟩,⟨Z2836,(R (R Z7586 u89 89) u123 123),Z2836,Z2836⟩⟩,⟨⟨Z548,Z5134,Z548,Z548⟩,⟨(R u32 Z1521 32),Z5994,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2261 48),(R Z6944 u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3182⟩,⟨⟨Z742,Z5287,Z742,Z742⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6212,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R Z7168 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3489⟩⟩,⟨⟨⟨Z186,Z3832,Z186,Z186⟩,⟨(R u85 Z1083 85),Z5586,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1950,(R Z6516 u89 89),Z1950,Z1950⟩,⟨Z2748,(R Z7435 u89 89),Z2748,Z2748⟩⟩,⟨⟨Z400,Z4939,Z400,Z400⟩,⟨(R u122 Z1348 122),Z5801,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2070 112),Z6780,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7632 u123 123),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z594,Z5164,Z594,Z594⟩,⟨(R u96 Z1560 96),Z6050,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u105 Z2326 105),(R (R Z6990 u89 89) u123 123),(R u105 Z2326 105),(R u105 Z2326 105)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5336,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1762 u97 97),Z6258,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2477 112),(R Z7225 u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3536⟩⟩,⟨⟨⟨Z285,Z3878,Z285,Z285⟩,⟨(R u85 Z1126 85),Z5671,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1973,Z6572,Z1973,Z1973⟩,⟨Z2779,Z7491,Z2779,Z2779⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5057,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1408 u89 89) u123 123),Z5836,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2151,(R Z6816 u123 123),Z2151,Z2151⟩,⟨(R u57 Z3000 57),(R Z7708 u89 89),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z650,Z5217,Z650,Z650⟩,⟨(R u96 Z1604 96),Z6112,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),Z7059,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3337⟩,⟨⟨Z925,Z5378,Z925,Z925⟩,⟨Z1828,Z6328,Z1828,Z1828⟩,⟨(R u113 Z2551 113),Z7301,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,Z5477,Z992,Z992⟩,⟨Z1865,(R Z6408 u89 89),Z1865,Z1865⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7347 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u3 Z317 3),Z4780,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u85 Z1188 85),Z5720,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2014,Z6674,Z2014,Z2014⟩,⟨Z2820,Z7540,Z2820,Z2820⟩⟩,⟨⟨Z512,Z5100,Z512,Z512⟩,⟨(R u96 Z1457 96),Z5954,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2219 105),Z6885,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3139,(R Z7810 u123 123),Z3139,Z3139⟩⟩,⟨⟨Z697,Z5262,Z697,Z697⟩,⟨(R u96 Z1650 96),Z6166,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2409 48),(R (R Z7126 u89 89) u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3436⟩⟩,⟨⟨⟨Z158,Z3816,Z158,Z158⟩,⟨Z1029,Z5557,Z1029,Z1029⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6444 u123 123),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2680,(R Z7375 u123 123),Z2680,Z2680⟩⟩,⟨⟨Z360,Z4880,Z360,Z360⟩,⟨(R u96 Z1238 96),Z5765,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),(R Z6737 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2841,Z7600,Z2841,Z2841⟩⟩,⟨⟨Z557,Z5140,Z557,Z557⟩,⟨(R u32 Z1532 32),Z6012,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),(R Z6960 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u122 Z3191 122)⟩,⟨⟨Z747,Z5293,Z747,Z747⟩,⟨Z1750,(R Z6228 u123 123),Z1750,Z1750⟩,⟨(R u48 Z2461 48),(R Z7177 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3496⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3860,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5596,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1955,(R Z6530 u89 89),Z1955,Z1955⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7440 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z434 65),Z4979,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5812,Z1360,Z1360⟩,⟨(R u112 Z2076 112),(R Z6795 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 Z2985 122),(R Z7692 u89 89),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z614,Z5178,Z614,Z614⟩,⟨(R u32 Z1575 32),Z6062,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u105 Z2333 105),(R Z7014 u123 123),(R u105 Z2333 105),(R u105 Z2333 105)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5357,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z6276,Z1796,Z1796⟩,⟨(R u112 Z2481 112),(R Z7247 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3559⟩⟩,⟨⟨⟨Z289,Z3882,Z289,Z289⟩,⟨(R u85 Z1130 85),Z5681,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1977,(R Z6594 u123 123),Z1977,Z1977⟩,⟨Z2784,(R Z7499 u123 123),Z2784,Z2784⟩⟩,⟨⟨Z489,Z5062,Z489,Z489⟩,⟨(R (R Z1412 u89 89) u123 123),Z5858,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u105 Z2164 105),(R Z6831 u89 89),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3009,(R (R Z7721 u89 89) u123 123),Z3009,Z3009⟩⟩,⟨⟨Z657,Z5227,Z657,Z657⟩,⟨(R u96 Z1608 96),(R Z6126 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2375 112),Z7064,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3375⟩,⟨⟨(R Z932 u81 81),Z5389,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1839,(R Z6344 u123 123),Z1839,Z1839⟩,⟨(R u113 Z2555 113),Z7311,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3715,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1005,Z5505,Z1005,Z1005⟩,⟨Z1869,Z6416,Z1869,Z1869⟩,⟨Z2663,(R Z7352 u89 89),Z2663,Z2663⟩⟩,⟨⟨Z336,Z4816,Z336,Z336⟩,⟨Z1199,Z5742,Z1199,Z1199⟩,⟨Z2018,Z6688,Z2018,Z2018⟩,⟨Z2827,(R Z7562 u123 123),Z2827,Z2827⟩⟩,⟨⟨Z522,Z5110,Z522,Z522⟩,⟨Z1482,Z5964,Z1482,Z1482⟩,⟨(R u105 Z2230 105),(R Z6899 u123 123),(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R Z3154 u121 121),(R Z7838 u123 123),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z721,Z5266,Z721,Z721⟩,⟨(R u96 Z1654 96),Z6178,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),Z7137,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3452⟩⟩,⟨⟨⟨Z178,Z3823,Z178,Z178⟩,⟨Z1037,Z5563,Z1037,Z1037⟩,⟨Z1924,(R Z6496 u89 89),Z1924,Z1924⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z7393 u123 123),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z377,Z4904,Z377,Z377⟩,⟨(R u96 Z1245 96),Z5776,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z6755,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2865,Z7606,Z2865,Z2865⟩⟩,⟨⟨(R Z564 u67 67),Z5145,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1546 96),Z6030,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z6966,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3222⟩,⟨⟨Z771,Z5305,Z771,Z771⟩,⟨Z1754,Z6238,Z1754,Z1754⟩,⟨(R u48 Z2467 48),Z7183,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3509⟩⟩,⟨⟨⟨Z261,Z3864,Z261,Z261⟩,⟨Z1113,Z5624,Z1113,Z1113⟩,⟨Z1959,Z6548,Z1959,Z1959⟩,⟨Z2764,Z7452,Z2764,Z2764⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4994,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨Z1374,Z5816,Z1374,Z1374⟩,⟨(R u105 Z2116 105),Z6802,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u122 Z2991 122),(R Z7697 u89 89),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z621,Z5186,Z621,Z621⟩,⟨(R u32 Z1580 32),Z6084,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2340 105),(R Z7042 u89 89),(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3318⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5363,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6290,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2485 112),(R Z7281 u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3566⟩⟩,⟨⟨⟨Z293,Z3886,Z293,Z293⟩,⟨Z1147,Z5694,Z1147,Z1147⟩,⟨Z1992,Z6606,Z1992,Z1992⟩,⟨Z2795,(R Z7516 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z499,Z5066,Z499,Z499⟩,⟨(R u32 Z1426 32),Z5868,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u122 (R u105 Z2168 105) 122),(R (R Z6837 u89 89) u123 123),(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨Z3077,(R (R Z7728 u89 89) u123 123),Z3077,Z3077⟩⟩,⟨⟨(R Z668 u69 69),Z5236,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1632 32),Z6134,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2385 112),(R Z7080 u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3393⟩,⟨⟨Z941,Z5396,Z941,Z941⟩,⟨Z1847,Z6352,Z1847,Z1847⟩,⟨(R u113 Z2602 113),(R Z7321 u89 89),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,Z5413,Z971,Z971⟩,⟨Z1853,Z6380,Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z7327,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z298 u69 69),Z4763,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1175 85),Z5702,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2002,Z6626,Z2002,Z2002⟩,⟨(R (R Z2809 u51 51) u53 53),Z7525,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z504,Z5071,Z504,Z504⟩,⟨(R u96 Z1444 96),Z5874,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u122 Z2178 122),Z6851,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u57 Z3106 57),(R Z7768 u123 123),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z677,Z5250,Z677,Z677⟩,⟨(R u96 Z1643 96),Z6150,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),(R Z7105 u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3412⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3761,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1018,Z5529,Z1018,Z1018⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6427,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2673,Z7361,Z2673,Z2673⟩⟩,⟨⟨(R Z350 u69 69),Z4854,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1218 32),Z5747,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2023,(R Z6710 u123 123),Z2023,Z2023⟩,⟨Z2833,(R Z7582 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z542,Z5127,Z542,Z542⟩,⟨(R u85 Z1512 85),Z5978,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2255 48),Z6923,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3179 u58 58)⟩,⟨⟨Z738,Z5277,Z738,Z738⟩,⟨Z1712,Z6196,Z1712,Z1712⟩,⟨(R u112 Z2434 112),Z7151,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3464⟩⟩,⟨⟨⟨Z183,Z3829,Z183,Z183⟩,⟨(R u85 Z1070 85),Z5583,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1943,(R Z6510 u89 89),Z1943,Z1943⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7414,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z385,Z4924,Z385,Z385⟩,⟨Z1307,Z5788,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z6769,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2890,(R Z7625 u123 123),Z2890,Z2890⟩⟩,⟨⟨Z590,Z5156,Z590,Z590⟩,⟨(R u96 Z1557 96),Z6044,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2305,(R Z6984 u89 89),Z2305,Z2305⟩,Z3261⟩,⟨⟨Z777,Z5312,Z777,Z777⟩,⟨(R Z1759 u97 97),(R Z6252 u89 89),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2474 112),(R Z7213 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3875,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u85 Z1122 85),Z5662,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1968,(R Z6564 u123 123),Z1968,Z1968⟩,⟨Z2776,(R Z7484 u123 123),Z2776,Z2776⟩⟩,⟨⟨Z475,Z5053,Z475,Z475⟩,⟨Z1394,Z5833,Z1394,Z1394⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z6812,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z7704 u89 89),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z645,Z5203,Z645,Z645⟩,⟨(R u96 Z1601 96),Z6104,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),Z7055,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3331⟩,⟨⟨Z921,Z5374,Z921,Z921⟩,⟨Z1819,(R Z6308 u89 89),Z1819,Z1819⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z7294,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z986 u67 67) u81 81),Z5417,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1858,Z6398,Z1858,Z1858⟩,⟨Z2646,(R Z7343 u89 89),Z2646,Z2646⟩⟩,⟨⟨Z308,Z4773,Z308,Z308⟩,⟨(R u85 Z1185 85),Z5707,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2009,(R Z6668 u123 123),Z2009,Z2009⟩,⟨Z2817,Z7535,Z2817,Z2817⟩⟩,⟨⟨Z509,Z5087,Z509,Z509⟩,⟨(R u96 Z1451 96),Z5930,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2208,(R Z6876 u123 123),Z2208,Z2208⟩,⟨(R u57 Z3118 57),(R Z7792 u123 123),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z689,Z5259,Z689,Z689⟩,⟨(R u96 Z1647 96),Z6156,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),(R Z7122 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3432⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1024,Z5547,Z1024,Z1024⟩,⟨Z1905,Z6434,Z1905,Z1905⟩,⟨Z2677,Z7366,Z2677,Z2677⟩⟩,⟨⟨Z356,Z4874,Z356,Z356⟩,⟨(R u96 Z1232 96),Z5759,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2027,(R Z6729 u123 123),Z2027,Z2027⟩,⟨Z2837,(R Z7587 u89 89),Z2837,Z2837⟩⟩,⟨⟨Z550,Z5137,Z550,Z550⟩,⟨(R u32 Z1522 32),Z5996,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2269 112),Z6946,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3184 u58 58)⟩,⟨⟨Z743,Z5288,Z743,Z743⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6216,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z7172 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3491⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5589,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1951,(R Z6518 u89 89),Z1951,Z1951⟩,⟨Z2749,(R Z7436 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z403,Z4940,Z403,Z403⟩,⟨(R u122 Z1351 122),Z5805,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2071 112),(R Z6782 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7688 u89 89),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z599,Z5167,Z599,Z599⟩,⟨(R u96 Z1561 96),Z6052,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u105 Z2327 105),(R Z6991 u89 89),(R u105 Z2327 105),(R u105 Z2327 105)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5337,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1763 u97 97),Z6262,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2478 112),(R Z7239 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3553⟩⟩,⟨⟨⟨Z286,Z3879,Z286,Z286⟩,⟨(R u85 Z1127 85),Z5676,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1974,Z6580,Z1974,Z1974⟩,⟨Z2780,Z7492,Z2780,Z2780⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5058,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1409 u89 89) u123 123),Z5849,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2154,Z6817,Z2154,Z2154⟩,⟨(R u57 Z3003 57),(R (R Z7710 u89 89) u123 123),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z651,Z5221,Z651,Z651⟩,⟨(R u96 Z1605 96),Z6114,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),Z7060,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3339⟩,⟨⟨Z926,Z5381,Z926,Z926⟩,⟨Z1830,Z6332,Z1830,Z1830⟩,⟨(R u113 Z2552 113),(R Z7305 u123 123),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3684,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z993,Z5478,Z993,Z993⟩,⟨Z1866,Z6410,Z1866,Z1866⟩,⟨Z2659,(R Z7348 u89 89),Z2659,Z2659⟩⟩,⟨⟨(R u3 Z318 3),Z4786,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u85 Z1190 85),Z5724,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2015,Z6676,Z2015,Z2015⟩,⟨Z2821,(R Z7544 u123 123),Z2821,Z2821⟩⟩,⟨⟨(R u3 Z517 3),Z5101,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1458 96),Z5956,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2224,(R Z6890 u89 89),Z2224,Z2224⟩,⟨Z3141,(R Z7813 u123 123),Z3141,Z3141⟩⟩,⟨⟨Z718,Z5263,Z718,Z718⟩,⟨(R u96 Z1651 96),Z6168,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),(R Z7127 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3437⟩⟩,⟨⟨⟨Z159,Z3817,Z159,Z159⟩,⟨Z1030,Z5558,Z1030,Z1030⟩,⟨(R (R Z1920 u69 69) u97 97),Z6446,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2708 113),Z7376,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z365,Z4900,Z365,Z365⟩,⟨(R u96 Z1241 96),Z5767,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z6739,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2843,Z7601,Z2843,Z2843⟩⟩,⟨⟨(R Z559 u67 67),Z5141,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1533 32),Z6014,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),Z6961,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u122 Z3202 122)⟩,⟨⟨Z749,Z5298,Z749,Z749⟩,⟨Z1751,Z6230,Z1751,Z1751⟩,⟨(R u48 Z2462 48),Z7179,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3498⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3861,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5597,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1956,(R Z6532 u89 89),Z1956,Z1956⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7442 u89 89) u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z437 65),Z4985,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1363,Z5813,Z1363,Z1363⟩,⟨Z2079,Z6796,Z2079,Z2079⟩,⟨(R u122 Z2988 122),(R Z7693 u89 89),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z616,Z5183,Z616,Z616⟩,⟨(R u32 Z1576 32),Z6064,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u105 Z2334 105),(R Z7025 u123 123),(R u105 Z2334 105),(R u105 Z2334 105)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5359,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1797,Z6280,Z1797,Z1797⟩,⟨(R u112 Z2482 112),(R Z7255 u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3560⟩⟩,⟨⟨⟨Z290,Z3883,Z290,Z290⟩,⟨(R u85 Z1131 85),Z5684,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1989,(R Z6596 u123 123),Z1989,Z1989⟩,⟨Z2785,(R Z7512 u89 89),Z2785,Z2785⟩⟩,⟨⟨Z491,Z5063,Z491,Z491⟩,⟨(R u32 Z1419 32),Z5859,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 (R u105 Z2165 105) 122),(R Z6833 u89 89),(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨Z3018,(R Z7722 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z660,Z5230,Z660,Z660⟩,⟨(R u32 Z1627 32),(R Z6128 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2376 112),(R Z7066 u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3378⟩,⟨⟨(R Z933 u81 81),Z5391,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1843,Z6346,Z1843,Z1843⟩,⟨(R u122 (R u113 Z2556 113) 122),Z7312,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3756,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1014,Z5508,Z1014,Z1014⟩,⟨Z1870,Z6418,Z1870,Z1870⟩,⟨Z2664,Z7353,Z2664,Z2664⟩⟩,⟨⟨Z346,Z4818,Z346,Z346⟩,⟨(R u32 Z1209 32),Z5743,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2019,(R Z6694 u123 123),Z2019,Z2019⟩,⟨Z2828,(R Z7566 u123 123),Z2828,Z2828⟩⟩,⟨⟨(R u3 Z529 3),Z5115,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R Z1491 u21 21),Z5966,(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨(R Z2240 u123 123),(R Z6915 u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3155,(R Z7842 u123 123),Z3155,Z3155⟩⟩,⟨⟨Z723,Z5267,Z723,Z723⟩,⟨(R u96 Z1655 96),Z6180,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),Z7139,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3454⟩⟩,⟨⟨⟨Z179,Z3824,Z179,Z179⟩,⟨Z1038,Z5565,Z1038,Z1038⟩,⟨Z1930,(R Z6498 u89 89),Z1930,Z1930⟩,⟨(R u113 Z2718 113),(R Z7397 u123 123),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z378,Z4905,Z378,Z378⟩,⟨(R u96 Z1247 96),Z5784,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),(R Z6762 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2866,Z7608,Z2866,Z2866⟩⟩,⟨⟨Z565,Z5146,Z565,Z565⟩,⟨(R u96 Z1547 96),Z6034,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),Z6967,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3228⟩,⟨⟨Z772,Z5306,Z772,Z772⟩,⟨Z1755,Z6240,Z1755,Z1755⟩,⟨(R u48 Z2468 48),Z7184,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3510⟩⟩,⟨⟨⟨Z262,Z3866,Z262,Z262⟩,⟨Z1114,Z5649,Z1114,Z1114⟩,⟨Z1960,Z6552,Z1960,Z1960⟩,⟨Z2768,(R Z7459 u123 123),Z2768,Z2768⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z5001,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨Z1375,Z5824,Z1375,Z1375⟩,⟨(R u105 Z2122 105),(R Z6804 u123 123),(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R u122 Z2992 122),(R Z7699 u89 89),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z622,Z5189,Z622,Z622⟩,⟨(R u32 Z1581 32),Z6086,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2341,Z7044,Z2341,Z2341⟩,Z3320⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5368,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6292,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2487 112),(R Z7288 u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3572⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4750,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1148,Z5695,Z1148,Z1148⟩,⟨Z1993,Z6612,Z1993,Z1993⟩,⟨Z2796,(R Z7517 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z500,Z5067,Z500,Z500⟩,⟨(R u32 Z1430 32),Z5869,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2169 105),(R Z6838 u89 89),(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R Z3078 u58 58),(R Z7729 u89 89),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z669 u69 69),Z5241,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1633 32),Z6138,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2386 112),(R Z7084 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3394⟩,⟨⟨(R u3 Z944 3),Z5404,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1848,(R Z6358 u89 89),Z1848,Z1848⟩,⟨(R u113 Z2604 113),Z7322,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30840 ok30840)
