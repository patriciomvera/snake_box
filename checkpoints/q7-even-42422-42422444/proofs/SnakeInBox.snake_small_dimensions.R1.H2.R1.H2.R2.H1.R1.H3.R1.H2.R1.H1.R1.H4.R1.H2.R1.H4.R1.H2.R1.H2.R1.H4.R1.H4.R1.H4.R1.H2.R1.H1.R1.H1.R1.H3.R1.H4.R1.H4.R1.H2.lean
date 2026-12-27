import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s35651 : Store4 := (node (node (node (node (node (node (lf 319503) (lf 9371729701549977747484) (lf 1044928579018309674) (lf 319503)) (node (lf 135802505322663) (lf 9150539935839179931724) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 135250735710290) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513274) (lf 909834881834975252) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1499289) (lf 8855364983772758523934) (lf 9003056050843736145988) (lf 1499289)) (node (lf 8523341871) (lf 88520215658510) (lf 8523341871) (lf 8523341871)) (node (lf 17114587343) (lf 765688907970199564) (lf 17114587343) (lf 17114587343)) (node (lf 3424537) (lf 1098971775351734298) (lf 3424537) (lf 3424537))) (node (node (lf 99517413531813) (lf 7822239238048180518958) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614661) (lf 141303216979994) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980517093) (lf 7231862345302922264590) (lf 16980517093) (lf 16980517093)) (node (lf 3539273) (lf 8781415881189735350308) (lf 3539273) (lf 3539273))) (node (node (lf 61026049777679) (lf 7896134305132256542774) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 1157560355573907498) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664461525) (lf 1125977980356149262) (lf 139104664461525) (lf 139104664461525)) (node (lf 5829873768000938803216) (lf 7305793449980110340134) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 1206988891270283277) (lf 8043618171436002656284) (lf 1044942872669356082) (lf 1206988891270283277)) (node (lf 16711622837) (lf 9371909876321398472788) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 1157562559697469558) (lf 52232909840411) (lf 52232909840411)) (node (lf 16980549821) (lf 1071967769371164692) (lf 16980549821) (lf 16980549821))) (node (node (lf 1777817) (lf 7379535391378320605224) (lf 1107994367903809606) (lf 1777817)) (node (lf 1056817) (lf 1157552657113350158) (lf 1056817) (lf 1056817)) (node (lf 1810649) (lf 882782498282045452) (lf 1810649) (lf 1810649)) (node (lf 3326245) (lf 1071964470836232218) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241189) (lf 9371846805035894243374) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107537483) (lf 909817295487451172) (lf 6107537483) (lf 6107537483)) (node (lf 8523751535) (lf 8781397854696597929998) (lf 8523751535) (lf 8523751535)) (node (lf 3359063) (lf 8560172045895129923620) (lf 3359063) (lf 3359063))) (node (node (lf 8781505959783715618958) (lf 9372062982216054931510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448521) (lf 141303619682354) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672243) (lf 5503139860) (lf 140204444672243) (lf 140204444672243)) (node (lf 8043618164838932889616) (lf 8560199068592405823526) (lf 8043618164838932889616) (lf 8043618164838932889616)))) (node (node (node (lf 43432789811215) (lf 9150566931048665137180) (lf 1107996566926999602) (lf 43432789811215)) (node (lf 104466222637226) (lf 9372026973210245202010) (lf 104466222637226) (lf 104466222637226)) (node (lf 6241869909) (lf 882782497342128140) (lf 6241869909) (lf 6241869909)) (node (lf 1056893) (lf 1108019656671526932) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736280076) (lf 9298113868637915480104) (lf 9076843030437243453514) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 141300398063636) (lf 2105505) (lf 2105505)) (node (lf 2007269) (lf 1098955282677645324) (lf 2007269) (lf 2007269)) (node (lf 3162419) (lf 1126010965704917018) (lf 3162419) (lf 3162419))) (node (node (lf 15637749925) (lf 9371927869829187059758) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849541) (lf 1157518573862993958) (lf 121509793849541) (lf 121509793849541)) (node (lf 1144046262788145326) (lf 909805195020877838) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3457393) (lf 9224281854147646013476) (lf 3457393) (lf 3457393))) (node (node (lf 32439284441139) (lf 8043744288718243676218) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 909835981346619425) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 1125990074983677972) (lf 66528306077753) (lf 66528306077753)) (node (lf 7822257240352062128152) (lf 9076897053841562697766) (lf 7822257240352062128152) (lf 7822257240352062128152)))) (node (node (node (lf 10035389090458612408332) (lf 6863008537417445982238) (lf 8560181070686570725444) (lf 10035389090458612408332)) (node (lf 12685107373) (lf 738678858970333196) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 8781388846397831544844) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 882796790993436698) (lf 3547567) (lf 3547567))) (node (node (lf 999903581619609742) (lf 8043600165833586163756) (lf 9224480053213180903534) (lf 999903581619609742)) (node (lf 5839069255) (lf 90170758299674) (lf 5839069255) (lf 5839069255)) (node (lf 136905372803273) (lf 738668406630465550) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473729) (lf 747687701452734500) (lf 3473729) (lf 3473729))) (node (node (lf 11068316686594672459788) (lf 7896161325630509187124) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 43435743043599) (lf 1157560355305472038) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867093) (lf 891790797048430606) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539321) (lf 7453250308979743342630) (lf 3539321) (lf 3539321))) (node (node (lf 103366442524836) (lf 9371873840927309676616) (lf 103366442524836) (lf 103366442524836)) (node (lf 52232641470535) (lf 1044946175029739594) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389615707) (lf 93463991631892) (lf 8389615707) (lf 8389615707)) (node (lf 8043492070646436053020) (lf 9002893906963499352106) (lf 8043492070646436053020) (lf 8043492070646436053020))))) (node (node (node (node (lf 13490135185) (lf 9371756723147742019612) (lf 1125993373518938154) (lf 13490135185)) (node (lf 3825655833) (lf 9372081008709192351820) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 1157555961688080488) (lf 16711885015) (lf 16711885015)) (node (lf 1144052310303523002) (lf 1098986069003108372) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 14429905049) (lf 9150566932148176764958) (lf 9224444001326417690692) (lf 14429905049)) (node (lf 17114325179) (lf 747686058359308302) (lf 17114325179) (lf 17114325179)) (node (lf 778329) (lf 9076563773175485513740) (lf 778329) (lf 778329)) (node (lf 3244315) (lf 108856349179930) (lf 3244315) (lf 3244315))) (node (node (lf 125356406538405) (lf 9297978763947629002798) (lf 125356406538405) (lf 125356406538405)) (node (lf 128107132035271) (lf 141303753916442) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980517037) (lf 8560027918612425900046) (lf 16980517037) (lf 16980517037)) (node (lf 3457357) (lf 882795691481907236) (lf 3457357) (lf 3457357))) (node (node (lf 131403519221927) (lf 8855392018564662329398) (lf 131403519221927) (lf 131403519221927)) (node (lf 8191291231262545068174) (lf 107762944606258) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298276040563618382004) (lf 9003083042754686468110) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 7822122127965194256400) (lf 8781532975879558823974) (lf 7822122127965194256400) (lf 7822122127965194256400)))) (node (node (node (lf 95118293082253) (lf 9371783744745506291740) (lf 1126007667169984562) (lf 95118293082253)) (node (lf 67624059232283) (lf 9298239993616737894484) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072694811) (lf 639588116256112652) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243729007) (lf 127550328815636) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 50031738724379) (lf 9297996775047603634216) (lf 9076843028238220197958) (lf 50031738724379)) (node (lf 1564849) (lf 1157559254183215118) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 7453376395475658784780) (lf 1777873) (lf 1777873)) (node (lf 3424553) (lf 909835981346619418) (lf 3424553) (lf 3424553))) (node (node (lf 10920940896786848227366) (lf 9150512897748741242926) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 119860593524939) (lf 1157552658589745188) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826572574767) (lf 765690005334343694) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408225) (lf 7453376408669798318116) (lf 3408225) (lf 3408225))) (node (node (lf 3288702993) (lf 9298059835337991585850) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 1157533969039278148) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672183) (lf 135247849275412) (lf 140204444672183) (lf 140204444672183)) (node (lf 9372026932528314974224) (lf 9224281855247157641254) (lf 9372026932528314974224) (lf 9372026932528314974224)))) (node (node (node (lf 113811198828687) (lf 9372080982320913285148) (lf 134148203888690) (lf 113811198828687)) (node (lf 137451705688234) (lf 9298276037806919712880) (lf 137451705688234) (lf 137451705688234)) (node (lf 8389369941) (lf 747674506507796492) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 90163309215770) (lf 2105597) (lf 2105597))) (node (node (lf 120958896832669) (lf 9298140890235679752232) (lf 9076897073632771997770) (lf 120958896832669)) (node (lf 1459212463857270853) (lf 10805198868) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16443547813) (lf 747675606019375118) (lf 16443547813) (lf 16443547813)) (node (lf 3326259) (lf 135247849734170) (lf 3326259) (lf 3326259))) (node (node (lf 3154485291) (lf 9372080992216517935150) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849485) (lf 891803996489564198) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577380161132323012656) (lf 1098956382189010958) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3178869) (lf 1125990074984054820) (lf 3178869) (lf 3178869))) (node (node (lf 168229171806259) (lf 9150566947541339553850) (lf 168229171806259) (lf 168229171806259)) (node (lf 102762974726248130400632852) (lf 108862456348742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445145505848) (lf 891803990382395412) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 9372080980121890029592) (lf 909820588183666730) (lf 9372080980121890029592) (lf 9372080980121890029592)))) (node (node (node (lf 14026940557) (lf 7600896314765679738910) (lf 9224263857341322543172) (lf 14026940557)) (node (lf 12685058205) (lf 141296639819788) (lf 12685058205) (lf 12685058205)) (node (lf 8523604059) (lf 747674507313201164) (lf 8523604059) (lf 8523604059)) (node (lf 3375377) (lf 1044926379994693658) (lf 3375377) (lf 3375377))) (node (node (lf 270361) (lf 9150503889449974857772) (lf 270361) (lf 270361)) (node (lf 117661570236615) (lf 93469293232154) (lf 117661570236615) (lf 117661570236615)) (node (lf 1117024664621449416) (lf 882783596853805070) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3178821) (lf 747687703600218148) (lf 3178821) (lf 3178821))) (node (node (lf 95119232770189) (lf 9298113875234985246772) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197523471) (lf 1157532867782803498) (lf 61028197523471) (lf 61028197523471)) (node (lf 1675407239156768852) (lf 9076689875064563744782) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3391869) (lf 9002776811174164250662) (lf 3391869) (lf 3391869))) (node (node (lf 134153036538020) (lf 9371900862525073948744) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564384967) (lf 1098989370558283850) (lf 14564384967) (lf 14564384967)) (node (lf 8523833403) (lf 1107978974740693012) (lf 8523833403) (lf 8523833403)) (node (lf 9371657643955939688476) (lf 891806190211219498) (lf 9371657643955939688476) (lf 9371657643955939688476))))) (node (node (node (node (lf 13423018128) (lf 8855256896282189807644) (lf 9224416965435002257450) (lf 13423018128)) (node (lf 3825541145) (lf 9371909873022863589454) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 1157559260625666158) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227619388) (lf 108857154650132) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14429905055) (lf 9372080983420424912926) (lf 8560199086184591867974) (lf 14429905055)) (node (lf 17114325151) (lf 141296774037518) (lf 17114325151) (lf 17114325151)) (node (lf 729169) (lf 76971317280780) (lf 729169) (lf 729169)) (node (lf 3490077) (lf 130849266090010) (lf 3490077) (lf 3490077))) (node (node (lf 3691323431) (lf 8043618181331607306286) (lf 3691323431) (lf 3691323431)) (node (lf 128107132035269) (lf 765702107411333156) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369609389) (lf 9224110705267177717774) (lf 15369609389) (lf 15369609389)) (node (lf 3162451) (lf 1044925280483164196) (lf 3162451) (lf 3162451))) (node (node (lf 131404458746027) (lf 9298122883533751631926) (lf 131404458746027) (lf 131404458746027)) (node (lf 5436465169) (lf 111061479538738) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 9224470993237368012814) (lf 69827109511255) (lf 69827109511255)) (node (lf 8043492064049366286352) (lf 7453376409769309945894) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 94568470151309) (lf 8043708243428550230044) (lf 1071965570347876402) (lf 94568470151309)) (node (lf 67624193450011) (lf 9372081013107238862932) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356811) (lf 639588118403596300) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186097745982) (lf 137447141425172) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1270064576834289691) (lf 7896107275837910876200) (lf 9076897071433748742214) (lf 1270064576834289691)) (node (lf 1548465) (lf 90170758299668) (lf 1548465) (lf 1548465)) (node (lf 1712289) (lf 9002902897670079692812) (lf 1712289) (lf 1712289)) (node (lf 3260715) (lf 1098987168514752538) (lf 3260715) (lf 3260715))) (node (node (lf 128104447402149) (lf 9371900848231422787630) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 1157559255659610148) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 765690007481827342) (lf 69826438094895) (lf 69826438094895)) (node (lf 3514795) (lf 9002902910864219226148) (lf 3514795) (lf 3514795))) (node (node (lf 11879702701) (lf 8043708259921224646714) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846528083) (lf 141300398178372) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144050661371822294) (lf 90163309215764) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 6862891440528599253016) (lf 1107976775717765158) (lf 6862891440528599253016) (lf 6862891440528599253016)))) (node (node (node (lf 927837191354318991) (lf 6862963501421172195358) (lf 1099005860212703282) (lf 927837191354318991)) (node (lf 8389107771) (lf 88520082333708) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 6125057699778824273932) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 90165456699418) (lf 3219847) (lf 3219847))) (node (node (lf 34636696870927) (lf 9298275998224501112872) (lf 1126027458379579474) (lf 34636696870927)) (node (lf 117111747322053) (lf 130852689133588) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642281) (lf 891790796242714638) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 1108013059601661978) (lf 3522871) (lf 3522871))) (node (node (lf 102266259734699) (lf 8043618184630142189620) (lf 102266259734699) (lf 102266259734699)) (node (lf 14832738501) (lf 91270270304294) (lf 14832738501) (lf 14832738501)) (node (lf 16175145169) (lf 7453367389375915655182) (lf 16175145169) (lf 16175145169)) (node (lf 3211639) (lf 9076870031144286797860) (lf 3211639) (lf 3211639))) (node (node (lf 29140480991253) (lf 9298239979323086733370) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269854716100) (lf 1157555959406379078) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445854497302812360888) (lf 1071947978161569812) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 6641539521041959993372) (lf 1098971775351799850) (lf 6641539521041959993372) (lf 6641539521041959993372)))) (node (node (node (lf 46732801155093) (lf 8855274911780210950174) (lf 9002920942854914785348) (lf 46732801155093)) (node (lf 16980091037) (lf 88520081948684) (lf 16980091037) (lf 16980091037)) (node (lf 6375989279) (lf 747674509460684812) (lf 6375989279) (lf 6375989279)) (node (lf 3490065) (lf 1125991174495322138) (lf 3490065) (lf 3490065))) (node (node (lf 1319065) (lf 9372080991117006307372) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 107762944606234) (lf 1646665) (lf 1646665)) (node (lf 1117024664621220008) (lf 1044913185855062030) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3293509) (lf 9076545771971115532324) (lf 3293509) (lf 3293509))) (node (node (lf 11611234445) (lf 9372026952319524274228) (lf 11611234445) (lf 11611234445)) (node (lf 131405666967755) (lf 93469293559850) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104933028083) (lf 8781559984283183562766) (lf 139104933028083) (lf 139104933028083)) (node (lf 3506557) (lf 891803990382493734) (lf 3506557) (lf 3506557))) (node (node (lf 34638307680295) (lf 9298140907827865796680) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577650887) (lf 1126010968322555978) (lf 16577650887) (lf 16577650887)) (node (lf 139105067229403) (lf 111055640870932) (lf 139105067229403) (lf 139105067229403)) (node (lf 6715389547731715719196) (lf 9076689890457726533674) (lf 6715389547731715719196) (lf 6715389547731715719196))))) (node (node (node (node (lf 1155085) (lf 7379535384781250838556) (lf 9224480015829785559082) (lf 1155085)) (node (lf 12416639145) (lf 9372062995410194464846) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278219) (lf 1157560360539963508) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599029) (lf 1107994367903711252) (lf 16980599029) (lf 16980599029))) (node (node (lf 10330573028833030774804) (lf 6715425583125804515368) (lf 9224281872839343685702) (lf 10330573028833030774804)) (node (lf 499769) (lf 1157533965415399438) (lf 499769) (lf 499769)) (node (lf 1827037) (lf 1107962482066341900) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 891820483057057818) (lf 3178789) (lf 3178789))) (node (node (lf 11678318759) (lf 9371783754641110941742) (lf 11678318759) (lf 11678318759)) (node (lf 15638143177) (lf 882795697723179044) (lf 15638143177) (lf 15638143177)) (node (lf 131956697825452) (lf 7305658328797149446158) (lf 131956697825452) (lf 131956697825452)) (node (lf 3293523) (lf 1125990074983792676) (lf 3293523) (lf 3293523))) (node (node (lf 7010555477762724118670) (lf 9150666024534118629430) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965257) (lf 141302814277682) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537923154006) (lf 3355656212) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 7527091316375616405520) (lf 9002902911963730853926) (lf 7527091316375616405520) (lf 7527091316375616405520)))) (node (node (node (lf 918828892453732493) (lf 9298113862040845713436) (lf 111056177938482) (lf 918828892453732493)) (node (lf 67623924883483) (lf 9372026971011221946454) (lf 67623924883483) (lf 67623924883483)) (node (lf 1126021967399051466) (lf 76967558938636) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445881521099197104318) (lf 1126027458379579412) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 51129237069845) (lf 7896134297435675148328) (lf 1107996566927065162) (lf 51129237069845)) (node (lf 1515681) (lf 93469293232148) (lf 1515681) (lf 1515681)) (node (lf 1908965) (lf 9076707888363561631756) (lf 1908965) (lf 1908965)) (node (lf 3457325) (lf 1044946171204288538) (lf 3457325) (lf 3457325))) (node (node (lf 128105521160359) (lf 9371909855430677545006) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249052440094493409292) (lf 1157562554194542628) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140203773255855) (lf 9076563774274997141518) (lf 140203773255855) (lf 140203773255855)) (node (lf 3359083) (lf 8560199067492894195748) (lf 3359083) (lf 3359083))) (node (node (lf 11879686313) (lf 8043735281518988918842) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 1098986072023400516) (lf 1744981) (lf 1744981)) (node (lf 1144050111280234678) (lf 90165456699412) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 8043492068447412797464) (lf 9224416963235979001894) (lf 8043492068447412797464) (lf 8043492068447412797464)))) (node (node (node (lf 44531361898509) (lf 8043564129339985739806) (lf 1108019656671526962) (lf 44531361898509)) (node (lf 4094009373) (lf 134151224172660) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 7305649320498383061004) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 1107975676205760538) (lf 3416479) (lf 3416479))) (node (node (lf 10551960982613844549658) (lf 8855220876281263800364) (lf 1126034055449444434) (lf 10551960982613844549658)) (node (lf 125358017413317) (lf 135250735710228) (lf 125358017413317) (lf 125358017413317)) (node (lf 1621361844068098088) (lf 1071934784021889038) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3350935) (lf 1126030756914511898) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 7822347327737772490804) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1071947981584711718) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 9002893891570336563214) (lf 16846332147) (lf 16846332147)) (node (lf 3424633) (lf 9224480012531250675748) (lf 3424633) (lf 3424633))) (node (node (lf 64324987297813) (lf 9372080998813587701818) (lf 64324987297813) (lf 64324987297813)) (node (lf 134155184283844) (lf 1157560357452955718) (lf 134155184283844) (lf 134155184283844)) (node (lf 2056315) (lf 93461844148244) (lf 2056315) (lf 2056315)) (node (lf 7526983236581629083676) (lf 7453367404769078444074) (lf 7526983236581629083676) (lf 7526983236581629083676)))) (node (node (node (lf 1243039680132481045) (lf 8043681222930297585694) (lf 1071964470836346948) (lf 1243039680132481045)) (node (lf 8523341883) (lf 1098966829160628236) (lf 8523341883) (lf 8523341883)) (node (lf 17114587355) (lf 9224119711366920847372) (lf 17114587355) (lf 17114587355)) (node (lf 3293461) (lf 909820588183601178) (lf 3293461) (lf 3293461))) (node (node (lf 1315079681447624741) (lf 9371756733043346669614) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729796874309) (lf 10805198874) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007691) (lf 1125977980355690510) (lf 1007691) (lf 1007691)) (node (lf 3375433) (lf 7305676355290286866468) (lf 3375433) (lf 3375433))) (node (node (lf 1433647) (lf 7822320307239519846454) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 1071950180607967274) (lf 131405532717255) (lf 131405532717255)) (node (lf 134706483601589) (lf 1044913185855520782) (lf 134706483601589) (lf 134706483601589)) (node (lf 3441023) (lf 1071947978161668134) (lf 3441023) (lf 3441023))) (node (node (lf 12416639143) (lf 9298276015816687157320) (lf 12416639143) (lf 12416639143)) (node (lf 5973401625) (lf 130852689133650) (lf 5973401625) (lf 5973401625)) (node (lf 140204578857147) (lf 134148203626516) (lf 140204578857147) (lf 140204578857147)) (node (lf 6862972507520915324956) (lf 8781559999676346351658) (lf 6862972507520915324956) (lf 6862972507520915324956)))))) (node (node (node (node (node (lf 581647) (lf 6862999529118679597084) (lf 1071950177185185834) (lf 581647)) (node (lf 16577388711) (lf 9371900864724097204300) (lf 16577388711) (lf 16577388711)) (node (lf 8120901657) (lf 141303753916498) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501002938) (lf 107757643005972) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1761433) (lf 8043735266125826129950) (lf 9224416979728653418564) (lf 1761433)) (node (lf 8523341855) (lf 88520215707662) (lf 8523341855) (lf 8523341855)) (node (lf 14966972575) (lf 8560054939110678544396) (lf 14966972575) (lf 14966972575)) (node (lf 3473689) (lf 1107978974740693018) (lf 3473689) (lf 3473689))) (node (node (lf 125905692598437) (lf 7896026214343152943150) (lf 125905692598437) (lf 125905692598437)) (node (lf 119310502125765) (lf 134151224066074) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175112397) (lf 7305649321597894688782) (lf 16175112397) (lf 16175112397)) (node (lf 3244363) (lf 9002776810074652622884) (lf 3244363) (lf 3244363))) (node (node (lf 91277957943850287122137102) (lf 8855364996966898057270) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439662223) (lf 1125993376136511530) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104664330421) (lf 8781695092272004923406) (lf 139104664330421) (lf 139104664330421)) (node (lf 6641530507245635469328) (lf 7453367402570055188518) (lf 6641530507245635469328) (lf 6641530507245635469328)))) (node (node (node (lf 1207006483456327693) (lf 8855274910680699322396) (lf 1071964470836232242) (lf 1207006483456327693)) (node (lf 16711622825) (lf 8855419056655101018196) (lf 16711622825) (lf 16711622825)) (node (lf 67626341195803) (lf 6051171644292049518604) (lf 67626341195803) (lf 67626341195803)) (node (lf 16980353213) (lf 1098989367538040852) (lf 16980353213) (lf 16980353213))) (node (node (lf 14564139161) (lf 8043618178033072422952) (lf 1126008766681727046) (lf 14564139161)) (node (lf 96718788214909369626001440) (lf 1071934784021995534) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810641) (lf 8781532961585907662860) (lf 1810641) (lf 1810641)) (node (lf 3162407) (lf 1098986069003108378) (lf 3162407) (lf 3162407))) (node (node (lf 57727649128485) (lf 7822347324439237607470) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107553867) (lf 1157536165915082788) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 9002758783581515202574) (lf 7584211023) (lf 7584211023)) (node (lf 3359067) (lf 8781532974780047196196) (lf 3359067) (lf 3359067))) (node (node (lf 8781505959233624260750) (lf 9372080996614564446262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948559) (lf 141303753916466) (lf 16174948559) (lf 16174948559)) (node (lf 136905775538391) (lf 127550328356884) (lf 136905775538391) (lf 136905775538391)) (node (lf 9371783738148436525072) (lf 8781559997477323096102) (lf 9371783738148436525072) (lf 9371783738148436525072)))) (node (node (node (lf 43433863553039) (lf 9298140883638609985564) (lf 1126010965704917042) (lf 43433863553039)) (node (lf 1126004373065261226) (lf 9298276025712291807322) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6241869901) (lf 76971317035020) (lf 6241869901) (lf 6241869901)) (node (lf 1056889) (lf 1126034055449444372) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736230924) (lf 8855401018067335692328) (lf 9003083075740035301450) (lf 85837127663781805736230924)) (node (lf 9445588753034933305504) (lf 108862456250388) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1876165) (lf 9003056020057410568204) (lf 1876165) (lf 1876165)) (node (lf 3195187) (lf 127550328815642) (lf 3195187) (lf 3195187))) (node (node (lf 15637881001) (lf 9150666020136072118318) (lf 15637881001) (lf 15637881001)) (node (lf 13758980293) (lf 91270270042150) (lf 13758980293) (lf 13758980293)) (node (lf 139654017433774) (lf 78070828908558) (lf 139654017433774) (lf 139654017433774)) (node (lf 3482023) (lf 1044925280483426340) (lf 3482023) (lf 3482023))) (node (node (lf 1378133375436881971) (lf 9298122885732774887482) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327135158293) (lf 909835987185123398) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943320) (lf 765703198936973332) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 8043618169236979400728) (lf 9224471006431507546150) (lf 8043618169236979400728) (lf 8043618169236979400728)))) (node (node (node (lf 9731956877) (lf 8043600158137004769310) (lf 8781541999571487998020) (lf 9731956877)) (node (lf 12685107357) (lf 747686058225090572) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 9002749775282748817420) (lf 16980353181) (lf 16980353181)) (node (lf 3383707) (lf 891803990382395418) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 9150404810258172526636) (lf 1318945) (lf 1318945)) (node (lf 5839118407) (lf 91270269943834) (lf 5839118407) (lf 5839118407)) (node (lf 136905372803241) (lf 747675606019424270) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506497) (lf 7231871364596804927524) (lf 3506497) (lf 3506497))) (node (node (lf 97318390292645) (lf 8043735278220454035508) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104534031) (lf 1157562554328760358) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727597867061) (lf 8560181040999756775438) (lf 68727597867061) (lf 68727597867061)) (node (lf 3187075) (lf 765703201621360678) (lf 3187075) (lf 3187075))) (node (node (lf 1098981675520925860) (lf 7896161336625625464904) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65427317907539) (lf 1157552661139882058) (lf 65427317907539) (lf 65427317907539)) (node (lf 8389615675) (lf 1044928579017981972) (lf 8389615675) (lf 8389615675)) (node (lf 8855148809891132719132) (lf 9076680883258471776298) (lf 8855148809891132719132) (lf 8855148809891132719132))))) (node (node (node (node (lf 13490266257) (lf 6863008536317934354460) (lf 8781695107665167712298) (lf 13490266257)) (node (lf 8120639543) (lf 9150539936938691559502) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 1157559260223012968) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 1107993268392067092) (lf 2072701) (lf 2072701))) (node (node (lf 1499295) (lf 9298140884738121613342) (lf 9224471022924181962820) (lf 1499295)) (node (lf 12819292335) (lf 1157516373229092878) (lf 12819292335) (lf 12819292335)) (node (lf 778321) (lf 9224137725765430362124) (lf 778321) (lf 778321)) (node (lf 3293467) (lf 111055640870938) (lf 3293467) (lf 3293467))) (node (node (lf 125356406571173) (lf 9371765740242601426990) (lf 125356406571173) (lf 125356406571173)) (node (lf 128107668906183) (lf 137449758998554) (lf 128107668906183) (lf 128107668906183)) (node (lf 16174915757) (lf 8781388847497343172622) (lf 16174915757) (lf 16174915757)) (node (lf 3490125) (lf 891802890870865956) (lf 3490125) (lf 3490125))) (node (node (lf 105015105904807) (lf 9150539923744552026166) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297806) (lf 141300398063666) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298262528114529304756) (lf 9076870019049658892302) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 8043483056850111528976) (lf 9002893904764476096550) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 112710479126669) (lf 7822338307344378200092) (lf 909835981346619442) (lf 112710479126669)) (node (lf 34638576115755) (lf 9372026969911710318676) (lf 34638576115755) (lf 34638576115755)) (node (lf 67626072629275) (lf 7231763265011608305676) (lf 67626072629275) (lf 67626072629275)) (node (lf 69826975227999) (lf 130849266352148) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 50031738740763) (lf 9371783751342576058408) (lf 9003083073541012045894) (lf 50031738740763)) (node (lf 1564833) (lf 1157560353694859278) (lf 1564833) (lf 1564833)) (node (lf 2105561) (lf 891789697536802828) (lf 2105561) (lf 2105561)) (node (lf 3457321) (lf 108857154650138) (lf 3457321) (lf 3457321))) (node (node (lf 10920940896786848227364) (lf 8855392014166615818286) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 13826097355) (lf 1071946882073083940) (lf 13826097355) (lf 13826097355)) (node (lf 62129856700463) (lf 7231889366900686536718) (lf 62129856700463) (lf 62129856700463)) (node (lf 3440993) (lf 891802891676336164) (lf 3440993) (lf 3440993))) (node (node (lf 3288670225) (lf 9371846811632964010042) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 909834887673495620) (lf 16174948553) (lf 16174948553)) (node (lf 136905775308983) (lf 137447140966420) (lf 136905775308983) (lf 136905775308983)) (node (lf 9372080975723843518480) (lf 1044926379995054118) (lf 9372080975723843518480) (lf 9372080975723843518480)))) (node (node (node (lf 95668115996815) (lf 6862945487022662680606) (lf 135247849734194) (lf 95668115996815)) (node (lf 4094124085) (lf 9372063014101892137072) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 891789696731136012) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 882795691481792538) (lf 2105593) (lf 2105593))) (node (node (lf 990895282853224588) (lf 9371927866530652176424) (lf 9224471026222716846154) (lf 990895282853224588)) (node (lf 178125984563269) (lf 17247649812) (lf 178125984563269) (lf 178125984563269)) (node (lf 15369543845) (lf 765690004797292558) (lf 15369543845) (lf 15369543845)) (node (lf 3391797) (lf 137447141425178) (lf 3391797) (lf 3391797))) (node (node (lf 3959791659) (lf 7822239241346715402292) (lf 3959791659) (lf 3959791659)) (node (lf 13758980237) (lf 1157533967026012198) (lf 13758980237) (lf 13758980237)) (node (lf 111225898279995991730552880) (lf 1107963581577969678) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3277173) (lf 8781695104366632828964) (lf 3277173) (lf 3277173))) (node (node (lf 1482805) (lf 9298140900131284402234) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 141300532396102) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955257345633878072) (lf 909818389160312852) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 6198817663272125448220) (lf 93463991697450) (lf 6198817663272125448220) (lf 6198817663272125448220)))) (node (node (node (lf 7674638256168252850316) (lf 7822257243650597011486) (lf 909834882371895364) (lf 7674638256168252850316)) (node (lf 16980091061) (lf 882794047046451212) (lf 16980091061) (lf 16980091061)) (node (lf 6376087583) (lf 7231871351402665394188) (lf 6376087583) (lf 6376087583)) (node (lf 3408145) (lf 1071947978161569818) (lf 3408145) (lf 3408145))) (node (node (lf 270353) (lf 8855364991469339918380) (lf 270353) (lf 270353)) (node (lf 13826064583) (lf 141298653020186) (lf 13826064583) (lf 13826064583)) (node (lf 1117024664621449384) (lf 891790796242763790) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3195205) (lf 8560036937906308562980) (lf 3195205) (lf 3195205))) (node (node (lf 11611234469) (lf 9371900851529957670964) (lf 11611234469) (lf 11611234469)) (node (lf 61029271330831) (lf 891806195512819754) (lf 61029271330831) (lf 61029271330831)) (node (lf 1675407239156768820) (lf 9224263827654508593166) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3416479) (lf 9076563787469136674854) (lf 3416479) (lf 3416479))) (node (node (lf 1098981675520925860) (lf 8855401035659521736776) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16577667287) (lf 1157559258209747018) (lf 16577667287) (lf 16577667287)) (node (lf 69827243499579) (lf 1125993373518610452) (lf 69827243499579) (lf 69827243499579)) (node (lf 6862945485923151052828) (lf 8560181056392919564330) (lf 6862945485923151052828) (lf 6862945485923151052828))))) (node (node (node (node (lf 13423149200) (lf 9150404801462079504412) (lf 9003083058147849257002) (lf 13423149200)) (node (lf 8120639529) (lf 9298140911126400680014) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 1157560360137310318) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658288700) (lf 1044943972181000212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 117659959279768) (lf 7379481348182792060968) (lf 8781560015069509140550) (lf 117659959279768)) (node (lf 516157) (lf 882794047180668942) (lf 516157) (lf 516157)) (node (lf 1056857) (lf 1044912086343630860) (lf 1056857) (lf 1056857)) (node (lf 3359007) (lf 134148203626522) (lf 3359007) (lf 3359007))) (node (node (lf 1324087980348211239) (lf 8855274920576303972398) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027399365) (lf 1157518573728776228) (lf 14027399365) (lf 14027399365)) (node (lf 16980222125) (lf 6272640660667535507470) (lf 16980222125) (lf 16980222125)) (node (lf 3195219) (lf 1071946878650040356) (lf 3195219) (lf 3195219))) (node (node (lf 131403384971407) (lf 9371909859828724056118) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448841) (lf 141300800766002) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 90162369609748) (lf 69827109511223) (lf 69827109511223)) (node (lf 8043537100045640073232) (lf 891803991187963942) (lf 8043537100045640073232) (lf 8043537100045640073232)))) (node (node (node (lf 112160656195725) (lf 7896161312436369653788) (lf 1098987168514752562) (lf 112160656195725)) (node (lf 32439015923739) (lf 9298140915524447191126) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967399051466) (lf 8559928838321111941132) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140204578889967) (lf 1071984262045827092) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1286173) (lf 8855337967672552390696) (lf 1044946171204354122) (lf 1286173)) (node (lf 1548449) (lf 141298250317844) (lf 1548449) (lf 1548449)) (node (lf 9445732885817342951584) (lf 9224263826554996965388) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309867) (lf 1107994367903711258) (lf 3309867) (lf 3309867))) (node (node (lf 11879653543) (lf 8855401021365870575662) (lf 11879653543) (lf 11879653543)) (node (lf 51132458688581) (lf 1107975679092113444) (lf 51132458688581) (lf 51132458688581)) (node (lf 140203907735759) (lf 8560054940210190172174) (lf 140203907735759) (lf 140203907735759)) (node (lf 3539297) (lf 9076689887159191650340) (lf 3539297) (lf 3539297))) (node (node (lf 11879702697) (lf 9298086856935755857978) (lf 11879702697) (lf 11879702697)) (node (lf 185823237144659) (lf 1044942876494856260) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144050661371822262) (lf 882795691481792532) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 8043483061248158040088) (lf 1125991174495682598) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 113261375897743) (lf 8043555122140730982430) (lf 1099009158747635762) (lf 113261375897743)) (node (lf 4094074925) (lf 10805583898) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 6272631652368769122316) (lf 14832853205) (lf 14832853205)) (node (lf 3285391) (lf 1044925280483049498) (lf 3285391) (lf 3285391))) (node (node (lf 52228882915343) (lf 9372062974519473537064) (lf 1099009158747635794) (lf 52228882915343)) (node (lf 125907840344261) (lf 141303216979988) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129453998121) (lf 909805195020632078) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359035) (lf 1126027458379579418) (lf 3359035) (lf 3359035))) (node (node (lf 11678351531) (lf 7822320306140008218676) (lf 11678351531) (lf 11678351531)) (node (lf 13758931085) (lf 141298384912422) (lf 13758931085) (lf 13758931085)) (node (lf 16175145137) (lf 882783597793673230) (lf 16175145137) (lf 16175145137)) (node (lf 3252619) (lf 9224443983734231646244) (lf 3252619) (lf 3252619))) (node (node (lf 64324987412517) (lf 9372026955618059157562) (lf 64324987412517) (lf 64324987412517)) (node (lf 120960776315076) (lf 1098987171535028294) (lf 120960776315076) (lf 120960776315076)) (node (lf 9445854497302812229816) (lf 1098969576328445972) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 6715326497336932417564) (lf 1107978974740758570) (lf 6715326497336932417564) (lf 6715326497336932417564)))) (node (node (node (lf 46732801187861) (lf 9150422816960100646942) (lf 9076707919149887209540) (lf 46732801187861)) (node (lf 4228341815) (lf 141296640081932) (lf 4228341815) (lf 4228341815)) (node (lf 8523603999) (lf 8560036924712169029644) (lf 8523603999) (lf 8523603999)) (node (lf 3522833) (lf 93461844148250) (lf 3522833) (lf 3522833))) (node (node (lf 1319057) (lf 6862999539014284247086) (lf 1319057) (lf 1319057)) (node (lf 44535120453701) (lf 108862456250394) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007727) (lf 1071934784021938190) (lf 1007727) (lf 1007727)) (node (lf 3342661) (lf 9224119724561060380708) (lf 3342661) (lf 3342661))) (node (node (lf 11611185293) (lf 9372062981116543303732) (lf 11611185293) (lf 11611185293)) (node (lf 114912858300559) (lf 141298653347882) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641320629) (lf 9002920913168100835342) (lf 136905641320629) (lf 136905641320629)) (node (lf 3539325) (lf 909818389160411174) (lf 3539325) (lf 3539325))) (node (node (lf 65425170161715) (lf 9371927884122838220872) (lf 65425170161715) (lf 65425170161715)) (node (lf 1108007568621101254) (lf 1157562556744679498) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139105067229371) (lf 5503336468) (lf 139105067229371) (lf 139105067229371)) (node (lf 6862963500321660567580) (lf 9224263843047671382058) (lf 6862963500321660567580) (lf 6862963500321660567580))))) (node (node (node (node (lf 24740957921293) (lf 7527109337371195686940) (lf 891820483057057842) (lf 24740957921293)) (node (lf 12416639129) (lf 9372081009808703979598) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278171) (lf 1126034058066739316) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599005) (lf 1126008766681628692) (lf 16980599005) (lf 16980599005))) (node (node (lf 1261056277933719577) (lf 7822230227550390878248) (lf 1044943972181098566) (lf 1261056277933719577)) (node (lf 499761) (lf 1157536164438687758) (lf 499761) (lf 499761)) (node (lf 1827033) (lf 1125976880844259340) (lf 1827033) (lf 1827033)) (node (lf 3195173) (lf 909834881834975258) (lf 3195173) (lf 3195173))) (node (node (lf 12215189671) (lf 7600959373956556062766) (lf 12215189671) (lf 12215189671)) (node (lf 8560262142083443769540) (lf 1157532867380150308) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 138554572898476) (lf 7453232281387094294542) (lf 138554572898476) (lf 138554572898476)) (node (lf 3342675) (lf 7305793448880598712356) (lf 3342675) (lf 3342675))) (node (node (lf 8781505959783715651750) (lf 9298239977124063477814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436416017) (lf 130852689133618) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923153974) (lf 107756703137812) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 8043600150440423374864) (lf 9076689888258703278118) (lf 8043600150440423374864) (lf 8043600150440423374864)))) (node (node (node (lf 1171471) (lf 9371900838335818137628) (lf 1044946171204288562) (lf 1171471)) (node (lf 94905178124558541550600218) (lf 9372062999808240975958) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 137453719216330) (lf 738667307118788620) (lf 137453719216330) (lf 137453719216330)) (node (lf 9445881518900173848766) (lf 1099009158747635732) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 33537051025421) (lf 8855364989270316662824) (lf 1126010965704982602) (lf 33537051025421)) (node (lf 2105529) (lf 10804936724) (lf 2105529) (lf 2105529)) (node (lf 16443580645) (lf 9224281840953506480140) (lf 16443580645) (lf 16443580645)) (node (lf 3506477) (lf 1071967769371164698) (lf 3506477) (lf 3506477))) (node (node (lf 15637749927) (lf 8855419035764380090414) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082885) (lf 765703198936973345) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654084813006) (lf 9224137726864941989902) (lf 139654084813006) (lf 139654084813006)) (node (lf 3285391) (lf 8781559996377811468324) (lf 3285391) (lf 3285391))) (node (node (lf 11879686289) (lf 9150539925943575281722) (lf 11879686289) (lf 11879686289)) (node (lf 64327403610195) (lf 1157559257807093828) (lf 64327403610195) (lf 64327403610195)) (node (lf 2039929) (lf 1071946878649925652) (lf 2039929) (lf 2039929)) (node (lf 6641602569237720039448) (lf 9003083055948826001446) (lf 6641602569237720039448) (lf 6641602569237720039448)))) (node (node (node (lf 44533509398543) (lf 6862999530218191224862) (lf 1126034055449444402) (lf 44533509398543)) (node (lf 8389107757) (lf 137449759055994) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 7453223273088327909388) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 1125990074983677978) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798350) (lf 9371729710346070769708) (lf 9003083092232709718120) (lf 86441664369572614550798350)) (node (lf 125358554284229) (lf 141303753916436) (lf 125358554284229) (lf 125358554284229)) (node (lf 1621357445551554600) (lf 1098956382188765198) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3375425) (lf 1108019656671526938) (lf 3375425) (lf 3375425))) (node (node (lf 33538124898341) (lf 8855364995867386429492) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523139655) (lf 1157555957258895398) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846348531) (lf 9076680867865308987406) (lf 16846348531) (lf 16846348531)) (node (lf 3449251) (lf 765703199473877030) (lf 3449251) (lf 3449251))) (node (node (lf 93091568025198314593337364) (lf 7896134315027861192776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269854716100) (lf 1157562556476244038) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 8523849851) (lf 882798990016725012) (lf 8523849851) (lf 8523849851)) (node (lf 7600770212876601507868) (lf 882798990956462122) (lf 7600770212876601507868) (lf 7600770212876601507868)))) (node (node (node (lf 1243039680132513813) (lf 7822338308443889827870) (lf 1098986069003223108) (lf 1243039680132513813)) (node (lf 4228309023) (lf 1157559254048997388) (lf 4228309023) (lf 4228309023)) (node (lf 14967070879) (lf 765688905822715916) (lf 14967070879) (lf 14967070879)) (node (lf 3326229) (lf 93463991631898) (lf 3326229) (lf 3326229))) (node (node (lf 160531650773029) (lf 6863008546213539004462) (lf 160531650773029) (lf 160531650773029)) (node (lf 57730333745221) (lf 17247649818) (lf 57730333745221) (lf 57730333745221)) (node (lf 1007659) (lf 6125057700878335901710) (lf 1007659) (lf 1007659)) (node (lf 3424585) (lf 7453250307880231714852) (lf 3424585) (lf 3424585))) (node (node (lf 25841409253391) (lf 9371846809433940754486) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 1157555957527330858) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028053) (lf 1071934784022396942) (lf 139104933028053) (lf 139104933028053)) (node (lf 3473791) (lf 1098969576328544294) (lf 3473791) (lf 3473791))) (node (node (lf 135802102669479) (lf 9372062992111659581512) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 141303216980050) (lf 8120901717) (lf 8120901717)) (node (lf 140204578660539) (lf 135247849472020) (lf 140204578660539) (lf 140204578660539)) (node (lf 7822203199355556839452) (lf 9002920928561263624234) (lf 7822203199355556839452) (lf 7822203199355556839452)))))) (node (node (node (node (node (lf 581671) (lf 7822230220953321111580) (lf 1098971775352061994) (lf 581671)) (node (lf 1107989974287311014) (lf 9372026965513663807564) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384981) (lf 137449758998610) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663316666) (lf 1044942872669356052) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12282224793) (lf 8043744273325080887326) (lf 9003083072441500418116) (lf 12282224793)) (node (lf 12819325111) (lf 141296773840910) (lf 12819325111) (lf 12819325111)) (node (lf 17114587295) (lf 8781415867995595816972) (lf 17114587295) (lf 17114587295)) (node (lf 3490073) (lf 1125993373518610458) (lf 3490073) (lf 3490073))) (node (node (lf 125906229502117) (lf 8855256906177794457646) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 141303619682330) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175112365) (lf 7453223274187839537166) (lf 16175112365) (lf 16175112365)) (node (lf 3293515) (lf 9076563786369625047076) (lf 3293515) (lf 3293515))) (node (node (lf 97318524510375) (lf 9150512902146787754038) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532684431) (lf 1125993373989027882) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298276040563618513108) (lf 9003056021156922195982) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 6715317483540607893520) (lf 882796791933206566) (lf 6715317483540607893520) (lf 6715317483540607893520)))) (node (node (node (lf 1207006484530069517) (lf 9150422815860589019164) (lf 1098986069003108402) (lf 1207006484530069517)) (node (lf 16711622809) (lf 9150566961834990714964) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 6124958620587021942796) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 1107996566926999572) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 32437673631771) (lf 8855274917277769089064) (lf 8781695123058330501190) (lf 32437673631771)) (node (lf 1564861) (lf 1157555955648282638) (lf 1564861) (lf 1564861)) (node (lf 2105565) (lf 9002893890470824935436) (lf 2105565) (lf 2105565)) (node (lf 3211559) (lf 1107993268392067098) (lf 3211559) (lf 3211559))) (node (node (lf 57728185999397) (lf 7896134300734210031662) (lf 57728185999397) (lf 57728185999397)) (node (lf 1486237360290627659) (lf 90170758676516) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7584210991) (lf 9076545759876487626766) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 9002893903664964468772) (lf 3318163) (lf 3318163))) (node (node (lf 3288719377) (lf 8043681238323460374586) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 137449758998578) (lf 14027448465) (lf 14027448465)) (node (lf 136905775538359) (lf 130849265893396) (lf 136905775538359) (lf 136905775538359)) (node (lf 7822338300747308433424) (lf 9002920926362240368678) (lf 7822338300747308433424) (lf 7822338300747308433424)))) (node (node (node (lf 113810124972175) (lf 9371927859933582409756) (lf 127550328815666) (lf 113810124972175)) (node (lf 137451705696443) (lf 9372063002007264231514) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369947) (lf 1044912086343385100) (lf 8389369947) (lf 8389369947)) (node (lf 1056881) (lf 747687700647411738) (lf 1056881) (lf 1056881))) (node (node (lf 103364831715468) (lf 9150548923247225389096) (lf 9076870052035007725642) (lf 103364831715468)) (node (lf 1613893) (lf 141300532297748) (lf 1613893) (lf 1613893)) (node (lf 1876133) (lf 78067070566414) (lf 1876133) (lf 1876133)) (node (lf 3277107) (lf 130849266352154) (lf 3277107) (lf 3277107))) (node (node (lf 8560118009301034123428) (lf 9298276001523035996206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 112713566560397) (lf 141298384650278) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1044913185855258638) (lf 1974385) (lf 1974385)) (node (lf 3506545) (lf 1071946878650302500) (lf 3506545) (lf 3506545))) (node (node (lf 168228903354419) (lf 9371909862027747311674) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327672045637) (lf 909835985037639750) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950943288) (lf 91262820859924) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 7822338305145354944536) (lf 882798990016790570) (lf 7822338305145354944536) (lf 7822338305145354944536)))) (node (node (node (lf 11879456911) (lf 7379535385880762466334) (lf 9002902928456405270596) (lf 11879456911)) (node (lf 16980091067) (lf 765700456734605324) (lf 16980091067) (lf 16980091067)) (node (lf 6376087639) (lf 9076536751577721241612) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 909818389160312858) (lf 3244301) (lf 3244301))) (node (node (lf 270367) (lf 8043618180232095678508) (lf 270367) (lf 270367)) (node (lf 1468220762757857351) (lf 91268122460186) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 132506789159081) (lf 765690004797341710) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522881) (lf 7305658340891777351716) (lf 3522881) (lf 3522881))) (node (node (lf 97318390292621) (lf 8855392017465150701620) (lf 97318390292621) (lf 97318390292621)) (node (lf 61028197556239) (lf 93469293297706) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528305913909) (lf 8781541969884674048014) (lf 66528305913909) (lf 66528305913909)) (node (lf 3219847) (lf 8560054953404329705510) (lf 3219847) (lf 3219847))) (node (node (lf 134153036562613) (lf 8855392028460266979400) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426781003847) (lf 1071967772794011722) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727731871803) (lf 1071950177184858132) (lf 68727731871803) (lf 68727731871803)) (node (lf 9150296715071022415900) (lf 9224254835848416624682) (lf 9150296715071022415900) (lf 9150296715071022415900))))) (node (node (node (node (lf 13490266265) (lf 7527091322972686172188) (lf 9003056036550084984874) (lf 13490266265)) (node (lf 3825639449) (lf 8855401038958056620110) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 1157560359734657128) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084829) (lf 1126007667169984532) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1761439) (lf 9371927861033094037534) (lf 9224480030123436720196) (lf 1761439)) (node (lf 12819226783) (lf 1157518572252381198) (lf 12819226783) (lf 12819226783)) (node (lf 761945) (lf 882782497342373900) (lf 761945) (lf 761945)) (node (lf 3391773) (lf 5503336474) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 7600896323561772761134) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 141304022384666) (lf 14564270279) (lf 14564270279)) (node (lf 16980418765) (lf 9002749776382260445198) (lf 16980418765) (lf 16980418765)) (node (lf 3539277) (lf 909817289648783396) (lf 3539277) (lf 3539277))) (node (node (lf 96218744414351) (lf 9371900852629469298742) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 108862456250418) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298276040562678857908) (lf 9224443971639603740686) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 6715326490739862650896) (lf 9076680881059448520742) (lf 6715326490739862650896) (lf 6715326490739862650896)))) (node (node (node (lf 112711552868493) (lf 8043699236229295472668) (lf 108857154650162) (lf 112711552868493)) (node (lf 34638576115739) (lf 9298276022413756923988) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357895706) (lf 7305550241306580729868) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711704186634747998) (lf 134148203888660) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1270046982769180699) (lf 7600959370658021179432) (lf 9076870049835984470086) (lf 1270046982769180699)) (node (lf 2105535) (lf 1157562552718147598) (lf 2105535) (lf 2105535)) (node (lf 1777825) (lf 8560181039900245147660) (lf 1777825) (lf 1777825)) (node (lf 3522857) (lf 1044943972181000218) (lf 3522857) (lf 3522857))) (node (node (lf 97318121824421) (lf 9150539919346505515054) (lf 97318121824421) (lf 97318121824421)) (node (lf 14631403723) (lf 1157555957124677668) (lf 14631403723) (lf 14631403723)) (node (lf 8523735119) (lf 7305676343195658960910) (lf 8523735119) (lf 8523735119)) (node (lf 3473761) (lf 8560181053094384680996) (lf 3473761) (lf 3473761))) (node (node (lf 7583703081) (lf 7822338323837052616762) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 1157536168062566468) (lf 14027399313) (lf 14027399313)) (node (lf 140204310421719) (lf 747687700647411732) (lf 140204310421719) (lf 140204310421719)) (node (lf 5829873772398985314328) (lf 1071947978161930278) (lf 5829873772398985314328) (lf 5829873772398985314328)))) (node (node (node (lf 113260302041231) (lf 8043537107742221467678) (lf 137447141425202) (lf 113260302041231)) (node (lf 4094124077) (lf 9372081028500401651824) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 76971317084172) (lf 8389369933) (lf 8389369933)) (node (lf 2105585) (lf 891802890870751258) (lf 2105585) (lf 2105585))) (node (node (lf 990895282853224588) (lf 9298239969427482083368) (lf 1071984262045827154) (lf 990895282853224588)) (node (lf 178126521434181) (lf 127554154201108) (lf 178126521434181) (lf 178126521434181)) (node (lf 1908841) (lf 78068681179150) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 1071984262045827098) (lf 3359031) (lf 3359031))) (node (node (lf 1342104577880981547) (lf 9371765743541136310324) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027432133) (lf 909818394999078950) (lf 14027432133) (lf 14027432133)) (node (lf 13577380161131920359472) (lf 1125977980355887118) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3309941) (lf 9003056033251550101540) (lf 3309941) (lf 3309941))) (node (node (lf 31339638579221) (lf 9371927876426256826426) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771141) (lf 1157552660871446598) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641238745) (lf 91264968343572) (lf 136905641238745) (lf 136905641238745)) (node (lf 6346391615862070296604) (lf 1044928579018047530) (lf 6346391615862070296604) (lf 6346391615862070296604)))) (node (node (node (lf 29139004497941) (lf 7896044219945569435678) (lf 8560199085085080240196) (lf 29139004497941)) (node (lf 12684992669) (lf 1157532865769537548) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 7305658327697637818380) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 1098969576328445978) (lf 3440913) (lf 3440913))) (node (node (lf 1319071) (lf 9371873825534146887724) (lf 1319071) (lf 1319071)) (node (lf 14362935495) (lf 10804936730) (lf 14362935495) (lf 14362935495)) (node (lf 1080992018976014504) (lf 909805195020681230) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3227973) (lf 8781397866791225835556) (lf 3227973) (lf 3227973))) (node (node (lf 103915460059277) (lf 9298122882434240004148) (lf 103915460059277) (lf 103915460059277)) (node (lf 100948774286038799349235726) (lf 1157533967294447658) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1675405039931916340) (lf 909805195557945358) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3441021) (lf 9224137740059081523238) (lf 3441021) (lf 3441021))) (node (node (lf 1499191) (lf 9150548940839411433544) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 1107996569813041226) (lf 135804653068487) (lf 135804653068487)) (node (lf 8255135803) (lf 107756703334420) (lf 8255135803) (lf 8255135803)) (node (lf 8043537106642709839900) (lf 8781541985277836836906) (lf 8043537106642709839900) (lf 8043537106642709839900))))) (node (node (node (node (lf 13423149208) (lf 9297978754052024352796) (lf 9224443987032766529578) (lf 13423149208)) (node (lf 8120639513) (lf 9371927887421373104206) (lf 8120639513) (lf 8120639513)) (node (lf 16711884953) (lf 1157562559160598638) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227422780) (lf 1071965570347876372) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1253401) (lf 8855220874082240544808) (lf 9002920943954426413126) (lf 1253401)) (node (lf 516153) (lf 1157532865903755278) (lf 516153) (lf 516153)) (node (lf 1056849) (lf 1071933684510507020) (lf 1056849) (lf 1056849)) (node (lf 3408159) (lf 135247849472026) (lf 3408159) (lf 3408159))) (node (node (lf 100617059377319) (lf 9150422825756193669166) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270277) (lf 90170758414372) (lf 14564270277) (lf 14564270277)) (node (lf 138554573095116) (lf 747675606824828942) (lf 138554573095116) (lf 138554573095116)) (node (lf 3227987) (lf 1098968476816916516) (lf 3227987) (lf 3227987))) (node (node (lf 131404458746023) (lf 9150566945342316298294) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965261) (lf 10805198898) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 91262015455252) (lf 66528440148023) (lf 66528440148023)) (node (lf 7822230214356251344912) (lf 8560181054193896308774) (lf 7822230214356251344912) (lf 7822230214356251344912)))) (node (node (node (lf 112161729937549) (lf 8043735265026314502172) (lf 1107994367903711282) (lf 112161729937549)) (node (lf 67623924949035) (lf 9371927891819419615318) (lf 67623924949035) (lf 67623924949035)) (node (lf 122060556427466) (lf 8781289767206029213708) (lf 122060556427466) (lf 122060556427466)) (node (lf 9445881521099734106334) (lf 1099005860212703252) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15944730714125) (lf 9371846801737359360040) (lf 1071967769371230282) (lf 15944730714125)) (node (lf 2105533) (lf 91270269943828) (lf 2105533) (lf 2105533)) (node (lf 1990885) (lf 8560199054298754662412) (lf 1990885) (lf 1990885)) (node (lf 3326251) (lf 1126008766681628698) (lf 3326251) (lf 3326251))) (node (node (lf 128104984289447) (lf 9150548926545760272430) (lf 128104984289447) (lf 128104984289447)) (node (lf 42336231399437) (lf 1157560355171254308) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735727) (lf 8781415869095107444750) (lf 140203907735727) (lf 140203907735727)) (node (lf 3211625) (lf 9224263839749136498724) (lf 3211625) (lf 3211625))) (node (node (lf 11879702673) (lf 9371873833230728282170) (lf 11879702673) (lf 11879702673)) (node (lf 185823505580115) (lf 1157552660737228868) (lf 185823505580115) (lf 185823505580115)) (node (lf 1117028513516011702) (lf 891802890870751252) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 6862900447727854010392) (lf 9003056034351061729318) (lf 6862900447727854010392) (lf 6862900447727854010392)))) (node (node (node (lf 1187857) (lf 9371720695450234617886) (lf 1108016358136594482) (lf 1187857)) (node (lf 4094074909) (lf 141302814277665) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 738667308058443788) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 1071946878649925658) (lf 3318163) (lf 3318163))) (node (node (lf 52231030431771) (lf 9372080988917983051816) (lf 1108016358136594514) (lf 52231030431771)) (node (lf 125908377247941) (lf 134151224066068) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500509225) (lf 78070828662798) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506491) (lf 1099009158747635738) (lf 3506491) (lf 3506491))) (node (node (lf 12483657899) (lf 7822338320538517733428) (lf 12483657899) (lf 12483657899)) (node (lf 14832738445) (lf 1044926383820439590) (lf 14832738445) (lf 14832738445)) (node (lf 9445818464106941382832) (lf 8560172033800502018062) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3342711) (lf 9076897052742051069988) (lf 3342711) (lf 3342711))) (node (node (lf 64324987412501) (lf 9298276008120105762874) (lf 64324987412501) (lf 64324987412501)) (node (lf 134155184308437) (lf 1157559257941311558) (lf 134155184308437) (lf 134155184308437)) (node (lf 9445854497302006923448) (lf 1107976775717404692) (lf 9445854497302006923448) (lf 9445854497302006923448)) (node (lf 6862900449926877265948) (lf 1125993373518676010) (lf 6862900449926877265948) (lf 6862900449926877265948)))) (node (node (node (lf 1243022086335823893) (lf 9297996769550045495326) (lf 9224281871739832057924) (lf 1243022086335823893)) (node (lf 4228341807) (lf 1157552656979132428) (lf 4228341807) (lf 4228341807)) (node (lf 14967070935) (lf 9002758782482003574796) (lf 14967070935) (lf 14967070935)) (node (lf 3178773) (lf 882798990016725018) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 7822230230848925761582) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 111061479538714) (lf 48933166964805) (lf 48933166964805)) (node (lf 909387) (lf 1098956382188814350) (lf 909387) (lf 909387)) (node (lf 3211591) (lf 765702099962249252) (lf 3211591) (lf 3211591))) (node (node (lf 12684992653) (lf 9372080995515052818484) (lf 12684992653) (lf 12684992653)) (node (lf 114912858267791) (lf 1044928582843695146) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664576213) (lf 9076707889463073259534) (lf 139104664576213) (lf 139104664576213)) (node (lf 3359103) (lf 91264968441894) (lf 3359103) (lf 3359103))) (node (node (lf 65424633258023) (lf 9298239987019668127816) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401673) (lf 127554154201170) (lf 5973401673) (lf 5973401673)) (node (lf 139105067032763) (lf 127550328553492) (lf 139105067032763) (lf 139105067032763)) (node (lf 8043555121041219354652) (lf 909820588720734250) (lf 8043555121041219354652) (lf 8043555121041219354652))))) (node (node (node (node (lf 42333143965709) (lf 7600896313666168111132) (lf 909834881834975282) (lf 42333143965709)) (node (lf 16711622839) (lf 9150548947436481200212) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905995) (lf 1157562559563251828) (lf 52232909905995) (lf 52232909905995)) (node (lf 16980598973) (lf 111056177938452) (lf 16980598973) (lf 16980598973))) (node (node (lf 10330573028833030774804) (lf 9150404808059149271080) (lf 1071965570347974726) (lf 10330573028833030774804)) (node (lf 466993) (lf 88520216166414) (lf 466993) (lf 466993)) (node (lf 2105567) (lf 7305793435686459179020) (lf 2105567) (lf 2105567)) (node (lf 3260709) (lf 107757643005978) (lf 3260709) (lf 3260709))) (node (node (lf 12215238823) (lf 8855337970971087274030) (lf 12215238823) (lf 12215238823)) (node (lf 1663051) (lf 891802896977936420) (lf 1663051) (lf 1663051)) (node (lf 138553767592108) (lf 747675608972312590) (lf 138553767592108) (lf 138553767592108)) (node (lf 3424597) (lf 7453367401470543560740) (lf 3424597) (lf 3424597))) (node (node (lf 8781442908838841073806) (lf 9372026953419035902006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965201) (lf 141303216980018) (lf 7583965201) (lf 7583965201)) (node (lf 1684412239320891446) (lf 108856348983316) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 9150404794865009737744) (lf 9224263840848648126502) (lf 9150404794865009737744) (lf 9150404794865009737744)))) (node (node (node (lf 2080514063) (lf 9150548916650155622428) (lf 1071967769371164722) (lf 2080514063)) (node (lf 138001394393259) (lf 9372081014206750490710) (lf 138001394393259) (lf 138001394393259)) (node (lf 137453853434058) (lf 747674506507747340) (lf 137453853434058) (lf 137453853434058)) (node (lf 2105473) (lf 1108016358136594452) (lf 2105473) (lf 2105473))) (node (node (lf 51129237069837) (lf 9150512894450206359592) (lf 8781695125257353756746) (lf 51129237069837)) (node (lf 1450145) (lf 17247387668) (lf 1450145) (lf 1450145)) (node (lf 15638241477) (lf 1044912086343893004) (lf 15638241477) (lf 15638241477)) (node (lf 3522861) (lf 1098989367538040858) (lf 3522861) (lf 3522861))) (node (node (lf 11879653541) (lf 9150566940944269787182) (lf 11879653541) (lf 11879653541)) (node (lf 14027432139) (lf 765703206922960934) (lf 14027432139) (lf 14027432139)) (node (lf 139654084812974) (lf 882783596854001678) (lf 139654084812974) (lf 139654084812974)) (node (lf 3408241) (lf 9002920925262728740900) (lf 3408241) (lf 3408241))) (node (node (lf 16174686381) (lf 9298113878533520130106) (lf 16174686381) (lf 16174686381)) (node (lf 64327672045651) (lf 1157560357318737988) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440393833) (lf 1098968476816801812) (lf 66528440393833) (lf 66528440393833)) (node (lf 6862999526919656341528) (lf 9076870032243798425638) (lf 6862999526919656341528) (lf 6862999526919656341528)))) (node (node (node (lf 82209907429036952849072140) (lf 7822230222052832739358) (lf 7453376426261984362564) (lf 82209907429036952849072140)) (node (lf 8389107741) (lf 88520081489932) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 738667310205927436) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 765703198936973338) (lf 3482023) (lf 3482023))) (node (node (lf 10551960982613844549646) (lf 7822230229749414133804) (lf 9076870068527682142312) (lf 10551960982613844549646)) (node (lf 125358554316997) (lf 137449758998548) (lf 125358554316997) (lf 125358554316997)) (node (lf 1621361843598065704) (lf 1107963581577723918) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3408193) (lf 1126034055449444378) (lf 3408193) (lf 3408193))) (node (node (lf 24741897609229) (lf 9150512901047276126260) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232104534087) (lf 1157559255793827878) (lf 52232104534087) (lf 52232104534087)) (node (lf 137455464251635) (lf 9224254820455253835790) (lf 137455464251635) (lf 137455464251635)) (node (lf 3473785) (lf 7231889380094826070054) (lf 3473785) (lf 3473785))) (node (node (lf 134702591025317) (lf 8855365006862502707272) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 111061479604298) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 891806189405683732) (lf 69827377979483) (lf 69827377979483)) (node (lf 7822131141761518780444) (lf 8560172049193664806954) (lf 7822131141761518780444) (lf 7822131141761518780444)))) (node (node (node (lf 10182981059645553180693) (lf 8043699237328807100446) (lf 1126007667170099268) (lf 10182981059645553180693)) (node (lf 8523341879) (lf 1125988426924900364) (lf 8523341879) (lf 8523341879)) (node (lf 14967038159) (lf 7231889365801174908940) (lf 14967038159) (lf 14967038159)) (node (lf 3375385) (lf 1044928579017981978) (lf 3375385) (lf 3375385))) (node (node (lf 160532187643941) (lf 7379517380278345973806) (lf 160532187643941) (lf 160532187643941)) (node (lf 12101532535098593321030) (lf 127554154201114) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 614443) (lf 6272631653468280750094) (lf 614443) (lf 614443)) (node (lf 3457353) (lf 765702102109732900) (lf 3457353) (lf 3457353))) (node (node (lf 61026049810471) (lf 8043699250522946633782) (lf 61026049810471) (lf 61026049810471)) (node (lf 131406606491851) (lf 1098971778372239402) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104933028021) (lf 1098956382189273102) (lf 139104933028021) (lf 139104933028021)) (node (lf 3506559) (lf 1107976775717503014) (lf 3506559) (lf 3506559))) (node (node (lf 16577405111) (lf 9372081006510169096264) (lf 16577405111) (lf 16577405111)) (node (lf 5973385241) (lf 134151224066130) (lf 5973385241) (lf 5973385241)) (node (lf 138005018534075) (lf 137447141163028) (lf 138005018534075) (lf 138005018534075)) (node (lf 8043564128240474112028) (lf 9076707904856236048426) (lf 8043564128240474112028) (lf 8043564128240474112028)))))) (node (node (node (node (node (lf 11342651537) (lf 8043591149838238384156) (lf 1107978974741020714) (lf 11342651537)) (node (lf 3825655849) (lf 9372062994310682837068) (lf 3825655849) (lf 3825655849)) (node (lf 14564384969) (lf 141304022384722) (lf 14564384969) (lf 14564384969)) (node (lf 1135045111048782010) (lf 1071964470836232212) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 14429708441) (lf 8855419026968287068190) (lf 9076870048736472842308) (lf 14429708441)) (node (lf 12819325103) (lf 738678859104550926) (lf 12819325103) (lf 12819325103)) (node (lf 778333) (lf 9002776796880513089548) (lf 778333) (lf 778333)) (node (lf 3522841) (lf 107756703334426) (lf 3522841) (lf 3522841))) (node (node (lf 125355869667493) (lf 9150404811357684154414) (lf 125355869667493) (lf 125355869667493)) (node (lf 13490512069) (lf 135250735710234) (lf 13490512069) (lf 13490512069)) (node (lf 16980517069) (lf 738668409717555214) (lf 16980517069) (lf 16980517069)) (node (lf 3391821) (lf 9224137738959569895460) (lf 3391821) (lf 3391821))) (node (node (lf 131403519221931) (lf 9371873831031705026614) (lf 131403519221931) (lf 131403519221931)) (node (lf 8781650092566125297862) (lf 1157562554597195818) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298276040563618513076) (lf 9076842997451894620174) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 6862891436130552741904) (lf 8560172046994641551398) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 1207006484530167821) (lf 9297996768450533867548) (lf 1107993268392067122) (lf 1207006484530167821)) (node (lf 1531963) (lf 9150666041026793046100) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 6272532573176966791180) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 1126010965704917012) (lf 2089087) (lf 2089087))) (node (node (lf 50029859676187) (lf 9150422822457658785832) (lf 9003056051943247773766) (lf 50029859676187)) (node (lf 1564857) (lf 1098966829294845966) (lf 1564857) (lf 1564857)) (node (lf 1810593) (lf 9076680866765797359628) (lf 1810593) (lf 1810593)) (node (lf 3260711) (lf 1126007667169984538) (lf 3260711) (lf 3260711))) (node (node (lf 10920724719606218145828) (lf 8855364992568851546158) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 120410416455883) (lf 141298250694692) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574799) (lf 9224119712466432475150) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375457) (lf 9224254832549881741348) (lf 3375457) (lf 3375457))) (node (node (lf 3288703017) (lf 8855337977568157040698) (lf 3288703017) (lf 3288703017)) (node (lf 14027432137) (lf 141304022384690) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672215) (lf 134148203429908) (lf 140204444672215) (lf 140204444672215)) (node (lf 9150503874056812068880) (lf 9076707902657212792870) (lf 9150503874056812068880) (lf 9150503874056812068880)))) (node (node (node (lf 113811198713999) (lf 9372026939125384740892) (lf 130849266352178) (lf 113811198713999)) (node (lf 137451571470506) (lf 9372081016405773746266) (lf 137451571470506) (lf 137451571470506)) (node (lf 6241869853) (lf 1098955282677137420) (lf 6241869853) (lf 6241869853)) (node (lf 2105599) (lf 765702099425329178) (lf 2105599) (lf 2105599))) (node (node (lf 120957017759884) (lf 9371909852132142661672) (lf 9224444004624952574026) (lf 120957017759884)) (node (lf 1459212463857270853) (lf 111061479538708) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16443547845) (lf 738668406630416398) (lf 16443547845) (lf 16443547845)) (node (lf 3309875) (lf 134148203888666) (lf 3309875) (lf 3309875))) (node (node (lf 1400875) (lf 9372062977818008420398) (lf 1400875) (lf 1400875)) (node (lf 14832738507) (lf 1157532867514368038) (lf 14832738507) (lf 14832738507)) (node (lf 13577380161132323209296) (lf 1071934784022134798) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3539313) (lf 1098968476817178660) (lf 3539313) (lf 3539313))) (node (node (lf 168229171789875) (lf 8855419042361449857082) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135043605) (lf 1157536168196784198) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950812216) (lf 882796790993436692) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 9372026936926361485336) (lf 891806189405749290) (lf 9372026936926361485336) (lf 9372026936926361485336)))) (node (node (node (lf 14026940559) (lf 7527109338470707314718) (lf 9076689904751377694788) (lf 14026940559)) (node (lf 12685058221) (lf 88520081686540) (lf 12685058221) (lf 12685058221)) (node (lf 6376087631) (lf 6272640659568023879692) (lf 6376087631) (lf 6376087631)) (node (lf 3293453) (lf 91264968343578) (lf 3293453) (lf 3293453))) (node (node (lf 270365) (lf 9371783753541599313964) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 141298384551962) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835670185) (lf 78068681228302) (lf 136904835670185) (lf 136904835670185)) (node (lf 3547567) (lf 7453232293481722200100) (lf 3547567) (lf 3547567))) (node (node (lf 11879686315) (lf 9150539922645040398388) (lf 11879686315) (lf 11879686315)) (node (lf 52232104501263) (lf 141298653085738) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727329169461) (lf 9002902898769591320590) (lf 68727329169461) (lf 68727329169461)) (node (lf 3375485) (lf 8781415882289246978086) (lf 3375485) (lf 3375485))) (node (node (lf 134152768102564) (lf 9150539933640156676168) (lf 134152768102564) (lf 134152768102564)) (node (lf 12618104422856315822150) (lf 1157555959674814538) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 8523833435) (lf 1098971775351734292) (lf 8523833435) (lf 8523833435)) (node (lf 9297870667660967264284) (lf 7453376411968333201450) (lf 9297870667660967264284) (lf 9297870667660967264284))))) (node (node (node (node (lf 11275534480) (lf 8043600157037493141532) (lf 9076843012845057409066) (lf 11275534480)) (node (lf 8120639541) (lf 9150548944137946316878) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 1157562558757945448) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227619420) (lf 909835981346619412) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1761463) (lf 9372026940224896368670) (lf 909835981883523142) (lf 1761463)) (node (lf 17114325167) (lf 88520215904270) (lf 17114325167) (lf 17114325167)) (node (lf 761937) (lf 891789696731332620) (lf 761937) (lf 761937)) (node (lf 3473693) (lf 127550328553498) (lf 3473693) (lf 3473693))) (node (node (lf 3154452519) (lf 7822257252446690033710) (lf 3154452519) (lf 3154452519)) (node (lf 15638012103) (lf 1157516374705487908) (lf 15638012103) (lf 15638012103)) (node (lf 16980418733) (lf 9076536752677232869390) (lf 16980418733) (lf 16980418733)) (node (lf 3359055) (lf 90165456814116) (lf 3359055) (lf 3359055))) (node (node (lf 131403384971431) (lf 8855401025763917086774) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965263) (lf 141300532297778) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 9076897040647423164430) (lf 2023543) (lf 2023543)) (node (lf 6862900443329807499280) (lf 9224254833649393369126) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 112711552966797) (lf 9150503880653881835548) (lf 1044943972181000242) (lf 112711552966797)) (node (lf 34638576050203) (lf 9372062998708729348180) (lf 34638576050203) (lf 34638576050203)) (node (lf 138003542139083) (lf 7453124193896525578252) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634616894) (lf 135247849734164) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1270064576834273307) (lf 7822320299542938452008) (lf 9224444002425929318470) (lf 1270064576834273307)) (node (lf 1548473) (lf 10804740116) (lf 1548473) (lf 1548473)) (node (lf 2105553) (lf 8781541968785162420236) (lf 2105553) (lf 2105553)) (node (lf 3195179) (lf 1071965570347876378) (lf 3195179) (lf 3195179))) (node (node (lf 11342766245) (lf 9298113871936450363438) (lf 11342766245) (lf 11342766245)) (node (lf 14631420107) (lf 1098968479837356068) (lf 14631420107) (lf 14631420107)) (node (lf 8523735087) (lf 7453250295785603809294) (lf 8523735087) (lf 8523735087)) (node (lf 3490145) (lf 8781541981979301953572) (lf 3490145) (lf 3490145))) (node (node (lf 7583703057) (lf 8043699252721969889338) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 107762944720964) (lf 50033618231379) (lf 50033618231379)) (node (lf 135805995245751) (lf 765702099425329172) (lf 135805995245751) (lf 135805995245751)) (node (lf 6715317487938654404632) (lf 1098969576328806438) (lf 6715317487938654404632) (lf 6715317487938654404632)))) (node (node (node (lf 113261375783055) (lf 6715389548831227346974) (lf 1071984262045827122) (lf 113261375783055)) (node (lf 4094124061) (lf 9372081032898448162936) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 1098955282677186572) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 909817289648668698) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 9372026945722454507560) (lf 1099005860212703314) (lf 1302559)) (node (lf 178126521466949) (lf 141302814277652) (lf 178126521466949) (lf 178126521466949)) (node (lf 66528037642313) (lf 882783596853755918) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424567) (lf 1099005860212703258) (lf 3424567) (lf 3424567))) (node (node (lf 102816082665643) (lf 7822257255745224917044) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432077) (lf 1157536166049300518) (lf 14027432077) (lf 14027432077)) (node (lf 16175194345) (lf 7305793436785970806798) (lf 16175194345) (lf 16175194345)) (node (lf 3342709) (lf 9003083054849314373668) (lf 3342709) (lf 3342709))) (node (node (lf 33538661834773) (lf 9150666026733141884986) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206597) (lf 1071965573770756166) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445854497302812360920) (lf 1044926379994693652) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 6420178592157042720796) (lf 1071950177184923690) (lf 6420178592157042720796) (lf 6420178592157042720796)))) (node (node (node (lf 46731190542357) (lf 8043618172535514284062) (lf 8781560013969997512772) (lf 46731190542357)) (node (lf 16980091053) (lf 1157533965281181708) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 7453232280287582666764) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 1107976775717404698) (lf 3457297) (lf 3457297))) (node (node (lf 1319069) (lf 9371927868729675431980) (lf 1319069) (lf 1319069)) (node (lf 14362984647) (lf 17247387674) (lf 14362984647) (lf 14362984647)) (node (lf 1117020815994978472) (lf 78070828711950) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3260741) (lf 9002758795676143108132) (lf 3260741) (lf 3260741))) (node (node (lf 12684992683) (lf 9150666023434607001652) (lf 12684992683) (lf 12684992683)) (node (lf 114912858300615) (lf 1157536166317735978) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675407238955171892) (lf 8560199055398266290190) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3473789) (lf 882796790993535014) (lf 3473789) (lf 3473789))) (node (node (lf 65424767508531) (lf 9371909869724328706120) (lf 65424767508531) (lf 65424767508531)) (node (lf 14967038151) (lf 1157560357721391178) (lf 14967038151) (lf 14967038151)) (node (lf 140204713140467) (lf 108856349179924) (lf 140204713140467) (lf 140204713140467)) (node (lf 6641602571436743295004) (lf 9002902914162754109482) (lf 6641602571436743295004) (lf 6641602571436743295004))))) (node (node (node (node (lf 109962438312080) (lf 9371765730346996776988) (lf 9224471008630530801706) (lf 109962438312080)) (node (lf 12416639157) (lf 9150666037728258162766) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 1108019659557224564) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824769596) (lf 1098987168514752532) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1261038684137005076) (lf 9150368779262130241576) (lf 9076707920249398837318) (lf 1261038684137005076)) (node (lf 516145) (lf 891801246435426318) (lf 516145) (lf 516145)) (node (lf 106390194915959185433296928) (lf 1098955282677383180) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490079) (lf 137447141163034) (lf 3490079) (lf 3490079))) (node (node (lf 100067236446375) (lf 9297996778346138517550) (lf 100067236446375) (lf 100067236446375)) (node (lf 15638012101) (lf 141298250432548) (lf 15638012101) (lf 15638012101)) (node (lf 138554573095084) (lf 7231871352502177021966) (lf 138554573095084) (lf 138554573095084)) (node (lf 3277139) (lf 1107975676205875236) (lf 3277139) (lf 3277139))) (node (node (lf 131403384938639) (lf 9298140897932261146678) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448785) (lf 17247649842) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 93461307146260) (lf 69826975031351) (lf 69826975031351)) (node (lf 6863008529720864587792) (lf 8781541983078813581350) (lf 6863008529720864587792) (lf 6863008529720864587792)))) (node (node (node (lf 112161730035853) (lf 8855392004271011168284) (lf 1126008766681628722) (lf 112161730035853)) (node (lf 67623924949019) (lf 9150666042126304673878) (lf 67623924949019) (lf 67623924949019)) (node (lf 137453853442267) (lf 9002650696090946486284) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445881521099733975230) (lf 1108013059601661972) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 33537051025429) (lf 9371864816135868874792) (lf 1098989367538106442) (lf 33537051025429)) (node (lf 1515697) (lf 141298384551956) (lf 1515697) (lf 1515697)) (node (lf 1982692) (lf 9002920912068589207564) (lf 1982692) (lf 1982692)) (node (lf 3391789) (lf 111056177938458) (lf 3391789) (lf 3391789))) (node (node (lf 12416524455) (lf 9298122879135705120814) (lf 12416524455) (lf 12416524455)) (node (lf 12249052440094493458444) (lf 1125990077601628196) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507191861423) (lf 9002776797980024717326) (lf 132507191861423) (lf 132507191861423)) (node (lf 3342697) (lf 909817290185850916) (lf 3342697) (lf 3342697))) (node (node (lf 16174686383) (lf 7896161328929044070458) (lf 16174686383) (lf 16174686383)) (node (lf 185823505596499) (lf 1157555959272161348) (lf 185823505596499) (lf 185823505596499)) (node (lf 1144050661371592886) (lf 909817289648668692) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 7822131139562495524888) (lf 9076843010646034153510) (lf 7822131139562495524888) (lf 7822131139562495524888)))) (node (node (node (lf 26939175854093) (lf 6862972508620426952734) (lf 1126030756914511922) (lf 26939175854093)) (node (lf 8389107765) (lf 141303619682337) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 7231862344203410636812) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 1098968476816801818) (lf 3350935) (lf 3350935))) (node (node (lf 10551960966121102983182) (lf 7600842279266732589100) (lf 1126030756914511954) (lf 10551960966121102983182)) (node (lf 116561924391109) (lf 141303619682324) (lf 116561924391109) (lf 116561924391109)) (node (lf 1621361844068098120) (lf 1044913185855012878) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522875) (lf 1108016358136594458) (lf 3522875) (lf 3522875))) (node (node (lf 12483674283) (lf 9371864822732938641460) (lf 12483674283) (lf 12483674283)) (node (lf 8117504253868195217548) (lf 1157552658723962918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 8781532962685419290638) (lf 16577896691) (lf 16577896691)) (node (lf 3408249) (lf 9224471005331995918372) (lf 3408249) (lf 3408249))) (node (node (lf 33538661720085) (lf 9372062984415078187066) (lf 33538661720085) (lf 33538661720085)) (node (lf 134154915848388) (lf 1107994370789785670) (lf 134154915848388) (lf 134154915848388)) (node (lf 9445854496202495295672) (lf 1125991174495322132) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 7379409283991684235292) (lf 7305793452179133595690) (lf 7379409283991684235292) (lf 7379409283991684235292)))) (node (node (node (lf 1243039678521868309) (lf 9371783745845017919518) (lf 1044942872669470788) (lf 1243039678521868309)) (node (lf 4228341791) (lf 1157555955514064908) (lf 4228341791) (lf 4228341791)) (node (lf 14967070927) (lf 9076545758776975998988) (lf 14967070927) (lf 14967070927)) (node (lf 3277077) (lf 891806189405683738) (lf 3277077) (lf 3277077))) (node (node (lf 29140078370853) (lf 9150395804158429397038) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 141300800765978) (lf 57729259987013) (lf 57729259987013)) (node (lf 909355) (lf 1107963581577773070) (lf 909355) (lf 909355)) (node (lf 3260743) (lf 7231889378995314442276) (lf 3260743) (lf 3260743))) (node (node (lf 6936768500368374268044) (lf 8043618185729653817398) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439695047) (lf 1157552658992398378) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664576181) (lf 9224281842053018107918) (lf 139104664576181) (lf 139104664576181)) (node (lf 3383707) (lf 1044926379994791974) (lf 3383707) (lf 3383707))) (node (node (lf 11437512784544570728486) (lf 9372026963314640552008) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8120901719) (lf 141302814277714) (lf 8120901719) (lf 8120901719)) (node (lf 140204578857179) (lf 130849266090004) (lf 140204578857179) (lf 140204578857179)) (node (lf 9297933718055750565916) (lf 8560199070791429079082) (lf 9297933718055750565916) (lf 9297933718055750565916))))) (node (node (node (node (lf 42334217707533) (lf 7822257242551085383708) (lf 107757643006002) (lf 42334217707533)) (node (lf 12416622761) (lf 9298122900026426048596) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905947) (lf 1126035157578367094) (lf 52232909905947) (lf 52232909905947)) (node (lf 16980549853) (lf 1044946171204288532) (lf 16980549853) (lf 16980549853))) (node (node (lf 1515673) (lf 9371765736944066543656) (lf 1098987168514850886) (lf 1515673)) (node (lf 1056825) (lf 141296774299662) (lf 1056825) (lf 1056825)) (node (lf 1826977) (lf 7453367388276404027404) (lf 1826977) (lf 1826977)) (node (lf 3309861) (lf 1044942872669356058) (lf 3309861) (lf 3309861))) (node (node (lf 1384489) (lf 9150485876150976970798) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 1157533966891794468) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 8560036925811680657422) (lf 1957999) (lf 1957999)) (node (lf 3539285) (lf 882795692421578788) (lf 3539285) (lf 3539285))) (node (node (lf 8781505959783715651726) (lf 9298276005921082507318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448525) (lf 134151224066098) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537855774774) (lf 111055640674324) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 9371765723749927010320) (lf 909818389697478694) (lf 9371765723749927010320) (lf 9371765723749927010320)))) (node (node (node (lf 25840603766799) (lf 8855419025868775440412) (lf 1098989367538040882) (lf 25840603766799)) (node (lf 138001528610987) (lf 9298239996915272777818) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810525) (lf 76969169551372) (lf 1810525) (lf 1810525)) (node (lf 1056895) (lf 1126030756914511892) (lf 1056895) (lf 1056895))) (node (node (lf 85837127663781805736280084) (lf 9150539916047970631720) (lf 9003056054142271029322) (lf 85837127663781805736280084)) (node (lf 2105521) (lf 107762944606228) (lf 2105521) (lf 2105521)) (node (lf 15638241445) (lf 1071933684510769164) (lf 15638241445) (lf 15638241445)) (node (lf 3457327) (lf 1107996566926999578) (lf 3457327) (lf 3457327))) (node (node (lf 12416524453) (lf 9298140893534214635566) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 765703204775477286) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436039342) (lf 891790796242960398) (lf 131957436039342) (lf 131957436039342)) (node (lf 3441009) (lf 9076707901557701165092) (lf 3441009) (lf 3441009))) (node (node (lf 16174686377) (lf 9371900854828492554298) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 1157562556342026308) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393817) (lf 1107975676205760532) (lf 66528440393817) (lf 66528440393817)) (node (lf 9371765728147973521432) (lf 9224443984833743274022) (lf 9371765728147973521432) (lf 9371765728147973521432)))) (node (node (node (lf 10035389090458612408334) (lf 8043591150937750011934) (lf 891820483862380612) (lf 10035389090458612408334)) (node (lf 12685107381) (lf 141296639623180) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 8560027917512914272268) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 91262820859930) (lf 3514795) (lf 3514795))) (node (node (lf 12819095695) (lf 6863008545114027376684) (lf 9224471046013926146158) (lf 12819095695)) (node (lf 1630279) (lf 141304022384660) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 1125977980355641358) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440961) (lf 6272640672762163413028) (lf 3440961) (lf 3440961))) (node (node (lf 11068316686594672508940) (lf 9371873829932193398836) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 61028197556295) (lf 1107976778603741222) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 7453376396575170412558) (lf 2007157) (lf 2007157)) (node (lf 3506553) (lf 7305676356389798494246) (lf 3506553) (lf 3506553))) (node (node (lf 134702859460773) (lf 9150512912042392404040) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587207) (lf 141300800831562) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827377979451) (lf 909820588183601172) (lf 69827377979451) (lf 69827377979451)) (node (lf 7895918118056491204636) (lf 8781532978078582079530) (lf 7895918118056491204636) (lf 7895918118056491204636)))) (node (node (node (lf 1302681) (lf 8043708244528061857822) (lf 8781695121958818873412) (lf 1302681)) (node (lf 4228243487) (lf 1157562552583929868) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 7305676342096147333132) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 1071950177184858138) (lf 3408153) (lf 3408153))) (node (node (lf 160532187676709) (lf 7600878309163263246382) (lf 160532187676709) (lf 160532187676709)) (node (lf 12101532535098593321028) (lf 130852689133594) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1630370142699995178) (lf 738668407570071566) (lf 1630370142699995178) (lf 1630370142699995178)) (node (lf 3490121) (lf 8560054952304818077732) (lf 3490121) (lf 3490121))) (node (node (lf 61026049810447) (lf 7822347328837284118582) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609439694991) (lf 1157559256062263338) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905641074869) (lf 1107963581578231822) (lf 136905641074869) (lf 136905641074869)) (node (lf 3539327) (lf 1125991174495420454) (lf 3539327) (lf 3539327))) (node (node (lf 12819292327) (lf 8043735291414593568844) (lf 12819292327) (lf 12819292327)) (node (lf 8120901705) (lf 141303619682386) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663513306) (lf 891820483057057812) (lf 1144052860663513306) (lf 1144052860663513306)) (node (lf 9150368772665060474908) (lf 9224281857446180896810) (lf 9150368772665060474908) (lf 9150368772665060474908)))))))
set_option maxRecDepth 524288 in
private def p35651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd28a0c32708691b2e3b586caa27f104c2ea513d8e2a1a263a98688a2772c6c58c82c2a27308dc7e25137897a0b6a899c4e70bad44c659b8b39058544662ad84b6a21b040413381e2a1eb12e425b4ab7956a2adc1614a8d967a2d041614a47850a09024cdc6330b711b4e3bb86d2930f1dac346490b85461d043a186e0914f05a401848a5899212da390c7770e41195638c856f0caa1d32450c17d03022a3244cc4a5093a10da381c4af05820afc016806a8bcf192432385e70bc617a42f68a468d6b193432588a71142133c45245e78c92191c2f389cd0bc227622f3c5e70bb6272a351d1030d45194e326864b0ca5195e32b86b48383070432686490c8e0ad41568899096a14ec29e85ff0c0209040c9849d0382129438184349133070432686470a760ab40e0864d0c92191c15a88990c0a090489a853c9133070434c83810e070de454c4699894a127421a465389a6135451b46518c9a191c29d464f8ea61c0a0e0c10d0c9a192432384ab094a0aec15a82ad038218142ff84b50ab2156c10282410ca20f443278ba1172e2e2c1df85150a2e22741988159029e2c5c16786f10caa1a7c07d810f02222402327c2b5055a0904113890b044e193432586490a2a145c44e833102b222643298b310d82193c34c80fb023e13ac87a4899a2122cd444c910b0dd31ba43b186c09133226458d4651844e0ad415682410ca22e5c485cbff1806442c360864f0d3219343248517113a056459381d301fd19461139131056a0ab412086510e32195436386531216442c89484f51725242e5d19101113a2cd2329d10d174119463288653174207d460c46538ca607d4584890b22522fba485c4272231194e3258647174644a44c383b70b2a165c5224651844e44c4156810d057608144858653076e0ecc89489870ca22fac2138b04930f2e4c2138aee8ca3193432481c90d8619443a8859f0b3a1584290899a9217192c3248ba318322c248948bef084e26544cc89968ca744a415a82ad0482193432486472266194c2c8899d130e14ac4859135829e145a899c3dd095e12748968386a263043415682bb040a2e745fd8c11182607d40e486c30d8e194432a87510e3223048988bfb182619343258649095612742ce83b30b7a1584604899109d20c141f9513187ba0f945e8912d860e0bb2460cbfb1822192c32384ab094a0f445db83bf0766262c2c8898c8383070489688c122611a8632b86a0918313045cb8b8b021a192c32484ab094a0afc15d82b507a22e841df84c509722c5c0f18b99028a048444d88c10ac622fa898d12d0382105c3268649096e15645cb8ba117160efc1da87110c9e1ba428a912f86620b3a896c4a5093a10d4895c4c322531934324911ca24f0efc892c3b522470b3c890d0f30e2122763268649113919d63b18674a1d702d405749838a6214a44c1499f87ca44524ccc5630ac2264e0e3898fa2260ed247dc7250e311c5e39d8716913b05ac28b41c1894a127421a889d0ab2156c2fe81c115f62ffc47d8005179523ee60181f517f6043415682bb040a0afc4c7837b03422a7c0ab818116e608cc47d498f980607d408682ad0576081417586530b7a0c3c5fb46538c9a192c32389a11332149c4c241c1821a0ab415d8205096a129424e8435082e193432481c10ca6304428a8331064e0d0c5dd897f1832193432384ab093a0fcc5ea83e5131e264c293898092ff43ac1db87110c9e1ba416586a785e20baa329c4a5093a10d40e0810d055a0aec1028417133e194c37784b50d4e1934324851506620d0c5db8899877e0b3a353c417133e194c37786a7096a1934325864912fe05540ab81790226047c2758899076a1c6432a86c7038a074c28a816b06620d0c1678b1a9133193432482bb056a14540b5834303c622624bfc10d0c9a192425584a5057e0ab40cd84f70a2a0c9c1a183d116d20efc4bf499f8c9619243628717038a267c1da511f8ca61c5c1db511b89ee2e020e0c41703ea2c2460c911b046607045c08155223e194c38b9119a2320ed288fc1590d3a05ac07f8b34a23b0d0c28a511b83ea306460984170c9a192c3239119076a1c6432a86c7038e446c4eb8521139d446e32686490c8e158c4ec852113a126ee32586491376158c4de511987862b6a88bc7190769227620b864b0c92191c3008227096e22740f681f50b66300c88883b50982131438c8c19166a19543639100a22b0edc0e491138e321c94363489d8c96191c0e486c10d8e193c32a86990e32444c1db889d07ba16c2889c4c1098a12e45ff8b2717ee074c09080fc913b072436386550e320ed41db810d055a0aec1029111021a192c32382bf05760ad426084c3098a12e40f18145113243d444e8591113d226615d82bf021a05141df8b1b21ee074c44c51118982130c60c83bf1779267e2b28567133d25fe4bf89010a562622887c0b500f52a6600080051531443660c910b83ea0722884c1d32202441e07f91058d82440e3b18698a203074c0e350ff8e761b1287ec4f509ee2dba87dc597128d43e62ca8a188e0b1c9438250f7963604845da50f59662048460550f38ec61ba2878c0b5004d43be0028b6ca1db1d9437a4b0196022f9c2138bfaa1d70f7417746a58eca1a92874c64d0c8e063c29e50e796ee05f460450e5873206b4269854aa1c70afc15d81150289) (ReplayFast.packedGroup 6 0x22444783cb04f6037401d806b0f52191c326864b149645c41ff89f707ee28e433f86610f8e083c36e8649149a0974073863d010e022444783cb04f60a8c0d5800d119d45c6323864d0c96292c33f86610f8e083c3248a4d0ac61d5c31e89d30b8d45be00380091169035e39486950c92191c3268a4d08a2039c014864b149618f425782c1057e16541e58085111e11bc24b80d70076016403587a893a7191c325864d1496020c0408a390b2a0f2a330c20f01ce100c036809880531924323864d149a192c52580190cc21f1c0748403042a00a44b891bf13a51efe074845100da46d2355c0a722e11a363a186aa805300a4346866105760ad4007917500c60784263868d020e1c0c3df8a2b8af212da014c68d0c8e19343258a4b0cc21f1c10a84030032192452684ab094a0aec15a800f22ea078426481070052211c228825d22d601bc1e98a2aa2d703a48d64b0984ba46f2346c68d05760ad409781e094830a8c04d86df0d031d6c34049d3908e1144036916f2369202636f82a28d1b1934323864b14961a34447808b011a0f2c51c85b70b2a2c245b08ba3038245ac610823713a51a36323864d0cc21f1c3258a4b042a100c074868d0cb219fc04d468d8c92191c3268a4d056a129416080c9108e097422886610f8e20242af80e9003218f424e868d0ed2030430980a70bb210dc52048098c92191c3268a4d0c96292c25584a505820aec15a81e507aa03244b88a2b1012158c56b51c5897a13a28a3d1470545470e074809d00c21b46340875b0cd9198632686470c9229343258a4b0c7a01fc8df80830102223c4238a39079616dc1fb8595041609ec5848c031746029c052899913a6171c8b5876103ee198436851c182fe2d6a366c7770d9946fe25282c1056a03228dec63d0ed2185a8ddc7310d09439e8dd91bd05ee439c5ab51bd96962db40be8bd0a3772da45db817d168d46e63268647032e14f28dbc2030b6546d612e80c284af158c12b519d841e172a45ac64d0c8e22d4267919c916b193432388b513ed2636326864b131946ce24b91b18d021d6c395465d8cba19ba8d7c7770d2546b604e918d018546ae36191a98eca1d428cdc12f2335469e1d991130389468e325864723454696325864705760ab4102855723470fc42d851a18766467e17082cca33b1354467519b8992042245ac4d11169466618b82d8a32f0b3c4a6c94d01f94656326864b027613aa8c7c6610ce5281e3258649095612941e98588940b1d742e54a03897e1934325813109d5255e0fa83ca916f1934324918f0c92191c3258a07141212ac25288b70ac2280c8b284c307a122de4ab86490c9a146c323864b140e28148ca8101020a22dc26884eb1815255e324864d0c8e192c5038a09140a255c8c88563232a13148b251958c92193428d81591662459425c84c318162eec26784d123270b2c4a680faa3231934324918f898214528c6c68d0ed619fa8c5c6490c9a12e428a51898cba1d028c3c64d0c9613ac00684e8a30b19343258c0b1662050427851458c96191c2d946fd8b960bfc3ae858d8e861bf22c4c58d096a16224d0c1730a2d2026038806f1011263625c84e892f7198435647bf898e0b7232dc0610cda196c340809a8797191c32589a10c92268c25584a507961efc26184b90982302c2b083db13191efe323864b1342193432484ab094a14543df83fb07fe26344bd82d107a526762158bde913f03a404e4817835e0e742a6425784ae185a3dfc64d0c92145428b8647094a0b0415a91850f7e451440b47bf8796191c32589a10c9a267432489a30c7a114412e861723061da414e8213042a196444f87bf0e7a1534006839912f54616323864b134219244d184ab094a157c2b083d51319460e12e84510b96185c8c0c75722ff1dac3b4517d8c961934275517b858e1bcc35080fea2f32c7c0028b0e94af2d1c0028ba8929b1a7c378c7250de10f2e8bc86470c9a267432589a1099e25ec268889f0c92268c31e84ab094a0aec15a83cb098613141e881e3131a00344a6856107f611243df8257041e295c30b80710ee6027438ec6610d0d0f2e8bc86470c9a267432589a1099e25ec268889f0c92268c31e84a505820aec15a85170a2a44344a6856304ae45ec162835305a226341fd84490c2e1db432d871d079601cc0668816a2f7191c32589a10c92268c4a6856317fe12ac25283d1177626341e08ad6a2f3193432484c10a2e45ec25584a507a6191c32589a10c9a2674268889f0c920aec15a9178a2f7193432484c10a2a145c323899d0c962684267897b09a2227c15d82b505a245e62c6810103c145de6078be3084a2fda8bac2b5057607928b9c0a922e31794586516f8d1a196433f809ca2db129416082b50199197e348865f0ee2185a8b5c2b5055a07041225169846a26e28b3c1d901fd459632686490a29458e32384810965458627185d68fef4584128824d0fed45863f9825b104d457e156849d01c14576134915b81de03228acc559096d455e20683d4a29b0e8423b9153229a12cc1938a6d881a0b72535ca6b14da0b0a8aac2d108b60d5a8a9c45308aa0b728a8cab315620b0a8a7c6dd054545361d084b306060e228a5c6610e65452632d8758a28f1b7435bc76b0d6d451601780ca8e5f197c39784968e171cc438551438d721d0c3b747758eee)) (q (ReplayFast.packedGroup 6 0xe3e08f83678c9a192c25c84ea8427084c094402b80de112c8b54009810a1924323864b149e00a416084af0956129415f8491091e0e741ca87ab141201ac0058009005a00ac00c88d50f9223c4424821304b245ac037866c810f001c0d680290c92191c31e82c1095e12ac24e82bf15420c6c5e68671010e152c1ce838f072a1eac50d8a0900d60d141c44087800e021460581ad0c92191c3258a4f05760ad43a087470e861b9c35680870f92003446a8213025603d417fcacf03d607644ba40878d06295432486470c96021c52741ad8052192432381ad035e235400587aa800f021432486470c96293c014863d13fa0e641ff83670f9213c46058aa1179a2b3c2a382ff0dfe1cc43a286710a9643940d788d5000e1eaa338c6490c8e12bc24e851f06d20e3450d4547810a192432384ab094a0b141e3866c89e3191c32483670f92192c52789fd07fe00a41cc80850c9a18f415d82b509e204ec0a0800703d61eac4ba81af041e150428f854b09d21d0425e8743078a28122a0c4af093a0afc156854086cf26341b343c5810a1924323864b149e12ac25282bb056a07ac1ed89750aca28c21b3c6490c8e192c527863d042a27f41ff80e901361a14398802907321a1c373870105fa1ccc3a284af093a2a841e2849706ce286c1c6851f0a8d0f1601486490c8e27f41cc864b149e0ffc074821501361a1c373870105fe0b1431e86850e621d7c2e58085095612941e2866d87b628c22a0c38d034219243238a1b0052252429586490c8e286c32689490a82010c55245c58e6219c21f1c1af073a0172042c085099a13042af86490c8e192c527864d0c7a0f8c33687c9042a100c2e587590eb61cfc2e284cd00521924323863d102e1eaa336c0850982461a2e2c00b09d5082e325820a8b87191c32487c9058212ac25282b50192212403783d314610f8e32580850982082e32684e8810b0ad425282c10192021432386491092039c3258a4f005212bc255820b042a100c1f184cf09a227f446a831b0016032c3d58019035e0e7432d43e38c92191c3258a4f0416100c10a888f1091082e04286490c8e192c52780290f920f8c00688d509a2082a1f1c6470c9202143258a4f005227f4267820b8c92191c25584a507a620a451840858c8e192442480e70abe192c52780290c7a0b142e289fd0732133c1ff8acf17ee1bf417f8295053a082c10982150df21bfc37d89a311aa1f243bb87310eb6001c349875f0cda1eac04480850b86018451e8891016a0f8c06c45c58c8e192442486490c8e192c52785c50b8f084c10a88d5001a1f222e2c3070abe1924323864b149e00a431e85c50f92100c45584d111aa002c3d581af073a22dc2e388cf14120b44518806f1596211456248cf81ce007432d48b780520e740d786490c8e192c527840301ce1d643af875b0e6219b43428061013a00740378a0905a228c2455c6490c8e192c52785c50f92100c447c0e70abe18f42e5875f0e621a1404d45c5860e039c260855f0c92191c3258a4f005218f4004800d0f5623540d7839d09a22fdc5e68845181a17142ab87590b0a1d6c168866d1412007403048458c92191c255849d0b1e0f941f98a3c8dfb0e6426783ff0df920a65678bb507822fda3f4c5570f4712ec25b465f88a2197c8da46918e621a42387c557096d1b76183801481970ad415680cb048a180e2ac865886db131c25b40cb894a0ad416080cb0c8e0db4301889902ae1c3c36e86ab8d56211441480ab0fd11c3e160915f0092023417746dd8bce2c32355c6dd10ee029c4e64663860e0b6232cc4c1096d0db6252849d06da10dc301c6490c8e1564300436d86da192432385590c050db625282b50582032c32384af057e0ab44478801139a0db4035915f0f4621dc0538a5f150a006c00e8041007e1aac45b89b50d2a05dc2888199033e466c1bc8a2b0cb10db63238801139a129415a82c10196223c1b68b0d10aa2bdc2128afa86db00ec323864913b2097422889cd0abe0b7c014863d1156301c3098427083e1d9c5f9866306f61c3c4da838f06d922ae215842917be21561bd832e9003200442a823704722d9a447c6490c8e212442288290bca200442acb8704662e9a423c6490c8e1812400caeb161a08d457746ab8c92191c478885511de1aac47347c78982145a3d4c90b0a991da618380128eaf00a4325864713ae134445546dd8152029444646958c8e20043248647129225048b989188cc32d5c60681f51731196625284af09820d5c03fc30705b500a63268647094a0b0415a802900fe0334423446f860e00421fbc25d08a2184c8c085c681af132c16d407f80fe19643b486490c8e193452684510c96292c31e80d704ae25c206bc0d70abe45d206bc6470c9a1924526845100fe1964584407f8c8e1934073864b149619fc03f87c7010f100c10a809a80ff1d5c01486470c961934525863d010628e41fb807f0f5245bc0038009119e13c41098a75159e172405a80d680ff191c325864d1496020c51c8087042601fc46740878c8e19340438971010628e43ab82bb0c8e192c3268a4b07ee18f415a89d303ca157c2e3407f8c8e192c3268a4b07ee1ca43248a4d08a2039c31e800d13ee0e6c24b846f00fe223a043c6950cfe191c32680e70052192c52584af05820afc33087c722e212241fb8a39010e) (ReplayFast.packedGroup 6 0x14f40c98849000223c248fc4af09560b4c18d491b96da2ddc17b8b689207192c323890321f20f2a481c5910b2e2612477c5bd0b3920a6326882911de135426889dc91df19343258a1709a6277a473c5611261231e0418010917b22f450847598eb2304a449c64b112520a6326864b1051227601d82ad057e068424e84af071a12ac1f9889d118e0da43af48b191622e0245acbdb116a3082456c90316c1225e5e68c0d07ca2fda44ac8ef11ce2f42449c895115a225c26788929217242c0bd818116f5242e8e08b4092072d2c1f28b5291632dcc1f28b6c8ca7192c32988b091e3000c5a548bb895612941ea864b057e0aec15a82ad16ae2d4c5ae88bb156d23be1b28369178d22d61f28c068eb32f441f28bfa8ca7192c45a86530eb1239e1b08be691b3304c5e88b9d133e2fea46bc1c90d8e1c9438c868b076a2bec56590eb14e5235688281c6916322d44f684d11161234e469899d15f5234e214842515ed232e32586470052291426888ca919f2e745698bb718222cb41e381d522f510e6252849d087122ae4558aac919b19343248029147e177c4e3466f8c9a191c33747018c92191c38086fb138a17744e147018c92191c38089c0912b19343258894918f0ab415d82050c9230545ad8c13173a2fec0fa83e5079626442ef85dd2229227615682bb040a2f445ed8bd9169622745c748c58a52285a3afc64d0c8e1d7c49248c38c96191c0148a3b099e27ba45ec9810b26283a45dc3c30b7a287245ac64d116922de3e4864d0c961bf42ef86b5139e13544d346fd8c9a192c32486fc916b230c32989ea8f93192c3238029116a1f2426989fa915b1344269891e912b250c44a84d5123922ae15682bb040a2a945458aab1522227631489569123192c32380291476134446345e98bc617a4003488f800a2f32424ca99151521165e8800516b520a645d88bd099e22b23e4c64b0c8e22d4469465b8c96191c32d47ab8c9a192c4948927099e246a3afca110a52283232dc65b0ebe164c2c889028ebf191c325865b0796165449c475d85760ab4102866107951d6626788c48e0328cc2ef8a348dfb292446684d513e91bee2f585e5000d1be63498a150bbe284a356d0ef15191a4e3248647136226d42ee89b28d0f00145b1468591b2149c46b467385ee0b2a295c5310a5600a2338c12f16b5010e020804310b119be48d89e10a5227722c0c5bd12cd0276073806f042202722bac5750b0212da336c1bb00d5196e48390fb126918f61d384550965152e322854a8b8f0eb403545c38c9208842be85d28a8f097430a4541a35e19f2278c4bd2331124626182d88897130c16e40bf81ce093c05480be87ff039c12c801b018506b60e981d91bdd026610a8403092e46c404c406580ca04f400940078c92191c16084a5056a001c0648848810b156c3004007800e021432486470956129415d82b507b628c40d680730921082e18b84e8835b021432486470c96293c15d82b515ae0ffc51885650921001e0038317000e12f41054007800e00ec04286490c8e192c527802905760ad41ff8a3107f6112c26784d113fa2354005800d035a1eac3e480eb073a017c10a866f0e861a0c04e8071092307944ba444b8c8e19241ff8a310c96293c0428c0b0aca45d44ba43ff810a12ac25283d4878b130c16d4399831a055a17fc699108d0336326864b060a4712043c17706ae146a003c00707320c3c1cc80cd000e021432486470c96293c01484ab094a0aec15a81eb05fe25d426888d5060e003404383db0f9201c45184399819a1924323864b149e00a44fe84cf07320bfe0428c0b1652192432382bb056a0bfa1ccc0290c92191c4fe83990c96293c1ff800705be133c17e86ff0e621d7c06680850c9a18f415d82b509d212f40f583c5233a25d21cacaa9154216f4555438f898a2272066c0f5000e021432486470c96293c01484ab094a03343d5838f13fa133c8c2839507aa035a1c7c0850c92191c3258a4f00520c1c187800b072a23542688c0a819b001c04286490c8e192c5278029058212ac25282b5071e0334424844b060e0c3c1ed83951462302c56b8a7b00e6134400d897511aa0404478444b8c92191c014839d000e0b7c3258a4f0c7a27f426783ff05fa1bfc3988745102d0e3e014839d035e03ac00382df0c92191c3258a4f0032018433986e70e020e3c4fe84cf07fe0bf21c7c007010a1924323864b149e00a425584a5060e0c3c1ed8a31071e0e5460584d111aa00342e143958c92191c04284ab094a0f6c518838f0786151c5d8438f95ae2b041df8aca80130d1401940078c92191c3258a4f0052001c26784d113fa23540d6800d00161f243d580e9042a100c1ce865b0c8e1924014864b149e001c26789fd09a2235400587ab001a1f240d682c1094a0ad400c8009025e150428f838f019a212400d806d11e204044ba438f80520e7432486470c96293c3e48403042a03a431e809d0d0a1cc43a285488013006401486470c92192c5278007099e27f426888d5001a1f240048087810a192432382bb056a2b5c0f58ab312ea074c55e4009810a192432382c1094a0aec15a80cd03d621240368974800f1924323864b149e001c2e38007035a021c18b80090c8e19241ca87410e861d743258a4f0c7a0e3c46a800d02821f2420183c50b950e56014863d0a99))) (q (q (ReplayFast.packedGroup 6 0x1c9433c46678e4a199a384c7430e111afe3a186be8d731d0c35c46cf8eb61b3a383c76b0e0d13fe3bb84fe8e471ddc39147338e761d2a33bc73b0ced19963a986648e5b1d9439a472b8ec61d2227fc73909fd125e39984968e531cb424b47278e56125a371c729092d1b86393849685471b8c15140e58dc20a8a06cc0e501b1036e07280da80bf03ac02f40dd81ca0372414c64b227d19b6079866c8b8f03cc2e343e381d60f8a05fc447017d205e3228816874f0e9c8aa47ab843e4432035c0f300d5031e07780c6818b03bc06245558c9a15522ebc64b0bad18ee323863a8bab192c2ea45d38c96174a2e8c64b0ba1173e32585ce81c303b407046398c8e18e231bc6470c6d18d632386348c4b1924312475f88b245723a8c0c916d91b7e09482a30dbe1aa63ad86a88dcb0a8c24b914b0dc91b6e36d82a2872b0a8c37386e48583018c01a41a3870a0bba0cec19d0552068a064c0c905820e54343c55b21e90e5606483950d0d1bd60c686c582760462343c2c10d0e07045a546878d0e0b04255849d07e6032442481c116b622b436284170a462d4c1db87130eca1bd45a2864d0c9612ac25282bf05760ad415682e505e213a425d8ab703ca0f545ae81d507862582362cb450c9a192c32486470c0a17fc1978227096a15641ac84e916ba0bc417286f50eca1b0c880838f161d1a1e002890285831b14160868701921d06101852c8d0f1a1c16080c90fd2192c32484a5093a0ad41568437048a00145a98b4516ba24945734719848a055a380c39d092e1cb43a18741102d14b609d811a85830324160839589724652160c849072a22ac160889c872b22d434382ad095612741f984a5056a10dc12287010583001445640c9928603245a5864b0c8e1c64160855b236d0b0638c80c9072a12742578849071a2f445e68943169612ac5ec83f30ea20b04291c52d0a4600a23a8cbd109ea2f1a38cc0c90d8b21245e884f317b50e564a180c91696063408c811f129207b45c7839902a6089c0ac81c90d8a1cec34e838f01f62c7a064c0c91286192c3248647072a156c04285ff0b6616c4113841703da0f741018b45222a2d4a1cac3950e3213cc45c4719909225c41cac0c90d260e54064894311e10e5606483950d27080c4a443959092250c15a82ad16b61a4c5b140c98ea22614424889501920cac3a8889110521eac4b884ab093a0fcc326864b0ebe0da454f8aab07ca26442938a37072a1c648ac475f909222540648751112220a43d58971093a12ac1f9898105830cac19782c1095e12ac15f88bd0ebe0c6c48f8345096e01ac2fe8081001e04540ab47ab8f5630523a8c0c9133e20a238cc91f0a5a230a064c4ab093a0fcc4248649095e0aec1c68829031a252408c815702a607b411388b501921564886883d1732303444b8bf71816072436186c70eca1c943a887190b3a249c1d9483d895612741f984af10920e3441488b5031a055c0648559129207b411388bb02a6056408c811f118a20f45d18c1903921b1439d869d071e03e459a483d87ca20f2462cb9717fe0724362873b0d3a0e3c07c8b26907b1934045804b0016230c290852f126503264248895093a12bc1c68829129207b40c68157044e22d445d81190c92191c2ff84b7082e0c9c41e80c91732225c88a8bf6907b2e8c60181c90d8e1c9488891168193089c0f684ab093a0fcc252808b0096018c005865907aa112c06483e5172e2b2c5ff8bb1078e235a064c64d1186032488a8bb10a420bdc4f540c9856a0b0425280c90c962e845778abd14d216f405a883c917719243238c0918262e743ac88d9082e07242ff86c30ab21d94608875111dd22d60c6893502ad20a6255849d07e622444a18b6116c622b430188ba8f572ab41b488b48ebf22f4326864b1052268c08a875f0f56164446248b980062ab244ac9a7112a13d45f74895912212bc424849d070e250c48189a71366225445a86470c92129421a85ff096a181425583f311720f9427a8bde9173193432491350ebd22d6255849d07e619343258c21181e22d445e8a0f0ebe28342688115117126ce2578849093a0e1c4cf49a79286240c4248971109206344a4815703da2c0411388d8920712bc424849d070e12ac15d82ad16b62d845a7835f040a0fcc45ec9030c96191c45e49a38c96191c0148a19099e27824cfc18d129226760458052930b000c550497582e2055244ac89506be2a6a448c9750bb2212425784a5093a2614448893902ae06341c68437065d264632384af095628441b48aa111860c6c48f9128912312ac24e83f312860afc15d8b5716c222b43148891071e05124c2c9750bb20ad41568693848a1a4a4c0c003155525d62ec894310922d6c49a8157031a25c60018aa49293063408e49439292250a35ac4d30d6925b627984f917cd2526424800509e62f424a1c00503822f6a042c6490c8e021249cc5d9126b0ad437cc2ad04891a4e252849d0bb210cc2578849070e1a4c1af8b93094a12742ec84330c8e234c57b88cd046e149c4e646938d261bec32486470df124a65ce81f51825249e2b2856112d9249611b8429139226644e548f1968a2d4c5738b570c96192425784ab094a127415a82ad048a2d8c21b823708520cb446689c91396133c4cc89a516ba0c6c48f82d10aae161207cc1d301f1212687486470c9a) (ReplayFast.packedGroup 6 0x9425a86490c9a1454087834b0796300c2c48c0687970b141e5866185760ad40f08a06879712d4324864d0a2a0d2c2ab8559004a145c198810f14e60e3c1e580cb0cc20bbc1ee883d15be18a456d4661858a22c48d282b5055a090c25584a506f622ac485867111260b9c32d8c2117462e0456d83d3046a0f0448743cb858a19841e58a030196303c3148c0c879719348d283cb1182148448248c187961934485898306f622aa330c1ed023a19848be86718202281a2c4c6290195009653984b50c92193428a8517004a2f9c8958bb7125216240868b9d06620aec1568671182608145fd8bb711820f0456948c1976e0b3c53486ef182a1c5c2ac88c08b132d6c2c481188ce3156c2ab8bfb182a30441df8a688b132e740ac83310c9619243388c110ab230545fd8a69077216240e581010eee2cb2534c2cf0de61bbc364871703921bec1da467182b219c24ccc1d3232d19c63be8671165924f61b38c08925329cc08781ed023a2d6c0f6864b0c8e24a448ec3f10b6d23b632586490c8e250449e893f0bbe2662475d1bb0135009653984b50c92193428b891d11da29cc18e864d0c9212d428b81590a2a0cc408784af094a29dc1ab8025071e23aa012c0cd18120afc15d8b2d028a1a1407d869f0cce009402a8768923b043c08e891d14bf023c176491d863a12d4324864d0a2a145c0878a73095e1294183835711db05c4475417f82fe05f4545410f821e29cc06488ed16de13dc5f3477ba3121dea476c4f514e60324475c4fd16f5236e20b85fe9167131428a473997b62efc17b8c0e8cdf29cc5bd84fd17cd021e3268649095e129415f82b5010d043e0648a730c9a192415f82b522561d440878739098a21140bb851b066219bc6048b2d11661a16090811f02322d6a337c2b501920afc0bb84ab095e0c6c32686470cde1cc4476891d02ba23ac34288da923b0afc15d82b5055a2ca489d82f7163d23b615f82bb056a0ab453a8a6f05ee29aa475c52b0c9a191c475852911d922ce0648b7b176e2f446048b2d14ee057417b9192908b0d2c19547398ea21ce2337c64d0c8e19bc295891d0a4e24823a8c0c90c9a192c32482bf056a12e428b851509d60d2c0a08176821f12742578a73071a0d6489580c90c9a192432382bf056a29a4087811f0e7212d426284c1108a297c0bb851b064e17fc3a888b309e6303a459c8b314f713dc5b44a5f8696297a459c2f70c96191c16586eb21da1cb417284dd07ba16c488d85bd111f13dc5bf48458c96191c5db8bd11812304417b82cb0dd643b439682e509ba0f742de85b118251ce6895810f14e603243268649057e0ad428b8515069605dc39c8bd1000a19c239cc2b5019219343248517057e14541a581772256043c09787390ea313dc3a8473981920afc15d82b5055a001453d410f94e604640878845150a223c25584af0636193444987c90e7214a4459410f823229cc4228a85111e12ac257831b021e224a542c0c902320afc15d82b5055a29ee27b8a8c94d312742578a7314d20e32539c64d0c8e14f2534c0c90c9a1924198851b057e0ad428a84c502ee297e03191bf0065295629c863a949f08742ea428d851a0382526ca93152a12ca26cc5bd09b1292e2dd859c81bf037c0294a4985e20bb2522d17f229d28fe0f6811a947b00148184a3b8396466a51cce6d04663dea51bc005203528d613381b1058528ce5398a71058528c657d8af9058528ae2de84dc943707d40894a19877e15ba50bc1f5038928562de856a94270efc6e94a11800a4272507c1cb021128361d182ea941304c408c4a05882e0ed24fec3dd076527de18784ec93eb0ecc4f7c2f113db0f7417649eb862e44da4f0c0031a011ba637481c693bf08742e949dd8466442a4ecc0051e55135e2de84d693af050c2e949d3827207e408d49cf8cce009a4e2c1970d89270e1e1906493830f0c1d947a38ab21e8a4dac1d121fe071a4d9c3b90769269e1dc807e93470854372430186020baa4cfc33109e1264618782ea93031a5c15149718d2e1b524a1c30f05d924ce18282ec924f13b427482230812174a492c4bd096d247e0e981c492370f7489647638b3a166431f827d0ec618c2481c063002523c6758800319e923660f6811f0235235e2de856c918716f40ea856c917b04bc08348bb83aa071245cc5ef096d04b60c4812d023122d62b6872b0d8122c60978118915b047c07d48a591f61a7a44ec197023122561c282ea912307443bb4849878607548d3483d87821d2a3bec1d30eef441c0e2436d8ab20db23b5c1cb02b2042a3b2c3bf07651d8e397877c89af166426b86270a8a14ea3adc4cb05b91d4e2de83c30ad91d2e89183b28e9315644524743884e0eda39dc54923121ca21fbc64107ed026607480988cbf039c32f47398192439a39ac641230500ae1fe802a8e63032448d4725819222c204ec3fd0139151e320854684af190c12b46ff8c964582373c64b2265172e32185ca8b93190c2e440c181ce0302061c0e7018518be31f862e8c6318fc318462d8c7e18b2308c6410c210186075806080bb03ac02e454d8c8a153204bc0e9012d026e074809a8c27190430946178c82185a307c6410c1d185632086148a9319142a446d78dce1b5a35ec6e70d791b6639886fe8d2f1cc434b46c98db21b2233dc6d90cf51a2e392868a8cf3)) (q (ReplayFast.packedGroup 6 0x224a342c41702ae089c5ff9115174100be257810f0a4a001c25b81530a220cac1bd832d082e05640ab822709720e3c89584ab094a12740178bb5149a1a5407d869b0e5a00043428b4705da04741ee81ed176244545c54695823e43dc08c8b468d0b192c32382f105ce13742d885bd177900be2d78525021e001c25b81530a220cb425c8659225612ac25283d1082e054c0ac8685077e14ac34f80ff039600bc325864911411a165fb815302b21a1407d811f024204645a9452b91f61bc429546858d3a43fc0ab82270cdf44045cb45b7877e0ec22d7c525021e001c25b81530a220cb420b81590cb20e3c8958a73176e2cb4608820f01f61a7c37888fb17f614ae1df82cd13de0ec2292c0070a4a055c15a82ad048a1924323852a8b1310d42ff456782e2054a2b2c0830029158604680528a571a642ff4525a1fa19ba1fbc007096d0f2e26284b6841f29cc08f8685127903360488052819745fc371404f898612da012c4f512da2fca003c025000e00be2978525005100b62798bbe800f043c027811d14be001c183810e800f043c027811d03da046401680250c9a192425a851702b2145432584ab094a001c0178bbb019a2ef4065894507a21eac496856711ed03365dd8649095612942ad85af17620f445df8b8b05de14ac19388ed0bba24dc1d7892e819700bc5dd85bd176a280c5c5877d163500be2ac8557177e18a45de4007821e013c08c802d0c9a192425a85170a2a192c32384a5093a0ad41568007128e03345dd8559019605c41a5802f048610cc34a40cd8abe158c3d588f8809f00b425a86490c9a14543258647095612940278007128e083c1e5855707ee043c32384a5093a0d0c0668433128245dc3258647128e158401443cb8c96191c0278947005200b408783cb177a03342b08c0c8797192c323804f128e00a4016810f079603343ae8561899e0c1c49043f797760f4447343cb968e0aec156820512ae2e2a107c04f005a0aec156855b079608145a38b8b12ae2ef2027c02d004a193432586490956129415d82ad041e15642ad820507962d1c5c58bbd07a22eec0fa804f120e158448443cb896a19243268515068600940e084f5169d083e016810f095e12ac252849d041e469448582ef05da0f2c1fb8b4717162eec295837b00022932295cbb1094a12745d68433084a23b21fbc4b50c92193428a84a5093a0ad415683430866091446989110bbe24fa1e5c307177d083e0168025021e193432586490a560fc41fb8907120a242429383cb11fe2efc17380cd041e23f2295c10f005a192c323865b0b6e0bb41838bbc87ef00b401284b50c92193428a810f094a12741f8858907ee18a41e58bbd06862fbc2198425127d0fde5b18c2103ea2e9a1e5c025005a12d4324864d0a2a129424e86290bba2ef41a184330a4224ea107c4cf181d05fe5fb83bf1815013e4c48529120100b63268649096a145432382b5055a00b40bf838f041e013c19382410c09013e0bf838f009e0f2c01282b5055a090425282c509560f442b2852b07ee2432295c52b077e2dcc5cb823315f515963268647126224ac29389228a572dfc5d082331609083e0bf838f009e12d4324864d0a2a00b41a583cb058a145c08784ab094a14ac3d5855d0b1e0f4410783fb87e20bba1fbc64d0c8e230448c420f856a0ab4121864b0c920c9c8b6869510022444479890f122e24543fc820f0aca0fec2ee83f68a5705fc1e5852a8df30fc4176452b896a0aec15a836783ca04220bfc04f096a19243268515005a0d2c28b810f057e0ad4156817702ae05fc4558367048a04740ab855b038217f45b08b57065e196c173889282ff0ad425a86490c9a1454016834b0a2e0afc0bb82bb055a05fc2ad88c5023208120bfc02d056a12d4324864d0a2a0d2c28b82bf02ee1be40ab404f896a19243268515005a0d2c0128517021e0ad4156852b009e23d438c82bf056a05dc097817e921716bc2ae48f5821e00b425a86490c9a14541a5852b009e145c15f82b50ab623d408e88c5025e05da462c1ed079612d4324864d0a2a145c087811f02b20cc40b58157044e231417882ed07ba242c59889299742224456b490b857e0aec15a82ad12160efc41e915113322af2485cb97164e224456548c59252242c4624929a3262cc2485c3bf058e1bcc35086c901f6072458b48f5804a193432484b50a2e043c15d82ad040a05fc0b588aa809f0dec027800b05d514ae012852b005a0f2c3268649096a145c0878a7306ce046447a855b1216070425282c509560f443258b5716c22d745a98a8b0b7a0efc1bd8a0a9217129416284ab07a2192c15d82b5121606040b58b45161e2d5c5b08b5d16a6078c48ec1d30b7a0efc4b348f5823212d4324864d0a2a00b41a58517057e0ad415688f50e3205da489c1ed123923d6012810f071e05fc1bd889991320cba455c11d0c9a192c15f82bb028a0c3c27448a1925a24bc2b188f48b13300c3148c0682ff0afc15d82b5055a22840bf8a8c805b29cc08782c5096a19243268515095e12941ab8517005a162445548c18a4e244a2c4c64b0c8e12bc24e83f10b6e0bbc045858891570b1425a86490c9a145425784a506ae145c0b883cb056a0ab42ae867184820bfa1e5c2c50c9a192425a85170a2a12bc25283cb06ae05cc330458980960e2a1e5c5570ab2) (q (ReplayFast.packedGroup 6 0x1c3268649094a127428b814f08660522017c6fb0c92191c01741498c92191c4d289f30bbe27c2017c9ab0bba26a2016c64b0c92191c25784ab225600bc01680c90ea20c6c0c081490bb2149427d8b77170216f44fc85db13f505260c08149095612bc895802d0ea20c6c017855f094a1274121819f07a20fcc44b817f13c5078e3bd8548833f090c0c08007005a0324297810d095612bc8958751063600bc2af864d0c96191c252849d07a20fcc0cf89e313d2279c4f2846d0b7a170429084d10c5a22bc3bc81150d9e25e413e81f6833f0604016912b005e1d440a4824303c6067c06483bf16e613dc5fd838100062a7a0f1c4ab095e0c6c2af864b094a2f345ec85bd07a2078c5e542438302001c01680c90a5e05243a8802f0abe44ac326864b0c8e12ac252849d07a20fcc1218bcd17962f641df85bd144e28bc50e84d30b2e22fc4c5812f21c5090e895802f005a1d440a48181033e1cc427b824307020bdc4c2419f895612bc18d8651033e1cc427b824398120bdc5e8419f8ca2157c25584a5093a0f441f9824317f61d640cf4243893a12ac1f984f70a461c944ed4181805a03243a8912b03021494121865107ed149639884fb0e71090e01680c9056a0ab40c08243095612bc89587510636192432385250bd226ac2ed89a88a4b0fdc1c0802d0192060429243f7805a03241fb84f309f62dea1fbc02d019206041fb452f8c9a191c15f82ad033606641c0853a83c70efc4f34181856a0ab40c0419f877e278a0c0c24101090526895802d0192193432482bf056a05240c0851b02ee21140648b69175212bc25584a5093a13dc5db8381000629320c0c149030212d4895802d01922da43248647033e2efc2ff83270ca213dc5db419f819213ec5b44181805a03243268649057e0ad428a8517069605da0a4d12b005a1d445da80c916d22ea425584af0636001c3268647093a0afc15683cb09ee13ec5db8bbf0a760e042ad819917620fcc5de83e5025e194a016d12b0302067c5db802d071e29ea016d12b033e06045db8149005907062de8598829300bc895819f163606045db855f0c9a191c15d82b509ee148c5b48149021e0c9c0f18b8b03a6256c290895e833f00bc29784c5033e070417582ef06560cbc17883dd0662144420b82cb02aa1bcc37782270d921c5c2db866f164d0706252912b095600bc2af83d10a5e13140cf800703021a540ac8511029e052419684170d0a0efc295869f038203fc0e989bb0bd22e9a34ac181094a44ac255802f0abe0f4429784c5033e12d425c864d0c92146c193810f23460aec2af82b503c6192c0e0869509e630245fd8c13123a2e7234ac64b180e303c610891d174d1a165fd84f3180d07060e08b2c833f00bc0038181057e0ab40cf837b05d60bbc195832f05e20f74198841705961bbc38b85b717f613dc5b9452f800e060415f82ad0a5e0e3c0cf819b06f60bbc097865b811e046a297c02f0a5e193432485170a2a0d2c19882bf056a05dc279865b05960b3c17883bf05d6301c193810e8cb7196c01786490c9a145428b81590a5e0ad41a582bf02ee13cc37986ef0d421c5c07f81d3174e2e5c1df8a05021d196e01786490c9a145419885170a5e0ad41a582bf02ee13cc15d82ad164e44c41df810f059e0c9c37782ef0e2e27f2297c1810c92193428a8331005e2fec1df82cf0dde1c5c017818117f6192432685150a2e056419880070abe44ac15f82ad07660f7417782ed06f60bc40cf838f119d083e1bd88448303193432383790a7500be01781810a5e196c1bc820e8cc30bc437c465b805e060406484fb16fd16be08f815901f514be01781810ca2083e2798c10830306042ec8898830344ac0c086490c9a130428a83270bb20ad415682430bcd00be3268647005e180c10783f70a760e041bc8525955a000c5ed43f7970e13dc60a420fa25606061c78660805f30743268647005e2dfc27b8c110a760e041bc8aa900062f52017c0c9021e052419382eb05e200ba0a4c0070c9a1924323851b0a2a053c25a8600821f001c32686490c8e17fc42384b5226900be064912b17760cac19782ef0662105c1ee82cb17fe447c377400794e600bc1fb80070982223c6084007805e14948958007021e29cc325864703020524297865b16f6304c10785b117f60f741df83b30e22440c87985af01f5196e0a4802f000e192432382b509ee13cc5c08b87228a291c30045af8302043c003852522560524297864d0c920afc15d82b5055a05640ae851b06620d2c16783bf146514be8d18bbc829300bc292912b14e6052453d8bb6829306041fb84b9005e14948958007021e29cc2978b7b1812083c2de855f0c96192432384ab094a13ec60a85ff082e2fec1e883bf125a14ac0a4869f01f514be2af83f7097200bc292912b0c96191c25584a509ee2ddc2de83d116e60efc517852f1259060600383cb005e29cc59684f7162500be292912b000e043c15f82bb056a0ab41c784b702a61964288832d0b5e00bc89d8b31030207062798b388303105c0ab822703822c5c5878b27023a14ac0f686c7039100be2d78525021e001c25b81530a220cb4195837b02b212e432c838f0c96191c0178aa90d0a16c460c818103da24a20c0c11d0cb606045ae468598160dec55482bf05760f74173868503da04740a28b5d0302) (ReplayFast.packedGroup 6 0x1214070421b8436046a016c1690059214e338816b02a5087610e8246805b054c0aa85e90059011e0da804700d5214623c85fb0c6d211e145828502ad209e1478718900334541c08f788f9b132c3ad832d05b2103423b8453074209223d5c32b0eb30cbc203c2eb05de11d4203402d82d200b43ac87ab02151f260bc8152827f05540a98107021604fc12f87c88f57097c3d547c9850e1eae0d982468ef7443c72f413f827e041a3bcc3b50ebb12ac46b475982d200b410f810a87570eac2aa4757825e099a3a8c19702391ce622d824884cf041c13381088e63120431c472584c600c238cc48114a91c0e17b82cc896706340dcc1b9073109860ab826102a5101e20384b28dfb087452785d70b4a196237dc16f0dcf08f40aa46cf82e200d235ac157037304640a98285043206e2358c15702a606e60dc8261048d1abe1e382cc8d5b0ed4353c67b0e351a6e07980f1025e003a34cc0f301da1a5e0c6804a8d2b1c6c1d94685a2420ed2338c3a30a6e06dc2aa43a987521552337c18f023916c631985b08ca7018c160803304da456a328c21d13be175c2d290f48c9b16ac4ef464b84461b9a060c45122fe261c35b8615018208e40af464986860caa06dd18d113d016634b872f00b2036a323c4150bad18f60c785668c5b0d4c16c45e982a60a1c0aa453f8a9e14fa2f3c4b906aa17062a78518800f001c51a44b3800e18f2161c0072299092600384b2848f001c16141e9848e0a9412441e783d20abc0f345b781420ab22ccc3e505c916262aa81b70acb059c0a9452f800e054c08c811d02ce08641614525882e0d64197419f833e222a291c0a7104d134e378874c895f15bc1da84ab91f61d32252c8a50769127636481c6887325341664433882e21521fbc06300610e3e1e181d512cd0e26141863085ff0f7442442bf905a21f405289ae8577079408542b58f9a214c0548850855b018c00842438e5a46a426e88d90b39082e47d83b4833f272c05288428303109c1da417fa2921c9a0a4d0ff038903262ee8876810f0d1419540858de20b32016c169020d00a62c7862e804b04bc00a40078c9a192425784a5000e00b401282f1010a03245f1808702922fcc01485150a2e05c40a7835703021f240bf88b70bbe1ad2014c0c9005a05245f9808517c6009432586490c8e12ac25284c309822eb45f58bdf07a20efc0cf8029099e28b42ee8a2e8053193432480290bba28a20cfc0c9005a130c5d684c117d62f7c1df84a509560f440a4849d086602145f180250c9a192c51284cf1445052617f8087805a03240a4808717e5052601680c909f62dba064c20b09fa032427c8b86819300b43248647094a12742c4819f004a032417882ed02920e143268649096a459428b8703118d082e1c78085057e0aec0cf90e9028a032401282f10aca0bb20cfc0c9004a0bc400382ed029212bc016849d0716011c463417f85e2192c32486fd09a6133c46841498d4e0092064c4fd029205fc32880c909ea2dea0bfc02d095e12741c391b90711052606482bf05760ad415684fd0d59021601282f113190096326864b010a130c1058024805f076407e4025804a00b45f1802f09fa2dda087c15d22cd02160128085021e2ddc01684fd17c5043e326864b0c9212e4275811f021e46540a091650a2e0cc40ac8149232645e20a4d19514ad043e8c58331010a090c50184b90c9a192c275811f005a192428b81590292043c8c984fd164505265d684fd16d1043e8c98b12810b00b43268649095e129401784b90a2e14540b88356805f00940168be309f20bfc6074025805a001c326864b0c92191c25784a5099a0094042838f0d32043c0a48975005e067c1ab8515096a16c42d983dd21c605fc5f98c07177e29fc1df8335059644841d9419f805e02140a4802d004a1a6408780c9071e1334326864b0c92191c261851702b206040bf8ba71672074c489877683030e3c064802d000e12bc24e82bf057605148748180805f02140a48975005a009434c810f01920e3c25784a5033e0d5c26184b70aae3074183802e833f1334003864d0c9619243238515232212d460e85b321c605fa0a4c085005a1a640878934810b00940168149033e2dbc042802d09f62fca0cfc0250292021427c84fd170d052615a82ad0481009601282ff02910606183818d07160baa0a4c025005a021e15a82ad0ce100960128181010e001c27e8b8721d2064c5b18001155900960c0802d004a3052043c02d033e06045f98bdf005a2eb417f8b6f010e052459184390de61a843648b93005a192432383f7044e052c30080ff0ab2074c5f54439805a193432482cb059a0cc41df851509822faa1fbc02d0c9619240e3910103962fac26085590b0d0bfe01684a5093a10d4087419f830200b45f98bef0c062fac2de82ff005a193432484c30a2e14541a98159000e05e415f82b5044e053c5b78177029a1abc3588b930e5a43fc26e81c7023e283a0bfc17f033d090e003864d0c8e0afc156819b03320e1429d419f8eae1bec4654181927200b42ec84390bcd05fe326864b0c9205fc37d85dd13a2275426888a882ff1924466817f09a223242ef88a282ff192c3248a430bbe27220a4c64d0c9213144d04087805a193432484af094a0d5c4598086805f130c003864d0c92052428b814f005d052626185d9005a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bd43ce855b0ba60aac15982bd14622c0c2ec8a5301e6038c25380f115e20f4419a8785135a27fc3d2882b10f61f14500824f08d6106420184fd00b11e764f3860701de1e4c57a890f160612b415c80f30f3a2c1c2e990f5096e2bf4261850f0b7a2bc419a88e90f4e006c417479d93ce18243c989fd15e91e4e3c9832c8f370c6c008479393ce243c58182b905660af4155833106862bc43c282cf0dde1c5c3c98ae90f32156c5188b07065e0ecc1f28af306f213dc57f47998c0e18243cbc50d11711e4e197815702aa144c3c6c6070c0a156c38c40bf93ce02fc3c68ae9065e055c0aa832d0a26181429c89a08f1b02fc57184f715fe27ec197478585720acc15e82ab077e28c220ec4b9083902fe57a80bf09fa2ba220ec54f21ea27cc2f78514817f2bd405f815501de2b8c20e8afd057203cc15e816b15c2051409083210fda00743c9441d866a267c57840bf95ea279c05f89fd122902fe15c84ad13ce243c2e980ed01de2c1c3cd8af515c600645818a53093e038c15580f115da08140fa80bf0c76147c3c2841d0f5e204c3e984030b7a11ac57e854f21ea20442f7873b088a205220ec2ab0bb20ae415982bd088e1e3420e8a308f1b2bb415c84ad0ba62c1c4278b028f0b03cc25884a70f321e741ab85bd09862bf42a784e9060a223205fc2b9095a279c48785d301da03bc58381471606176407982b3057a0aac3028a31083210743f887970f1a1e143ce879f049e09dc2c8823b109202fc36a47f1828e294c07680e301de03c442787af102620343e9880b0806144c02c824d0fe1213e0a38a530036213c0b5877d15c1213e00d80ed01c6238c42789d511bd1e6e0778ae313ce0ae407982ab132a181448a8b0715da08140fa879b12fa203c289801b11c126560a38af513ce27f44cb82b9095a279c48785d3160e2b8c58182ab15da08140fa899521ea16f457e499781da03bc5838ae313ce17642f789a915da07d44cb897710c6203c12e845104ee08ec2a386d78dae1dca4fec63309ea2bfa4fdc3791119279e4f38ae913f627f40c9818f1506000457149fd95fe13cc58549fb93ce055c57449f98cb218da4f9c54f0a7927c61c0832e93df06bc2a4473b835e0e7439d49a38806268a4f4c34b0659279e27d8b0a93cb03bc079803093c700f454149db831e046202cc27700b1275613b824f0b7e016602c86d5047522360028af2817f1a4405f40c9819217942ef888c8193032443749d1a2fe18524c2c71d231e26124ddc497231e017a1c4c473071126ae06886d081ab03541ce81af0dca0a8c05c91bb113d03560d780d4908706bc201821504ba26ac06ac0d501a60a8c2e291bb108526ae12e8451073a06bc20182150dca125c068918f07c602d404c427b81da21bc077828304f61aac2d48976931346ec2e284011311262e25680ed04220834426885f0afe192a495c4ad057203b43bf87730c5e163c2e9855f0af6262a2d3c4ad093e0ae415585a70baa24ac2e9498181da03bc139827910c620262d486aa8c2708440d582a3101217144c0454b81da03bc05285a90d5603cc3c8839d049e12b415c80e30b8617544ef894711161814266855f183e184c3b7877123121cbc315854a8b5312b424f82b9055616a42ea892b13bd26a615c82ab0409268624f82ab133318ec31c898d8ab6181a4c5c613111526261cd8985913e260605a8060901306ac40449798afe20d24b6c4e1002d257e07680ef015602a42f287e692b703cc076878f035e21c24abc0ed01de21cc05388248a4703b40778522929b03cc076878f073a0e44438853310d11ec607680ef01e21ec405387b490870f8c05a889e908303cc07180ef01e2208442188410f161ecc41f82290462190410a81af073a0e543a38548911321040528888928f0294228888a8f7303b407780f10f7202943d9417f8c860854201817f0b91251602f865d01c92506104893f9302037249ec0ed01de17ac2ef819e90eb03b407785dd0a47148c43a493b87ca270249cc8b7049124de17582ef126b0bc41ee88b2926324c46de83c11e4924c61df83c31b6524be0ae80fa80fb03a407382cd025a01f2496c18d023124ae3d18636925308842bf85d692470f341e7824892430d0c196491d8326055a48cc2030ea1245e17683a105dd19662ab8658922b156c3044913865a0e7c197490f8ab21864303490d87461552485c07b121302a40e34907859a1bbc38b88fc920b0efc46b490183a223fe07f81c702b2089c0aa48fd87820ed247cc15d221e03fc47bc6770d3923d63248477065923ce0f691148f7703bc07887bb00de1fba476c0f301e20042473c0f301da0132469c0f301e2003a468c0f301da0dec02648cfa20e071a404c89f0d022022466c0850d8d232e37782cc919301bc0368438918f0d2c28d85f50659086e09b821b002d011e1d28046918b087c10b811a918305cc085457389d608842b981e4875b003c00a83ad0cd9152e0d7839d0a951b4610a840301361b4402f48bf88520ed245bc40d080a0bb2459c3b3115f448416648ab86f60caa454c3ab141a1552450c1b70ce20eac175489987020caa44bc1ff023904b633d86f2800f04bc45e88b1025a04240ca8485000d224e231915a911f04bc25f8a0910ef042445e811b0516085c00345c789960422242c21b001e171c01242918522) (ReplayFast.packedGroup 6 0x3cc0768059017602943c8824f0f7203bc2848507056a21f400d816107fe232419c40d5890e00ec0768059017602940798791093e03bc25882ab0a3e0dac43f838b071a0c74173888508da1aac31c863b0ab6181c3cb887d003a0cda05ec0e30176093c8a780c3072a1dcc07291890cba03cc0768059014a1e4424f80ef055602f402e84870036007415a82bf0a26142c0cf87a50c2a27bc2ec80c90a3e18e2061c0f301da016405d80a50f22093c0778397073a0afc3d285070a16067c15a801b018102ee02c82b901e603b407180ef09620af415580f110de1f0c3d080bb01b60a6413d838f0c86100c06184c1121e1e14355828308e603544e3829f099a155428f8255136219c44888659034a00fc07289410d7e02fc0c1810d04090956071805901da21bc07987a101e21f0c13d838f0c86100c14c80bb01de030c260890f0f0a1aac14180d5138e11cc06d8391008202f40d488e50a12067c228872f0ee2185a05ec0e50dca197405e805c818703c43e1827b071e100c3218299017603cc3d080ed10de016407180c3138e06bc1ce89ab01a9030e076886f00b2127c07784b1057a0aac061828304fe1aac48885350aaa032e31c86870c75030e07887c304f60e3c20186430532036c05d80f30f42038c07784b1057a0a7c266855501860e5412a877311ca006c53c80390a0e067c2288616818703c43e1827b071e100c32180db017603cc3d080ed10de016407180ef0352069447289110186142c29a819f135e1aac2288617072e11cc065429f8c861cd42e589cb0ec214241ca81a911c909ee14c80db017603cc3d080f100b212b415c80e304f60a7c52c85d7099a1ea44e386ff12d90a7e02c827b0532036c05d80f30f4203c43e180ed10de038c07784c1121e1e14355863f053e271c0d780d5072a12341fe87731372185c2bd89ca853f13043cf429981b602ec07987a101e21f0c076886f00b2038c077829f0412085410680bf071e25442d486ab08e60a642be857f033e26e422883fd00de185c32f87710036007439788e5057e0e7428589c6853303c43e18215071e082405f84ad0ca1036e07887c3095a157c06d8209042a02fc328838e81b7129c2af80f10f8612b406d806f07aa26e206dc0f30f420a6447281a9017603c43e1805901c6036c249848d08060ffc1c7869104f60a8a06dc0f30f420a64472801b035203c43e180db091e470a06dc0f30f4203c43e1829911ca036c1ff42998abe03cc3d084ad05720acc061819f04aa06ac0d788a3138e1bfc1c7856312a2040608081ea84ab030c0cf845101e61e84076886f093e12c412a89c70a1626bc1cb801d05321974384805d066e00ec01f8041063a24444d8853707150a6607987a10186067c12a89c70a1626bc00e80f10f860ae4159868f0f7e07944a8425588a2190405d80f30f4203c43e180ed10de016425682b901c603bc421839d071e175c13d84cd102e1d143a391890b8a0e543ce8209114602fc32585a9134a1aac20084730e51030e05d80f30f4203c43e185090a26271c4d7801d089e095434780c3053201b44a8429985720acc0f2425581e61e841ce81af093e12c432e870923120f8c19b854900760d9418e851f071626c205dc05905320a6c12c80bb04aa02dc12e88e512a2272c28489c701e61e841ce80f10f8612b403091c30b8a0ff4201874513720e3c2a684cd12511ebe30b839701951ea60d7839d0f511e9e07780f30f16208402c81a9035e1fd428487a48f0b127c155870f0c6d1c7e28388748c1f0e5c00e86e30e0e0cda1e4c0ed00b2243c3658071014e111c3d8855f0af615f4435885b07fa01bc10683c880e3016436587b1121e157c07680ef0caa1aac307857b0afa207c401844107fa083403883c995ba10a41e4871f0e3a227a307c0ed01de1f54141846b01e61e1c25682b901e2148c43a84450c1e1d9c3b78775231218bc2c785d5099a205c3c288228d97243c2af8059095a0ae407980ed01de03c405480ab0f02195435585eb08d209e436587e704a218443b3876f0eea4624317858f0baa133440b87850fc51b2e07680f101de1eb42bd857d0fba1f440388adc83b703b40778059121e195435587e104ee1ee42af80e3045224f411b857b0afa20d4403820d00e2453c36581da8f4b03b4077883f014a221a3cfc70f0f251e76108806101760e523c9c4ad0572175407980f10f0b138c4b64655893e0aac4fc438f80b20e3c4e4419f80b203b4077819e883312b415c82b3094e01bc03681e507aa253a1c7c0ed01de222205fc05901da03bc4bb8861014e202a02cc05914ba279c05f855b071e181a1d3c1d30caa0eca1c7c0f301de00c42898032817f02fc07680ef00b229744f3890f160603cc078809303da00c40ac817315c21df457640bf895a127c1f982ab05660ae415e8a3113ce243c581805914ba02fc5788785126a23b205fc4c306a6198a02cc9e7121e2c0c25682b9056612c425382bd0556006405f879300b20d5c26187990ab628c458385d3071e0e9c16d83d1895a129c1ea43a78962129c1ab83a70e260f441d943a785e2090c18b8afc871f2bb425884a706ae2c0c15c82b307ba0f94579893305da2bf41d38aaf03ca16f41c7405993ce243c25684a700b20f5422542438b7a090a1e8c3c3155d016615c84ad13ce243c07680ef0f26)) (q (ReplayFast.packedGroup 6 0x1ec43c38041012e0e741cd882309c2206204bc0f301de1e1c3f581ab01b6017a020c0f301de1e1c3f581ab042203b43ea82b9095a175c26680e3056600ec02080d1103a03944118645102e1ea43a28747237625ec04b812b01ea075c0f5880281cb127c25884e10a9e1be41c640db81e603bc3c387eb03560ae425685d7099a03c42e287450a9a25b441140d5857212b400e80710bae133402c80f301da03bc07880ab0f9603544b687e281ab03b407880ef00b2007405587ad01e61e040d58211073a205c3a287470b8a25ec02f8001025100a602c801d01920ae425680710bae1334014864b01aa03cc07680ef0f0e1f5441181af073a205c3a285c5007a017a06ac2b9095a007403885d7099a016407980ed01de03c405587810f5a1f8c3eb81af073a205c20087450b8a1b6402f800305f9032607680ef12ae02ac3f240bb803a12b415c80710ba500a600e84ad057203bc014882500e21bfa014c01d00b212b415c80ed01de02ac3f286cb0dfd007602c84ad057203cc077801d10421e2c01481a9035606bc3fa87ed0f4a141405d838f0dfe138c38785d48177007401480ef053a03c43d984030136007401487a7033e03bc079878b03521fd402c8821035e1e94285882d089a0e5c14d82a101da1f84071867f0d0245fc393861508e202ec41840c381a646cc04d40bd8806085452040518f2e0cb2014c0ef01e600743c580ed0fc200f401480ef003a208402c80ed0fc209dc07887b301c60acc25380510bb208a431284c10f0a1aac31f847303b6036a028c029018603bc00e882101da1f8413b80f30f1612b415c80e300be171405e80c9071e174c02885c3121e201c52d824b0545032607780f3003a1e2c06180f10da21eca05ec0ef01e600743c580c300be171407887b3017a1b441c740bd805203bc00e882101da1f8413b80e300a20324151824d04961fd4403850f017a168425b40c981de0074410805901da191431f8a5b0f4a1aac2f78501096d014607880ef003a1ecc104820d101e201c2d480bc8053030c077801d1042016407687e104ee03cc3c580c9090e014406a86ab01ca017c33481610eea00a20b0c0c900a203bc00e8821033e094432080ed0fc209dc07887b3095a0ae4071866b0b8a45fc1518611042a157c2e9838e81cb03b40778059019200740cf8449106a113415f87e101e61e2c256849f0962129c01d8041106203941c5834307a5039600e80ef01da1f84079878b008220c401f87fd00b2035435580c900a2030c410851f0a6e0e240f187a481ab03bc0768059033e032422682bf003a1f84079878b093e0aac06a883101ca00fc3fe85390e3218e42ad879881cb0074077819f019203b4243882104a219043f0827701e21ecc0718941101e16a406dc38f042a24fa06ac0ef003a067c06480ed090e2084128864101861f8413b80f10f6603cc3c580e30082250440785a9071e08544a24051833e03b4077801d0fc203cc3c5882100b2127c15585d90472177c30680bb0d5620c431c8637008219645538b7d03260142064c0ef003a20840cf82510c82030c07687e104ee03c43d980f30f16016407180c90bbe1aac05d8831008211c44a089a3101e16a41c740bb8bb2127c15580ed01de01640cf801d1042177c35586370c72147c25682b90176196442085d70b4243d2064c0ef003a20841288641018603b43f0827701e21ecc02c84ad0572038c30a87670ee21dcc3ba839504120854106880f071e201c2d486ab08e618bc397858f07fa25e42e940c381de007441080ed0fc209dc07887b301e61e2c02c84ad01c612542478397073a0e4415f87a51062142c283819f0fee02ec30a8773072a084410482150fda203c1c784e30df902ee02c849f01da03bc15585d90bbe010e35585330c71007602c80ed01761ee405280c30192010c14a823113020e3c201801d033e251c2a3805d8eda1a0404d401d80b202ec3dc80a5018603240218981071e100c07680ef04f21aac13a8859045e03cc3c8824f093e038c25880db0f4a0e7407282b50a26143c43e801d089e03543a285c50e161cbc02e833706c600ec18e887f0a720e2a06ac0f301da1e441ce849f055627bc28f80d481cb0e7400d815f0d76171403040db893e0aac280853501ab18e488c863a819303cc0768059017602943c880ef0c8a19043d2888b0a0e142443e8039003a2942061c0f301da016405d80a50f22127c07782ab035206940d782b510b21e9428480c30a6a2662061c0f301da016405d80a50f2206bc3d280ef03520ad4285887d003a14240cf8605019229f44ba8b8304662e92021c0ed00b202ec052824f0f72038c07782b3094e010c244848d07f20ff42018401110a220c1c788790b4e262c35583951256176449e857b0c49010e0768059017602943dc80ef0086082410a820d10c60e3c42f85a90d5602f40cf8947127a151c3b887670eea030c23688850b561e4c2a587a4818703cc0768059017602943c880e30e5e0e7431787a50b1e1e4a05ec4ad0566129c2e1857d122a1892021c0f301da016405d80a50f22093c3dc80e301ca0e548a782a30d721c248c48773130e46ec4c480c30c2602f402186e50172227a021c05901760294076884d10f203cc3c8824f09620af424380d50a921e94272855501b6067c30a80c90a6614d4021887e81b7) (ReplayFast.packedGroup 6 0xa402c801d005602a407680f101de02ac3d68215080603cc3c0864301c617ac234827900861f9c22282510c2a1dc43b9872f072a0e5c1ce81a90fb21f8c28582b4808700ac13c801d08d217ac0148059015203b407880ef01561eb410a80f30f02190c25680e30962010c22184410fb21f7428385130fc60ad40d7824d0f520e5426684cf0efe1f5c318862f05a2149c2c8831b0fb60b9c3ef404380b2007401580a901560104234802901da03c407787ad042a100c32180e3092e1c7407680f101de026c3d6404181de03cc0768781072e0e743ec85070fc500ae00e80ed01de016402084c1121e010c05387850d5611a4079878f088e00a43d884030c86038c015860f0856109c602402b803a016402180a701da03bc02084c1121e1e14355846901e61e3c22380290f620854201864310ce01c428582b504b2006c8b5806d10b600ac25b857910d501c607680f30f1e038c438895b0139010e07680ef00b20104260890f0f0a1aac00e87d508d603cc3c3855f00521ec410a84030c86038c0218061104601c414d81a90fe6142c284881b0f5e148a038c0ef01c61ec4079878701da1f54235806110460a0c05d839701321c7c40d4061835e0e7405d404381da03bc3ea80590082130448787850d560a0c00e80f30f0e1ec4014864301c6111422184410186148c40d881f1046144c2c181af0fe6200c12980bc8083016400e80610082029c07784431036110440f80f30f0e010c4118029007a03cc0778787073a06bc25684a700be17143a28817099e0f6c168881880c303cc077801d00b2010405387870086208c1ce81af08d600a43d882150806190c07180ba808703cc077801d00b20104053878708d600a43d882150806190c24f80ed01c60aac06180430fd601c424b872f231e1dc406487f30352018440d8507017e148c3fb85d90bba1b94355827f0c7214d43fc40c9818603bc15c82b30a12148c12b81011005018607980ef0f0e06a400f8060817f030c077850b0a0e1fdc30a852280e3007402c8041014e03bc02187eb01e61e1c01487b1042a190c076839707220e6c40d881d1032142c27287f300e206a4355828301920262021c059003a029c06180f301de1e1c23580290f6208542018643093e03b407182ab017e0e5c1c8881b103a141c29180d10bb2177402140d1814e03bc079878701c61ec423580c3017e0e5c40d85070a46142c3fb80cb80ba1852061c0ef088a110c2918507103502fe0d580bb818626ea04cc0f301de1e1c071848f072e206c28585070fee148c1ca87730c2901060148059003a1ec410a84ad01e603b407784a70f1e1f5402086ab013203241cb839d10ce21c42858507056a181412c801b14fa00ac1a983db10d501060768041109603cc3c78029003a016424f82ab01760e5c1ce894d10ce21c431d86390a0e263205dc7b101da03cc3c781ab01de1f5422382150806190c07182b3094e26143b98747092e108c233854710d2148c31285ef012e21c487a8070812f134440b404181da03cc3c7805901de12c415e804112b606a40d282b510ae142c4338397013202fc29a85548083007407680ef0faa111c079878f005201643d882150806190c07180410d5611a404b88650176032404c8397073a0e44433887110d2142c2838671056a148c42b82590c2a0a04522409980b2007407680ef0d5611a43ea844700521ec432184190131032615984a70bb2189443a40bb81da03cc3c780e3099a139406440978736025a020c01d01da03bc3ea844701e61e3c01480590f620854201864301c6010405d84cd017e03263808870817f127c155854f019502ee07680ef0faa03cc3c780e309620af405d88710aaa253404b40bb81c602761ce8097930a125a020c0ed00b200743d88029093e0aac2458421083e119c232886910da01040388871012e18ec31c8bdd0b5a0144303409781da03bc3ea80f30f1e0854201851f13de26143a3407189620af42998554808303b4232886d0916127c15584cd00821534438854f0c7616b487a4041899a03b42338869084603bc3ea84470f620854201849f0566129c155873d0e7e45fc8a485470b92148c2c786250f2e1c6420e863a8053007402c84ad057203cc07680e301de03c401480a7088e02a43c787b510e601c404b864b0bae1bfc43284cd008221c44ad84010c8a205c3a289890e5e08242348809017d025e038801d00b200a405380ed015221cc22380ef09620af42af84c1121e1e141e486ab0a4611a443a825d0c2e1d9c3ba8097052e256c31884e30a3e155204bc55f0052016400e80a9014e03b443983c90a46097422386170ede46243b3877501de130448787850d5621d4234807101e61e3c25682b9012e0a54317858f0baa133427180410a9a21c204bc55f0052016400e80a9014e03b443983c90a46097422386170ee61dc407784c1121e1e14355863f00e2038c1ca809704fa02fa04bc0ed01e21ed4079878f095a262443284e70df901c600e80590052029c07680a910e603c43da844701de212c038855f0982243c3c283c90d56148c43a825d0c2e1db4340809d10d615fc42d806d15b901c602c801d005202a407880ed014e21cc25682b90ba6175c87a85a50b46024a020c39d073621c427088648053007402c84ad057203cc07780c900e202ec2eb802901aa))) (q (q (ReplayFast.packedGroup 6 0xa6c12a83dd06920e541c48d66872b0de417743899ac20e241da8391882e27a21c7c1d3142d0e2638d86c907110d261188d68856b11e429d425585360d2412a838f056a359a1c7c3b30e221c6c87986c9059e0cc41958379071306b450b8d3e86d7105c19643499ad235fc15ac379065e0cac20b833122460ec214dca8904a63462125c1290226092c0028d23077e3472125c00504950a6629283b0850705643e4424b9a4a348c25c8d1f05ee0b34377873311ae07f60e98d148253044c67d8d0f1a1a0a6409483bf1a0d04a668182311a0a341c27e8cfd12ea089c6708cff084e263c885411383fa092c14d82b5022635b4094821d89fa34c2094c567032235841f88d7d02ca0f1c540821d09f23602089c2b509720d2408983631ada0fc427c84fd1a7604ac09486fd08260bb2089c4b90ace35840bc84b51af204841f882d70dd61a9408981ed05060bba1a4cd1d056b07ac1a484b9056a0d8c1b583f10712048417682f1059a1bac39684f909fa137469d85bb02510e2627e8d3286d735cc6b7812107e20bb4178843903a635021b1cd5f09fa34b21a4c4b912ea159c0c881eb044e05941a4836306d62a9c1f8821d09f236421b5c22702ca0fc416b86f30dde1b2438b9101076a2a3c212821d1a990d8e0b28d67152e0d8c1ee821d09f235aa1b1c22707661c6c36491011a7d0d266b98d1b1ade04846a081d3067303f488186c122010a6e6828d0d0536341a10ec12b02da0874094429b877e340c14d83b50e2243cc33082cc85af292416642d1861e1be215fc3d909420f5a14dc42719c1092e0fe829b0496001415acd1309fa346a151c4f909fa34ea125c24b077e0a644ba8227000a346c68a8ce303a60a862138992853f1ccc34e4299800a33ea125c0051a4507f60fe824b0532358214dc0051a390a4e09082f70871092e0028d1d03fb07f412589e9082e0a4c14d82a1053e0ed4388871b21e61b24167833106560de46b38d2d19d60a761199100849707f414e824a85430efc14c8d66853f0a6469f429d869625d4422856702e20a1c122853704ca146a14dcd0305330de41fd41fd83fa00146898cfb1a4634541df81d313d2105c4c9823319c50a5e0e389930d8e105c3788295a25e0cb20fec00503f90a4e4ba88450ace05c429b88c6850714e42dc41fd82ca12d467d8d231a2a0efc0e981fd03a60efc12b8ce285030564448416d82da1b9a13fc2370852445213ec349049109ee21b801c84f3074c12b41fd9a4e18cc0fe812b0b660f742dd83b304ef12ac2b641fd951207b4423877d02b21b9c0fe824684af08dc214899284ab2a746b0825386f21eaa125c24b09f608c46b5424b9a5a08c61bc8844845f126c21b422986560cbc1988417224907ae1df83c119b5078e20b81d683b70de449b41d786620cb20d7c07b22ce02cc0ac803682cb05940c38152817b03a405e40c1849e03020bfc0e902fd06ae0978484800f1a6c00341a58f9a0caa02cc39f00b1067e1a188f48337062c08c41838d6a047204ec4c30139058625987508257156c4cd41298ab616c2080c18f0a8503962288546803f131400f40e3898a230206dc69b111d0356209864a81a3089432340c988121932061c4c30c5902fe14488508177132c16c40ab86620caa04ec3430cc502662a784ea812f01c46878d0d1186331a038c0fd03a6074466d4059894612a41d082d905ae131c1ea4043887a126421d404184060472015c4570c4900a613285f30c49007e0b98106803b127c07680ef0556016400e802b015202ac02186ab012e0104243848b08ce1f6c00f87e704a218543b79189133203bc07980ed0f02147c29989ef0fc5007e07680ef00b2010c355801d005602ac0548097008210842458487005203c43d6821501e61e0432180e300e217bc3cb84b70fb2143c15a8039003e0cdc0aa870d14ca08bc04c40718566129c03840978566129c2ec895f00e31954312404181da03bc02c80430d5600a400e802b015203c405587ad080603cc3c08643093e038c1558071052609d43e780bb00821f9c30a87710e5e0e741c887e30fb614d43c68638808300a43218059003a00ac05480ab01da03c407787ad080601c414980430d5609cc3e982750f9e02ec05f86bd045e0a5c0798781093e038c15580410e52462404b87d90186027415a40c3803e057a04bc04101da03bc2838513012e1f8a05dc0ed01de0acc2538445088611043f387d90fba1e5c2ba8624812f03bc07980ed0f020af415580970a921f2c28f811502aa066a038c0ed01de016402186ab0052007401580a901e202ac3d6840301e61e04321849f055601c43a380bb056a09340d480bf091e111422187e70fb2141c3f185490a3e1e5c31c40bf8ee603b407180ef092e185402087e6817703bc07980ed0f02038c05d8497072e0e743ec850b0fc502ee07680ef017501c60148059003a00ac05480ed01e203bc05587ad042a03cc3c0864301c6026415a80710177111422187e70a261f62038c05901de03b400e802b0156038c0148643015203cc3c080f10f5a085404c82b500861aac201849f055601c43f3809d8a12143c3f1873b0a3e22e431c4099849a06a41ca40718052016400e802b015203b407880ef01561eb410a840301e61e0432180e304a218541ca8771035e06a439787e3056a0e5c28587d88087) (ReplayFast.packedGroup 6 0x159a292c4c309723c82291c3bf07ad144e008800f05e2047c8c941138982044a287c3c111fa0744353807a87b30f041ec43a180d20e84008450991ee01e2089c5050986044a283c3150491044e08984e38912354a089c5050912044c2618cce822714142448113098614146ac834b09c514161a584e580c60cb427286528227079c08984c31a011406452802e89d70f0416644e783b20f1c03c812d825a0b3a272c4590065138e1e1832d082e0ed43888675220606ba270c3bf0782385a26fc3811b7513561e08228899f05c416044b38276240a01ac031006a11848ad435586aa092224dc6f111f612664fa82cc892f09f4124836f06551256197832b08ea115421b449386ee09f2247c30f0029088e1a5822310890a8e1518d7709f634ba246c8c5048d122e05980ae8913079c0894487a2260eca04bc09719f50cfe3af80368227044c0154165874a063c0b2811d02ae0a14123427d867e09f2242c30d05d911e6131915a88e716f4238c1d912cd11ae2fa846a88db146c01b8265112511ae132862488d313dc69744678e9e235a226c233038d11261198441919a071a0bac17502e2291c1208287023910f631985fe887704dc08d44238de60b321ffc1ed0a590e6e1cd8cdb03a23522038c0fd00e20e6c6a443eb81fa05260a4869c874b063c130422388ee18f436783a50719084e4669100805700ac109822309720fac54e8253108a35ec1b784f709e634c41ff8d808447088c2118d7309ea13f46c4863d1a6d108e25c8aa7046227a46c484f709e634dc6c8818302e225d42fa8418880f1a84364834887ff05c44ba8589118d088e111839b0972101c37986ef0d421b2438b873301fa03fc2b7811f02b2182c08c811b03da10641da81c507fd1066118834b1142146a204c18f0305101e1cd82cf059a0cc417882ed05d60f7420387110765101e881872b01fa03fc2b7811f02b2182c08c86710a350ffe6a0842719cd0fe60e9834887c70f744a142138056088c10983e307d735b427a84fd1af618f469843e39ac235f466a84b9069635e417b82cd0de619ec35081ae87b7350427e8d2887b30bdc1ebc6850599084e01582230426359c66d84b91b0a0bdc6a482d7859a074437984390d920b5a109c02b0446084c1eb8d5f09ea13f46b2863d1a590f5e25c839b07ae0b3421c86f30dde047c3648717023607b410181c5199a24ec6a543d785ee35bc6a28cf1084e0e244c98d33044e25d2109c2c5057e00ac11184b9069627a420b821319a2358c0ec88fd0e220f2688190f30e5603f416684d50ad9084e086839b12aa0f244c983b5095e178c1288711089a185488190f30e561db407e80ff059a15b435481a705ee084a1e4cccd1a8a23f417b88ae8737074c0ec8ccc8713109c119899286c71a7c363834981fa0b5e08f8a3f03890a86388871b22060a6e36489008447088c68284fd19fa18f427a8d0a8447088c54382531a1613dc2798cfd1a2212e40b889750ace061445488c6852b04ec00a42239a0e0a546858d0d198e33fc1118d0f008213dc2798cfd1a2212e4422817112ea19c446342959a0e34346638cff0446343c02081fd031e344427d8cfc8447075468183e51276212438881ed0e56046c482813b1a1107f625a82030c6604ac08d85b307d6137c11185d68057044c01541b789020e3204bc0051a0500ae04b81b7005607f414a8d7b09ea35b214ac295053613d46b984b9054235bc37981210d4201c46a042a189720b3417886f905ae35d41ee8388853735c46c484fd1a6a25d41138cd919e6351c0ec82a0852b001414d425583a6351a0fecd0b025313d4682402b812e06dc094802b04aa35ea015c1fd036e0d2401584f7052900ae27b84b9108a27a41b78417005634cc090852b19961a7c017430b86160fa417643499b1233640ec84b913d2360c20b81210a560a7e34f80fc84ab13dc12a8d30852b34dc12ac4b9108a0dbc015c9e9069625d40b885670b1217a40d0851b118e0ac40154129800a359427b84f31a5a04a46b5424b882e0a520fecd0b09ee13cc67e81291a2106de69081b709ea346a0f5c45308b60cb20dbcd2109ee13cc6898d27025325d40b88567047e231c0db81a0812f025c089c11303d635f2089c3bf078e335204bc255049604a4089829b053e0f741a481fd06c612e41768d8505e2048416686f30dde1a8439980971a910d8e1ee8363097235e409082ed05e2350c0e9843886c70f741b184b905da0bc416686eb0dde1cb438b839b07630484515439b99ae33c41cbc42711f90d8e1768cd305e2076421c830f024235ba0fec3dd1a460bb417882cd0dde1ccc0fe88d70972347a1a4c29f07ba35fc6ba82d70dde33dc38b8180853f0d241b1829f1afa35cc27e8d3712ea089c67a8d49084e07d488a43899ade04842de83b30e261c44396910321e61cac26c80fb059e15a42a2815907110a7e1cb84b91af2048466a81d9005e0a7c46b439789720ecc3898711235219d488190f3059e0cc40d78cd7199a07d447741af83b206ba1cac0b3006d0e26198860b0a350d8e6918d1d07661c4439584b91a3e07f448243499b1e34946bf8cdd07661c4488184b9005e04846c3429b9ac2357c6b3836312ea089c6758d3f035a0a8212ac24b04aa0a6c1bc832f0656101c55383c715010a6e6b383bf1ac1095612581290226)) (q (ReplayFast.packedGroup 6 0x184260812701ee008c26a8359039a0bdc1ec82cd000a105c37586f300060cb487686a109ee166427d8207021e131425a850d1e323c5c21e8f12840f15ec82941cd824e414474784c51e22076447c41a98982008c0308df51bf20bdc30785350dd60d64876800509ee000c2cc8dc51bee333448c8dfa824f0f041df8df881ef130408980610046325c29a84f7000632541c08c28804712e4011405f9fa235242a48f7a804701840e682070782032c17b82cd0dd61bb437986ef21da1cb4332867b0e2e000c002829907be0f8405a910f00ee23f4106841701360cb434183310cba1a3401380230352017c1ce84db01ee049a14cc29905c90f8672f8e730a92339a1ebc0c504c5032e00180051f9a032c6a24207800600146ec8ccd0a9237120e6c0610226000c00280eb98d231ec2a48c28819715247bb4061898a018410385a10196130406384c31e4a24c40ea8e4b0466443c0e386750d81031e2618db280c312e42d0820701960b1408984c1057e24c4114800306b2177417b82cd07ae1bac37686f3082e43b433286890cf613dc19682e506620d1c286850307be0f8406384df0c2e08cc05a841b221e008c0568077107220dc0e680eb0c82018230bcce10702395226fc4df198d1776684838109ee3d2a2d0c0cb040e044c2d081131876044c26a800318460e0427b8c60840f12e4103444783aa098e05a8804818b0314131826d02a90b4e040811a840f13140658447040e032c2ee82d309863bda169c005019612d431981e70c2e18bc31683c303aa000c31b82d3221e095c363874d0cea071c0e288d70ade15b4388822703da182c2dd83b3076a0f7420b85b50c0e3d6231bce450a923382316c0030c5918ce263862f800618ba318cdad0a92331a317cee30a9234022eec0cb022616862618c56840f081c2ee84cb0006355400285a08bbb130c7904447898a111a275c3c10bb9111e22382c5019613ac17b84c112620b3437983d70cf61b240018005082e0cb4288862f1b5e3c0c0ea910f1c8d18be30b8155044e071c0ea862d9a1a152477746179b5a1524292c003198d13ae77f84bb8006001468485491dd5111e0658113000600142628c531846152462842d5898a1492103ceff09963f720adc1d30466057446740cb8972081c16a80cb000a13dc001815d11f61bc407a84c103ce130c15f815b03a2224407f81ed0d3a43fc0e3844707860ed446e84170a220cb2223c2331daa28e43a88cf4885b3ed46c2875121b5056e0ad81d30efa03fc0f6869d21fe071c1198da30c1e381c6e38751199d056e7048e3519b638ec33980ab870202aa065c4b9040e0b5447d86f10cf2044c26084fb09860afc2168233088e074c88086c122061cac07f80fd02b612ec1e183b300f201ec2b783df042202e406544bb9882183c6224447988e330c2758ca4885b03d40f38113063a30e40e88c4f07860ecc03d83b507c2111c20b842d065a1c8c286876701ca25a216ac6c70d3e001416a815d125e12ec07f811f0466074c0e881c903da046c287c4c11ba50b5600286c702260b5411984c1038e44040e88c4689771a7c0ae80ff03a60744228c4c11b4d0b560898c390afe3122103c4c3000a044c22882d5040e143c0e8800311f61bc433c80f50976157c1e1893b03ce0afc887807b076a32246338c2718fa029c02084d50092217225dc1d10976443c1e0861389823f8225dcc870976320c63e84eb85ee13aa287c8fb0de2376c2608de7077e4682222c2e10765081e2618206849b074c0e88de6840f00143a686c70d3e044c30981d10afe16ac07f81c7038a3d7459d8b3f18ce081c260824d034e08dc11683c1016a3da48a7856f0a1e45fc22286148c27370c1b181d30c2313046f342d589720b522bcc3c3221d0b5622884c30af10b4e47d83b50766105c19682d505a60b844a945ef9ba6152466d457981ea044c25a85790abe074c2d881e7057e151c33c86f111f61d3c2f7860f0bf60f0c49d807b076a15b41d9910f014e16ec1ee8ca710ba022c2da45fb800600142fd460f877e1c0a2f7c003000a17ba2bcc003098215e42f585a68af3336c2a485788bdf18342f585ee8c1b373c2a48cd68bf7333c2a48dc68bdf16846aa44518986130425c85ef0bf6114473a46058afe3d72228c1d1063a0a6c2be82a10e9e19e475183c30ade0ed41d9807b0bc2114407283e10ece1c8c21645fb83a20f042f58e7d05ee0a4c1668e5d0de215fa2f7cd9b1b46369c2f78d96810b02142d845ef877e16c417b80848bd70f0414d82a104971bcc12588fc8bbb0efc6f345cb91f60a842bf8f648b93063c02045c58d161b1a226c1d5089911061e384408b8712e473e444183aa11022d9c4b908db0d2c422817112ea159c338846c8b63074c2d445ad800a3bb22d5c1d101f916a634f86c711fd169e0028d590a923e2a2d2c003000a345a14dc6a10535168e119849c8b432ecc0dc8f8688f7014c23d84368b230e0448e8193065e17ec2a14289851209122c7c4c1097242022c1cfe51d4e08cc814457f83a20d8a2bec6c70d3e24020b2c165031e086608e8219023115ee1c08d231b1e07f46c84113898a044a2bcc0051ba5044e00181128ac73a044808e928a9b072c07e454b812a015400845498d3206e60c681b91291151e35086c911fd151608f800e8a6b0efc1144527831a) (q (ReplayFast.packedGroup 6 0xc40ba84fd084e0ed400288fb0c0905d6018802b0b1e017627e8e74806303d42d3855f0ac60afc0f383c30b1e074401580231fb23a6c11988f9000644044a78c9f000a3544363805d0cf205d4031807b016600c22d3c58f0056008c2608fe109fa41c22c7c56303a215f433c829b0e9e0a842c783c300f201ec1da83b30ade15b41ef82150bc218da2c7c4c30056000c26085a68ac7158c01580230986376c27e8e008ac7130c01585fa85e713047c5422b89823a8a0fbc4c30b1d01762618f828057017401582f305ee158c2f783c703aa0b3437986ef0cf61b24399807b00f2071c0e288d70ade13ec104822b03ee03922f7c023098a13f46db45cba1e6183a2b1c02b00ba008c27e84bb898a130479e42f38056017401184fd05e5081e262820688cb131426084b91e990e7672784bf1d7100ae02e839d004600ac27e81d11d6e08cc31880e9078e44041f0c3c90d8103a626090b681cf039c0748074873b00ac02e802302ff13f470e402b80ba05fc0e883c100560bdc16686f305eb1a84364825d81fe052c0e3402b80ba13f402e817f03a20f0426082c5057e03d40f384b900463ae411988f9129e000c0028cb500563e8403181750e4a00d20bfc4b909820174011817f04ba0efc0e983c90d82440427e82331b3d097627e8e2282ff19441df81d30c820e246d1405d87c201740bf825d05ea0e7429a4445898a1304781439d85ee0f1c0ea82cd0de61bbc33d86c90e6601ec03c81c5038e235c2b784f901ca09cc10481f78ece1b3400281f685eb0bd426083e103a2097417b805d200a0b5c1e3829285eb130412e82f700ba0f84042800507390b5e8028f63078e0b5a12ec05d098a12e47a184b902fe01741f0864d20020f1c0e885b1053619e4378874f00f601e4166856f0ada0bd410a809b0cfe45fc27c80e482ff017401184c51e6e13040bf82f700ba0f8401181d104ba3fec1e382cd05261bc42bf8f6084bb0bdc12e8085878e021212ec023216d05fe02e80230c6101761f083c104ba05fc17b82cd0de61bbc33d86a10d921c5c39988fd076613e421383df098a130422281d500f601e40e28a1901ca082402e44458ac6395a0bfc25d07c2131425c844502fe3bfc73e8181000a172a0bfc4b9098a05fc25d44458972130426283e107823d34211900c888723ec1b1442385421114211425d87c20f04011844305ee0b3437986ef0cf61b2438b873311fa1314260846503aa01ec0e281c71432097413985ed0152039436b823a88cb3fec2118f3c88870f8401186450c1a05fc179c4c50c9505fe0ea83c105360a84211857d0de61d3c49d88fd07660bcc33c82cf0ada1194221817f00f10f862f78003000a0f82326c4c10972433a318c4b9216517be2f786310c9a13046f38d970c1e44840c0464d8046377a318c5ef0972378a306c4b91fed17be30685ef0c1e1bc42d880050006131431845ef8006001426085ee8c1b194432686530302000c00288fb0c1a16c425f86308ca712e46d14651898212e471a464d8046131432686510c1e1bc42d88db68ca3008c323464d80461902325c4b91e71191e2608e228c8b12e426090be8c8312e470f4181877e0602096c12d221d18e60028ee688470f0414d84228c2f13147244061898a130c72540558982130c792402380c2131402a80230a1b130c78f406180aa008c03083d9898a3c3a030c0610c2e015401183d905ee13147288233088236e21ecc4c500aa008c103c4b91e85018601180611f96008c1ec80618046018410384cb1fb6137e00180050a19081e02a80230006001431c406189be185c011806105ee001400183e1078e075416686f30cf6443c10346399dfa3ba4089c5491a0d018626f80550046018426282c50c2e157c02a8023022639440628db9057e079c05a83c70c5f0754402439d80060e7230bc02300aa14d626084c51e8d141e0028ee880c33bf425f900080ab018408980230a6a32440ae86171d1a37cc08781d9016a1a7c47c86670cf21a2c00183c7004e008403a833100aa0254196832b082e11dc8758239172a350c80f904d06e6004421785068a6b185c0e98061004618bc29a815d01fe1a7487f91010466130c74e462f8c2e074c0308023022618bc0ae877701fe1a7c34e86790de243fc3999101046608d46d083c700f601e4166856f04120bd431bc05d01c918be0e98c43078e313411991010d820f2425c8cbc8c2f008c30b84c12091185e03080230c2e057431780ff0d3a43fc0e382330c671304763462f83a218b62608e2c8c2f044c01185dd898233022d0c4c10972414229ac0230226130c6504061804601847e583d9800600147ba85491a85018626f80230a6a074c0308de11cf600147b1857f0cf2443c1e384c31fb5018629a81d309be008c2d8867900c2000c00283d9221e0f1c261850c8af7130480245358046000c00284c1073914367c285491aa501860118003000a018226fc113004632040018c310a92001463844dba20616aa21ec4b909823b3a1f0cde107b333542a48dcc873b35f47d785492009081e73d806199de15247334023898601840118207053313147844207840e008c0308113098632346f68e87041a07641e188f8841b1304812420780c2008c26181a8839b000c00283e083533f1400180051a7a15247b740f7824224ba011c4b90352) (ReplayFast.packedGroup 6 0x23625a83cb005602341e381d501a604b477e8c5d00e325d40b88070811b130425a83cb0056111429a83c109ea24dc7a78725070a00046864071844e071c36386790de201ec1ca82ce805712d404680e900560efc232873f0d920f2c0388233220213dc0ed8dba80e312d41e580e900560efc232808d09ce0dac038864b0975139e25a83cb08ca17ec0468daf198e2ac41298dbb000236b40c1818b030a13cc6e086fb05f6454225dc0011b851196074802b077e023425a83cb1b6e0dac0e985ef0b46377a015c08d0c8e00ac260846515aa094a232c4f71c7500ae04686470982379c0158ad50002094c6e98e3b0306062c0c284f31c861bec200c24705f707e421d40e9811a12d470e83cb1b721ad431681d301d2378411991010d82440c07f815d188608c4103c4f71c5503a625a83cb1b72074c25c8e290002373439a83f90e9e1cbc5648e2f0f56094c0c18a150ce238ac413860b09e638c430085ff029e0c9c28d408d896a0234119812301d20f0439385e1126e19ec364874d038e0744103837909ee0f2c38c4123878e07540e386c70d8219e4378872b221e01e403d82cd059e15b405c840107261a0a074c08d046603a429a81d10982071c360910301fe05742ee823109ee434a046c08d07821c9c33d86a10d92034c17d84450dca074426885ab01ce443c03d80ff038e04840928123016e08b60af822d167e451a17dc0d30bc21d34393867b05360bec10340d38bc21d34393867b0782034a17dc3c1126e0de41b782c5019617ec393829b096a11942668589079613042d98f4f165e343463180c5000202d477788370e6a060c290872f104e20ea103c3c10976034e0ea8a190ada095c03c807b042a100c31b408d896a0bec046857b078e07541e58efd01a612e41e4900081a712d41e58efd03aa157c2fd86c1038e22ec11b81ed16e234c480480011ec60b5c08e87ab05e20b9c176408d85f60b14273855f078e0754318820701ea07342d8808503ce1bcc3a7867905e20b3c2b680e7221e01e403d82ed01960e4c22783370c86100c381808d0e0e217406986e28c6307541e3855f096a0b1417c83cb0b66079c06280cb04c63172273c2fb0a6a03d40e886bb000213040f385b3018a2ff427386bd0f56060c39a80b5008e1e0c01e87d085f718c40748ff505f2131479b42f983aa0f1c14d85b1010a1bcc3a7867905f20bec167856d221e01e403d844f0d07085404d83370e121a0a39fc71b0de60ed4163c2c707651cbe10183f10e5e1be239ec00119b115861c281930ac2068a173c2e701060fa40088493008d1cee5a882531f591cd62fd80ed0f56060c1bb828c8e5f046c00680928e4f0f042f7472589822cbc77784091e9d1c8e0008ce08e3f0004665471d800233d238cc4c11e9d00ae0158e2286ab0d3c1aa470d83b20f1c09647038abe17ec2448c3089cf13047d7412d866a04b2075c14701ea03ac381806309ce0cc436744e7878e07642739197012a1512381c55f0c891c0666685fb1be106e66a08f73172206e21fcc6a10d920fe237fc3c7221d1bf61e38de08dd713046a446e789823f42372c4c10972403236cc4c119b50e5619883948daf130470b46d189823fba1c1c4c10972429a1bac38306ea0922366c4f509fa15ec2608faf17fa102486946cb95fa094c76646bf8982427a35ec4c1216e40142d98cc08d77130485b85fb1af91ad670e85fb19a91aae19a82ce89a317842bf436b877e17bc0e6c1d30a8d01c62fd84c10972169c11483790d561d3434f82c50196079c1cd80710ada07341e484d10e2225941da850306d507362fd81cd1a66043c2448c328d5734dc354c4f71b111a460ec910e8d1f13047d2468d869606ba342c4c11d251a06260903e8cef15b426889648cd719dc465466989ee40c232fc4c109c119760ec83c88cab3cc42f590328ca31304819464d89823ac2325c1d30c1d00ae56a802b19b5073656681cc858f0f7420b82ed065a0bc419882c6892f2d0c0158d148927124c218842f092d19162448c288c8308cc7f34493865e124c196460f8b4e0d8a306c00119b5181634d82528bf70dec46887aa8bdf1c6c37984988bc30f0424d45a78de223ec0f1c2cf03c60ed2066c1a3032e1d441c280cc872f08dc7f9429383d624e20e6c02b19ad032e0f588b707a500ae455837b0eb1008e262802b01963c3c065802b00463c347248db10982130c25c8f151e123c440d4860e8197032c01580232072130425c9049208a0734261901e839b37cc0ec83c705ee0a4c16686ef00061ccc46b84f5208e3dd46a18919209506a63778717072d032e01580230196130c80e84fd0351032e01580230b4e0f0426084b90bc2032c17b82cd0dde1c5c1cb84fd0399032e25c802b09fa032a2f0c3c1207640fc17b860f03b21bbc14984390e2e3dcc08f893b0236080c82045a78056008c6f884c1097237e46fa860f0dde1c5c0c08d988457130c1154563898612e4702450d898241c2018c3c3076900ae2628563006200ac286458f86620b022b1c0310056008c2b181750986131427e8ef682eb130c0ba4563806200ac01184c302ea131402a8e4b0982109c4988db3076a075438889930cea089c887897518ad05d62628f1c8063130c0ba80310056008c26fcfdb09fa41aa0bac4c30056137c018c4c30ac6169c1e1858f0056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b441c484c12129017e0e886bf1fd20f1c1e4805e81a70744015802301a60f042f580eb8afa0a8433c88fd221e109c0388ca881a7074401580230d7e0f1c17c8071025a32aa065c02b0046032c069831d01d6131477c84c10466048c79840eb898a008c01580cb01a60f0416284c10b66079c15f865518b2031422340d3878200ac01180d3098a3ca477c84c1071203a60ea8f3081a7131401580231e52130479881d5025a01c462c40cb898a3caa060c6c10e56235a04fc0011acd02160008d5e80bf1b0414e402b8056017c6cc802b00be37cc2608127126e2aec0428df10e020de46fb84f7000237646e281830e6a0614279818b1bfa1bec1738247011b07e404f8092810b017c0158abb1be61304093808d1bf224dc1ac84b91bea109c0c084f50e2a1c446fb864f07920e14192839b09fa0cd40008dd9187e05946e2405f80be00ac04284b91d1d0216015805f1d1a0f0404680c11d1617ec34281d9020a1784090874d1cbe235c04240c18056017c74683c1011a1a140ec81050bc213d4090874d1d22397c46b80cd010b034c74a405f80be03a41e0808d01ea00ac16285a10abe076408281e7057e1c9c2f0867b0d421d3403d8079221e459c50c856d017202dc10881a70806026c33f917f0d6e030430a815f129e17640a381e880bf03a41e0808d0056133402f80eb0076034c39385e1126e19ec350874d087a0de404284c10196076408291671432235c08f81590c16111420c81188197414c27b86e6810b0b14065803b01a602340158735098216cc22282d7018a2e7c64b80850305111682c8691193110f607580e907820234015805f0076034c49b83590bc21d3421e842709ea23f438a87110c9e43cc19282cd066a0bc417683ef0106023c08d811d023e04141d084fd031e1b9a1d0cc9507420e2a21ec68120820b5e0ec88d681d7017c07483c1011a00ac07585fb0dd6034c0ec85e11a961d3446b40eb80be023407a802b01d60b5c21e86eb09821c34322443d80be00ac06683d989ea13f47e7404987f61cbc024804085af00ac6a08fc9019a06e627b903c81d7017c086808d005615240dc80eb0dd5017e07483c1011a00ac02f84c11ef6076439383c90cf61c4488788fd030231a420b89e91ee5017e00080e900560b5c02f83d91eb613f47b943d981d202340158121020a1b9c27e868087af0fc40d142d7811a00ac2fd84970dd60484082405f828e023401582d71ee6130402f80eb8e1a03aa16bc0e9011a00ac09081050dd61a042b084c1042b13d482940e9805608540158b95011a03d416284c120920afc1e381d905ae094c82380e909ee3f2a16bc02b20720b5c1cec4fd1f95034e25a83f10e5e080c06942d7811a00ac260904920721c3464881d9078e05c416b8f750c7a0cce27a904685af03d416281210002465c2c784e2842b12e48224105811a00bc350872681d313042d981e707ae324205ec23f0c750236015808d098a36c2046c02b0c2e131401583d90782130478a893706b202347868427030213d427e87151e263bd43278385064a33fc19a800118aa18f4770408d80560f6426083c1126e0b1415f8b150bf60de467f8f1309ee3bd400085b31dc2315406281830e6a021605a80470fba00f43c4402b805602146d084c51b26194c22883bf03a617bc35083f901fa04846ca4085805602340e8808507821c9c2f084d10cf61a84364829b0e9a039c03d80790b5603fc0e381c5049e08240d38273017a10f42e1856d0ade043c32180c1229d02f63a6812115ca02f42b684c11cd902160158af9010a39ec27b8ec504a613f475b4085805612e476180e9078e02340e8808505360bc43a786f911ae3b22074c02b0c65023601582c5011a0f0439385e1126e19ec364874d01d2157c0ea88bb14320afc03c81c70ada08541398403020a0b5c19984fd0b850cce015808d078224dc074855f03aa17843a68a19058a0afc393867b00f21b240e3856d042a22ec1398403020a16ec0f68905066609447414333811a03a40ea85e10e9a0f0449b87270d9222ec0e3856d0056157c50c82c5057e19ec03c821504e6100c08284fd05af16ec0f6802b05ae0e742e184f709721b2a16bc74d005612d4482825107963962128c4b507e216d2082c22704a2051c0ab8155020a076c11d85d90bbe25ac14785390e61076e47586d4820b04140f340e9805612d41e584c11cad023601584c51ca100ae015808d01d2076c0e982d7084e0dac1df852b07121a7c363836301fa07140888dc285af023401584fd1bc213d47158ac90ac2335400084091b990a461f8812a83b7023401584fd03b613146d741db81d2076c1df802b03021c44879808d09ea0b3c19a84b5052200041e58ab11b7630ec0b28dac85230f2c66385611b75076e04684c51b7103a6046802b09ea03a427e861081d303a42b086d90002143c0c784c115aa060a074c4c11c75023601584fd0119034e14885b8811b12e4260808d03a203a41e380d303b640041e486c111760ccc7b182d707f20bc43a786f911ae401a199c12103ea10e4330900683b703a41e3808d03a200ac2a385b10de61d3c33c82cf0ade15b403c807b0666100c10a809b016e13e44e8867e81d3023426080e90af61b9439384d10d423da409085aa81d302340e884c10056151c39386cd09ea000486985611af9) (ReplayFast.packedGroup 6 0x31c47d783c700e119362688b371e0e10247a945e782e2179a323cb55027e3d9215dc13f02d60acc15c82ba8c8b038c085810902d604c464144978a9e125a321c643201213cc801464389f613dc86b46418c823fd427c90088c8313ec27e90ba86ab05cc1aa82c08c6f3ffc2798ff88c672d3409f8ee68c2f34342328d228c1b3c0c2328f688bcb0efc88086c90bdd168e27a84f31d81136e1df85ee89330efc24c44498396038a222cdd308ca36f220ccd9308ca3652109c12109b5017e22286f905e2010420c805f005612dc2ad8557089208dc10985a30bf619140e881c70d8e1b043789103059a16ac1e38121061e433a2d1c2c5057e190c30681d10a8e1bcc27c82cd078e42da109cdcd1f5e0f1c109444985e23ecc71890d903a20f1c21c8121061e4342222c6f905e2010420c805f1b42399c0e886591d8e0f1c21c8121061e3b0a20cc05f005612dc2ad855708320fec37c804105e2111413c84410c66138c27c8e22888b0bc422284490bf619040e887270d9200042a381c7046634ea224c0f503ce0b1415f80430c6e07441e0872712c619ec364890a888b0bc430b4279877e09e220cc02b096e155c2ad805f0df2010417884490b4610640e887270bca1b242a38e81046a071a20cc4190889168e1788edd077e074c21c8121061e3b4a224cd951cda179473844459b3e369c21283bf03a6264c1da82350e36151c6cb411183a21c9c35086c90b5604440e2444183a20f0412b405f80be00ac16286f905e2111425b855b0aae0afc2d18449046e1104321831d0bf6191411b8001024635f2322c00119a91106015864508822ff409f8f468c8b2b2409f8db88c87010c11b81e90c1a13ec7fa900508560f1c4dc460d89f23872224c02b1e92301471890d9027e07541e384492011168e0158e511b422be47658ec7027e07541e38e7b059a08d4374449d824642da222c6f905e2017c01584b70ab6155c24e85fb0b46111411b84290a4618341e088fd04ae1c540e58689000243ac68680e3186d111632083c1088a075439382cd0cf61b24377807b038e1c5c05488fc8c83000466f45a38bf6168c20c871d0bcb0f040ea8727059a1b2437781c70e2e1ccc47e85e51431168e0008cf8893b0b1415f8043093a168c11b84290c820f0447e82570e2a072c0ea868921d613e465b80e31e7919062148237005613e45638db71c4604fc1df81e91371168e01586370c823d045f890cb027e07547ff85a30e4d1906015863118363d5c27e813f202d18de71386311c85127601586410c86127431b8e4f15ea04fa24ec6371d7a39e40ea8235093a1c9a321c02b1b26367c5578da7084a04fc1df81e922d2365a320c02b1d82396c585813f0c7713f4742463787821094483413f82d604fa319cdd71ba6148e21485228c630efc457818084f70aac25382b3048a09ea2efc24903060d1c0c2818b065a091c22b816f0a39017e2ee802b0bbe01041fd86f905e212dc2ab86171f66373402f8fae8c2f185c1bc862d0e4e0f0433d82cd0dde1c5c47e88bf082e3f0c4f481d5221e31e2316cdd709e6374230bc61107820b34377871711fa22fc2138fa88c23375c27c8dca8c13075412b45e189ee13ec71f45df8bba00ac25b8557008239147338d951ce239b439381d50d92071c11382351cba05ac0aa45dd805644622e1c40f07a5142628480fc85070a0c07d45b39ef200046a345b1870a16a60008d408b430f040f1458f83a224b44a4811f03da05260a485aa8af700046c045739c6215647164535a02a1564809450f9ffe15647fd450381420052273ce230ab2389a246cdcb091a377a20cc5fb0831138e2fd860c888b00046c8443387823fe421982cf066222ac22244338dde000438b8d35086623f2016ca89005a309225dcab504a5125e16b8131056615cc0844495958e0b5a246cac708123882241c02b08cb1a6c1454451a2323cfa223cde51572094a222c0011a6910f61e08936883300046624403800233b21e5d0c5070a35d21e4c55b20850a3618e828c87071254177428b8eae22c409788bd023604240d8828b09190be61c2899085af28240988876853b2b741298e3e851b2ac46db82531b750846129869b164905a60008a9c82cb00b40b489e4825b00046bd41278002350a024c0011a0d0106397804100920fec241828c820b023c337405f846e1102028c233046e3c1a015c4b5004600ac02f8e111bde367436b865f09720f2c7098db503a6095c1e48e1b0d821c4488083b50302089c20b8e0f0c0e0144304405f8056008c25a82c500be3aac1e0864d1d1212e41e584c103aa3ab472681e7057e0f243608711220223f41138417020a39dc11a8eb50c0e18243cb832d12aa0c8475441058056017c01184b507963934744864d03aa3aac1e085a90bd601c43788ea90d56312a069c00119d5017e015802300be034c25c902e81a7008c02f802b205a0f0425a82c50ca20f2c2608f0b057e079c0ec83c90e2223f40c0841720560cb42d383310a061d3433b91968197000469f405f8056008c02f838301960f1c0ea80d3020a049c11983890245049e25c8fea820b07541e385a9054219e447e818100f602a409140d38972426a02fc02b0046032c0e880d300be0f04082860f0b4e1a7c36385ab038e04841198f5e820b04141e486c10e2244040c08640820b)) (q (ReplayFast.packedGroup 6 0x3bcc11b8429117e1c54388868921e643ac628817112ea17a4122862103d744bc28e40718782075439380710cf6443c628405b80ae02dc14e805a811b162c2c381eb0b85016e6d6802b06d6374c8ac862d0d7a184202bc0b7053a02341e084d100ae016c1638237085222fc12b87150e36075434486c921d607240f6811d0cde13cc0c5802b1e9e31840b88975048a188436882e79142145a163c4d1166e051c326802b087a13d42468f4080b7015c268829d1cb62b8420484f31ca9015e14e805f00560b142ec84b70ab2152415f805700b6079c26883c1087a1c9c33d86c905ce13d420082c70e9a113c0ea88bb0ada07b42c9811d104e25aa227c43d06ee0dbc268802b165e1212200c02b045a0754038910f18b50b9e21e84d100561004173865306de0ddc5958484880310f41ac84d10782109c47e87150e22193c8798325059a0cd417882ed020a3d3c63081d500e10b9e79d8b210811039e4b2852112d5016e2688b330801015e0f384d10782051c72c8e5719c2075421e872700e219ec36480e700f201ec45d81c70412093c0f681f3023a19bc11d8827008e395436a86d312d61e54385863f0b2e1b6c41e84f500ae016c2278336811b02dc015808d0bde1b2c25b82e709e613d456e84e7070612361b78377090b0bec24242e7816e1b2c02f802b053a1adc04685ef05ce12dc2ae81471c7e2b440c184f9091a0e0c1b783770c3e07b408d8137090b177c1f4c3e90909187e11b802b04fe07241ee86c705da1bc417882cb06620c3c18688a10492187c28a46cb811a17bc01584b70ab22b54200c1830df606140c5840085cf00ac204818f074a0aac0ab8ad522b20912046c29d0d9636ec04684f31b81023614e86cb1b76152437d84f51b6e2ac40c187ab030a062c1bb915101c20b9c04646cb9562102235bc02b1b2617bc6d391591b561adc2798da48d6f2abc204460da2b23e92223d159219108b67a091591e7902de116844707820a7402f86cb0c1a02dc76f84f71dd9183636586b7063a00ac26882c70e9a1b347828f01096e1b4477f84f31e0e156430681d512091b4609d86818d02250a366c02b0466048c27b84fb059312dc7a985591e9d0b1e1e086f111f60b1c47e41d783ae0b22365c6cb1cd613dc72e46cb89a2395427b8e468d6f1adc36686cb03a21c9c36481c704663d8427a8f668d9b13443668efb09ea3c02366c4d109fa13dc79d46b78d6e399435fc4f51cd51ade2688e5509a213d4727422d888e194c22383c1053a017c35b86bf0d9602de0e887270cf61a84364910f01ce01ec03c85ab01fe071c0e280b70412069c119822c8d973b7c27e8ee68d7f1adc28f83c10056134435f8f051df6109c47e84b70e2243cc39584f9059a1934178855905da183404181d5052a241477f46bf89a200ac27e823302463cf425b855909f63d0235bc6b71cca13f472e46b789a2393c2f0c4fd1c8d111e35b86bd088e374427b8dc2888f0a7401585e1088e12dc6d785ef09e6379c2ac8dea8bc31af401584f70bc212dc6dd85590bde38ea35ec379065e0cac20b833112fd1ade35b86bd09ee13d46ef46bd9c4213f46f246b78d6e372c27e8dc28d6f0a7402f802b096e147c35b855d0abe1af424684f91bd51af627e84fb09cd1ade2ec85590d6e13f46d785ef1bcd1ade6db84e70bdf0efc1fc85ee817b181c05e85fe8c8f04fc46886468d6b2d6409f424b8e36092a32ad13d21d50f2e1e0837b11560cbc19884170795191e09f816b05560af40d08152853b0a74287c02b09b704fc0b582bb05560acc0aa8749048912ee56c813e8867094c1bc82ab05660cbc0b581550bfa09121aac5f10a390a761aa85fb063a017c14e84bb087a1c9c1bc86c909b610cc00084f31a7234ec0fa8749117634da26dc6c909ee000467989dd1b1512ee14e83550bf61c7c0ccc10d005612dc2fd84fb09ee1cf4129837905560af456e832f033217dc2a1429d86aa0c7414e83c1087a1c9c1bc867b0976120c32a87491cba3da40ea910f00f6319c059834b02e600da25dc4fb09ee120c7358fbf04661d240918fba853b00ac35a835509ee0a7425d8dd0853b13dc27d802b053a18146d287490cae136c71d44499ffa13dc86243cba24623f21aac05f0c8e1adc21e872706aa15dc364802b096e112400083cb1ffa07d488588bb046e143a1e5c4f713ba0f2a224ce7909f63afc76081f50e9222ec75e435589fa13d400085770e4e1b2421e835907821af421388fd0e2a1c4432790f3064a0b3419a82f105da11f41f48449070a2de41aa8c84889334e46138449142d1af673f838519c91ade323805f0d6e389435e85771bbd1af66cf802b096e13ec4ee84e70d771b2426d46b78c8e15dc27a84fd09f237ac6f287491bce0efc0008937070a332a323c6b70c8e15dc2418e651ec213ec1198fa902461d247d246578d92195c119814d8392071c0f681cb023a042c0bc81590299191e2bb84fd09f2017c35b83c10056120c7b68f6b0e923da472e81d503021c44395868311ae191a35bc02b0d6e11946e546b789fa15dc01586b588ca370a355c5f30a3915de01582c5027e05ac2bb82ba8d0b2ad409f4577896e129c258810b13ca0d5c2bb851c8d07250c0a086818106123a33fc435003919de15582b3048a055232fc1d1080d19567b684f31ecd194e1bc843c8ca3) (ReplayFast.packedGroup 6 0xafc1e080491d2e3a4c724842503b2010c4b141358056196488c8dfd1bf20efc49b84f91d160de42798df682233dec8ac8f7e80e327a41a58173067e038a02fc47f0c69015e024805700be044436880708223044427b8fc91eb617ec0008d28822340f42fd85b280e3012402b8071078200ac162804102223f3c7e68fd309e63f548ac8fd1057e16f423282fb1dea079c2e88470822301041e0804900560b1427b84fb209e415482b846505f6456478985d120a6079c15f847280e3376427b8df680bf01241ec8057809200ac16280570782017c07a843d06f201c40888fc91ee6010482086d105f640ec27d904322b2079c15f903f0ba211ca038c43d070a0de403884fd07b63f3400086d11eb501c61e0802b09fa13e47398fd5084e456447e8fd10cba1c4202fc0570092017c0388111887a0de42d8407180be012402b831d087a00041c283da80bf015c024805f005610f41bc8f7308ca3c3202fc049005613f477a84651eb5015e0248dd90d7a014627e8df080930444086807100ae014401580490422017c0fa81791122047c090815902aa054c1438001026a0c742fd81690342154c4fb413580e200ac02880570092044402f81f5112205640aa822702f2048408f8211026a0b2c27a84f3024642ec8ac90b685971a0486641359d8a13d475b405f80be0144108811121aa13d485c85fb02690846024802b00be014408880710ac208440bc811f024200046bc830f0503153c27642118ac204d60008d7e80930144088810d00e2084409a80491e8a17ec27a8f3684230444015805100e2158425b8049086615da088c0570222074407a802b00a201c416282110502399c7d684f509e63e7c7d9915903323ebc0f382bf0ca20314163c3c704c50a0602b81d100e2151c3a7828109e601c4028802b058e45646028264858f0b1c02b81d100e2014401586d104ca2fd41738bfc858f01c4028805f00563004132428180e201440158bf904c9084602b811100560144038851f0422399c39d8f9f0502456427c8fb2850307447d7870d0ca10846337818f03da0a040a9411180560144038811104222c94132c1830316061420486d105f622a4123816f02aa099428b4211805601440388483022105a66bc85fb216501c6038805700a2017c0b4900703ea084477e81d1038a1b0488185ab023e0484340900085071864046421180e201440b4821100b63fd42fd8231800234c2108c05102d22dc4129807100be401c0fa80570c821d2480281d511761b0439582e70d0640020b4c05700a200ac118805700a205a427e84f70c863d14762874904660b1a0b4c07100ae014414185fb02d2094a038c05104221b4402b802b00be014403881d1080e1d3c165900716e24004173900522b2190c129864085cf0f1c46b42cb80ae00ac02880710463074416284fd09ee0a0c1188ec50c8608cc8ac82c6846303d41298231057a129c15982b9095a29c40bb81e107a605743dd88dc850713f40158eb70c82456414142c9818222ea038c07100a208467b1805109ee1cec27e8f9e80e30144108848300e23bf2163c12321a50846028821109060a7677e84fd1e6d0a0e11984fd093907061a5851c833305c44ba89e9069604e62fa851c826b00ac323857682232d4409f8ee880e313dc7a2405b89ea13f4801405780a2016c02b8dcd000233542b08e2b0bf613d470e40578056014402d84b700ae36e402f8e2f00e238ac27a8e1d09e615cc2af855d0df604440cc81ed0236047409c813503162b24123419987f21bcc0e9855f005612dc3be81c502b21b040aa91030bfa03f4196811f0662046c16582f105da0324277411187f21d543a7873703a638ac71485bd0ad6182c088869d21fe07140f6811b023e136426e852105e227b40e0411181fa03fc08f815905ce0462038cac90811016e0288de100a213dc71584fd1c3a2b2412940578056136c0288de100ae06640bf405780a2373427b8e2b0c0a05fa028c05100b601c402b408b87820b142af81d511760afc0f386c7129619e447d808b00f623f4053885c80af014402d8057053a017c08881f500561c9c364910b117600041418237058e17ec2b0822d09ea0b22163cd1122b23432141c02b058e395c72a915909e6396a088c0011a1e17ec2b08f3f09ea3d42028c05b00ae0a7402f811100560a0c0fa84b706d61c9c36489dd221622ec781855900a10dae72382c709ee3952163c43d070a1c8a141cf0509fa3cfc2fd80011a1d05e6141910b044e05540ab815902f203ec3518a1a85071b0c36086a522060a0c50d428d89fa13d46f2405b80b6015c146844f06d6000416384f3090a38842fd8cd8890b158435e8cd2858f000401584b709ce17ec16384e2889f00ac27a84f906d6000422785611c76456471f444f99b60b1e8ac8cde851b016c02b828d03ea113c163848509ee377c2fd871e890b38842fd873c858f0b1c01586bd096e377c11984fb0bca139a227c1f5058e00ac21384fd09f237ac8ac8de703a614ac3638a16858f00ac6cb84fb1b5645646d385e502961df2146c05700be37a40cc84fd1c49016e02b829d00b60b1c6db85fb05190b1e27a8dbb0ac20a360008cc6816f121c4ee405b853a36bc27e8db709ee0a3202bc05b016e015c038c1d10a8e1c9a02bc05b00ae02dc14e8e45078200ac0388eef22b2))) (q (q (ReplayFast.packedGroup 6 0x13e40168021011a02fe6ec8fc91f9e13541c080031a5102360168021085202341e088fd0e2243cc00182cd05ee001419f8f7705123452046c02d087a0082016c4fb04c200b411b8021085200ac2798279078223f412b87150e221c6c0e5868921e61b2400190eb059a072417b81ed011a02fc3a884b719fa125c69940bf8c8a3c02046c02b005a13cc0108279078210a447e871121e60b3417b82370e361b240e481ed0006095c0ea82450e1e0b3c1c983310e2a1a2487581cb09f2098402b82c5050a0cdc26a832d08ee08bc21b843f0942115c22c83f3011a0f9405f427989e60984016802b04f211946d74279850a1342130c02d004200ac220827909f613cc130870f056a37a46f283e504fe07b4001875119950ad6015802d088209e427d84f304c21c3c0108429050a38f41f283b704fe1c440f69103000633640c681170b5e054a130cde7050a38ea122c10d0a5a10b2016c4fb0a5e008411b84290056091427c84f3056a0f0447e82570e2a072c344800321d609840158633090e13541c0802c856b370c3428dac84c3319c0718ede848b14bc01084411b8613e42798dcb1ba2000c66480df832624741c0826101be0912046c08d00ee3cfc15a8c64811b155c3f4808d090914be0028020805b00b467d44e3856a25d44f484570051134603b8dba890f1ad477642b582e20702010c057056a008427d8ddc856b008402b802b090e008402b8def09a20ad4010805704f22b0c70b86591c3205e427143a5831e1372142c66f074a063c142815682f304840bc452b89e640c224ec18d04c21272291c399031a09840a9824502b222b40cd4223844627a215ac021056a015c27c8e0e89c710246e444dd912e14ba144c193123a098414489f2856b0ad4268c02100ae128e2798e14893b0e644a48285850a0912193c0570056121a15ac02100ae128c1df849d068e0cf4268854f056a0cbc1be854f0056385c56182490b9a0c6427442b5864e0ad421b44d180ae384a24ec02100ae1272251c02100ae22fc38890f3225e1276015832d065611dc21b84570a2a153c709402180ae0084238842911fa015c01084dd03d20f0438890f3093a0b3c19884cd00560b1426a832d08ee08bc21b84a308ae147428a89bd037a155429985db137d008602b802b00ee008427c902b08823ca224ec05709a212742384473839611ca26ec23704723f1a24ec3c1085223f438890f3059e0cc4268849d00ae00ac26a832d08ee10dc22b85150a9e113a268c49d0042015c0158077085223f4388872b21e6440c1e082cd059e1374178833109a1137602b84d9088213cc79744d982d240aa268d0f50a9e13b427485190a2a047c2dd81590c1615c407d85691e6101de09f816b0ced008621488fd0e2243cc33a87150cca0f0402b802b059a0b3c26a82f106620cb423b8437094e115c09f851d02b205c426880b50042152c03b44d1991e110462c449d885223f438a86890782015c81782370882095c8758f2d0396038c656448d95e604fc7264487958604fc6da448597c204fc79c447f969204fc77243d397ae0f4a117c453045d11ce0718c7e88e311c484c84fd1fe511c627d84f91fcd113e22790af09ee3fca227c4fb09e63fb221ec0051b890f4e09f8f32866f42f437a8d70845f08bc1e940bf943e20cc05a83370e161dc407285db0bc6288405f89b687073c4c2798f1885970b2c74b433f9efe13cc7bc42659a920e6c46b8d44826b186428a41118b4613e476c40b987821c6c37988fd06420b3a02bc02b00ae12dc09a8049067e02e42ae855f087a0e0c21e83790bf600ac13285b3089e00042798110889f13cc6a64265887a0de4015844f09e62e6c132444f974a099221ec02b087a113c2388b91000209947b94471800213e40b48ba508123dfa227cd4109f2353221ec561079305a4821836b89e640f205cc36b0782015c024802b058a456415f82bb0e4e19ec05c85fb033204141e480011ef63b843488c6887930aec1e4843d221e07645cf8264887b299c13243c9962a0992082cd4919fe1a4461440b98056456439386a10cf6079c2ec83c1096e051c0828f0d207e07640179167221e01ec0d3815904b202e40af81550d7217cc3b7861512d1041639386a10cf610f41ac83c1084e23f427a87150e22193c8798325059a0cc419a82f105da0fbc041810507420004108856120a63c4c0d78c9487433dec77081af18d108461088d48820b152408283a0867f0dac1e4833f00ae01241e48e8b026a3a541b583c10056456415d8e931c92076439385a70cf61a843a68079005e241404a811f091e3a3a1e4c04906d6015c18e85771c920f2427c8e9687931c9c350843d005612dc8ac8e9322ce05640aa81530be6145c29b84f51d210dae024805706d637c42fd8ccd005600046e28abb04c90dae1b58057009200ac1e49159086713e46fe43c99bf218c427a82f11bee0bb42b081051b8a0004666436b8092366209ac02b00ae446402484b70cb204d41b583c105761be439382f10cf60b34377871711fa22fc20b84270792416c78c89e903b2443c64d436b826a1964024802b223237f46fc86610a4505a627a84f920ad04d60159119009204d40b4833f887a012474b8e8b06f20b2e2798e9082d300ac02b8659009204d415d911902d1084667f81af185105a618e81e7058a) (ReplayFast.packedGroup 6 0x8cc1d791591b790ebe1f283bf076613dc38d8dbb0d9207240f687510a49075e010802b22b204e40ee8053004200ac1d784390162077c06783bf223238dc6ea865705ee1c6c37981d7076910e60159119000a375456c82d687bf0cbc2fb853a875f00ac193d1191b7d0a1e1df83b30b961c42055c0030e9602ac6644139805600848ac802b0042014c193800507ca077414383bf00061d2c198832d074e05ac09c8154874f1bec6d68cc70d32066a193c02b03ba0084170d11905c1075e20b81d685c312ec6df4287857636f20eec021005645640ee41e3804200ac8ac41dd8162014c0ee80210056078c1df8de71ba6000c66d84b709ee38ec0cb83810433150c2fb832e83c7014c0f183e503ba00ac12b874b0d42000c198832b0432074c1d380ff04b3182c1ef42199bce336c27b83811c75078e0ee80210056077c11981e322b2033a0f1c3bf22021b2412b41dfa23237a20eec02100564564058808d1ba6008437d805315aa000c66d819b831a0e640a9823f02ce086412340cfa2323902058c00500a7015c1938ddd0872015c1938ddd033636d4010802b00a637243a486571c2e019638d86f3077e078a029c057064e37740928e1913ba13dc70a80010d8e23ec0cd8db500a60ed420b832d065e27a4198838105c230b2029c057064e377411981251c32277427b8e1503ea1b0c00086c70d1646a40cd8db5004200ac1dc83bf1c2e15643d186190b16161412c81df03ba16ec1d78ac319a220a42cd80b10702019431380cf048e18041438052864f066c19342e18056169c16786c70dda1bbc50b910b0cca1c5c0e583b5021602a40ac80268337015c1708ddd033610e627e8e0e87bf056428e419b8042015c01583df1b9209e40cd43df80ae0b846ee81251c32008401589dd0d8e1b042d3910307720efc70b85590f461864709858b02421532170c057004200ac1708e0f033606060e980bf03010b860108057005602340cdd1591c2d058e3ab869b025e22f40b1819a85173cbc139c4f51e5109662c58585039616ec0e291ab0b3904962ee802080fb44647f840778c321472010c02100ee00ac03e8e5b08b239c4585828a80fb116401080771d2e36ac0e880571d6a0f0421f83df05c201f416684390de6049433d86a10d9201e403d80ff038e071404d825904e6052c33e86d3047501f60e882e1059a01f421c86f30cf61a84364854700f201ec07f81c7038a082412c81a704e6052c5c286de887f008403b8dab1d2e0f041d987110cea440c21f4459804201dc02b842d800a3ad2165c2f10b7613ba142c5a70afd01de0108077050a13ec739428580ae008403b8e8905960a140028e5e81b7391c5748e7d05ae397203bc4fb08b2008406d842d004200ac27c80771c9d036e22c802101b610b627c8e7881b7036c0e8842d0782151c38d86f3234111662168459090a008406d84d509e639fc1c0800319c9121606d84d5004200ac279848507020a1400284878006338a242c0771ca9116606d83c103a2095c33d86a10d92071c2f6844191fa1c4421fd0f3059a0bc4122442d81b6008402b802b1cee10b475485eb091910b602b802b084a23f4150848c866f3dac7788b5f027d0a5e23f8f5e84c30f4c7f8424b9fde0aec798424583a216ac03c811f012a005206dc4fb01b5066e0cd824681b7036c0108d9709e6369400282851b29036e02b80211b3902361df81d30a8e095a010c0db011a00841228dfd09ee13f482b904309aa0e040018d4c816f0f9405b4245811a0084015824504c213f412584651e81092e046823309fa008406d824504c213dc14b8123078200ac26a8337070210b432b824a885b000c6884337a1be3d4c38790e107ca0ecc38d86c91476071a14bc02b15ba370471f8e2705ae195c71c86f3052d098604680db0042098427b84fd066e00147d4439187ca0eca19bc0db004213540028fbf07020a260018d2684c300146eb4245811a08cc06d8245078207440e386c70de223ec8d04245811a091401080db09fa13dc1198e3f1c4e0a2471c82610de20a5e00186730156337a130c6c7039207b43a882608513000c66f8197070214fa122c08d0466036c01084fd000a375c7d483c103a20a5a06dc0570042386c1e09037011a00ac06d8f35048a11947ce42458042015c0468e1b028e113c23884d5070208be0008d6a81b708cc0e8838911f2264c84c8391196502360108245011a37ac1e0822f1eda036c7ff81a9059a000c17b8d3b09ea404409d889d2029036e01082451bd608bc7b683c1011a0a24783802b025e036c084801f2022072c64582f70cd6443a144c3c100423f5404681d104ae19ec001910f1a7614146454279877e192a122c245011a09e4010802b0006127403b8d1084f30a1401082790512000c15a83990a46089c34e89b507910ad66c684f51aed0a2671f84f51c4d09e624e802104f20f0412b80030d421b244808d4c84f30084130c00319bd09161228021005608bc03b8ef2848b02340108245004200146eb83c103a2151c05c8fa904af1bcc38d81e2848b00147bf422f800a023205fc5470e35023601080571fe6008402b802b011a01dc79a408d8042015c70d8057206e07442a3871b0de602e42d09098804313ec010402d88ca3c4a010c08d005a008427c84f3017e00b40108285000612746a3408d89e6)) (q (ReplayFast.packedGroup 6 0x72c8878c8882630b5c09889d3056604243a481e4804f009c029831d0466048c054808b078200ac2d380050d8e071c0e581090282008401582c5223202dc7da81d71f81009e116824b00a602a404583c100560a0c7b282f7059a1bb437986ef0cca19ec38b88fd082e0cb44f4833118ce02d4013876b221d0a0e00280a8849708b4010802b2232092c029802109aa0d64054808b07820f940028003107a0ecc59e8d1306621c4c1bf8373065a43b42178599028209241788502849702a4122c0051ed502c642980b1057508b602980210056022c0549119045a0f9441e833102d601dc15d422d8056022c054817981ea001419b40a982f2014c11980a901160f040a6c02b0b4e1acc363814c82f300ac01080a92232022c07a80530782015c130850f16d60b5c7f585a70e9a08b40bc8fee845b00843a4808a82f3075417340b182d6186428b40a980420c7402983c100ae00ac16285a70d8e02a40588179046627740e38123039602dc7cc41799ebe07d450b88bb039602dc7f740b18152014c1e080210b4e1b1c18e805700560b140588233038e048c0e59119216202de2ac82828163008402b802b00f902a602983c10042169c363808b01ea015c01580a9028e11fc0fa88bb22b2092a054c021011603d402b802b22320f4a045c08b016202a402980210bb200ac05b823309fa048c11640b782f202dc04580b10152014c1e0802b1df606a416682f105ee13d477f813b05023c0205bc08b016202a402983c1004200ac0bc824509fa3b9c05b845082f3022c05880a900ae3be4075c4fd1e51022e0158021223203ac05880a900a60f0426a808b03ae3c1400184f71a1e0e047a8408b80a60f0401085a70d8e13540bc810d01d602c4054802b011608cc27b81c703aa0a1c1f28003107a0ecc1988715065a1a2420b90eb05fa0e048ac8616850f44648ac8f54811700840bc80b10152014c77f87a31e060ffc045417981d6008405880a900a60f04015828703ae00140bc428780a60f0401085a70d8e03ac05880a9048a08cc00281c71dd607543d18eee848b001476f41dd87ca3c12075c0b10152015c77c82330042014c1e0802b0b4e1b1c0e381d522b23cc2054c24501d6014c0e880a90042015c0ee802b1fce08cc09191592129091605480530782008412283e5050e06a48cf424580a6074419383c104890a1e01591191ffa08cc091844683bb109c22188fc81d703ac02981d1064e02a41e08021005600140ee83e5048b0ecc459871105e219d412241dd83ba0e2488c8f6a83bb44647d340eb80a6074405483c10042015c015828703ba03aa193c3c10d3e1a7433c88fb21fe01ec48488fc850f3d7c1c48f9083bb02a402981d10782015c0fa8a1711221b1c36481590cf21bc405c910f00f60b3c1ca8ca881d701f41c480cfa232425a054c05303a20f042d382570d3e1b1c33d81c700f602a422040b18162014c06783c103ba0f941d980030e2219d441e833103ae0a1c07580210bb2100427a8335063e063c31e841d18bd0c7e685852718c102c602980cf078207741f28003107a0cc40eb828701d602c40108ee71dd633ec27a8eed03261072143c0cf01d602c40108053078200ac0ee83e5000620f41d983310e2a1c4419686890cea105c14342fd9a16139463042878df6066414382fd184629840c042fda21e43ac0ea82270c060e64686428798a2443c0ea86031ddd077601080cf01d602c401586fb02f2446459980031a1e06060c684dc82f3446477840eb80a60f0421140cf8162008402b80cf01d62c747948ee509ea1bec1d28f2e81d7014c1e0805703a203aa067c02100a60f0402b802b058a17ac0cc8c59018a02d430180ce8163001402983c100ae02c421388fd00021c4438d910321e61b24167890106620cd468184cf18b102c605880530782015c5e28bc11e5207442a3871b0de623f41d982cf059a107c20d839307ea1b8439487210b1a0f9c0bc82fc81630084029802b0bd6446405840cf9e620afc0f3862e8163008402980571e6607d404580ab8c063cc2029c053019e02c40c081dd0156000c010828d09fa370c665889d0e9204c41b340ab83ba02c406780ab00a600842ec802b1b96125470f81d7077e139c25b41dd80a6033c1f281dd0e861c6c0c080b1004200ac27e8dc31b5e45641fc8de683bb02c402980cf07ca02ac0ee4181830200840159159057506060588053019e0f940558287084e1d0c389871121da43cc0c08327063e063c0ab811d044e23ca18fc31f1b9d0c9e27a8e33063f0bdc339831f0b310b8634c81608303014c06780ab01620a1c00184f5004200ac8ac82e103020e9a170cdd31c76271466d428787ca07766e58db70042176401584b709ce0efc1fc8694819f02ac010802b03ba00ac01080cf01ea0b820eec1dd09fa077a067c0ab004200ac06784fd03b9033e010802b22b2008401581df015600840158327019e06040eed1191c4902ae01083af0e9202aa0ebc2f702730f9445940ab875e02c402981d707ca04e40ee80ab06ce10e4143802b088910e60158e351b9e0efc1d986570e350d9e1f28de7050e378a055c3af0162014c0eb83e5027200ac21c84f7087e02ac16b813113a60acc1b340ab9ba60efc055443f9ba22b4416b44399b862ae416b43af8162014c0eb813903ba00840158daf1b5a) (q (ReplayFast.packedGroup 6 0x2e400286c902ce197c24b8e57117607b433784fd01b5059e082802b004a001c05881250782052c25b816101721b24350800509fa3974480850f1c89058675f83e507661c6c0028e650cbe125c727414b820a0f0409280b1000e0094010802b029602e400281610cbe04c401284f51ca9058601286be82973aec75f83e5076613dc388871b1cf2440c3648005120239940988e4e820b04940588007004a00846cf8da907ca1e8c6d383bf076613f438d8d970aee07346c940b180ae009405880071d5200ac24684fd1ced02c602b80251b3a001c75481251d6602c4731865f017102c60e88a170d9202e2003c057004a001c7448d990782022e01085dd1d2a0f9445982f105ee3a3c0028e5f005b0a5409d82d2800f02c4045802d07820084012802b09aa04140a5813109ee001c0eb800319e20e047664007816200b401281250056022c0a584f709aa3b5c1c08071000d052e082802d09aa02c401284f7000a39ac1c08486820b00b41e080210b4e1d3426a80b10116009402b802b22323acc27b8eaf070233ac0008e63096e1d2424b8ead11863ac2058c08b01ea00b41e08021005602c4082911902960536086802500563a0c0eb80da829700ac26d808a820b022c012802b020a136c72e4105800a02c601280571cee00ac02b8025011603d4246408b805a0f04010802500564464058808b020a39641f281d70766394c38890f30e561e8c72b81d50ada13dc16685bb1caa0bc4091c54f09d10416058802d0782074417a8256816300ac01080b1223200b41e080250bb204140918e5907ca0ecc388871b0cea1cac36491591cae0754424856d00f601e40e381ef03e616fc12781db0475048e01683c105090416016802500ae39342f58e76816302c401683c1004a39140e882570bd61a8436480ff038e052c72e40b1800a022e01683c1004a015c72681d104ae17ac35086c904ba39da016c0250056022c016841881170084012802b005a365413c8051896e15646d3402d804a015c0028d9c804f0c642db4025805a009c012808b07820142045c0b1004a022c0168027004200ac27e911920820f9427b88b3207a0bc417b903b0a9e04ec27640b1811600b4013802509fa048a045c057004a00b4013805389fa40aa016c053090600b2029c08b004e00940b08053011700b4241802700ae00946f784d501163dc2016c0b1004e0094015814d02ce041400184d509ee33fc1c0802c820b009c058814d02ce000c27b80210782169c3a684d504ae00ac88c8025058a04148ac8179070209946a54179a0aa413c82981d905cd0416350867b2232456415f81e702f20e04082868d1a9105e682a905307ca04ec0ec865b12c1059e0128161800a135400184f71001053605880270042009401580050006371466684f71bee065c1c08219096d02c602b8025004e3c2c02b80251bde0f04010802b04ae02c4087d159206502c6350867b021e1a34647408b800234fc1c08668804f00940a681790056015c01080250162022c0b2802702ce05841e081a902620b3c166833505ee324a0bcc02b00ae0094058808b000a2d0c09f4161972204fa058c025004e02c40a6c0571f8e053401380251bb20f0402b8fc71f9206a416782cd00060cd417882f707b631ec2598fcc824700147b940b182f2008401286fb030202c4001812319fd02c60c0816107820084012802b03320f941d9883d0e220cc433a9103000602c46a0833522b208420ccc02b004244640129041084e23f400187111a96440c058418182c20f040108025000a3dcc0d482cf059a02e4198833505ee19ec35083a10f463dda0b0c025157637c40028dc509ea37dc0018161199905e60128057205637bc21383c111fa1c54388868921e60b3c1988335191e25d40b88227091600da013c02502f200ac02b8027011600946ec83c1004200ac0028f5b223204c47e981d71f9905e601584db004d059e55d813e81173f1c5c6813e804f00ac0109119004a009c0458dd907823bd47e9825707ca19ec350874b03c60cc47e881d9035e443c63d414d800a3d6a058c6fb0d3206341cc8153047e05640b380fb048e047c0fc8116811702c41e0808b00420094015814d22b21bec0cc81230209053638d86f30b41041633d80030209048e34c818081630084045802500061bec55d819b1999022e029802501160014770408b805600840cc83c1004a0b1412b867b000a31a488781cb03b202dc7bd4053804a10f2013c02500ae3f1c02b80251bde0f04010802b058a3c2c12b81990cf6323c88781cb03b202dc81940258056022c2328027004a014c010802b016208cc27e8123000a1832058c0210056446401380250116014c058824507ca001441e8f6106620cd4633800302e60b0468940b1804e009404580f500a600ac0b2817907ca001441e8633066a298c09f4027804e08cc012808b00a6008402b84fd02461d2484a40a989fa13dc84940278056015c04580f5052e009402983c10042009c7f38427017223f43648711223243cc13082cf142e0cd42394027811615dc012c08b00a60f04013802504660532012c02700a6008426a83590056022c098911901520f04058822d07ca075c001883d07662dd469983310e260dfc1b9832d21da10bc2cc824905e20284012422d8056403c17b82cd0de619ec0978109003e) (ReplayFast.packedGroup 6 0x3cc07680ef094e03c455d8aed172a10d405a8427000e1e2c3f08b89007a2a3c2378009093e03cc07684b111ce012c0c983868013002400e82b30556090201fc4c30a39002600d80f301de096c01f8009171203cc07789e5049e00ca052c01b014900fe00d803f01f32e24052c007172900fe00d8a67172a127c253843704b62d9420b803f02b2057458a84cb0686042c3ad851d03960ee43058619095e2e7a01fc01b014a2c5412d83430eb600fc1e840a58036299c15982bd01ea05dc07a801b15da0ae407782b31576078405a87ef03b200fc5cf407387e6024a037c1d1029101361a184908037013400d8023223209e2036c023223101360b5801b05be12b424f80ed094e03c41f980a5012607b401183d5009a0d64036800700de305c5dc83e505b60bc417286f721fe1c5c0e4825d040901be03684a7095a0f5413c849f00de072445d8227157e00748a082dc80df0b7c24f80f301da0acc25882ab0d8e1b0447d9103040a105c00e82410d2e0e340c784b70232054c2fc811f02b214f407c8a0910a501b615982b903ca129c25683d501e603b45fe8ac903aa01bc34b827a809b006c07680f3009a09ec00d82df014a09bc07880ed095a127c1f9809304f2008c0f6816b000e01b4098832b065e105c102871b0d9207141a1807280db006c16f80f101da12b424f83f30126001c05280f3009a129c0b583d504f2008c0f6825b086a12dc00e85f9044e04040e486c30d8e43b447d820500da0b6c178828504ca2c1c2138bec84cb0b7c2cc893b04ca2a02137c01b05be029407980f101da12b424f83f3012605ac13c802303da0acc155826f003a089c12081c9065e1b1c36088fb22061a6c007811f022a054c25b81590bf2040414180f9050b305c5818be907ca1d0a07cc0f9156224ec599428397ba13d45fc427b80062a72137c01b05be03c407684ad093e0fcc04981ed014a05ac2538417086a0cac13d826f044e055c08a88d284df03cc07782b3039209bc3638009006a23ec1258205175d09ee25682df01e612c4078879b093e129c21a841701e603bc004869b04de09ec102871b0d9207141418233160607545574283849a2c4213dcaf904662dc2137c2b905660af415581c90d8e1a2c47d820515f228cc8758ac8840b0edc1da83e5182e0f0c56c416b82d609e20a7c14f003905ae00d80a780464562052c4ad093e0ae407682ab01e20fcc10280928037006c301827880e72afc0e88b1880db2bc42138baa807f0db413c401b84de006c56180f301e2001c2378abe80370acc15c81e5094e12b41ea826f093e03cc07680f1007e2bcc58181d507861e5442e806d00362b840398435003a089c0e386c12206151407e407381e603c4046846f15e1006e079879501de20144538a5d003605ac46e406d84b623444f1403f894e12b41ea826f01e603b407782b3055603c405381d103aa2cbc5e9803f00da01cc05a87b714f2029445382410f8100fe0ea81d1165e129c25683d501e603b407782bd055609ec3c487dd0506105c2138be911a20cbc5538379007e1fec34d81a0850703bc07687dd01e61e2424f84a7106a10d4468803d154d09ee25384ad07aa0f045dc830701ad029e15982b903ca129c25683d501e603c405383c107862ee42378bd2814f03b4077880510ba029c052899284df09bc5e4406f95f203bc15982ab01e22dc412082330f7a253c037880284f3127c13d426f81e203cc024846f175d09961378bc304ca2f3a137c36106d22f9212dc49f0566129c155825a84cb0d7c1b28a9684b7090433f424b82b20cc412d816b000e092c592426180062e3212dc24f05660af40bb84b1058a12b407980f10022003c0a0831b000e01245ca424f82e6096c198834b049d097620b82270039096e19884b1094e0b1418e835702e605c412d84fd1621096e0ac824a849f0564590824b81e603c428942458de61bbc3648733038e178c2b74051897e014211fc089002908b63958a188377116c1ea4017899604f40dd8016808f011c00b42198826277a108c44b0635041e265810683e706d40a941bb8376041a0f7c45f07a9069e1e186ad221d057e1e1802f22ce443c03d856f034e096c0af914301c907ae1e1860883c7065444b419192120ed2058c1910161076e0ed81e3084e10a483a41e3a0fa10ac83541db9d4e3a742128e9a835f06ac7c28f8b0786371a0d5c1ab142637320d5c3c707823eba0d4c45f22b5066e20985ce824712e409141998a321454137818788ba18920c0c453080a11d41244179823e0faa0b3c2db05b2101439c41619ebe05360018d1282970d1416c413f877e1bf205bc4c1016d04961c08228822312d42714105863a044206dc2b7035502e6262813e813312e404c40b1830e091a045c6190bfd015e18784ee80a30504084402582760b2a010c1c50eee1b1c0ac86f103d5001e01280071b320f0402b808b1d11001e0588025004200ac06d80510782001c05c810522b2197c09281d71ca613f415d8e7c824b014401280b1024a001c05c81050cbe00ac01091590782396415d84fd029904160588025024a036c0288005078239a40eb8e6e800f01441e080db024a02c400380251d72075c75f4051804a02c409280db004200ac6d18da903ae0efc02840db820a0f0426681250162001c01280210056052c3d184b702c2))))) (q (q (q (ReplayFast.packedGroup 6 0x8c0158d4f035a354406a84c51a0106b601584f51aae13040158d590046353c0a48d51035a34ac0d28d1709f235742628d0103a604841f581ed03ea0a446ad41ad8056008c6a7814909fa354206ac02b0bf6354c07a831b02d6035401585fb0082024c6ad81d1080e1d3c26087531ab1035601585fb1a2e12e40fb81210bf600ac2608d5902160dbc1bb817702d6074c1f581ed03ea356c04981e70df209441e180d5113505ae015901f005608340158023203606b411f83b307ba245c176830d02d508fe11f809303b200ac0d98d3d0046406c388872b0ada00047b78041063616f4813416b847e024c0ec855f01ea079c0d682bf00563a1c14c8023203600c445f8417084e40a480e816b06ee0cb464680f1016a1184402429980563a1c01580232036042c80e82ef07ba0bac178823f0e861c4c27e84f50e5a3f1481181a5053212e47b79027076207da14cc02b00460fec80d423f80560a620d9c02b0046406c2fd901d09fa13d47e2856120450386015901e818f109c0184093805637b4007c02b001e381c0118dff0292380404984fd1bb5024e01580231bfe003c11f8e06801f00ac0498e0b09ee376c25c84c50cb2003c0d98db2812700ac0708ddb018e131426085631b6638240e9809285fb0bec07740e18056038427b8e06847f06942b08dc70002333a070c02b004637fc0a48e01018e13f46ed8563034a13142608dc71b663824068c1f502420072063c02b1bd9024e01580931b8e07d409083ea8127157c07a84cd03ce00ac0118dff020e06942a4800f1142381c6678e0b0b7a024c0cd896f018e209c2908972818f00ac0118dff021625741b28e00812700ac0d28e07004637fc083818b030a0bb42798e0d0df603bc21d8133047d003e01580231bfe1be40158659098a031c17e80231bfe003c0208dc6801f00ac0118dff096a04841fd83f107d607b412885b90826175c06a80d109020a9c049800f01c10c6e25c81f686331a7487f869f0cf20f0c0c8c19100f507de01581f705fa3f7481082331d3d0c4607a815d03ce237217ec02b0046418417e907f034a15847c380011aa90bf60158e9f005607dc113815505fa408411b90831aaa055c0d880011f0e0bec0c583018df603ba17ec02b00460c4483041f78056008c83090771d3e38148108301038e1b1c47d82fd029241b421383b5078607da17ec02b0046418483f82fd1aaa0c462fd84f520d90bf6015907f05aa00ac74f90772042381418081c70d82440c2d5811f00023e1c08d81ed05f90c060ea81d12102132479042fd83921b1c36084f309ee19e4881872b05aa07dc0e8815e85eb00ac77b802b00463c6c0a4802b09ee3c8a172c603027d0b5e7ec85fb000234aa169cc3102ba341a104d12d060e016410441ad8abe06b2165c3c301810b0e261911c8583115c23542bd830a1592159c8a1023108ee7c181a51fb106d627e8fa8833b06740da85e9034106ce0e98e08835b0acc1e183c7203d01160749033035a3c2a007c045001d036606c8971047503ce73b83e51cf503a607481d103a6385a074c0e91b69022e1cf81b301e6022a0dec1bd0aa90aee0028e9885730014755420188ee10bc1b780f081af0c5406b8411002107ee10081fb01dd0ade1a184c314da0132140c28105d90a1637888fb093109662148655117d05961428259094a459a052c4c502c901ce0a0831700e5012e30c84c705b2012c0528514848f18643e341fd83fa4462070c0e1012504fe09f824720090ace6f98df9077e37b2155c67b0e9d0aa619d80f0852f0bdc357401b85ee006a045c55901150a4e1b78300850f067c09883730c910a161e181d9095d0a0e1b9832a840b0efc0eb40398072081428e41b388ee0e7c078411583660adc1548114850311f40b341f3897a250c4f586631322101422d847d03e603c213ec4cb08c909ee1a2866280b30164180427987de0ddc17440c183aa030450b407983b20ecc3888675220601e40178095023e1b72016c317005909c61a984f084df27a44228477069601342618059089610348a980f084db074c0ae877684cb3cac0e9909e84130fbc0b3409b8412026a130c2c104da00ca112c415044a174a12ec54f0a75096e32484c3124203e4026425389720a02127c0051e15092e4988f1f1e8e0f1c6dc4249885e0cb209fc13f1fb60f0c6ed424789d63f82120c2b1056e079209bc023096d04ce099813701dd0816231827122b507ce1cf831105b107861878012816300140008d2c8013002405841678012059a0c0c0090301069600484088173002405c418380120dd20bbc009052505ae0048492829f002413e41498012094a098c0091245045600486b0821700243d541078012060a080c009034903e600482c281e700248b140f180120922077c009048d03b61ee88ee81770d0c22540a5837a0eaa03bc37b0c9101ce08384bf0176142c276406d80d619b40f940298052145a025c4c100ed00f634590ea803b074c1f5401b878222ca004c01b01f2002400e8153003612b424f80f301da03c42378b8d001e09e40028b4300da0454039401d803a006c25684a7007a02945c4844b098609e48ac83d4807b092c1a18b88803b006c00e8a8f04c2006c5ca80f301e2001c2378b88803b002400d801d14ce127c07980ed094e012c4f28435029d007600d8b91093e) (ReplayFast.packedGroup 6 0x18d216dc0051d110b5e0029036854f1474153851a81270ca41b8809285ab182c28a42a987461922153c4b90ce10a9611b81c68523130c0cc40d586e60352143c90d0c9108e63149072846b08d47e383971ced08d611a8287047240da11ace89046a3ad2147c46108f10a1e11b82331fe5019e1898067002109ee18980f084ef0d041544261824200c2100c32b04020cb2128d0290c52408a125c4b90aa2249a0c0c0bb052606044904243869a0c4c248423b847613f405c8c66847f0f0c3ae89c08477314463a8c6903a631c461e8c4907861d74063422b80023e3a109c347067a03c20fcc58303f208e411a8e8683f344e473a41f7a3521cb426b41eb8002354a0ddc06304c106de1a182b712420b748a9828707a906ce16d81bb05b106b644c89f10702115423d41a182de146a0cac3bf04ee1d9209cc3bf027105e614b84d305cd03b68d480ec82ef109c8924175897217020b5c34b11310466099811881cf003c13d40d586fe03c205fc0051c99024e1be80f080f344b41ee8078811f00046734079878601e2017c02f114a270202ac0011ee900c60fa806e801f130c007402b83da05e2011c3f12259003e18d816b001e023c02a802b004613140fb8f811f123b8c0a48f830126398421381d10056008c7c080551f1205247c184fd05e63d7405f8030817b07d400e400f811e003c06a802b0179023e0b580550056023c0739079034a3f6a073c0550056024c0738177034a06b40ba81b282ef00ac02a80e70126184c19381758abe07ac0d040e79cea0694750408f832a00ac0478e9d0082039a047c093046606540478055005613f40ba907906f241aa0bac4fd032a01040478055005606dc20b817705f605d20bbc055005605241b7837702ee0cb40d681b3069614442af81d307860c446514175899a41cc0ba84c5098207440f39071057e17441e18580836f07e41bc8175098207440db907083f306b40d981d3036f0f0c4c94195811e01540158023096a417c83181b7042606240ca8539047e024c0b5823305f603bc27d906903f2187446d4213823a07b408c811f0056008c049816b00de09420d8c4fb09fa41d2047c1b1021a0154015808f036e0bac177810b05e20f74109822b034a010475090870e861c4c12181ac845706dc01580411cea3f8c3a187130486184a109c055005607fe11d906e836f0154015802320c606947eb408f836200ac01184fd036e023c82e832f012605ac20b823303f309440e884c11386264a047c1b700560bbc085901d011e08cc049811b023e05d40e888d50b5506de015823f02163a6a0d8c0550056008c83c905f0292069426f410389fa3f6a05ec0011f0901560158055001e03540008f8509ee3f6c2798107030a062c83e86fb05f901560158103017a015418d80411d0e039e0498ea5045601840ea83c311ae101c3a74037869600da02ac31b0362133405e81030a3e00ac26284c100aa13d40ba810b06de0ddc0bb82f5020e079c2c4816b0082024c125882703aa039a0d8c093017a05ac27b84f3098206860e884070e3600ac0d0811f0b5601bc18c81ed0c26422c08e818b0df604ca0d0c1d1080e1d3c015811b023207b40ff81f9038a1b1c36086792206057c309908b030a0c0205ec16b0126003c06a802b017a000417940bd801e035401581d5017a22ec36386c10cf2440c395800109ee13cc2628ee302be398205ec1ed07860754081851f005612d427b84f509e6068438d874f00620ecc2b7856d082e0f7430585bb0b2a0bbc2da90731fc642341bb80bc834313d427b855f057e0f0c0ea8103001e00ac35086c9038e089c0db810b06de068416b8f5c8343147c480815702aa0b540d884cd0aaa068415282a7051e079407341b7805605d42a38fd8820700ac011810309ee3f5a081c02b00461304832816b012607540fb8f81036e1a8436488bb038e24040f682271e36046c0818154836f00ac01184b5012605ac260906509ea41741e181d50a3e003c38d874f006215bc27984170c1641a41978913036e17fa0fbc00f000203520d9c4c51e45038627a8fde801f003c0158023066e03847eb85491f010386070800f042600ac06684f503ed0386007802b066e3d742b08f8909ea084a007c1b301c2003c19b831b052204840d98213005607442d58fdb0d3a43fc27a81c7044e247483c433789fa084a02ac4c500a90c9e2628ef6852306cc01584c51e3d06ce1488327042600ac01184fd09ea3f5c83184c1032641942b381b3193a3a640e98427034e024a193c291064e00ac743831b0242084c11581d307d607d475283d709ea3a82193c31b052204841098427005613f427a8093053206b42b08612853314040184291842600ac0118251098a13d427e8f230ac23bda11fc02b00463a62109c23f0bf600ac74d829102ea084c0074291805608fc2fd901c847f00ac011823f04a3131478d423f8056008c74c816b0056008c82e823f0972024c0e882511fae08cc0e386c7098223ec27b906520c600c420b89f084a30744015802320c215242a38f810e3604842d583190982419211fc02b0046417a109c02b0bf641ac18d85fb03a200ac1098fd90a92151c7c1871b024216ac18c850c842717ec0e8802b046608340e38f8304261b02106c0cd09ee41ba0fbcf890a9213f47ef41ad8982421206ac31b02d6)) (q (ReplayFast.packedGroup 6 0x6dc80d427d84fa034204fc0cb011a027a13ec00703d509d60db8c9c84bb07d44484253800e034211fc1cb016e01120f5c00104b6353a0e7cddd05ca443a013c9e9108a10bc01380d4827304e46bf412786ee10c4197411180023582068c0d1039e1e8c11f84b72232049c84f90a1205a074c0fa84f7123e3fa43638679022232ac3be815902aa38442fe910f12420f1c82f41278bf607cc093804903d508fe25c81cf839e426c090800f096e44642ac90a1205a09940fa83ea839f17ec0079119000235e46bf8d43024204e60188cd4820b042c1bb83e901e7084c10040d181a203cc84e80011ac227c41c084b9096e17dc12e40d181a203ce0a485fb025903460688121001e4464850902d00623842068d09b0292433205fc19302a501861f782e880970d4c025402180c203cc0108091034a0412030c1cf00c203440798021012202fc2a4836d11e213d42a481d30272000c0d28eae827300ac67940bf9d1213d474882e1017d04ce0c5813280c3034404880611c9a13d417e8e5480c30b14030820881e7024427e80f301a2024418884f91d0903ce04883150042024409c81cf04fa178430184fd01e639cc6cb8e811092236401741cf853e034209cc09109fa39ea068c13900420244068833700ba3a1c3018ea303a613d40158ea081a3001c068413981a2001c72540d18042024472880d10c063b1c27e8e7b1d1a074c27a802b1d8902fe0018ce68057276c015866e80af04f408d40238276015a010c091004202fc129402181220084011831a804304e41888020804704e40118020802b047c18b80148273024405f8139047e09d419b8091039e0c6c27c8e971da60c6476e42758cb2008211fc0bf004208fc27c8090847f00141688eb4839f024427c8e5a838b07440e24139827202fe01080798ab6003c25b4021812202fc12980bf1cde399c0e780211cc6391473486031cda0f9472f81d3047e3652010c0bf0042399c3018e6d1c8a01e46ca41cf817e39bc010809103e60c5c4f58e630772399c0e7825389f239c20e7c3e51c8a1e8c72f8e6d03a60ecc38884f50e5639ac13a856c817f02fc01081cf0aba013a0e7c091039e0c6a0cac3b913d504e604880d189f23b2a05fc021017e130c00282091d6502fe05f81390c06034414f80208273008409c81f3032904e601080bf097a1e8c0f9831704a604e405e811f0029094e0f982da81b3094c4eb8122817f008472c80bf1ca2394c3018e5705da392205fc1f3017d0086048802101b20cde27c8ea681b3001c06c8e66863713e42164151844e05640a8431589f218ea15dc00119dd08b60008ce8832b00147594139800a3ac206cc0d90571008611680211d6600147374021845a02440108e611cc6065473482f71cce04e418d41959c8a399c72f84f51cd60f943018e6d03a604e40ca82f104eb16ec091402184ea0ae405f82bb09721e8c0028eb11d120efc0104275817e180c068c0051d5a3ac40688e88845b08b413a83151cb239bc7528ed11d2a0c643018eda863304840b34315862a39a47228e611cbe0c6418dc6031cd90c661df81d3120a126c3a64315800e3a7c72581211d0e02f43018ea285db0b2c6c942759d9208b473386031ca23b1c74681f503a60fac0908ec2845b02441168e6f09ea3b5c87a827504fb13f47414275862624740008cf6845b1e8c04884f5045a3a8c7258e611d423a1c0fa838f0d8646a44a1830f07ba292c091422d81221e8c13a84f5012243d417684fd21ea02441168e5d1cd639b418983bf12ea312419a83e30e9508b687a84b9062a0efc13e8319004307d40e9838f00421b04305822c86333a44189891d011d09f635d827c862b3a0476a83150627153c25c8312862b247438e42ed9c8a39542f0854f09720bb4189c5f90be644d44f942ed923a1c8a164c1710d5625d213ece81071e39ca13ace9d01b30124746409181b209f404842198786075416440d981b209d4101809081b309d40f680d91d7a393c75b8ebf04323ae41768ea907ca23bc3aa86c9123e3a2a176ce8b04323ae475f827503da036475e83131c9e074c0e286c32352246c4774275862609d4176831189864462176c0d91d7a3afc72780911d6e0bb475483e50236047c0178d9e85db0c4c14fc4c3041103661898091098e0a7c76085a309f63aec73c82e119da082406c429f86da0c4a13ac0911d82168c27d82751d7509f613e831284eb19bc73c4219862600b404841cf898e08220bec13b061e094a0b3c3bf03a6126c14f413d84a6086404c40d980063aa202cc30700b102460488e65062600140118ea8802b005405081b280b30bb402c83ed02cd0246189831109963adc7328ebf1d160014754807f0cc6116c0f98eb9060e367c1658ebd079a02441ee82e90306100a048c3130622132c75b8e651d7e3a2c0028ea900fe07cc75c8d9f05963af41e6866308b60ee418381f5234e0ecc0e581cf0e261c6c2e386a523521b2408f813d1436167c8858275000233b444a81831d760ea4174817d0a6218ac31485291306024406c888086233afc7328e8b03ea393c1888eb9024201bc6cf43119cca0c4c0f9831086273a6c0038eb682df05bc0a84311800a3aa2180c22509dd0bf6001800519c2391417085e084f70c5413d42f588221034008423b98e631bc11d8c7685e706f428a42eb8902) (q (ReplayFast.packedGroup 6 0x5409c80111fee001c836800509ee052c848406783060ba404183ef00ce03c20cac005002240ac003829f2039022e0b8803480c30c1c44a8307048612441e2835109ea404c09883cd01160182009c3310025052e85e8307112902561e1860320e1005600281950296025400a8139041607cc131827189ea4272131c193123a1e8c0a982270502427a105c1950296025400a813909ea082c1389078841706540a58095002a012413a41cf9c0601247084195800a0254007814b002a04e400881cf03e6098c01081d12232109c27a820b123a089c0ca89928417109c8568a170d8e082c4f54263839e052c00a813909ea07cc70a891d062624920e7c0950296005409c800704e2003c88c81cf09ea098a138c5610505098e83190870f4607d44a182ff04c5073e00384f51bfe0be40e74215801e4464717414b800a00440108139002a02540a5821503e609da10ac14b09fa059e7f480491fb5052e0b381f3001e1e8c88c84fd1bba3fbc0e883c30295059e00380cf09fa09c2067c4fd01c10256067801502721e8c0028df31d1a40b40f9901f2092076438683c719220c3c04a40cf8f46033c00a8139000a001c0b38e8903e63a1a0b3c427042a07cc8198def01f2059a10ac147000e406c10a8dec819f001400a819103e6033a0c8c00709fa3f12067c4fd1f8d005600887a3055a005406781f3000a423a067c191002b003c88c8007002a033c8394015801e0b440f98005212a005405e42d1800e41c405e811f05a2001482e42d1801e123c1878300849309244e042bba23242e2067c1f3000a033a112c225013106460028190855b00441568005032207cc8474191832241aa156c00500220ab400882b9800e4072156c1f320550a160028fd6812b0ab44818095023e1422141c193123a1e8c0a9822720ca0a060ac910884fb4124648870d1be509760ac825c84eb04e427a909d032624740a9822702b2442413a427789fa3fa213ac603213d082e1dc820a84e3180c13882f91fad09c621382f91fde074c1df91270972153c257833105a9098e27a908484ab0f0c1314253866a449a10ac5d90f46085406381d904931c4433a91030e56057a10ad025060a225410a423f800a3f1a116c005205508a60028dee8273004409c80208403180c7f74139800a04e20f0c3530592013a0efc00f03bd06de03c90dc827300440db81e1001e000410082291ac235e402481211aa6016409c4229801e001c11484fd045908a60078201000e08a4090911922b20e6c1f5854703ea1c6c66e80c71b1d08b669682091a5508a66b182091aa908066a1800f000e34fc1048d3c83d7003c70f9119024238948ac80bd1c45078600785a9000235bc09091191aea456405e8d72839f381c0f98e14836f001400881b70002073c0f081f31aa634f4213894307ba13f41db87a31a561c6c0e68d5883c335846a78d3f084e27ac1dc83b50e3613f4696829b19a1073e00380011ac201246a141b7832200046a881f31abd0646003908f009240e20b3c271191d052e2138389076a444c0a5415b8c063562034c9911286078423e80690715052e7e38fef071e3fc208ac6031af903e60ec81a681ab0f041df8e22811f07440c840118022023c0008d070bf62762008c011011e03542fd82b881ab004404782ba81a703e40a5409f9d120524748408f800a023c04f80d30bf63932069c09f0e46023e04780f7000a023c04f85fb000e3a62047c005013e035404780d30002028c1858303198a33c437c8121006233da073c00f0501023e04f808e81ab027c11680e7013e03540008ce50bd63312073c09f000e3a1a06ac00119d6052427b8cf2813f0454002801101aa039c04f8167029f001c78d40e7800a039a074c36d01d1039e073811581aa03de00781b681cf035400885fb1e3636d41e082570cf6316405a823f00f5035600280e701a9028e09380a281cf0044000809d1a050356003801100023402068cd030292342a051c2770401027e04f832b065e10c40a7409f86fe03540a78248812715441c640278862024a009c2f109210046002809f01fa009c2fd8027024e03cc013809f021a12a4186806d01a2004400980a3022a0512068c30d1286102c008409f804e17ec0ad802701ee03440a480e7000e000404f4167861a16da07bc15b004e17ec0a480d1053e00040b3809f0c061aa4142869f09ee360c07b8c3482cf00043d1809f0002059c142869f09ee30d40ae825501fd059e00086a882b7009c2fd80d102b604840008167053e34aa0b3c5fb0c0634dc0b38d2882b717ec0008d330f4607cc18786f91a6e34ac69c82850d8e0e3c694409f89ee355a013c00f01a2009c301809f2232001c13a80fd93d20d2c42289750ace05c42fa82a6813f180c04f81ea804f09f401380fd13d20d2c0b58283001e12dc2f882f30a3903f6301827d004e034412980fd02b604840e781d304660ce20e7cc8f02ba13dc114800f05a1056e656815b205d03f663f8feb1f8e04840e980bd01fa3fc434f855b0cf2013c0e74253996240cc8538fef046603dc34e90ff008a071a013c25321ea27a41a58845097210c42f885150aa2153c013838c845301941df86a1045203fc1c081d320610b6e2a7838107bd094e343827d0f46034425c825304eb09d416881b720ce41940e9838f0d8e37fc33c857885a3) (ReplayFast.packedGroup 6 0x20c05c8f1c810700d483a84f30105011e00a800f008e01240444047809200547c18041017a00547c18549001e0154839804720da03848ac907103a638041e1829b08cd038683a814709e607fa05ec00f002a02f40248fd9032a13dc01a906f1e3a44643a4868320e641c483681f5000227746a886c301da068a05ec00f00aa005402480bc819f22d40e340bd9f063f64044820d096e065411985590ab641c4839804703a6440483686c10b7a1cac2b683c31c0102267c184651e39020e837856102a5015602a820909860152034c0ef0316225a02ac015207201248354015853e015400a80690ac2064402a80690ac200541ce406980d2001c00a833280d3005427a9022802b0154034801501060e1444a81a30ac20bc41ee80490e861c4c34180f509fa04e47ee83270e9244647f081f71fc5020e02480150172033a00ac055002a1584066804909fa04e40da8f5c802b012402a808309ea06dc7c480151e45020e27e854901c101a603480b90092040a034c05500d2158406680491fb6077c27d907c80d3012427a907880ab0154003808280ab02240348d43098a119402a40898092020e0348083011213f405c8d2a8113000427e80b91eb9020e0458069810602f4034800709f24132034c0490179011e4a1830f132205f4296813b0d8a02240348046817b020c05e813f09f2357209fc4f9045502f604181b7034a04e2041c079017a0c3c18580830f460362041c0bd1322250c1f7838b0c06020a05ec16f000e02f478484f5006a408c7b784fd02323f1205ec1c3017a340427e8ef7023205b205ec1c3084e00d405e8f871f1a180c7c581d3035e1de205ec2fb03c602f41f485d509fa180c0f581d300563f8c7ee85bd027d07ae0f88fe08387070c213860309ea4214843907f03a61de41e18e0682df07ac78780351eea13f427a8fcb208e04660c781e302de04620f5c04903d504fe15f813f03ce259a0f8c18f02df08f40b741eb83be3c7c80f860320f6074c27e8fdb09ea00ac83c40fb823e03ea0efcf85006a3c7a0e1c4f51e4506de27c84f5211106d601a8ef6835313ec0da419589ee13ec0d88149211106260188fa309e63ea20a5cf8f09e63e220a2c14503a2052a02fc05f05d60bba0c1c4fd09f6410a011c4b90045058e6ef81d51ff505460b1863709ee431a07dc69f0d8e03ec0a881c882db0004771416783a20a920b2c6c90899058e27d863682a700046a8414b83aa3bba0a2cdad03a6374a09cc4fd024313e47f2410f89fa13d427c901481bb0c7406e410d89ea13e47a940dd89f20ad205ec0ef03120462056c4fd09f23db204dc4fd09f23f52045c4c508c9020e184824a80eb0d0c1484067896a0b22030c00f02c500fe1a1803e806b03d400a403387860592018c4f909ea3efa00cc2dd035200ca00ac061002a004400c90b30062006403080150272001484d90010ac213d4866403180c20054008801909fa42ca00cc0610022006470e8061010600646f08139000a38442b084f51c55006600c8061002200c41308066806300440108019000a04842d5869d21fe020c0308139006a440427a8031044e01d448e807921a901d60078fe90412059a01ac019000a074409085ab0d3a43fc34f868b0cf2199c041800f00c204e401d8035017a02d4887807507720ff4045809b044e24740aa815921e20cc419a84f505ba41e204dc1c3015e02b40f8842101ba150404d40bd990232ac2b084f5197d00d60028061006a05c4045c603200900d600c8061002a04e40868063006a0ac4157816d028a3fa43b481668107048400c80610022020c27e821503ea0fac0e98603216d020e09080190b561a7487f84fd00320184008802113ba019e00782ba80330014030813900ce40b41ce8019192205b4031808a80333a3400780190106082480f4083a2b209f2033c061002240e2030c00500220084041806100ce001c00780150272109c05e8121021e074414c857d0b5600c427a88fb0d3a0ed487f83b9038e089c48e814b00f201fc843414b89ea180c855410f827200540338061010602f4003800f09ea043c1048121001e38540c9891d2232054c1138e1902b2442c88280fa821f37fc2b08e06817b109c003800f017a074427a810f029615840db8a170d8e23ec4d9807e829742940c9911902a60974854410fa0c2158483f40bd89ea38cc2b08e128107001400880210272005403380610106048421384f5017a0a6408785610c06414a087c0bd0532003c08740bd9bde15846fb4083800a13d48178561209d018600280830242018403381390022008427e8427001e176405e82990b5613d434f88fb076e0f7410081a30a6a12da05ec1df0c0602f46f34083800a019c00a8139010613f47f5830709ea22548054083800e13f47ee4061800a004409c801500ce064404181210042052c213829909fa3f1c27e8060829713f46ec408389fa3f32033c015027200440ca8083000a001c0a5812100ce16ac2be80310d3a19e447d90ff030601e400790971d7e269c047418380f241ca033c121000e383c03c8e25017a388c700800f00fe0c1c1e683cf00cd052e0a385d91c3e3ae40e880792182285c36386c10cf2440c395815f0c0642fa041c195002a00440418121001e07ac0e880310b561a7487f81c7029608cc88c8ebe8297003c88c8ffc8107)))) (q (q (ReplayFast.packedGroup 6 0x74c2a380471c1d02ce082805c80df02f4036806e8153039c6dd40a79fba3f8c46b8fe080df041c0c2818b024e1bec077821b061a03ca02dc03d03a2016c65484f5005632ba02dc021007a016c847806f00f7180c84a406f83a20f0c066405b807a074402d836d09ea00ac855405b8042074401582710083109c07c403d9c1e13d470a80e9005500de0e984070e361bcc01b8d9d1d32168475540378abe0afc0f381d3006e37fc12a905e806f157c0f381d302420b1c708402f882e00f200cc1530a92006200ed09509ea42aa00cc019003a3f2c01781bf09fa40e2017c019003a3f2c012c4f7208d0076020801d0c06227408f875103da006401280d500320074012889d023e1d440f681bf00de05fa012c1bf0539007600c8151003a3fa427b909c803b003c020911900820074803802500b63fd2012c0a7200a03b47ed8de103a60f1c01281792001007600e84f700b642d200ec01d005e03dc119820703a2071c36386c10cf2440c27b80ff21a641e40ae83c70d1a32fa017c4f71d89007630180408033010400c81bf003a00bc0298fc6805f227408f800f2232180c01b8ef51fa23f4c1f2802f1bb100de0df803709fa227408f800f2232180c0df9041207e0f940178df0806f13f4786401d8082006444e811f0ea207b401b801d03063be200ec89d023e1d440f68603037e03ac27e801d212900de00780412232180c44e811f0ea207b40df803700f600840378ddf1bd20f943a1871b0d92247c6f3407b9e063c141f288491b5d00de00780412232180c44e811f0ea207b40df8197006e008411984fd03921b0c8d486c500de387c71181911c4900de00780412232180c3a881ed037e05a401b823309fa07248d581b4806f06fc0104019803201ec01b83d91f9101ee00c803707b206e201bc00701da017a00cc0a902ca00dc00c8fed09ea3f9a00cc00700323f7c27a8fd8803300641468dde80330104010800f2232074403d84f5084e180c80981a70032321203dc5d91ffa0f9412486031ff500de0548007006e03dc7eb4037801e010488c80a902ca001c07b8fe31cea001c6ed81d105ca0e4438886752206443c03d80ff18fa02cc0ac803682cb038477c40a982ca02a40b281b7001e010488c8021046613f422484f707ca38840e881c70d8e23ec4e0860321850596003816501da13dc83141bb84663a620b2c00f0082446400380ed09ee421c3019085000e381c49d8ea102ca1c6a06ac01d2009025630180d5012a38020dacf3f1e723cf40c8c3e511dd05a64e280e0804b1e8c25c9005080e1bcc3a782cd004a15b201fc03f037a0b0a090c04509c2183a066d10f0cf20d8a02fd02309ee3f12020c5490081010e27990468083010c02081bf0c81010e32180418a9205a409080cd0322001c0ed804303f207a4020800700be27340dd81b500aa08e483741b584a2409a0c8c5fb024105f60738f2282d30a7c090416781ce3d4a090c12105c2070c0b384d902fa04840b381690b1e0b8425141698b1e386a0b3c12105c2070c0b3819102d20b841b5419185c2415c27a904282cf064427c81dd032205f409081c302ce0b842798e2082cf08dc214818d02ce1b1c349868b11f643ac1db83e50ace32e20c8c1c302fa04840c882e10b1e13d471f4191836a389a0bec12105c206da090c1c302fa001c0c881211fb1064600381b0830701bc6ee417d838611c40ef81910386060c04d80210ea207b40be827f07ca13e448c8ffc82fb1d447ff820302fa40620c1c1df0322070c010809b09f61d440f6889d023e00640c141df8386043a0eec1c3004106460e18471038606dc3a881ed03be008427d8ef50322077413f41df9e8213f478341c38a92070a0e2c4f31fc9070e0df80070386071407b84f31fbd071600380f71fc9070e27d81bf000e03dc27b9088837f065c3a88381133906ee83a80552051060e11981c90d82440c27e892f197505460708f2a8137026c0c18fc8821f043c0a841b781c203220dac58f2085068e0b3819d8b8a43aa0c8c91901c105f61f287430e361b240f684f91bd607147ea401b87ca006a064c0c91e5d053e84484fb1fbd039e28f80c981ce053c08280148047008c4a187a3019214b20b7c2f50789053e070816f029e3caa0b7c0e101da09ca094c2b3037e22a2073c38309e604a400a810b06de039c0248f2681cf0c1c07341538bf60052094c0e109e63cd2089c181126503860708007022501a615e8068821b05c41a58567033a1b3a070c12901c204a40b78f3b1e8a003c0a98f51223204320a9ce551b76054c1f285ad1e761d0c38a86890076109c0c68157044e43ac18f416f825203b4791412982a604a40b784f51e3905be279816f1e4d04a607681288227141c0a98003022501a64e980688253054c27a81290a9218e20b7c9e1002215247714129800604a20a9c15302de054c27b816c82df3c8c0038f4482db3bdc0038efc82a7054c0768f3b09fa3c020a9c0ed09ee13d477d401989860d4c03181bb003104fe11b842921d5040e0018cfe81db03dc12d40e18006342a05ec975108a0d2c2b389e902e20b041534091849e3b82044c0051e51020e126836d1bd5015618e8054802b0a7c02e80151d0e001c746405d802a024402ac29f0092005401080b900b9011e1e18466802b0a7c00a80550572012402380bd002a) (ReplayFast.packedGroup 6 0x216002808481bb446481a40db800a005481540d59fe213f484b40d3800a0442068c005215d03360028470819300147f940978292400a041c4c303c101d606d801280d30384797405b80323ba202bc0f50025006600c8012808707640af403f802600fc04b82df007e039c0688014807f004c00080031dca039c0538eec8073052405d818100ea24cc143801d0562061a014c54f096a25d40b885e7005100b60a784f70389008e27984f92125007616182a9007d004e00e80130206004c011802d1a0a341c01c84fd19f900e60098023005a0074070866f03da00842e48d0f07ca09fc08c8d10805b007400980e10046069467e80430046004c68380390046007400980e10c0600b468681fd1a120efc0eb8d0e808713ec68840398046004c0768d00804f009c13d40138046004c02d8039004601a402180071b0213ec0d28d30808701a401c80230106015c0218d6c810706940038cef1a6208cc3018d7d22120564169848913d212dc2f881c080d300e401180690105024e06e82b509e635c2041c0071af613cc6c04081810234d427d8d8c810313dc2798d3a80d300e40118069000e35ec27b8d3080d300e4011801d0df6015c08a81cd0de601a466a82971af1015e00380398046004c00e8d3d19d200e46ae84f31aae13ec0d28d2a8073354c01c8d57023234ac27e82331aa2180c6ac910902b2057461589e90696003c1aa8136807300e427b8d2a80731bec15e80391ab6333c2bf88fb1276056a025c4331be100e60fd811b02660472016c74100ad004e009802304b635041ed84f509f2351c08c8d4c802700e40118013005a010e0d2821c805b13d46bd4013803a00e4009831d004213f427c802d0d3e1b1c1a481d10102020a016c4270e0a23ec3a183b505c60ee402183248027007401c8023005a130c18e8021084e13d45518d8309f2037488c8d8b07ca0edc389871521da46a4327801306ba0d6c02586031b11012e0e985bd0ef20ef41dd87628027166400983248073008c01c802d0126012c0108d6f09860d4c31e844b1a5e0ee411982a306da44646b98d7503a616f40674093805a012c6b8824309860d4c04984688073008c01c825b1ad900e6011802d003a03b40108d6f185e130c66980391aee44643018d751ae624ec2558036812705c42c4851880df090c02682b7068600fc03782110c36455a023c4b90a3205d4049402b82b2089c4674023800600760158023003a3cd402384fb1df1011e0158023008d010e198844a8057008c015801d206e010c27d8fc6808740dc0d2852a807310a411b81a2805700740118043005611c2005c00b007100ae01180430056383c27c801d0046386c015c0430046032427c81d1005613cc84940c98086008c00e909903a200ac27a90ae80bb01740e74053a0d2001c8514043803a008c02984fb0086428a029c0230192014c7f440c98192014c0d2802309e64272064c0530046007485140c785ce0aac37f405380460074021825b00a6069405ec0071fad014e279805280bb001c6ff4053800e418a021c25b000e41a2011c02300a600540a48043000e052414f84f32045014e00e8023002a027481480072099008e02e8053003a13dc368804909f605240948023211102060c7866f13b607b407d405380ba1b4402980810292007405e80491fbd02f602481c48103042c1bb836f020e06140c5814902520fa417d80f1042603bc31181a080a70174089801d029204a4011c4c3068602ec1618575033100760118081205a0204011801d000e406a00ec01d0102008c12d805281030204059c31d00290206011801d010240e4012c1490049020604080a782920052040c01d00460a7c00384f72045008e01180a7003a020407540578276015a053c0810046007430180a70042001c059802d09fa4172059c4fd0466003c848909522021b0488c872b212e00dc70740a789fa423a040c02301023cac003825b1e3502060079159001e446400e8023014e012c05e80b320be099484f84071c221bcc29686af01020bc414a40b3801e446402580b3017b001c8329067017a418409d852d09ee04f483140bd83a6001c2de8dff1d320f0c11980ce814f008c00e825b014e02f4296909f195607b413640bd814e02ce007911920be099484f90a12136101c3a782e71c21029e0039065193a074c0ae81bb119d01be1218619007d008e00e805d013a0524024817d004613dc83c4023801e456488c809d0292012401184f720fe421484381d3080e381c3a7803783aa1d4a00ec01d006e3f1c0378087a03601f6003902c80df069481880ed09ea40aa01bc01d053e00dc7e280071f95016e6a180071a7900de00a800f22b2042c1b7806e803b007401b8ef9008f0694064403780920a7c0b681a502f9007600e8037008e3f5c0038fe8808f3fa4007804700f9012e0078087068a034c19640478c063fbc0e984070e9e074c6ee83c3005a235c7f54037853e012400791591fc2074c7ed84070e9e44646ed83c30046029a00ec01d016600dc0d28047000e417427a9062808f09c484740378166088c3018047000e427c01b8caa808f419464e8037818a00da01ecd61000e353a00ec0b301da00b40d2803d003a012c02d403d834a003c88c802d008e13d484e81d30a8e3abc38d80c70079011e84790972122011c301801c808f)) (q (ReplayFast.packedGroup 6 0x18e0ec875d1275016602c8dd31b9a373c1028dd480b3016417b82cd0de61bbc33d87170e66018c7e083911f5d018e03282e700c631da032c14503b20242031c2e70dfe39ba02cce691f563ed46398eeb1f6e24ec0ec86a70dfd015e0d780310036051402b81c70d8e19e437882cd05ee39a46e78fb50dfe31ca00dcf6f1eea37147be801b1eed015e7c58f8d1b8e3e1c2de803d83aa033a019c2f7059a1bcc36481c703aa37340eb8dd480633dc47318f811f2a3e6c7cc8dc918da07540634027804e00743498056803b00747bc803109ea3dca018c0ed003a01246348f6f004e3dd46e2865907823dec03281d90cf61dea00ec01d007a005200ec031003a3e8c01380591f12130c4908343082e3eb46e880330cb23eea02cc01d00623e8c6e885eb1f5900760188027003a156c02c8f91009e009c3438f8301ea3e8417b8f9f1b96025416686f30dde19ec3648717011e008202cc059004e0074343806e80b3009c02480f5018a196415f8145035e079c012880518e2399c05a8dcc8073000c691401d8312009c279801d099a12e402c8fb3011a052c4908343082e00cc316401d807200740cf892108ae10da01cc4f300723eca018c02700f200c202ccfc30fd23ee2013c0f5003201640138f7309ea3de202cc027002a009c07a801900b23e9c7c881891b963e7c150893b00bf180c7d24059804e03d400c818909ea37447cb8fbd1f5a0a6c38d893b0c063eea021c0031a29009e07a8019004e01647b88f7d1ef20cfc2798f7501fa31a472f814701da37147b783c10722095c388867b0d421cac8878043039602dc7bd405981ea006401ec03d00930d2c3678063021900f6013803d01ea00640248051018a31c46e68e67016a03dc07a80191b9a074430181e7057e06bc40240519f2601360018d1c809303d400c803d009213cc7d6404981ea00647d9803d81ea006401e80fd04de00e201ec0ed01ea006401c8603004900e60a585eb0c5900be7c080031a2d009e07a8019004e02747ba80071edd009e07a8019004e02740248f84804f03d400c8027041e0432013c02f004e17ec14980a300da0c0c0b74027804e00bc07a8019009231ac73090f5007212a42c480251b8e130409a82470afa02d41988159139d00e609380f2805f03d400c804902960a4c01c819f026202ea013c0f50032027401380490295009e07a8019013a12d48ac802581ea05140d780250afa0a6c33c825718d6443c73040259ba602346e34017877e0492005c01700e2002a00fce2b000e381a005c00b0992136c013800b002e007c04e8603004a37640178dec804b007c00580170c0602740008025005e3f2c1e58d28805f001c27d904c804b3f1427d9028803f002c301802e802f005400b8005014a002c3018470802f005c00584c9017200f200bc005001640ac27c8603206d002e05c800b009a002c038801f004a3f2c0058017000e3f12012c00b004a01360388026804b08fc00fc00b003e01c4013804d000e0092026c00b00e2009c00f80170292017a00fc00b00e2009c114800b00e2009c026800b00e200bc00f8051004e28da028c07300dd007e0058071004e13140178051003e0136002807c803f131488c851f00e200146479033205e406c06e804d06860adc2de819b05ba016400f81ef013e454c22e817b016a0ca428a85370ffd007e0a488991a7d002e03d80e3003e087c0f2826b04be09040b984c500fe021c7fd8ddf00163f647e481631fea025c28e8517069e05042aa4097878e147428b83310a9e0b3c8938ff7048a105c1658fff0c0e156c7fe408780fe01ec071801f02e6087c0f2826907ee02cc058400b80f6132c005407f80f613f403f8085802a021203fc0e3003e087c0f2826902e60fda005c01f02e60d4c00580c280f701ec0138015047d01ee27e802701b501de0028e0e80d7001404b405d800a08ba02cc2d922ae0b7200bc4cb05260c1c03b807f0366035c208801700d500be013802f00b2001400080f71a7d01660138005010d00be04d8027898a00bc01380150d06017402c830700ee01fc1188001052634e4699827903ea04c469b821919950176017802702a600040248d2a804f001402e8073007a00bc63f8ddd1fd201ec7f58ddd056e0d0c026806f05ba009c88c83b9079e3fc406080ee80f739dc11a8ff304b20ee41a182dc80bb00140178fe9005e02f201ec02f007a00146ee847100e63fac7f491191fe207d410c8200807b00bc0028fd718fe3f9c2388e77066a3f5c7f482e502ed00b601680070c8500be262802f053e00bc075803d005e001427e8e0f223201cc84b909100f6423a01ec02f09f60334002800101ee35aa017c03d002a026488c805d029213dc6518e071d42421c119800113ba355c363802f10a9026601e819500bb012401ec005013200f464e8dff09ee13f4831905d2232419c0008d4f13e23a6420b8233033a277201ec00501e203ec04c80f909fa040400080d5223200f44f8805d000e03fc20b90a121d6171488540d5a122423c707911901aa01ee165807a820308cc07fc0071d5503e607c80fb89ee001c84e40f98c060142078c0071955026604c800509f641a204cc00701e101460a0805104ce0794110809881e3001427d90a281df00147f740eb86860402074c13903623f6204bc0971fd1039e01681490509) (q (ReplayFast.packedGroup 6 0x4002800d1a350016000800b00220212001c0150009000600b80010006029400c40038002005c052804900220072000c00f0002002400b80031f6613cc05c8fad002205240284003802e02e4008803f0002003c07680070006006c2d24007802e000400780b90026052407680071f01003e00b8019025e003c030810900ea085c0c68116800b000c7ce40018002002c0098149002200140654001802e03b400580130292004401f80050002034c6a785eb19a100760a4846d108a0d2c0b8837d008d004e008801d003e04b400f80130022008407680071aad0086000801c803f0074279801e803b005c008803f0032007200fc01301da004c008803f0012005c00f800119be35742f58d4c803f0044004857a802700640048189002200040494011802e006400880090026062400a83c9028e015400280232131004e00b85610022051c009801f0042015401680888043005c2b0801f0026004400c802109f200b47734021802e1584004801f002600640168ef2803f004400c8009003e3dfc27c8f72803f004400482d709f208b2009c011002e006400486110096051c02a80768023005c00480df004a004403480a91e8a03b41e58f228023009400880ed003d004600b8019004a00a401380210bd615f400880130d1600ec00480ed006e04fc6514027804e3bb2014c0250032002419f80ed204637dc82383cb1479009627980170032002401280271de500962798009004a03b48148dfd001241341e582d6804b002400b84f302ce001407685fb20d2386c2f590a2804317ec508401381da3a82008c049002d002601780090022004a00dccc90bd63452008c00b0021004e00b8009002603f4076801b007e009c0a4860300a2009c0a480250061006e03280271dc6001c02d40098012004e05c80168013005c0148017001200d401f8561028e022402a824e8013005c01080150026006c04180091dca3e446e48c6d1f26180c0208f988013002400b8013002a008400d80830066130c88c86030476051401e802b1f4e3f047d880411de100ae009802b00fe016a015c02b00720134020807c807b020c00984c32232180c11d8015006605146e58dad1b9a374c015800300f500ce26191191dc23ddc7b88dc51efa3dd430180631ef500c60218f708037005c00480790026005430181af003624744ba803100b2169200dc01303ce0afc0d7801b0a3e17640a3822700ae159c0b8800f096e019c2fe85f3051e258c4b48517100a19c407289590ece0c8c27f401b808a051400d401385c2004a016c1d10055002600b8009005300540148035004d00a6070828a801b00540018f908013180c343802d001a1bec87a8313005205540ab83ad02860022006c0a101b20034112402d8972247418984b6802f005c01680350016004401e804f00660054038404f802e00b40058011006a3c3400b802d001600d427e8ef4806700d4005801100aa3bea016c02d002e00cc320900909e601aa019c007006500f600280168067005c01980e9098608240664033805a005c0738033029203dc058403381ee0274019402d802e00b40878005014e11c2016c01709ee13ec0168005000200dc0a4805d01ee01ca01bd08901ee3632016c4fb058a00b400282c50292014a019c44f0006020200bc017005f022c00c401780da01bc27e8017035200bc30184fd1f3e06a401e84fd1f4a06a42ad804f1f0600dc01983b3002a1c442e58f90807b1a1c7d04037877e017a019c4fd0352156c0278f8307ba04ac0f68f7322321a3c26284b9077e3b9c7d0891f03a60f82017c6031f4e3e7c7d2802f1f4200cc7c184c304123dcc7c880371276372a01bcfa71f3e1c4439580371b9500ce7d28205002a3e42017cf9f011a001c7c14017805e399c036806f005e005c01e8e60802f13ec73881491cc6180c24380171cd900be019800700da052403784fb005e180c7c78f9d01ee0a22017c06d0066021c01789f102d6105c6358f8b1b8e069c0ea8f6e805f0524017408780da00f61a1889904b500ce037803309f63e147d9804f06da0d0c2ad8faf089613c47ba8fb107723eac11985bd007a3732019c06d02923e4c037806d009a13ec7d98f75026e180c03c82db04663ebc0d580331f5501be036808700de3d72043cf63053e3d7c04780ad010e3d82047c36d1ed2021c027855b1eb602347b28f6b07ca3d8404787431cb9023e7b587110e5600dc6e1408d93d60c5c091840f01b1021e07b814c80db01b47b384f51ec201bc7ae809d01ee0582037c0071ec501b627b8fad00da001c7c4406d89ee13f47d184fb1f7e02741a184f100dd015618e84f900aa0014043801500d9021e0058035007e13d427c831d010e02342b080bf123a020c1888db502b2089c62c8f330042442c05a86c70cce1a2c8788321015d02360058035063a0232043c00b006a0c74043808d802a01a2043c00b006a00fc18e8561017e01cc0b88c5900423cac21382530155015602a84f90192015404684f9063a002c002805d010e3cd405f822702b2233c0e88e1a811b13d427c80d0810f0014238891d00b900ae48e802b017d01fe7758eef12761c4439580371dc101f67d08fa500c70f0c031407b863a00840208cc880e7002c78d803520d101c600584fd09f63ca40088f3480db002c77c80351fe501960c985910359) (ReplayFast.packedGroup 1 0x9002e02e40088005002613e400080a700b90006004802f002e02e4008800509f2349c0008002800b005c05c8011005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35651 : (runProg 6 (evenMask 217) (s35651,get4 s35651 0) p35651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h68 h73 h75 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u4 := (R u68 Z141 68)
  have u74 := (R u75 (R u73 (R u65 Z434 65) 73) 75)
  have u77 := (R u75 (R u73 (R u65 Z443 65) 73) 75)
  have u89 := (R u75 (R u73 (R u65 Z446 65) 73) 75)
  have u105 := (R u75 (R u73 (R u65 Z447 65) 73) 75)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u53 Z2681 53)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s35651 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5114,(R Z7667 u105 105),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1404,Z5799,Z1404,Z1404⟩,⟨(R u48 Z2260 48),(R Z6646 u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3153 u117 117),(R Z7249 u74 74),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u75 (R u73 Z541 73) 75),Z5288,Z7756,(R u75 (R u73 Z541 73) 75)⟩,⟨(R u32 Z1581 32),(R Z6102 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2435 112),(R Z6975 u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3434,(R Z7431 u77 77),Z3434,Z3434⟩⟩,⟨⟨Z920,Z5525,Z920,Z920⟩,⟨Z1845,(R Z6336 u77 77),Z1845,Z1845⟩,⟨(R u118 Z2771 118),Z7085,(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3660,Z7508,Z3660,Z3660⟩⟩,⟨⟨Z1167,Z5681,Z1167,Z1167⟩,⟨Z2019,Z6488,Z2019,Z2019⟩,⟨Z2989,(R Z7157 u105 105),Z2989,Z2989⟩,⟨Z4751,Z7588,Z4751,Z4751⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5143,(R Z7691 u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1452 96),Z5842,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2310,Z6712,Z2310,Z2310⟩,⟨(R u118 Z3202 118),(R Z7268 u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5363,(R Z7780 u105 105),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u32 Z1640 32),Z6148,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2477 112),(R Z6994 u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3496,(R Z7449 u77 77),Z3496,Z3496⟩⟩,⟨⟨Z993,Z5550,Z993,Z993⟩,⟨(R u53 Z1879 53),Z6370,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2789 53),Z7103,(R u53 Z2789 53),(R u53 Z2789 53)⟩,⟨Z3716,Z7525,Z3716,Z3716⟩⟩,⟨⟨Z1199,Z5706,Z1199,Z1199⟩,⟨(R u112 Z2061 112),(R Z6524 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3026,(R (R (R Z7195 u74 74) u77 77) u105 105),Z3026,Z3026⟩,⟨Z4854,Z7606,Z4854,Z4854⟩⟩⟩,⟨⟨⟨Z309,Z5184,(R Z7710 u89 89),Z309⟩,⟨(R (R Z1513 u77 77) u89 89),Z5865,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨(R u48 Z2349 48),(R Z6907 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7290 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z695,Z5401,Z7806,Z695⟩,⟨(R u96 Z1657 96),(R Z6196 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7019 u105 105),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3553,(R Z7467 u77 77),Z3553,Z3553⟩⟩,⟨⟨(R u68 Z1031 68),Z5580,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1955,Z6404,Z1955,Z1955⟩,⟨(R Z2838 u115 115),(R Z7120 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3829,Z7545,Z3829,Z3829⟩⟩,⟨⟨Z1255,Z5738,Z1255,Z1255⟩,⟨Z2145,Z6569,Z2145,Z2145⟩,⟨Z3067,(R Z7214 u74 74),Z3067,Z3067⟩,⟨Z5005,Z7630,Z5005,Z5005⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5247,Z7735,(R Z379 u4 4)⟩,⟨(R u96 Z1547 96),Z6046,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2389 112),Z6955,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3339,(R Z7413 u77 77),Z3339,Z3339⟩⟩,⟨⟨(R Z774 u77 77),Z5449,Z7851,(R Z774 u77 77)⟩,⟨(R u3 Z1774 3),(R Z6294 u77 77),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2671,(R Z7068 u77 77),Z2671,Z2671⟩,⟨Z3617,(R Z7490 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R Z1121 u54 54),Z5632,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1990,Z6444,Z1990,Z1990⟩,⟨Z2958,(R Z7138 u105 105),Z2958,Z2958⟩,⟨Z3864,Z7570,Z3864,Z3864⟩⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z5767,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2200,Z6606,Z2200,Z2200⟩,⟨(R u53 Z3113 53),(R (R Z7231 u74 74) u105 105),(R u53 Z3113 53),(R u53 Z3113 53)⟩,⟨Z5068,Z7649,Z5068,Z5068⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5126,(R Z7672 u105 105),(R u68 Z185 68)⟩,⟨(R u32 Z1419 32),Z5816,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),Z6660,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3157 u117 117),(R Z7254 u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u75 Z548 75),Z5304,Z7765,(R u75 Z548 75)⟩,⟨(R u96 Z1602 96),Z6118,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2457 48),Z6980,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3445,(R (R Z7435 u77 77) u89 89),Z3445,Z3445⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5530,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1850,(R Z6344 u77 77),Z1850,Z1850⟩,⟨(R u118 Z2775 118),Z7089,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3675,(R Z7512 u89 89),Z3675,Z3675⟩⟩,⟨⟨Z1181,Z5689,Z1181,Z1181⟩,⟨Z2025,(R Z6494 u89 89),Z2025,Z2025⟩,⟨Z2995,Z7167,Z2995,Z2995⟩,⟨Z4761,Z7593,Z4761,Z4761⟩⟩⟩,⟨⟨⟨Z287,Z5147,(R Z7696 u89 89),Z287⟩,⟨Z1476,Z5848,Z1476,Z1476⟩,⟨Z2314,(R Z6890 u89 89),Z2314,Z2314⟩,⟨Z3222,(R (R Z7272 u74 74) u105 105),Z3222,Z3222⟩⟩,⟨⟨Z628,Z5371,Z7785,Z628⟩,⟨(R u96 Z1645 96),Z6160,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),Z7001,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3510,(R Z7453 u77 77),Z3510,Z3510⟩⟩,⟨⟨(R Z1014 u4 4),Z5563,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6380,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2796,(R Z7107 u89 89),Z2796,Z2796⟩,⟨Z3759,Z7531,Z3759,Z3759⟩⟩,⟨⟨(R u32 Z1215 32),Z5715,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),Z6536,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3032,(R (R Z7200 u74 74) u77 77),Z3032,Z3032⟩,⟨Z4900,Z7611,Z4900,Z4900⟩⟩⟩,⟨⟨⟨Z346,Z5192,(R (R Z7715 u89 89) u105 105),Z346⟩,⟨(R (R Z1518 u77 77) u89 89),Z5869,(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨(R u48 Z2360 48),(R Z6933 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7400 u77 77) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5410,Z7815,(R (R Z720 u74 74) u77 77)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6206 u74 74) u105 105),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2557 113),(R Z7040 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3561,(R (R Z7472 u77 77) u105 105),Z3561,Z3561⟩⟩,⟨⟨(R u53 Z1046 53),Z5586,(R u53 Z1046 53),(R u53 Z1046 53)⟩,⟨Z1959,Z6414,Z1959,Z1959⟩,⟨(R Z2864 u54 54),(R Z7125 u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3842,(R Z7551 u105 105),Z3842,Z3842⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5744,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2159,(R Z6574 u105 105),Z2159,Z2159⟩,⟨Z3077,(R Z7218 u74 74),Z3077,Z3077⟩,⟨Z5056,(R Z7635 u89 89),Z5056,Z5056⟩⟩⟩,⟨⟨⟨(R u68 Z392 68),Z5260,Z7740,(R u68 Z392 68)⟩,⟨(R u96 Z1557 96),(R Z6060 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2404 48),(R Z6960 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3392,(R Z7417 u77 77),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5478,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6302 u77 77),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R Z2675 u115 115),(R Z7072 u77 77),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3632,(R Z7494 u105 105),Z3632,Z3632⟩⟩,⟨⟨Z1127,Z5636,Z1127,Z1127⟩,⟨Z1996,Z6456,Z1996,Z1996⟩,⟨(R (R Z2967 u50 50) u57 57),Z7143,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3874,Z7575,Z3874,Z3874⟩⟩,⟨⟨(R (R Z1358 u74 74) u89 89),Z5773,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u75 Z2224 75),Z6618,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u53 Z3120 53),(R Z7236 u74 74),(R u53 Z3120 53),(R u53 Z3120 53)⟩,⟨Z5072,(R Z7653 u105 105),Z5072,Z5072⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5134,Z7677,(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u32 Z1430 32),Z5827,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),Z6692,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3180 u54 54),(R (R Z7258 u74 74) u105 105),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u75 Z557 75),Z5312,Z7770,(R u75 Z557 75)⟩,⟨(R u96 Z1608 96),(R Z6128 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2465 48),(R (R Z6985 u89 89) u105 105),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3456,(R (R Z7440 u77 77) u89 89),Z3456,Z3456⟩⟩,⟨⟨(R u3 Z944 3),Z5537,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1856,Z6354,Z1856,Z1856⟩,⟨(R u118 Z2779 118),Z7094,(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3697,(R Z7516 u89 89),Z3697,Z3697⟩⟩,⟨⟨Z1189,Z5696,Z1189,Z1189⟩,⟨(R u48 Z2039 48),(R Z6502 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,Z7171,Z3005,Z3005⟩,⟨Z4779,Z7597,Z4779,Z4779⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5167,(R Z7701 u89 89),(R (R Z294 u66 66) u69 69)⟩,⟨Z1482,Z5852,Z1482,Z1482⟩,⟨Z2335,(R Z6894 u105 105),Z2335,Z2335⟩,⟨Z3235,(R (R Z7277 u74 74) u105 105),Z3235,Z3235⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5376,Z7794,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1649 96),(R Z6178 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2485 112),Z7006,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3522,(R Z7458 u77 77),Z3522,Z3522⟩⟩,⟨⟨Z1019,Z5571,Z1019,Z1019⟩,⟨Z1924,Z6392,Z1924,Z1924⟩,⟨Z2807,(R Z7111 u105 105),Z2807,Z2807⟩,⟨Z3763,Z7536,Z3763,Z3763⟩⟩,⟨⟨(R u96 Z1229 96),Z5727,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6544 u105 105),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3046 u115 115),(R (R Z7204 u74 74) u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z4910,(R Z7616 u105 105),Z4910,Z4910⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5211,(R Z7720 u89 89),(R Z351 u67 67)⟩,⟨(R u32 Z1523 32),Z5879,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),Z6946,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3320,(R (R Z7404 u77 77) u105 105),Z3320,Z3320⟩⟩,⟨⟨Z738,Z5415,(R Z7822 u105 105),Z738⟩,⟨Z1749,(R Z6218 u74 74),Z1749,Z1749⟩,⟨Z2646,(R Z7044 u74 74),Z2646,Z2646⟩,⟨Z3579,(R Z7477 u77 77),Z3579,Z3579⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5603,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u118 Z1967 118),(R Z6422 u105 105),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2878 118),Z7129,(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z3852,Z7562,Z3852,Z3852⟩⟩,⟨⟨Z1315,Z5748,Z1315,Z1315⟩,⟨(R Z2183 u105 105),Z6588,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3100,(R Z7223 u74 74),Z3100,Z3100⟩,⟨Z5060,(R Z7640 u89 89),Z5060,Z5060⟩⟩⟩,⟨⟨⟨Z475,Z5264,Z7745,Z475⟩,⟨(R u96 Z1561 96),(R Z6074 u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2410 48),(R Z6964 u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3397,(R Z7422 u77 77),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5508,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,(R Z6310 u77 77),Z1818,Z1818⟩,⟨(R Z2679 u115 115),(R Z7076 u77 77),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3639,Z7499,Z3639,Z3639⟩⟩,⟨⟨(R u118 Z1131 118),Z5649,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2006,(R Z6466 u105 105),Z2006,Z2006⟩,⟨Z2973,Z7148,Z2973,Z2973⟩,⟨Z3878,(R Z7579 u89 89),Z3878,Z3878⟩⟩,⟨⟨Z1371,Z5781,Z1371,Z1371⟩,⟨(R u75 Z2235 75),Z6626,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3137,(R (R Z7240 u74 74) u89 89),Z3137,Z3137⟩,⟨Z5090,Z7658,Z5090,Z5090⟩⟩⟩⟩,⟨⟨⟨⟨Z247,Z5138,Z7687,Z247⟩,⟨(R u96 Z1444 96),Z5836,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2300,Z6704,Z2300,Z2300⟩,⟨(R u118 Z3189 118),(R Z7263 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z588 u11 11),Z5340,Z7775,(R Z588 u11 11)⟩,⟨(R u32 Z1632 32),Z6136,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2472 112),(R Z6990 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3488,(R Z7444 u77 77),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5541,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u68 Z1864 68),Z6362,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7098,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,⟨Z3704,(R Z7521 u89 89),Z3704,Z3704⟩⟩,⟨⟨Z1195,Z5702,Z1195,Z1195⟩,⟨(R u48 Z2047 48),(R Z6512 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7191 u74 74) u77 77) u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z4840,Z7602,Z4840,Z4840⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5176,(R (R Z7705 u89 89) u105 105),(R Z299 u66 66)⟩,⟨Z1486,Z5859,Z1486,Z1486⟩,⟨(R Z2345 u77 77),(R (R Z6902 u74 74) u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3261,(R Z7282 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z678,Z5391,(R Z7801 u105 105),Z678⟩,⟨(R u96 Z1653 96),(R Z6186 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7014,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3531,(R Z7462 u77 77),Z3531,Z3531⟩⟩,⟨⟨Z1024,Z5576,Z1024,Z1024⟩,⟨(R Z1950 u54 54),Z6400,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2833,Z7116,Z2833,Z2833⟩,⟨Z3801,Z7540,Z3801,Z3801⟩⟩,⟨⟨(R u96 Z1238 96),Z5733,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,Z6558,Z2136,Z2136⟩,⟨(R Z3051 u115 115),(R (R Z7208 u74 74) u105 105),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z4932,Z7622,Z4932,Z4932⟩⟩⟩,⟨⟨⟨Z357,Z5230,(R Z7730 u89 89),Z357⟩,⟨(R u32 Z1533 32),Z5943,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),Z6950,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,(R Z7409 u77 77),Z3331,Z3331⟩⟩,⟨⟨(R Z747 u11 11),Z5427,(R Z7831 u105 105),(R Z747 u11 11)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6226 u74 74),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7049 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3613,(R Z7485 u77 77),Z3613,Z3613⟩⟩,⟨⟨Z1095,Z5625,Z1095,Z1095⟩,⟨Z1977,Z6434,Z1977,Z1977⟩,⟨(R u113 Z2924 113),Z7134,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3860,Z7566,Z3860,Z3860⟩⟩,⟨⟨Z1327,Z5752,Z1327,Z1327⟩,⟨(R (R Z2187 u74 74) u105 105),Z6596,(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3105,(R (R Z7227 u74 74) u89 89),Z3105,Z3105⟩,⟨Z5064,Z7644,Z5064,Z5064⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5272,(R Z7750 u105 105),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1576 32),Z6090,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2430 112),Z6970,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3418,(R Z7426 u77 77),Z3418,Z3418⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5520,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1830,(R (R Z6322 u77 77) u105 105),Z1830,Z1830⟩,⟨(R u53 (R u49 Z2698 49) 53),(R Z7081 u77 77),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩,⟨Z3652,Z7503,Z3652,Z3652⟩⟩,⟨⟨Z1148,Z5665,Z1148,Z1148⟩,⟨Z2015,Z6478,Z2015,Z2015⟩,⟨Z2982,(R Z7152 u105 105),Z2982,Z2982⟩,⟨Z3883,(R Z7584 u89 89),Z3883,Z3883⟩⟩,⟨⟨(R u75 Z1394 75),Z5786,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2249 48),(R Z6638 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3144,(R (R Z7245 u74 74) u89 89),Z3144,Z3144⟩,⟨Z5104,Z7663,Z5104,Z5104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5116,(R Z7669 u105 105),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u75 Z1406 75),Z5801,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2261 48),(R Z6648 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3154,(R (R Z7250 u74 74) u105 105),Z3154,Z3154⟩⟩,⟨⟨(R u75 (R u73 Z542 73) 75),Z5293,Z7758,(R u75 (R u73 Z542 73) 75)⟩,⟨(R u32 Z1582 32),(R Z6110 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2436 112),Z6976,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3436,(R Z7432 u77 77),Z3436,Z3436⟩⟩,⟨⟨Z922,Z5526,Z922,Z922⟩,⟨Z1846,(R Z6338 u77 77),Z1846,Z1846⟩,⟨(R u118 Z2772 118),Z7086,(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3665,Z7509,Z3665,Z3665⟩⟩,⟨⟨Z1173,Z5683,Z1173,Z1173⟩,⟨Z2021,Z6490,Z2021,Z2021⟩,⟨Z2991,Z7159,Z2991,Z2991⟩,⟨Z4755,Z7589,Z4755,Z4755⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5144,(R Z7693 u89 89),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1457 96),Z5843,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2311,Z6887,Z2311,Z2311⟩,⟨(R u118 Z3204 118),(R Z7269 u74 74),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R u68 Z611 68),Z5368,(R Z7781 u105 105),(R u68 Z611 68)⟩,⟨(R u32 Z1642 32),Z6153,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2478 112),Z6997,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3498,(R Z7450 u77 77),Z3498,Z3498⟩⟩,⟨⟨Z1002,Z5559,Z1002,Z1002⟩,⟨(R u53 Z1885 53),Z6372,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2790 53),Z7104,(R u53 Z2790 53),(R u53 Z2790 53)⟩,⟨Z3733,Z7527,Z3733,Z3733⟩⟩,⟨⟨Z1200,Z5707,Z1200,Z1200⟩,⟨(R u112 Z2064 112),(R Z6528 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3028,(R (R Z7196 u74 74) u77 77),Z3028,Z3028⟩,⟨Z4858,Z7608,Z4858,Z4858⟩⟩⟩,⟨⟨⟨Z310,Z5185,(R Z7711 u89 89),Z310⟩,⟨(R Z1514 u89 89),Z5866,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2350 48),(R (R Z6910 u74 74) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7291 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z697,Z5404,Z7812,Z697⟩,⟨(R u96 Z1658 96),(R Z6198 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7024,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3555,(R (R Z7468 u77 77) u105 105),Z3555,Z3555⟩⟩,⟨⟨(R u68 Z1035 68),Z5581,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u118 Z1956 118),(R Z6406 u89 89),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7121 u89 89) u105 105),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3830,(R Z7546 u105 105),Z3830,Z3830⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5741,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2146,Z6570,Z2146,Z2146⟩,⟨Z3073,(R Z7215 u74 74),Z3073,Z3073⟩,⟨Z5007,Z7631,Z5007,Z5007⟩⟩⟩,⟨⟨⟨(R u68 Z380 68),Z5253,Z7737,(R u68 Z380 68)⟩,⟨(R u96 Z1548 96),Z6050,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2390 112),Z6956,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3341,(R Z7414 u77 77),Z3341,Z3341⟩⟩,⟨⟨Z777,Z5451,Z777,Z777⟩,⟨(R u3 Z1783 3),(R Z6298 u77 77),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2672,(R Z7069 u77 77),Z2672,Z2672⟩,⟨Z3618,Z7491,Z3618,Z3618⟩⟩,⟨⟨Z1122,Z5633,Z1122,Z1122⟩,⟨Z1992,Z6448,Z1992,Z1992⟩,⟨Z2959,Z7139,Z2959,Z2959⟩,⟨Z3866,(R Z7571 u105 105),Z3866,Z3866⟩⟩,⟨⟨(R Z1355 u89 89),Z5768,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2201,Z6608,Z2201,Z2201⟩,⟨(R u53 Z3114 53),(R Z7232 u74 74),(R u53 Z3114 53),(R u53 Z3114 53)⟩,⟨Z5069,Z7650,Z5069,Z5069⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5127,Z7674,(R u68 Z186 68)⟩,⟨(R u32 Z1420 32),Z5820,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),Z6664,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R Z7255 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u75 (R u73 Z550 73) 75),Z5305,Z7767,(R u75 (R u73 Z550 73) 75)⟩,⟨(R u96 Z1603 96),Z6120,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2458 48),Z6981,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3447,(R (R Z7436 u77 77) u89 89),Z3447,Z3447⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5531,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1852,(R Z6346 u77 77),Z1852,Z1852⟩,⟨(R u118 Z2776 118),Z7091,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3677,(R Z7513 u89 89),Z3677,Z3677⟩⟩,⟨⟨Z1185,Z5690,Z1185,Z1185⟩,⟨Z2027,(R Z6496 u89 89),Z2027,Z2027⟩,⟨Z2997,Z7168,Z2997,Z2997⟩,⟨Z4763,Z7594,Z4763,Z4763⟩⟩⟩,⟨⟨⟨Z288,Z5158,(R Z7697 u89 89),Z288⟩,⟨Z1477,Z5849,Z1477,Z1477⟩,⟨Z2315,Z6891,Z2315,Z2315⟩,⟨Z3228,(R (R Z7274 u74 74) u105 105),Z3228,Z3228⟩⟩,⟨⟨Z634,Z5372,Z7791,Z634⟩,⟨(R u96 Z1646 96),Z6164,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2482 112),(R Z7002 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3512,(R (R Z7454 u77 77) u105 105),Z3512,Z3512⟩⟩,⟨⟨(R Z1015 u4 4),Z5568,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6386,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2797,Z7108,Z2797,Z2797⟩,⟨Z3760,(R Z7532 u105 105),Z3760,Z3760⟩⟩,⟨⟨(R u32 Z1218 32),Z5716,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),Z6538,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3035,(R (R Z7201 u74 74) u77 77),Z3035,Z3035⟩,⟨Z4903,(R Z7612 u105 105),Z4903,Z4903⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5197,(R (R Z7716 u89 89) u105 105),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1520 32),Z5870,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),(R Z6937 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7401 u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z721 u77 77),Z5411,Z7816,(R Z721 u77 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6208 u74 74) u105 105),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2558 113),(R Z7041 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3564,(R (R Z7473 u77 77) u105 105),Z3564,Z3564⟩⟩,⟨⟨(R u53 Z1051 53),Z5591,(R u53 Z1051 53),(R u53 Z1051 53)⟩,⟨(R u118 Z1960 118),Z6416,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2865,(R Z7126 u89 89),Z2865,Z2865⟩,⟨Z3847,Z7553,Z3847,Z3847⟩⟩,⟨⟨Z1307,Z5745,Z1307,Z1307⟩,⟨Z2162,(R Z6576 u105 105),Z2162,Z2162⟩,⟨Z3078,(R Z7219 u74 74),Z3078,Z3078⟩,⟨Z5057,(R (R Z7636 u89 89) u105 105),Z5057,Z5057⟩⟩⟩,⟨⟨⟨Z403,Z5261,(R Z7741 u105 105),Z403⟩,⟨(R u96 Z1558 96),Z6062,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2405 48),Z6961,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3393,(R Z7419 u77 77),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5484,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6304 u77 77),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R Z2676 u115 115),(R Z7073 u77 77),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3633,Z7495,Z3633,Z3633⟩⟩,⟨⟨(R u118 Z1128 118),Z5637,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1997,Z6458,Z1997,Z1997⟩,⟨(R (R Z2968 u50 50) u57 57),Z7144,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3875,Z7576,Z3875,Z3875⟩⟩,⟨⟨(R Z1359 u74 74),Z5775,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u75 Z2225 75),Z6620,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3121,(R Z7237 u74 74),Z3121,Z3121⟩,⟨Z5077,Z7654,Z5077,Z5077⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5135,Z7682,(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1431 32),Z5830,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2285 112),Z6696,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3181,(R Z7259 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5330,Z7772,(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1627 32),Z6130,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2466 48),(R Z6986 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3460,(R (R Z7441 u77 77) u89 89),Z3460,Z3460⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5538,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u68 Z1857 68),Z6356,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u118 Z2780 118),Z7095,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3699,(R Z7518 u89 89),Z3699,Z3699⟩⟩,⟨⟨Z1190,Z5697,Z1190,Z1190⟩,⟨(R u48 Z2041 48),(R Z6504 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,(R (R Z7188 u74 74) u77 77),Z3006,Z3006⟩,⟨Z4794,(R Z7598 u105 105),Z4794,Z4794⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5172,(R Z7702 u89 89),(R (R Z295 u66 66) u69 69)⟩,⟨Z1483,Z5855,Z1483,Z1483⟩,⟨(R Z2342 u105 105),Z6895,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3248,(R Z7279 u74 74),Z3248,Z3248⟩⟩,⟨⟨Z671,Z5378,(R Z7797 u105 105),Z671⟩,⟨(R u96 Z1650 96),(R Z6180 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2487 112),Z7008,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3524,(R Z7459 u77 77),Z3524,Z3524⟩⟩,⟨⟨(R u68 Z1021 68),Z5573,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1929,Z6394,Z1929,Z1929⟩,⟨Z2821,Z7112,Z2821,Z2821⟩,⟨Z3764,Z7537,Z3764,Z3764⟩⟩,⟨⟨(R u96 Z1232 96),Z5730,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6546,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3047 u115 115),(R Z7205 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z4916,(R Z7617 u105 105),Z4916,Z4916⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5217,(R Z7727 u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1530 32),(R Z5895 u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2375 112),Z6947,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3324,(R Z7405 u77 77),Z3324,Z3324⟩⟩,⟨⟨Z739,Z5416,(R Z7827 u105 105),Z739⟩,⟨Z1750,(R Z6220 u74 74),Z1750,Z1750⟩,⟨Z2647,(R Z7045 u74 74),Z2647,Z2647⟩,⟨Z3589,(R Z7478 u77 77),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5610,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u118 Z1969 118),(R Z6424 u105 105),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2879 118),(R Z7130 u105 105),(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z3854,Z7563,Z3854,Z3854⟩⟩,⟨⟨Z1316,Z5749,Z1316,Z1316⟩,⟨(R (R Z2184 u74 74) u105 105),Z6590,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3101,(R Z7224 u74 74),Z3101,Z3101⟩,⟨Z5061,(R Z7641 u89 89),Z5061,Z5061⟩⟩⟩,⟨⟨⟨Z478,Z5265,Z7746,Z478⟩,⟨(R u32 Z1573 32),(R Z6076 u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2411 48),Z6965,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3399,(R (R Z7423 u77 77) u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5510,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1819,(R Z6314 u77 77),Z1819,Z1819⟩,⟨(R u53 (R u49 Z2692 49) 53),(R Z7078 u77 77),(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩,⟨Z3641,Z7500,Z3641,Z3641⟩⟩,⟨⟨(R u118 Z1140 118),Z5651,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2007,(R Z6468 u105 105),Z2007,Z2007⟩,⟨Z2976,Z7149,Z2976,Z2976⟩,⟨Z3879,(R Z7580 u89 89),Z3879,Z3879⟩⟩,⟨⟨Z1373,Z5782,Z1373,Z1373⟩,⟨(R Z2236 u105 105),Z6628,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3138,(R (R (R Z7241 u74 74) u89 89) u105 105),Z3138,Z3138⟩,⟨Z5091,Z7659,Z5091,Z5091⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z5139,(R Z7688 u89 89),Z261⟩,⟨(R u96 Z1445 96),Z5837,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2302,Z6706,Z2302,Z2302⟩,⟨(R u118 Z3192 118),(R Z7264 u74 74),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5345,(R Z7776 u105 105),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1633 32),Z6140,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2473 112),(R Z6991 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3489,(R Z7445 u77 77),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5543,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1865,Z6364,Z1865,Z1865⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7099,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3706,Z7522,Z3706,Z3706⟩⟩,⟨⟨Z1196,Z5703,Z1196,Z1196⟩,⟨(R u48 Z2048 48),(R Z6518 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7192 u74 74) u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z4844,Z7603,Z4844,Z4844⟩⟩⟩,⟨⟨⟨Z300,Z5177,(R Z7706 u89 89),Z300⟩,⟨Z1490,Z5861,Z1490,Z1490⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z6903 u74 74),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3262,(R Z7287 u74 74),Z3262,Z3262⟩⟩,⟨⟨Z679,Z5393,(R Z7802 u105 105),Z679⟩,⟨(R u96 Z1654 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2550 113),Z7015,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3533,(R Z7464 u77 77),Z3533,Z3533⟩⟩,⟨⟨(R u68 Z1025 68),Z5577,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1951,Z6401,Z1951,Z1951⟩,⟨(R (R Z2834 u115 115) u117 117),Z7117,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3823,Z7542,Z3823,Z3823⟩⟩,⟨⟨(R u96 Z1241 96),Z5735,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2139,Z6560,Z2139,Z2139⟩,⟨Z3052,(R Z7211 u74 74),Z3052,Z3052⟩,⟨Z4953,Z7627,Z4953,Z4953⟩⟩⟩,⟨⟨⟨Z363,Z5236,(R Z7731 u89 89),Z363⟩,⟨(R u32 Z1534 32),Z5951,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),Z6951,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,(R Z7410 u77 77),Z3333,Z3333⟩⟩,⟨⟨Z748,Z5430,Z7837,Z748⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6228 u74 74),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7050 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3614,(R Z7486 u77 77),Z3614,Z3614⟩⟩,⟨⟨Z1100,Z5628,Z1100,Z1100⟩,⟨Z1978,Z6436,Z1978,Z1978⟩,⟨(R u113 Z2930 113),Z7135,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3861,(R Z7567 u89 89),Z3861,Z3861⟩⟩,⟨⟨Z1330,Z5762,Z1330,Z1330⟩,⟨(R Z2188 u74 74),Z6600,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u53 Z3107 53),(R Z7228 u74 74),(R u53 Z3107 53),(R u53 Z3107 53)⟩,⟨Z5065,(R Z7645 u105 105),Z5065,Z5065⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5278,(R Z7751 u105 105),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1578 32),Z6092,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2431 112),(R Z6971 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3420,(R (R Z7427 u77 77) u105 105),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5521,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1832,(R (R Z6324 u77 77) u105 105),Z1832,Z1832⟩,⟨(R u53 (R u49 Z2699 49) 53),Z7082,(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩,⟨Z3654,Z7504,Z3654,Z3654⟩⟩,⟨⟨Z1160,Z5671,Z1160,Z1160⟩,⟨Z2016,Z6480,Z2016,Z2016⟩,⟨Z2984,(R Z7154 u105 105),Z2984,Z2984⟩,⟨Z3884,(R Z7585 u89 89),Z3884,Z3884⟩⟩,⟨⟨Z1395,Z5787,Z1395,Z1395⟩,⟨(R u48 Z2254 48),(R Z6640 u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3147,(R (R Z7246 u74 74) u89 89),Z3147,Z3147⟩,⟨Z5108,Z7664,Z5108,Z5108⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5120,(R Z7670 u105 105),(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1408 u89 89),Z5813,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2269 112),(R Z6650 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3155 u117 117),(R Z7251 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u75 Z544 75),Z5298,Z7763,(R u75 Z544 75)⟩,⟨(R u96 Z1599 96),(R Z6112 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2437 112),Z6978,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3437,(R Z7433 u77 77),Z3437,Z3437⟩⟩,⟨⟨Z927,Z5528,Z927,Z927⟩,⟨Z1847,(R Z6340 u77 77),Z1847,Z1847⟩,⟨(R u118 Z2773 118),Z7087,(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3668,Z7510,Z3668,Z3668⟩⟩,⟨⟨Z1175,Z5684,Z1175,Z1175⟩,⟨Z2022,Z6491,Z2022,Z2022⟩,⟨Z2993,Z7160,Z2993,Z2993⟩,⟨Z4756,(R Z7590 u105 105),Z4756,Z4756⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5145,(R Z7694 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1458 96),Z5844,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2312,Z6888,Z2312,Z2312⟩,⟨Z3207,(R Z7270 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z621,Z5369,Z7783,Z621⟩,⟨(R u96 Z1643 96),Z6156,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2479 112),Z6998,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3500,(R Z7451 u77 77),Z3500,Z3500⟩⟩,⟨⟨Z1004,Z5560,Z1004,Z1004⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6374 u105 105),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u53 Z2791 53),Z7105,(R u53 Z2791 53),(R u53 Z2791 53)⟩,⟨Z3756,Z7528,Z3756,Z3756⟩⟩,⟨⟨(R u32 Z1209 32),Z5712,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),(R Z6530 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3029,(R (R Z7198 u74 74) u77 77),Z3029,Z3029⟩,⟨Z4869,Z7609,Z4869,Z4869⟩⟩⟩,⟨⟨⟨Z335,Z5186,(R (R Z7712 u89 89) u105 105),Z335⟩,⟨(R (R Z1515 u77 77) u89 89),Z5867,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2351 48),(R Z6911 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7398 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5405,Z7813,(R (R Z718 u74 74) u77 77)⟩,⟨Z1712,(R Z6200 u74 74),Z1712,Z1712⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7038 u74 74) u77 77),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3559,(R (R Z7470 u77 77) u105 105),Z3559,Z3559⟩⟩,⟨⟨Z1037,Z5584,Z1037,Z1037⟩,⟨Z1957,(R Z6408 u89 89),Z1957,Z1957⟩,⟨Z2840,(R Z7122 u89 89),Z2840,Z2840⟩,⟨Z3831,(R Z7548 u105 105),Z3831,Z3831⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5742,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2153,Z6571,Z2153,Z2153⟩,⟨Z3074,(R (R Z7216 u74 74) u89 89),Z3074,Z3074⟩,⟨Z5022,(R Z7633 u89 89),Z5022,Z5022⟩⟩⟩,⟨⟨⟨(R u68 Z385 68),Z5258,Z7738,(R u68 Z385 68)⟩,⟨(R u96 Z1549 96),Z6054,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2402 48),Z6957,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3375,(R Z7415 u77 77),Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5459,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6299 u77 77),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2673,(R Z7070 u77 77),Z2673,Z2673⟩,⟨Z3619,Z7492,Z3619,Z3619⟩⟩,⟨⟨Z1124,Z5634,Z1124,Z1124⟩,⟨Z1993,(R Z6450 u89 89),Z1993,Z1993⟩,⟨Z2962,Z7141,Z2962,Z2962⟩,⟨Z3868,Z7572,Z3868,Z3868⟩⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z5770,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2203,Z6614,Z2203,Z2203⟩,⟨Z3115,(R Z7234 u74 74),Z3115,Z3115⟩,⟨Z5070,Z7651,Z5070,Z5070⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5129,Z7675,(R u68 Z187 68)⟩,⟨(R u32 Z1425 32),Z5824,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),Z6668,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3164,(R Z7256 u74 74),Z3164,Z3164⟩⟩,⟨⟨(R u75 (R u73 Z551 73) 75),Z5306,Z7768,(R u75 (R u73 Z551 73) 75)⟩,⟨(R u96 Z1606 96),Z6124,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2461 48),(R Z6982 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3452,(R (R (R Z7437 u77 77) u89 89) u105 105),Z3452,Z3452⟩⟩,⟨⟨Z936,Z5534,Z936,Z936⟩,⟨(R u68 Z1853 68),(R Z6348 u77 77),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u118 Z2777 118),Z7092,(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3679,(R Z7514 u89 89),Z3679,Z3679⟩⟩,⟨⟨Z1186,Z5692,Z1186,Z1186⟩,⟨Z2028,(R Z6498 u89 89),Z2028,Z2028⟩,⟨Z2998,Z7169,Z2998,Z2998⟩,⟨Z4772,Z7595,Z4772,Z4772⟩⟩⟩,⟨⟨⟨Z289,Z5160,(R (R Z7698 u89 89) u105 105),Z289⟩,⟨Z1478,Z5850,Z1478,Z1478⟩,⟨Z2319,Z6892,Z2319,Z2319⟩,⟨Z3232,(R (R Z7275 u74 74) u105 105),Z3232,Z3232⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5374,Z7792,(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1647 96),Z6168,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2483 112),Z7003,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3515,(R Z7455 u77 77),Z3515,Z3515⟩⟩,⟨⟨Z1016,Z5569,Z1016,Z1016⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6388,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u53 Z2801 53),Z7109,(R u53 Z2801 53),(R u53 Z2801 53)⟩,⟨Z3761,Z7533,Z3761,Z3761⟩⟩,⟨⟨(R u32 Z1219 32),Z5718,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),Z6540,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3037,(R Z7202 u74 74),Z3037,Z3037⟩,⟨Z4904,(R Z7614 u105 105),Z4904,Z4904⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5203,(R (R Z7717 u89 89) u105 105),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1521 32),Z5871,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),(R (R Z6939 u77 77) u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7402 u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z723 u74 74),Z5413,(R Z7819 u105 105),(R Z723 u74 74)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6210 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2628,(R (R Z7042 u74 74) u89 89),Z2628,Z2628⟩,⟨Z3572,(R Z7475 u77 77),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5597,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u118 Z1962 118),Z6418,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R Z2866 u54 54),(R Z7127 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3848,Z7554,Z3848,Z3848⟩⟩,⟨⟨Z1310,Z5746,Z1310,Z1310⟩,⟨Z2176,Z6580,Z2176,Z2176⟩,⟨Z3092,(R (R Z7220 u74 74) u105 105),Z3092,Z3092⟩,⟨Z5058,(R Z7637 u89 89),Z5058,Z5058⟩⟩⟩,⟨⟨⟨Z471,Z5262,Z7742,Z471⟩,⟨(R u96 Z1559 96),Z6064,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2407 48),Z6962,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,(R Z7420 u77 77),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5487,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6306 u77 77) u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R Z2677 u115 115),(R Z7074 u77 77),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3635,Z7497,Z3635,Z3635⟩⟩,⟨⟨Z1129,Z5641,Z1129,Z1129⟩,⟨Z1999,Z6460,Z1999,Z1999⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7145 u105 105),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3876,Z7577,Z3876,Z3876⟩⟩,⟨⟨Z1360,Z5776,Z1360,Z1360⟩,⟨Z2232,Z6622,Z2232,Z2232⟩,⟨(R u53 Z3125 53),(R (R Z7238 u74 74) u89 89),(R u53 Z3125 53),(R u53 Z3125 53)⟩,⟨Z5083,Z7656,Z5083,Z5083⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5136,Z7684,(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u32 Z1432 32),Z5831,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2287 112),Z6700,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3182 u54 54),(R Z7261 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z565,Z5336,Z7773,Z565⟩,⟨(R u32 Z1628 32),Z6132,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2468 48),(R Z6988 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3462,(R (R Z7442 u77 77) u89 89),Z3462,Z3462⟩⟩,⟨⟨Z967,Z5539,Z967,Z967⟩,⟨(R u68 Z1859 68),(R Z6358 u89 89),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z7096 u89 89),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,⟨Z3701,(R Z7519 u89 89),Z3701,Z3701⟩⟩,⟨⟨Z1192,Z5699,Z1192,Z1192⟩,⟨(R u48 Z2044 48),(R (R Z6506 u89 89) u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,(R (R Z7189 u74 74) u77 77),Z3009,Z3009⟩,⟨Z4831,Z7599,Z4831,Z4831⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5173,(R Z7703 u89 89),(R (R Z296 u66 66) u69 69)⟩,⟨Z1484,Z5856,Z1484,Z1484⟩,⟨(R (R Z2343 u77 77) u105 105),Z6897,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3258,(R Z7280 u74 74),Z3258,Z3258⟩⟩,⟨⟨Z676,Z5381,(R Z7799 u105 105),Z676⟩,⟨(R u96 Z1651 96),(R Z6182 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2508 113),Z7010,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3525,(R Z7460 u77 77),Z3525,Z3525⟩⟩,⟨⟨Z1022,Z5574,Z1022,Z1022⟩,⟨Z1931,Z6396,Z1931,Z1931⟩,⟨Z2822,Z7114,Z2822,Z2822⟩,⟨Z3794,Z7538,Z3794,Z3794⟩⟩,⟨⟨(R u96 Z1235 96),Z5731,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6548,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3049 u115 115),(R Z7206 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z4926,Z7620,Z4926,Z4926⟩⟩⟩,⟨⟨⟨Z353,Z5221,(R Z7728 u89 89),Z353⟩,⟨(R u32 Z1531 32),Z5930,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),(R Z6948 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3326,(R Z7407 u77 77),Z3326,Z3326⟩⟩,⟨⟨Z740,Z5417,(R Z7828 u105 105),Z740⟩,⟨Z1755,(R Z6222 u74 74),Z1755,Z1755⟩,⟨Z2648,(R (R Z7046 u74 74) u105 105),Z2648,Z2648⟩,⟨Z3595,(R Z7483 u77 77),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5618,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u118 Z1970 118),Z6426,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2891,Z7131,Z2891,Z2891⟩,⟨Z3857,Z7564,Z3857,Z3857⟩⟩,⟨⟨Z1317,Z5750,Z1317,Z1317⟩,⟨(R (R Z2185 u74 74) u105 105),Z6592,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3103,(R Z7225 u74 74),Z3103,Z3103⟩,⟨Z5062,(R Z7642 u89 89),Z5062,Z5062⟩⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5266,Z7747,(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1574 32),Z6080,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2428 112),Z6968,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3412,(R Z7424 u77 77),Z3412,Z3412⟩⟩,⟨⟨Z883,Z5514,Z883,Z883⟩,⟨Z1820,(R Z6318 u77 77),Z1820,Z1820⟩,⟨(R u53 (R u49 Z2693 49) 53),(R Z7079 u77 77),(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩,⟨Z3644,(R Z7501 u89 89),Z3644,Z3644⟩⟩,⟨⟨(R u118 Z1141 118),Z5652,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2010,Z6470,Z2010,Z2010⟩,⟨Z2978,Z7150,Z2978,Z2978⟩,⟨Z3880,(R (R Z7581 u89 89) u105 105),Z3880,Z3880⟩⟩,⟨⟨Z1375,Z5784,Z1375,Z1375⟩,⟨(R u48 Z2247 48),(R Z6630 u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3141,(R (R Z7242 u74 74) u89 89),Z3141,Z3141⟩,⟨Z5097,(R Z7660 u105 105),Z5097,Z5097⟩⟩⟩⟩,⟨⟨⟨⟨Z262,Z5140,(R Z7689 u89 89),Z262⟩,⟨(R u96 Z1446 96),Z5840,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2306,Z6708,Z2306,Z2306⟩,⟨(R u118 Z3193 118),(R (R Z7265 u74 74) u105 105),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z591 u4 4),Z5360,(R Z7778 u105 105),(R Z591 u4 4)⟩,⟨(R u32 Z1636 32),(R Z6142 u105 105),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2475 112),Z6992,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3493,(R (R Z7446 u77 77) u105 105),Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5547,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1871,Z6366,Z1871,Z1871⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7100 u105 105),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,⟨Z3710,Z7523,Z3710,Z3710⟩⟩,⟨⟨Z1197,Z5704,Z1197,Z1197⟩,⟨(R u48 Z2050 48),(R Z6520 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7193 u74 74) u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4846,Z7604,Z4846,Z4846⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5180,(R Z7708 u89 89),(R u3 Z305 3)⟩,⟨Z1501,Z5862,Z1501,Z1501⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z6904 u74 74),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3264,(R Z7288 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z680,Z5394,Z7804,Z680⟩,⟨(R u96 Z1655 96),(R (R Z6192 u74 74) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2551 113),(R Z7016 u105 105),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3534,(R Z7465 u77 77),Z3534,Z3534⟩⟩,⟨⟨(R u68 Z1027 68),Z5578,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u118 Z1953 118),Z6402,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7118 u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3827,Z7543,Z3827,Z3827⟩⟩,⟨⟨(R u96 Z1242 96),Z5736,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2142,Z6564,Z2142,Z2142⟩,⟨Z3054,(R Z7212 u74 74),Z3054,Z3054⟩,⟨Z4980,Z7628,Z4980,Z4980⟩⟩⟩,⟨⟨⟨Z377,Z5240,Z7733,Z377⟩,⟨(R u32 Z1535 32),(R Z6042 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),(R Z6952 u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,(R Z7411 u77 77),Z3335,Z3335⟩⟩,⟨⟨(R Z749 u11 11),Z5436,Z7838,(R Z749 u11 11)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6230 u74 74),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7051 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3615,(R Z7487 u77 77),Z3615,Z3615⟩⟩,⟨⟨Z1101,Z5629,Z1101,Z1101⟩,⟨Z1988,Z6440,Z1988,Z1988⟩,⟨(R (R Z2942 u89 89) u105 105),Z7136,(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z3862,Z7568,Z3862,Z3862⟩⟩,⟨⟨Z1348,Z5764,Z1348,Z1348⟩,⟨Z2189,(R Z6602 u105 105),Z2189,Z2189⟩,⟨Z3108,(R Z7229 u74 74),Z3108,Z3108⟩,⟨Z5066,Z7646,Z5066,Z5066⟩⟩⟩,⟨⟨⟨(R Z485 u2 2),Z5280,(R Z7753 u105 105),(R Z485 u2 2)⟩,⟨(R u32 Z1579 32),Z6098,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2432 112),Z6972,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3432,(R Z7428 u77 77),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5522,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1843 u4 4),(R Z6326 u77 77),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u53 (R u49 Z2700 49) 53),Z7083,(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩,⟨Z3656,(R Z7505 u105 105),Z3656,Z3656⟩⟩,⟨⟨Z1161,Z5675,Z1161,Z1161⟩,⟨Z2017,Z6482,Z2017,Z2017⟩,⟨Z2985,(R Z7155 u105 105),Z2985,Z2985⟩,⟨Z3885,(R Z7586 u89 89),Z3885,Z3885⟩⟩,⟨⟨(R u75 Z1396 75),Z5788,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2255 48),(R Z6642 u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3150,(R (R Z7247 u74 74) u89 89),Z3150,Z3150⟩,⟨Z5110,Z7665,Z5110,Z5110⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z184 68),Z5122,(R Z7671 u105 105),(R u68 Z184 68)⟩,⟨(R u32 Z1418 32),Z5815,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2273 112),(R Z6652 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3156 u117 117),(R Z7253 u74 74),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u75 Z545 75),Z5303,Z7764,(R u75 Z545 75)⟩,⟨(R u96 Z1600 96),Z6114,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2456 48),Z6979,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3439,(R (R Z7434 u77 77) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5529,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u68 Z1848 68),(R Z6342 u77 77),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u118 Z2774 118),(R Z7088 u105 105),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3672,Z7511,Z3672,Z3672⟩⟩,⟨⟨Z1178,Z5686,Z1178,Z1178⟩,⟨Z2024,Z6492,Z2024,Z2024⟩,⟨Z2994,Z7161,Z2994,Z2994⟩,⟨Z4757,Z7591,Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5146,(R Z7695 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨Z1466,Z5847,Z1466,Z1466⟩,⟨Z2313,Z6889,Z2313,Z2313⟩,⟨Z3211,(R Z7271 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z622,Z5370,Z7784,Z622⟩,⟨(R u96 Z1644 96),Z6158,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2480 112),Z6999,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3503,(R Z7452 u77 77),Z3503,Z3503⟩⟩,⟨⟨(R Z1010 u4 4),Z5562,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1899,(R Z6376 u105 105),Z1899,Z1899⟩,⟨Z2795,Z7106,Z2795,Z2795⟩,⟨Z3758,Z7530,Z3758,Z3758⟩⟩,⟨⟨(R u32 Z1212 32),Z5713,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2067 112),(R Z6532 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3031,(R (R Z7199 u74 74) u77 77),Z3031,Z3031⟩,⟨Z4873,Z7610,Z4873,Z4873⟩⟩⟩,⟨⟨⟨Z336,Z5189,(R (R Z7714 u89 89) u105 105),Z336⟩,⟨(R (R Z1517 u77 77) u89 89),Z5868,(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨(R u48 Z2352 48),(R Z6914 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7399 u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5407,Z7814,(R (R Z719 u74 74) u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6202 u74 74),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2556 113),(R Z7039 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3560,(R (R Z7471 u77 77) u105 105),Z3560,Z3560⟩⟩,⟨⟨Z1042,Z5585,Z1042,Z1042⟩,⟨(R u118 Z1958 118),Z6412,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2861 u54 54),(R Z7124 u89 89),(R Z2861 u54 54),(R Z2861 u54 54)⟩,⟨Z3832,(R Z7549 u105 105),Z3832,Z3832⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5743,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2156,Z6572,Z2156,Z2156⟩,⟨Z3075,(R Z7217 u74 74),Z3075,Z3075⟩,⟨Z5053,(R Z7634 u89 89),Z5053,Z5053⟩⟩⟩,⟨⟨⟨(R u68 Z386 68),Z5259,Z7739,(R u68 Z386 68)⟩,⟨(R u96 Z1556 96),(R Z6058 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2403 48),Z6959,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3378,(R (R Z7416 u77 77) u105 105),Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5463,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,(R Z6300 u77 77),Z1796,Z1796⟩,⟨Z2674,(R (R Z7071 u77 77) u89 89),Z2674,Z2674⟩,⟨Z3620,Z7493,Z3620,Z3620⟩⟩,⟨⟨(R u118 Z1125 118),Z5635,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1995,(R Z6452 u89 89),Z1995,Z1995⟩,⟨Z2965,Z7142,Z2965,Z2965⟩,⟨Z3873,Z7574,Z3873,Z3873⟩⟩,⟨⟨(R (R Z1357 u74 74) u89 89),Z5771,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2214 u11 11),Z6616,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u53 Z3119 53),(R Z7235 u74 74),(R u53 Z3119 53),(R u53 Z3119 53)⟩,⟨Z5071,Z7652,Z5071,Z5071⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5133,Z7676,(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1426 32),Z5825,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),Z6672,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3179 u54 54),(R Z7257 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u75 (R u73 Z554 73) 75),Z5309,(R Z7769 u105 105),(R u75 (R u73 Z554 73) 75)⟩,⟨(R u96 Z1607 96),(R Z6126 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2462 48),(R Z6983 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3455,(R (R Z7438 u77 77) u89 89),Z3455,Z3455⟩⟩,⟨⟨(R u3 Z942 3),Z5535,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u68 Z1854 68),Z6352,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u118 Z2778 118),Z7093,(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3680,(R (R Z7515 u89 89) u105 105),Z3680,Z3680⟩⟩,⟨⟨Z1187,Z5694,Z1187,Z1187⟩,⟨(R u48 Z2038 48),(R Z6500 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,Z7170,Z2999,Z2999⟩,⟨Z4773,Z7596,Z4773,Z4773⟩⟩⟩,⟨⟨⟨Z293,Z5162,(R Z7699 u89 89),Z293⟩,⟨Z1480,Z5851,Z1480,Z1480⟩,⟨Z2329,Z6893,Z2329,Z2329⟩,⟨Z3234,(R (R Z7276 u74 74) u105 105),Z3234,Z3234⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5375,Z7793,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1648 96),(R (R Z6174 u74 74) u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2484 112),Z7005,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3519,(R Z7457 u77 77),Z3519,Z3519⟩⟩,⟨⟨(R u68 Z1018 68),Z5570,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6390,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u53 Z2802 53),Z7110,(R u53 Z2802 53),(R u53 Z2802 53)⟩,⟨Z3762,Z7535,Z3762,Z3762⟩⟩,⟨⟨(R u32 Z1221 32),Z5720,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,(R Z6542 u105 105),Z2084,Z2084⟩,⟨Z3041,(R Z7203 u74 74),Z3041,Z3041⟩,⟨Z4909,(R Z7615 u105 105),Z4909,Z4909⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5210,(R Z7719 u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),Z5872,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),(R Z6943 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3318,(R Z7403 u77 77),Z3318,Z3318⟩⟩,⟨⟨Z724,Z5414,(R Z7820 u105 105),Z724⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6212 u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2645,(R Z7043 u74 74),Z2645,Z2645⟩,⟨Z3575,(R Z7476 u77 77),Z3575,Z3575⟩⟩,⟨⟨Z1070,Z5601,Z1070,Z1070⟩,⟨(R u118 Z1966 118),Z6420,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2867 118),Z7128,(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3849,Z7561,Z3849,Z3849⟩⟩,⟨⟨Z1313,Z5747,Z1313,Z1313⟩,⟨Z2179,Z6586,Z2179,Z2179⟩,⟨Z3099,(R Z7221 u74 74),Z3099,Z3099⟩,⟨Z5059,(R Z7639 u89 89),Z5059,Z5059⟩⟩⟩,⟨⟨⟨Z472,Z5263,Z7744,Z472⟩,⟨(R u96 Z1560 96),Z6068,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2408 48),Z6963,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,(R Z7421 u77 77),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5502,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6308 u77 77) u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R Z2678 u115 115),(R (R Z7075 u77 77) u105 105),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3637,Z7498,Z3637,Z3637⟩⟩,⟨⟨(R u118 Z1130 118),Z5647,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2004,Z6464,Z2004,Z2004⟩,⟨(R (R Z2971 u50 50) u57 57),Z7146,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3877,(R Z7578 u89 89),Z3877,Z3877⟩⟩,⟨⟨Z1364,Z5778,Z1364,Z1364⟩,⟨(R u75 Z2233 75),Z6624,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3132,(R (R Z7239 u74 74) u89 89),Z3132,Z3132⟩,⟨Z5089,Z7657,Z5089,Z5089⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5137,Z7686,(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1440 96),Z5832,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2295,Z6702,Z2295,Z2295⟩,⟨(R Z3184 u54 54),(R Z7262 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z5337,Z7774,(R (R Z586 u4 4) u11 11)⟩,⟨(R u32 Z1629 32),Z6134,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2471 48),(R Z6989 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3465,(R (R Z7443 u77 77) u89 89),Z3465,Z3465⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5540,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u68 Z1860 68),(R Z6360 u89 89),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7097,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,⟨Z3703,(R Z7520 u89 89),Z3703,Z3703⟩⟩,⟨⟨Z1193,Z5700,Z1193,Z1193⟩,⟨(R u48 Z2045 48),(R (R Z6508 u89 89) u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,(R (R Z7190 u74 74) u77 77),Z3018,Z3018⟩,⟨Z4838,Z7601,Z4838,Z4838⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5174,(R Z7704 u89 89),(R (R Z298 u66 66) u69 69)⟩,⟨Z1485,Z5857,Z1485,Z1485⟩,⟨(R (R Z2344 u77 77) u105 105),Z6898,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3260,(R Z7281 u74 74),Z3260,Z3260⟩⟩,⟨⟨Z677,Z5389,(R Z7800 u105 105),Z677⟩,⟨(R u96 Z1652 96),(R Z6184 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z7013,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3528,(R (R Z7461 u77 77) u105 105),Z3528,Z3528⟩⟩,⟨⟨(R u68 Z1023 68),Z5575,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z1948 u54 54),Z6398,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2823,Z7115,Z2823,Z2823⟩,⟨Z3800,(R Z7539 u105 105),Z3800,Z3800⟩⟩,⟨⟨(R u96 Z1236 96),Z5732,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6556,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3050 u115 115),(R Z7207 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4930,Z7621,Z4930,Z4930⟩⟩⟩,⟨⟨⟨Z356,Z5224,(R Z7729 u89 89),Z356⟩,⟨(R u32 Z1532 32),Z5942,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),Z6949,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,(R Z7408 u77 77),Z3328,Z3328⟩⟩,⟨⟨(R Z746 u11 11),Z5423,(R Z7829 u105 105),(R Z746 u11 11)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6224 u74 74),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7047 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3596,(R Z7484 u77 77),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5624,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1972,Z6428,Z1972,Z1972⟩,⟨(R u113 Z2921 113),Z7133,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3859,Z7565,Z3859,Z3859⟩⟩,⟨⟨Z1324,Z5751,Z1324,Z1324⟩,⟨(R (R Z2186 u74 74) u105 105),Z6594,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3104,(R Z7226 u74 74),Z3104,Z3104⟩,⟨Z5063,Z7643,Z5063,Z5063⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z5267,(R Z7748 u105 105),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1575 32),Z6088,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2429 112),Z6969,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3417,(R Z7425 u77 77),Z3417,Z3417⟩⟩,⟨⟨Z894,Z5518,Z894,Z894⟩,⟨Z1821,(R Z6320 u77 77),Z1821,Z1821⟩,⟨(R u53 (R u49 Z2694 49) 53),(R Z7080 u77 77),(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩,⟨Z3647,Z7502,Z3647,Z3647⟩⟩,⟨⟨Z1142,Z5658,Z1142,Z1142⟩,⟨Z2014,Z6472,Z2014,Z2014⟩,⟨Z2979,Z7151,Z2979,Z2979⟩,⟨Z3881,(R Z7582 u89 89),Z3881,Z3881⟩⟩,⟨⟨(R Z1385 u11 11),Z5785,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2248 48),(R Z6632 u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3143,(R (R Z7244 u74 74) u89 89),Z3143,Z3143⟩,⟨Z5100,Z7661,Z5100,Z5100⟩⟩⟩⟩,⟨⟨⟨⟨Z263,Z5141,(R (R Z7690 u89 89) u105 105),Z263⟩,⟨(R u96 Z1450 96),Z5841,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2308,Z6710,Z2308,Z2308⟩,⟨(R u118 Z3201 118),(R Z7266 u74 74),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z5362,(R Z7779 u105 105),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u32 Z1638 32),(R Z6144 u105 105),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2476 112),Z6993,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3495,(R Z7447 u77 77),Z3495,Z3495⟩⟩,⟨⟨Z989,Z5548,Z989,Z989⟩,⟨(R u53 Z1874 53),Z6368,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2787,Z7101,Z2787,Z2787⟩,⟨Z3715,(R Z7524 u105 105),Z3715,Z3715⟩⟩,⟨⟨Z1198,Z5705,Z1198,Z1198⟩,⟨(R u112 Z2058 112),(R Z6522 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7194 u74 74) u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4848,(R Z7605 u105 105),Z4848,Z4848⟩⟩⟩,⟨⟨⟨Z308,Z5183,(R Z7709 u89 89),Z308⟩,⟨Z1507,Z5864,Z1507,Z1507⟩,⟨Z2348,(R (R Z6906 u74 74) u89 89),Z2348,Z2348⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7289 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z694,Z5400,Z7805,Z694⟩,⟨(R u96 Z1656 96),(R Z6194 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2552 113),(R Z7018 u105 105),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3540,(R Z7466 u77 77),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z1029 68),Z5579,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1954,Z6403,Z1954,Z1954⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7119 u89 89),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3828,Z7544,Z3828,Z3828⟩⟩,⟨⟨(R u96 Z1245 96),Z5737,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,Z6568,Z2144,Z2144⟩,⟨Z3055,(R Z7213 u74 74),Z3055,Z3055⟩,⟨Z5001,Z7629,Z5001,Z5001⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5242,(R Z7734 u105 105),(R Z378 u4 4)⟩,⟨(R u96 Z1546 96),(R Z6044 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),Z6953,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,(R (R Z7412 u77 77) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u75 Z767 75),Z5443,Z7850,(R u75 Z767 75)⟩,⟨Z1765,(R Z6232 u74 74),Z1765,Z1765⟩,⟨Z2669,(R Z7052 u74 74),Z2669,Z2669⟩,⟨Z3616,Z7489,Z3616,Z3616⟩⟩,⟨⟨(R Z1119 u54 54),Z5631,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1989,Z6442,Z1989,Z1989⟩,⟨Z2946,Z7137,Z2946,Z2946⟩,⟨Z3863,Z7569,Z3863,Z3863⟩⟩,⟨⟨Z1351,Z5765,Z1351,Z1351⟩,⟨Z2191,(R Z6604 u105 105),Z2191,Z2191⟩,⟨Z3109,(R Z7230 u74 74),Z3109,Z3109⟩,⟨Z5067,Z7648,Z5067,Z5067⟩⟩⟩,⟨⟨⟨(R u75 (R u73 Z539 73) 75),Z5287,Z7755,(R u75 (R u73 Z539 73) 75)⟩,⟨(R u32 Z1580 32),Z6100,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2433 112),Z6973,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3433,(R Z7430 u77 77),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5524,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1844 u4 4),(R Z6334 u77 77),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R u53 Z2705 53) u54 54),(R Z7084 u89 89),(R (R u53 Z2705 53) u54 54),(R (R u53 Z2705 53) u54 54)⟩,⟨Z3658,Z7506,Z3658,Z3658⟩⟩,⟨⟨Z1164,Z5680,Z1164,Z1164⟩,⟨Z2018,Z6484,Z2018,Z2018⟩,⟨Z2988,(R Z7156 u105 105),Z2988,Z2988⟩,⟨Z3886,(R Z7587 u89 89),Z3886,Z3886⟩⟩,⟨⟨(R u75 Z1403 75),Z5797,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2259 48),(R Z6644 u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3152 u117 117),(R Z7248 u74 74),(R Z3152 u117 117),(R Z3152 u117 117)⟩,⟨Z5112,Z7666,Z5112,Z5112⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35651 ok35651)
