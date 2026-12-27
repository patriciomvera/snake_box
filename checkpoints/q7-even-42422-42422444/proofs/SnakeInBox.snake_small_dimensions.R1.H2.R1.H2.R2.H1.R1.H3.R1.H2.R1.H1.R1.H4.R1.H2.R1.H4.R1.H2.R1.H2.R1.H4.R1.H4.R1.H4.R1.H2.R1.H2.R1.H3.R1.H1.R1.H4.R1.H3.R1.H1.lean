import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s35227 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3408145) (lf 1098993765584617492) (lf 1106053)) (node (lf 810742502202318980) (lf 7379481334988652527632) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1548473) (lf 9297996778346138517550) (lf 1548473) (lf 1548473)) (node (lf 6241869853) (lf 1157540566243360838) (lf 6241869853) (lf 6241869853))) (node (node (lf 24740957921293) (lf 3178821) (lf 9002776810074652622884) (lf 24740957921293)) (node (lf 11879686315) (lf 6641584554839210524696) (lf 11879686315) (lf 11879686315)) (node (lf 972891882211803272) (lf 9372081028500401651824) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1892547) (lf 90169080578056) (lf 1892547) (lf 1892547))) (node (node (lf 82209907429036952849055752) (lf 3178869) (lf 9076680883258471776298) (lf 82209907429036952849055752)) (node (lf 12416622757) (lf 7379481341585722294300) (lf 12416622757) (lf 12416622757)) (node (lf 7583965263) (lf 909805195020738574) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 9076545758776975998988) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120407194837147) (lf 1135017070347386952) (lf 137453047332946) (lf 120407194837147)) (node (lf 16845856939) (lf 7600959365160463040542) (lf 16845856939) (lf 16845856939)) (node (lf 14564384979) (lf 765702107411333156) (lf 14564384979) (lf 14564384979)) (node (lf 139105067032763) (lf 115458251046926) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 7231871359099246788634) (lf 11208302727)) (node (lf 819750800968704134) (lf 9298059812248247402512) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 46734412161093) (lf 7822320306140008218676) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353181) (lf 1157562556744679498) (lf 16980353181) (lf 16980353181))) (node (node (lf 95118293082253) (lf 3162443) (lf 9224281854147646013476) (lf 95118293082253)) (node (lf 25841409253391) (lf 6862999526919656341528) (lf 25841409253391) (lf 25841409253391)) (node (lf 981896882577490058) (lf 882794046778015752) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7181262891) (lf 108860778528776) (lf 7181262891) (lf 7181262891))) (node (node (lf 150638596145172) (lf 3391869) (lf 135251339690026) (lf 150638596145172)) (node (lf 16577405111) (lf 7600959364060951412764) (lf 16577405111) (lf 16577405111)) (node (lf 14027399313) (lf 141298384551956) (lf 14027399313) (lf 14027399313)) (node (lf 1135041811574325428) (lf 115458116829196) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 85837127663781805736280076) (lf 6346364587667236257808) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 9298140884738121613342) (lf 12685107357) (lf 12685107357)) (node (lf 5973401625) (lf 891803996489564198) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245757) (lf 10334978068) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 84122371432583) (lf 3326247) (lf 107762474844186) (lf 84122371432583)) (node (lf 6789194545579406164104) (lf 6198808653873847435288) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630279) (lf 9298140900131284402234) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 5682227753418909384712) (lf 14967038111) (lf 14967038111))) (node (node (lf 43433863553039) (lf 3490133) (lf 9002776811174164250662) (lf 43433863553039)) (node (lf 12819226767) (lf 8855401009271242670104) (lf 12819226767) (lf 12819226767)) (node (lf 13758980237) (lf 738678858970333196) (lf 13758980237) (lf 13758980237)) (node (lf 16175128751) (lf 639588114242846732) (lf 16175128751) (lf 16175128751))) (node (node (lf 14429708423) (lf 981891930814890000) (lf 9076743947946906239044) (lf 14429708423)) (node (lf 3825541145) (lf 9371927859933582409756) (lf 3825541145) (lf 3825541145)) (node (lf 119860996235458) (lf 134148203487252) (lf 119860996235458) (lf 119860996235458)) (node (lf 140204310192311) (lf 945833992576466958) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550798350) (lf 7822122127965194256400) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341879) (lf 7822257249148155150376) (lf 8523341879) (lf 8523341879)) (node (lf 16711884953) (lf 882798996258062378) (lf 16711884953) (lf 16711884953)) (node (lf 17114783935) (lf 891803990382395412) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 7379454313395251101828) (lf 3522863) (lf 9224470999834437779482) (lf 7379454313395251101828)) (node (lf 96218878664843) (lf 6346391613663047041048) (lf 96218878664843) (lf 96218878664843)) (node (lf 48933166964805) (lf 9371909873022863589454) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105567) (lf 909801896485748744) (lf 2105567) (lf 2105567))) (node (node (lf 113811198828687) (lf 3514795) (lf 9224281855247157641254) (lf 113811198828687)) (node (lf 11879686313) (lf 9297870667660967264284) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300615) (lf 1157559254048997388) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974481) (lf 1125976880844013580) (lf 1974481) (lf 1974481))) (node (node (lf 14564139161) (lf 878296495940796446) (lf 137452242026566) (lf 14564139161)) (node (lf 67624193450011) (lf 7379481342685233922078) (lf 67624193450011) (lf 67624193450011)) (node (lf 134704470319301) (lf 891801247240732698) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827377979499) (lf 7305676343195658960910) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1319069) (lf 6346436645261274316816) (lf 1319069) (lf 1319069)) (node (lf 516153) (lf 9298239969427482083368) (lf 516153) (lf 516153)) (node (lf 138003676356819) (lf 1125993373518610465) (lf 138003676356819) (lf 138003676356819)) (node (lf 3350935) (lf 909834881834975252) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3522833) (lf 16509747220) (lf 1597575)) (node (lf 1026919682631049348) (lf 8043564121643404345360) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1515697) (lf 8043708253324154880046) (lf 1515697) (lf 1515697)) (node (lf 8389369933) (lf 1157560357452955718) (lf 8389369933) (lf 8389369933))) (node (node (lf 1206988891270283277) (lf 3342661) (lf 107763145932836) (lf 1206988891270283277)) (node (lf 12684992683) (lf 8855193843688383250456) (lf 12684992683) (lf 12684992683)) (node (lf 58829979623499) (lf 93469293944874) (lf 58829979623499) (lf 58829979623499)) (node (lf 1876133) (lf 7748380183268449107976) (lf 1876133) (lf 1876133))) (node (node (lf 97316511015049) (lf 3408249) (lf 108863060230186) (lf 97316511015049)) (node (lf 16443154597) (lf 7895990175650529263644) (lf 16443154597) (lf 16443154597)) (node (lf 5436448785) (lf 945833995731091470) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028021) (lf 93467883945996) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407194820747) (lf 981897981551394894) (lf 137455463252086) (lf 120407194820747)) (node (lf 1548349) (lf 9298059819944828796958) (lf 1548349) (lf 1548349)) (node (lf 14967038163) (lf 891802890870751265) (lf 14967038163) (lf 14967038163)) (node (lf 1144052860663316666) (lf 134149948997646) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 91269800181786) (lf 13355835527)) (node (lf 1384489) (lf 7896125277042280857616) (lf 1384489) (lf 1384489)) (node (lf 178126521466949) (lf 9371846809433940754486) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376087583) (lf 1157560358258262098) (lf 6376087583) (lf 6376087583))) (node (node (lf 112710479093893) (lf 3293515) (lf 9224317882944665042980) (lf 112710479093893)) (node (lf 97318524510375) (lf 7379535382582227583000) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132458688581) (lf 945844441561317384) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980517069) (lf 111059801817096) (lf 16980517069) (lf 16980517069))) (node (node (lf 5704491029) (lf 3506557) (lf 7748524331441874059332) (lf 5704491029)) (node (lf 1499303) (lf 9298059818845317169180) (lf 1499303) (lf 1499303)) (node (lf 50033618231379) (lf 107756703195156) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440148023) (lf 134149814779916) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 121508719730843) (lf 7379382255796850196496) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091061) (lf 9372080983420424912926) (lf 16980091061) (lf 16980091061)) (node (lf 8120901705) (lf 1157536166049300518) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345000124) (lf 747687700647411732) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 110512261111943) (lf 3457321) (lf 9002902905366661087258) (lf 110512261111943)) (node (lf 828759099802173576) (lf 6862891440528599253016) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 179226167328839) (lf 9298077857433082495048) (lf 179226167328839) (lf 179226167328839)) (node (lf 778329) (lf 76974940848136) (lf 778329) (lf 778329))) (node (node (lf 1216014783430656015) (lf 3473751) (lf 7453367402570055188518) (lf 1216014783430656015)) (node (lf 3288719401) (lf 6198817663272125448220) (lf 3288719401) (lf 3288719401)) (node (lf 14832738501) (lf 882782497342234636) (lf 14832738501) (lf 14832738501)) (node (lf 17114652879) (lf 78074720927756) (lf 17114652879) (lf 17114652879))) (node (node (lf 117658348617862) (lf 878297595049787416) (lf 137452107808836) (lf 117658348617862)) (node (lf 12416639145) (lf 7379454321087469649950) (lf 12416639145) (lf 12416639145)) (node (lf 64327403610195) (lf 141304022384660) (lf 64327403610195) (lf 64327403610195)) (node (lf 1144050110474928310) (lf 6272586617472006963214) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 105014032031887) (lf 6198817656675055681552) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325111) (lf 8043681228427855724584) (lf 12819325111) (lf 12819325111)) (node (lf 50033349713947) (lf 909820594022334506) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056895) (lf 1098969576328445972) (lf 1056895) (lf 1056895)))) (node (node (node (lf 9597722763) (lf 3424567) (lf 7305658340891777351716) (lf 9597722763)) (node (lf 102266259734699) (lf 7379409281792660979736) (lf 102266259734699) (lf 102266259734699)) (node (lf 12101460473106039078920) (lf 9298122900026426048596) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105565) (lf 1107960283042840584) (lf 2105565) (lf 2105565))) (node (node (lf 7600842271574581174410) (lf 3228003) (lf 9224317884044176670758) (lf 7600842271574581174410)) (node (lf 16174686377) (lf 6641584557038233780252) (lf 16174686377) (lf 16174686377)) (node (lf 14027448463) (lf 725164211931660302) (lf 14027448463) (lf 14027448463)) (node (lf 7986913395) (lf 7748326142271943819276) (lf 7986913395) (lf 7986913395))) (node (node (lf 2080612379) (lf 918841536971112478) (lf 115462277578826) (lf 2080612379)) (node (lf 12685107355) (lf 8043564129339985739806) (lf 12685107355) (lf 12685107355)) (node (lf 990910679573217476) (lf 945844442769276954) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 68727732002907) (lf 9076563774274997141518) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 29140078370853) (lf 7600815242275805528080) (lf 29140078370853) (lf 29140078370853)) (node (lf 499761) (lf 7527055302971760164908) (lf 499761) (lf 499761)) (node (lf 120410684874907) (lf 909834887673495620) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 909835981346619412) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 11074084997) (lf 3424537) (lf 1126035154961088532) (lf 11074084997)) (node (lf 1324087980348211239) (lf 7379517363785671557136) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105521) (lf 9371900848231422787630) (lf 2105521) (lf 2105521)) (node (lf 14832853197) (lf 945866983227408458) (lf 14832853197) (lf 14832853197))) (node (node (lf 95117487743115) (lf 3260743) (lf 7748524313849688014884) (lf 95117487743115)) (node (lf 11879686285) (lf 7600833261072361553944) (lf 11879686285) (lf 11879686285)) (node (lf 1486246157188972619) (lf 725157614459142152) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 2023655) (lf 7305676339897124077576) (lf 2023655) (lf 2023655))) (node (node (lf 6493974569610265067656) (lf 3506553) (lf 111062083518506) (lf 6493974569610265067656)) (node (lf 1499191) (lf 9371765730346996776988) (lf 1499191) (lf 1499191)) (node (lf 14027448525) (lf 1157559254183215118) (lf 14027448525) (lf 14027448525)) (node (lf 139104664461525) (lf 7453376395475658784780) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 981871590655615114) (lf 1135023667417153620) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8389107771) (lf 9150512888952648220702) (lf 8389107771) (lf 8389107771)) (node (lf 14967038151) (lf 945846092506480676) (lf 14967038151) (lf 14967038151)) (node (lf 2072701) (lf 9224470993237368012814) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1122313) (lf 3227941) (lf 7305676349792728727578) (lf 1122313)) (node (lf 10920724719606218145800) (lf 9150512881256066826256) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125908377247941) (lf 9371900852629469298742) (lf 125908377247941) (lf 125908377247941)) (node (lf 6375989279) (lf 17248977012) (lf 6375989279) (lf 6375989279))) (node (node (lf 7526974222789667537028) (lf 3490125) (lf 9076897052742051069988) (lf 7526974222789667537028)) (node (lf 11879702671) (lf 7822320290746845429784) (lf 11879702671) (lf 11879702671)) (node (lf 12249052440094493409292) (lf 1157559253780561928) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980222125) (lf 9002956938666584981512) (lf 16980222125) (lf 16980222125))) (node (node (lf 46732801155093) (lf 3408255) (lf 9224263857341322543172) (lf 46732801155093)) (node (lf 16577388711) (lf 8855364982673246896156) (lf 16577388711) (lf 16577388711)) (node (lf 7718215763) (lf 111055640731668) (lf 7718215763) (lf 7718215763)) (node (lf 13798705064518622036022) (lf 9224470992137856385036) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 990895282853224602) (lf 8043465042451602014224) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298010295745849426076) (lf 7379481348182792060968) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564384969) (lf 11141390374) (lf 14564384969) (lf 14564384969)) (node (lf 14093889002893577273406) (lf 909817289648668692) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 92919001325701) (lf 3244331) (lf 115459056353306) (lf 92919001325701)) (node (lf 58827026571307) (lf 7822122132363240767512) (lf 58827026571307) (lf 58827026571307)) (node (lf 127007083520135) (lf 9298113886230101524552) (lf 127007083520135) (lf 127007083520135)) (node (lf 761889) (lf 78074452492296) (lf 761889) (lf 761889))) (node (node (lf 113809185431691) (lf 3473755) (lf 9076680881059448520742) (lf 113809185431691)) (node (lf 7583703085) (lf 6862900449926877265948) (lf 7583703085) (lf 7583703085)) (node (lf 8117504253868195217548) (lf 891801246301208588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654084739278) (lf 747674506507747340) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 1253401) (lf 878288799225069596) (lf 111063962566726) (lf 1253401)) (node (lf 12416622745) (lf 6420241643651337650206) (lf 12416622745) (lf 12416622745)) (node (lf 64327135158293) (lf 1157516374034399258) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710125068344) (lf 84671925010446) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14966841503) (lf 6862900443329807499280) (lf 14966841503) (lf 14966841503)) (node (lf 12819292335) (lf 8855364989270316662824) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357961242) (lf 945849388893880362) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105599) (lf 891806189405683732) (lf 2105599) (lf 2105599)))) (node (node (node (lf 10403045515) (lf 3506491) (lf 9002758795676143108132) (lf 10403045515)) (node (lf 1417261) (lf 7895918115857467949080) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 9298239993616737894484) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777825) (lf 7231817306008113594376) (lf 1777825) (lf 1777825))) (node (node (lf 9346855575561) (lf 3285391) (lf 9076897053841562697766) (lf 9346855575561)) (node (lf 12483739828) (lf 7895963154052764991516) (lf 12483739828) (lf 12483739828)) (node (lf 122609439694991) (lf 747686058359308302) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986896979) (lf 90169349013516) (lf 7986896979) (lf 7986896979))) (node (node (lf 6107144219) (lf 954870334661230632) (lf 134153975529546) (lf 6107144219)) (node (lf 138001394393243) (lf 7822239229252087496734) (lf 138001394393243) (lf 138001394393243)) (node (lf 1098999269854716100) (lf 17248239642) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827243630683) (lf 9076680867865308987406) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 160532187643941) (lf 9297915697060171284496) (lf 160532187643941) (lf 160532187643941)) (node (lf 1056825) (lf 7822338316140471222316) (lf 1056825) (lf 1056825)) (node (lf 8191345281055680184474) (lf 13154656324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211529) (lf 1107994367903711252) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 13221798021) (lf 3375389) (lf 7748371185964799000602) (lf 13221798021)) (node (lf 100617059377319) (lf 7600959357463881646096) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630403) (lf 9372026949020989390894) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 1098989367538040865) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552835723) (lf 3424585) (lf 9224263839749136498724) (lf 112711552835723)) (node (lf 12684992653) (lf 7379481339386699038744) (lf 12684992653) (lf 12684992653)) (node (lf 120410416439435) (lf 738678858701897736) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781927) (lf 107761266884616) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674638256168252833928) (lf 3277179) (lf 9002956957358282653738) (lf 7674638256168252833928)) (node (lf 12416639143) (lf 7896044218846057807900) (lf 12416639143) (lf 12416639143)) (node (lf 14027432137) (lf 90162369667092) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982748884) (lf 9076689873965052117004) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 15944730714125) (lf 1144052856904466556) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094009373) (lf 9298122870339612098590) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 765703206922960934) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227422780) (lf 765696601867108372) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 9224137733462011756570) (lf 40134926082057)) (node (lf 92919941079177) (lf 9298113855443775946768) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 8855337977568157040698) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587355) (lf 1157560360539963508) (lf 17114587355) (lf 17114587355))) (node (node (lf 7527046286980976582788) (lf 3293523) (lf 7305676356389798494246) (lf 7527046286980976582788)) (node (lf 12819226795) (lf 9298059816646293913624) (lf 12819226795) (lf 12819226795)) (node (lf 121509793849541) (lf 725157614727577612) (lf 121509793849541) (lf 121509793849541)) (node (lf 138554572898476) (lf 137448081276936) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 14429708441) (lf 878285499884830736) (lf 9076707919149887209540) (lf 14429708441)) (node (lf 8120639543) (lf 8855401011470265925660) (lf 8120639543) (lf 8120639543)) (node (lf 12470512453668972429395) (lf 141301337702420) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 140204444672183) (lf 765690004797292558) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 34636696870927) (lf 6346382602065745772560) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 7822230227550390878248) (lf 4228341791) (lf 4228341791)) (node (lf 16711885013) (lf 1107976778603741222) (lf 16711885013) (lf 16711885013)) (node (lf 140204578889919) (lf 1107975676205760532) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 110512261177481) (lf 3440941) (lf 134150754304026) (lf 110512261177481)) (node (lf 1342130966160048171) (lf 9150287705672744402968) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8486466154191170060422) (lf 9298113888429124780108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106390194915959185433296928) (lf 747672307484491784) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 96217938911371) (lf 3408225) (lf 108862791794726) (lf 96217938911371)) (node (lf 11879702701) (lf 7822131141761518780444) (lf 11879702701) (lf 11879702701)) (node (lf 52232104534087) (lf 9395511308) (lf 52232104534087) (lf 52232104534087)) (node (lf 139653413453998) (lf 909804095509004300) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 10330573028833030774792) (lf 954870333855924252) (lf 9002956972751445442630) (lf 10330573028833030774792)) (node (lf 16711622809) (lf 7822194193255813709854) (lf 16711622809) (lf 16711622809)) (node (lf 119311307530437) (lf 882790193923629082) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854497302812229816) (lf 6272640660667535507470) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270365) (lf 7822131135164449013776) (lf 270365) (lf 270365)) (node (lf 17114325167) (lf 9371900844932887904296) (lf 17114325167) (lf 17114325167)) (node (lf 121510733439131) (lf 17248370730) (lf 121510733439131) (lf 121510733439131)) (node (lf 3187075) (lf 1098971775351734292) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624369291) (lf 3473729) (lf 7305676355290286866468) (lf 13624369291)) (node (lf 11068316686594672508940) (lf 9297870665461944008728) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7969930299079227113608) (lf 9372081014206750490710) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 942187) (lf 9076491713382424199176) (lf 942187) (lf 942187))) (node (node (lf 44531361898505) (lf 3457393) (lf 7453367404769078444074) (lf 44531361898505)) (node (lf 1482805) (lf 7379472334386467536924) (lf 1482805) (lf 1482805)) (node (lf 14966972559) (lf 882783596853862414) (lf 14966972559) (lf 14966972559)) (node (lf 64329148440629) (lf 7231871351402665394188) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 50031738740763) (lf 1144021519950659638) (lf 9224471026222716846154) (lf 50031738740763)) (node (lf 105015911211163) (lf 7600896314765679738910) (lf 105015911211163) (lf 105015911211163)) (node (lf 12618104422856315822162) (lf 1125988427864424474) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 114248065300118170422165562) (lf 9076689875064563744782) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 125906229469349) (lf 7600833256674315042832) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564857) (lf 7379517380278345973806) (lf 1564857) (lf 1564857)) (node (lf 9224371956382669815962) (lf 909835981346619425) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 1098989367538040852) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 1138821) (lf 3440913) (lf 1108000964973576212) (lf 1138821)) (node (lf 1026919682631073957) (lf 7527055287578597376016) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1548465) (lf 9371783754641110941742) (lf 1548465) (lf 1548465)) (node (lf 6241820749) (lf 13288128545) (lf 6241820749) (lf 6241820749))) (node (node (lf 42333143965709) (lf 3195205) (lf 9076563786369625047076) (lf 42333143965709)) (node (lf 103915460059301) (lf 6862945483724127797272) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 9372081032898448162936) (lf 1663051) (lf 1663051)) (node (lf 15436906690) (lf 6272640657369000624136) (lf 15436906690) (lf 15436906690))) (node (node (lf 79724190736521) (lf 3211639) (lf 9224254835848416624682) (lf 79724190736521)) (node (lf 16443187381) (lf 7527055294175667142684) (lf 16443187381) (lf 16443187381)) (node (lf 5436465169) (lf 909815644944941070) (lf 5436465169) (lf 5436465169)) (node (lf 13724918087124272185396) (lf 7231889365801174908940) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 102814874558603) (lf 1144024269602144328) (lf 9076897078030818508882) (lf 102814874558603)) (node (lf 16845856923) (lf 7822320294045380313118) (lf 16845856923) (lf 16845856923)) (node (lf 14564384967) (lf 882795691481792545) (lf 14564384967) (lf 14564384967)) (node (lf 140204578660539) (lf 9002956941965119864846) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 7305658335394219212826) (lf 13355786375)) (node (lf 1035923583082487942) (lf 9371846788543219826704) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1459212463857270853) (lf 9371864822732938641460) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826911) (lf 14094180434) (lf 1826911) (lf 1826911))) (node (node (lf 112710479126669) (lf 3195211) (lf 115459727441956) (lf 112710479126669)) (node (lf 34637770743823) (lf 7379508360984463310872) (lf 34637770743823) (lf 34637770743823)) (node (lf 981897982089117834) (lf 882780302412906504) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980517093) (lf 9076689871766028861448) (lf 16980517093) (lf 16980517093))) (node (node (lf 1946361877) (lf 3416479) (lf 137450362978346) (lf 1946361877)) (node (lf 12819292327) (lf 7822320292945868685340) (lf 12819292327) (lf 12819292327)) (node (lf 16174948497) (lf 93461307203604) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 9002956940865608237068) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736230924) (lf 6420151563962208682000) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 9371927861033094037534) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 1157533967026012198) (lf 5973385289) (lf 5973385289)) (node (lf 16980599005) (lf 1098962979258581012) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 92918464454791) (lf 3375401) (lf 9224254827052323602458) (lf 92918464454791)) (node (lf 828759099802173604) (lf 6346382606463792283672) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 47834058006599) (lf 9371927876426256826426) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 7231754255613330292744) (lf 14966972575) (lf 14966972575))) (node (node (lf 43433863667727) (lf 3539285) (lf 9076563787469136674854) (lf 43433863667727)) (node (lf 7010555477762724118670) (lf 9298239960631389061144) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432133) (lf 1157515273583230988) (lf 14027432133) (lf 14027432133)) (node (lf 17114734799) (lf 5682236762817187397644) (lf 17114734799) (lf 17114734799))) (node (node (lf 14429905055) (lf 878287699444989976) (lf 9224317900536851087428) (lf 14429905055)) (node (lf 8120639529) (lf 9372026939125384740892) (lf 8120639529) (lf 8120639529)) (node (lf 119861130453186) (lf 141303619682324) (lf 119861130453186) (lf 119861130453186)) (node (lf 1144050661371723990) (lf 9529622542) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10551960982613844549646) (lf 7895909104260166680592) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228243487) (lf 7600959370658021179432) (lf 4228243487) (lf 4228243487)) (node (lf 9150562459341049888920) (lf 1157532867782803498) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 17114587327) (lf 909818389160312852) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 7379454317793297612932) (lf 3391797) (lf 9224480007033692536858) (lf 7379454317793297612932)) (node (lf 102815948431499) (lf 6420178589958019465240) (lf 102815948431499) (lf 102815948431499)) (node (lf 40136939708425) (lf 9372026966613175435342) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 945830694041583624) (lf 1826977) (lf 1826977))) (node (node (lf 6420178585566483398790) (lf 3539297) (lf 115459861659686) (lf 6420178585566483398790)) (node (lf 11879686289) (lf 9371657643955939688476) (lf 11879686289) (lf 11879686289)) (node (lf 14027448523) (lf 1125988426924900364) (lf 14027448523) (lf 14027448523)) (node (lf 1974449) (lf 6125012663782550487052) (lf 1974449) (lf 1974449))) (node (node (lf 119309428007049) (lf 878297595452440606) (lf 9076897071433748742214) (lf 119309428007049)) (node (lf 67623924883483) (lf 7527055295275178770462) (lf 67623924883483) (lf 67623924883483)) (node (lf 134704738771141) (lf 1157533966220705818) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827377979483) (lf 7453250295785603809294) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319065) (lf 6420223621556246741008) (lf 1319065) (lf 1319065)) (node (lf 516145) (lf 9372026945722454507560) (lf 516145) (lf 516145)) (node (lf 122610245066907) (lf 1157562554597195818) (lf 122610245066907) (lf 122610245066907)) (node (lf 3416479) (lf 945863679390810132) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597579) (lf 3391763) (lf 16778215444) (lf 1597579)) (node (lf 1368103) (lf 9297942718657935556624) (lf 1368103) (lf 1368103)) (node (lf 1515681) (lf 9298086850338686091310) (lf 1515681) (lf 1515681)) (node (lf 6241755165) (lf 1126008769299300422) (lf 6241755165) (lf 6241755165))) (node (node (lf 1207006484530069517) (lf 3162439) (lf 9002893903664964468772) (lf 1207006484530069517)) (node (lf 11611234445) (lf 6420241640352802766872) (lf 11611234445) (lf 11611234445)) (node (lf 1486237360290627659) (lf 2105377) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443547845) (lf 91268592222216) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059465) (lf 3424633) (lf 9076689890457726533674) (lf 114908697059465)) (node (lf 134702591025317) (lf 9297942725255005323292) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965257) (lf 9529729038) (lf 7583965257) (lf 7583965257)) (node (lf 136905641205973) (lf 7748515293456293724172) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 120409073901723) (lf 1135020368882270286) (lf 9224480056511715786868) (lf 120409073901723)) (node (lf 4094124085) (lf 7600977379558972555294) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164807) (lf 891802896977936420) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663316666) (lf 135249460641806) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1368199) (lf 3522847) (lf 9002758790178584969242) (lf 1368199)) (node (lf 26940786663461) (lf 7822347307946563190800) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 7822347328837284118582) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 1126015363751493665) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552835717) (lf 3342667) (lf 134151425392676) (lf 112711552835717)) (node (lf 97318524510351) (lf 7600896311467144855576) (lf 97318524510351) (lf 97318524510351)) (node (lf 42336231399437) (lf 9127075848) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517037) (lf 9076707886164538376200) (lf 16980517037) (lf 16980517037))) (node (node (lf 5704687637) (lf 3539325) (lf 108864805060676) (lf 5704687637)) (node (lf 2023607) (lf 7822338307344378200092) (lf 2023607) (lf 2023607)) (node (lf 63227757764691) (lf 107762944606228) (lf 63227757764691) (lf 63227757764691)) (node (lf 69826975260759) (lf 135249326424076) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 121508719730829) (lf 7600743184681767469072) (lf 121508719730829) (lf 121508719730829)) (node (lf 12684992669) (lf 6420241649148895789096) (lf 12684992669) (lf 12684992669)) (node (lf 5973286937) (lf 945847192018108454) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 765702099425329172) (lf 2089087) (lf 2089087)))) (node (node (node (lf 84122371432581) (lf 3522857) (lf 9076689881661633511450) (lf 84122371432581)) (node (lf 828759099802157192) (lf 7379400274593406222360) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 118211393167559) (lf 7896161336625625464904) (lf 118211393167559) (lf 118211393167559)) (node (lf 778273) (lf 639585915219591176) (lf 778273) (lf 778273))) (node (node (lf 1216014783430770703) (lf 3490135) (lf 7748515307749944885286) (lf 1216014783430770703)) (node (lf 3288719377) (lf 6346391615862070296604) (lf 3288719377) (lf 3288719377)) (node (lf 121509793800333) (lf 882794047046451212) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114652847) (lf 9002650696090946486284) (lf 17114652847) (lf 17114652847))) (node (node (lf 117659959279768) (lf 878304192119652376) (lf 9076897070334237114436) (lf 117659959279768)) (node (lf 12416639129) (lf 7822176178857304195102) (lf 12416639129) (lf 12416639129)) (node (lf 64327672045651) (lf 738675003700289562) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515480) (lf 7231817309306648477710) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 122606218076303) (lf 6346391609265000529936) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 8855337967672552390696) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694811) (lf 1157536166317735978) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056893) (lf 1107976775717404692) (lf 1056893) (lf 1056893)))) (node (node (node (lf 10403029131) (lf 3506487) (lf 7453232293481722200100) (lf 10403029131)) (node (lf 95669055742090) (lf 7526983234382605828120) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912455614661) (lf 9371909876321398472788) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810593) (lf 1125974681820758024) (lf 1810593) (lf 1810593))) (node (node (lf 7600842271574581174406) (lf 3260771) (lf 134151559610406) (lf 7600842271574581174406)) (node (lf 16174686353) (lf 7379454319987958022172) (lf 16174686353) (lf 16174686353)) (node (lf 13893198023) (lf 1157509776159227918) (lf 13893198023) (lf 13893198023)) (node (lf 8255348851) (lf 84671790792716) (lf 8255348851) (lf 8255348851))) (node (node (lf 32437673631771) (lf 954870333990141982) (lf 9002956974950468698186) (lf 32437673631771)) (node (lf 16845873339) (lf 7379508364282998194206) (lf 16845873339) (lf 16845873339)) (node (lf 1098999269854716114) (lf 1157540563290570778) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727732002875) (lf 9224137726864941989902) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1315079681447624741) (lf 7822176171160722800656) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 499745) (lf 7822203208151649861676) (lf 499745) (lf 499745)) (node (lf 138003407855771) (lf 945863679390810145) (lf 138003407855771) (lf 138003407855771)) (node (lf 3547567) (lf 945864778902454292) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 13221568645) (lf 3473689) (lf 6125057707475405668378) (lf 13221568645)) (node (lf 161631296618535) (lf 9371765723749927010320) (lf 161631296618535) (lf 161631296618535)) (node (lf 2105505) (lf 9150548926545760272430) (lf 2105505) (lf 2105505)) (node (lf 16980353243) (lf 1157540566511796298) (lf 16980353243) (lf 16980353243))) (node (node (lf 112709673787531) (lf 3293511) (lf 108862657576996) (lf 112709673787531)) (node (lf 103915460010125) (lf 7895981166252251250712) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 88519813005320) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892551) (lf 93467615510536) (lf 1892551) (lf 1892551))) (node (node (lf 7674566190327676371080) (lf 3187075) (lf 9002920928561263624234) (lf 7674566190327676371080)) (node (lf 1396149973103861798) (lf 7379535384781250838556) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 14027448521) (lf 1107974028549603342) (lf 14027448521) (lf 14027448521)) (node (lf 139104664461493) (lf 7748524300655548481548) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 981886983952629915) (lf 1144030866671910996) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074925) (lf 9371873817837565493278) (lf 4094074925) (lf 4094074925)) (node (lf 16577716439) (lf 11007172644) (lf 16577716439) (lf 16577716439)) (node (lf 14020102025499227619420) (lf 9224480000436622770190) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 22541666230281) (lf 3309861) (lf 7453250302382673575962) (lf 22541666230281)) (node (lf 10920724719606218129416) (lf 9371873810140984098832) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 117111747289221) (lf 9372026953419035902006) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523603999) (lf 17248993398) (lf 8523603999) (lf 8523603999))) (node (node (lf 7527046280383705464964) (lf 3440975) (lf 9224471005331995918372) (lf 7527046280383705464964)) (node (lf 105015105904807) (lf 7896107267041817853976) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724082885) (lf 1107974028146950152) (lf 114912724082885) (lf 114912724082885)) (node (lf 138554573095116) (lf 9076743914961557405704) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 46732801187861) (lf 3441023) (lf 7748542345840383574084) (lf 46732801187861)) (node (lf 3825655861) (lf 9298086840443081441308) (lf 3825655861) (lf 3825655861)) (node (lf 6107619411) (lf 111061479538708) (lf 6107619411) (lf 6107619411)) (node (lf 13798732086116386258998) (lf 9224479999337111142412) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 8117414157133615939724) (lf 9297843639466133225488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564735) (lf 7822203205952626606120) (lf 1564735) (lf 1564735)) (node (lf 16711885015) (lf 17248337958) (lf 16711885015) (lf 16711885015)) (node (lf 14093889002893308837950) (lf 945846087204503572) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 110511187370117) (lf 3309867) (lf 9002956948562189631514) (lf 110511187370117)) (node (lf 58827831894059) (lf 7895909108658213191704) (lf 58827831894059) (lf 58827831894059)) (node (lf 127007486173319) (lf 9371900862525073948744) (lf 127007486173319) (lf 127007486173319)) (node (lf 729169) (lf 9224011622776840503304) (lf 729169) (lf 729169))) (node (node (lf 96217938927759) (lf 3539291) (lf 9224254833649393369126) (lf 96217938927759)) (node (lf 3288670225) (lf 7379409283991684235292) (lf 3288670225) (lf 3288670225)) (node (lf 1695823) (lf 909815644810723340) (lf 1695823) (lf 1695823)) (node (lf 139654084739246) (lf 765688905285664780) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 31337759285257) (lf 900827138327379996) (lf 9076707920249398837318) (lf 31337759285257)) (node (lf 16711622837) (lf 6862963501421172195358) (lf 16711622837) (lf 16711622837)) (node (lf 64327135043605) (lf 765696601867165722) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554777) (lf 9224065669270903930894) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8191210140627843104910) (lf 7379409277394614468624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819292319) (lf 9298086847040151207976) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357895706) (lf 1157540564364312618) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105597) (lf 909820588183601172) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11476787339) (lf 3350935) (lf 9076545771971115532324) (lf 11476787339)) (node (lf 24741897609229) (lf 8043492068447412797464) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 9372026969911710318676) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105553) (lf 7748326140072920563720) (lf 2105553) (lf 2105553))) (node (node (lf 26939175854093) (lf 3375473) (lf 9224471006431507546150) (lf 26939175854093)) (node (lf 1491124) (lf 9297915703657241051164) (lf 1491124) (lf 1491124)) (node (lf 13893197967) (lf 1157516373229092878) (lf 13893197967) (lf 13893197967)) (node (lf 8255332435) (lf 9002749775282748817420) (lf 8255332435) (lf 8255332435))) (node (node (lf 50031738724379) (lf 954870334929666092) (lf 135253487173706) (lf 50031738724379)) (node (lf 12819325099) (lf 8043600158137004769310) (lf 12819325099) (lf 12819325099)) (node (lf 1761367) (lf 1157559254988521498) (lf 1761367) (lf 1761367)) (node (lf 69827243630651) (lf 9224254820455253835790) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 160532187676709) (lf 6420241635954756255760) (lf 160532187676709) (lf 160532187676709)) (node (lf 401441) (lf 9372026947921477763116) (lf 401441) (lf 401441)) (node (lf 9224371956933029675162) (lf 17248583748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 1126008766681628692) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 882795696314450053) (lf 3391773) (lf 90170288537626) (lf 882795696314450053)) (node (lf 96218610196615) (lf 7822320286348798918672) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663171) (lf 9372062977818008420398) (lf 1663171) (lf 1663171)) (node (lf 14832803997) (lf 1157559258209747018) (lf 14832803997) (lf 14832803997))) (node (node (lf 86321394720901) (lf 3457353) (lf 7748542328248197529636) (lf 86321394720901)) (node (lf 6936768500368374268044) (lf 7527055291976643887128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 981897982156300482) (lf 747686057956655112) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15503777959) (lf 9076680864566774104072) (lf 15503777959) (lf 15503777959))) (node (node (lf 221205) (lf 3309947) (lf 9076743933653255077930) (lf 221205)) (node (lf 1515703) (lf 8043618171436002656284) (lf 1515703) (lf 1515703)) (node (lf 16174948557) (lf 90170758299668) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982748852) (lf 9224263826554996965388) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 85835946946058649289785356) (lf 5756068777307456864272) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107741) (lf 9371909846634584522782) (lf 8389107741) (lf 8389107741)) (node (lf 5973401685) (lf 1157518573862993958) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025498824769596) (lf 882790193923571732) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 1188989885655154697) (lf 3227943) (lf 7305793443383040573466) (lf 1188989885655154697)) (node (lf 97318121824393) (lf 9372026932528314974224) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412634141899923931268) (lf 8043699252721969889338) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070879) (lf 1126034055449444385) (lf 14967070879) (lf 14967070879))) (node (node (lf 1171471) (lf 3342675) (lf 7453250308979743342630) (lf 1171471)) (node (lf 11745452175) (lf 7896134288639582126104) (lf 11745452175) (lf 11745452175)) (node (lf 13758980293) (lf 88520081440780) (lf 13758980293) (lf 13758980293)) (node (lf 138553767592108) (lf 9076897037348888281096) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 14429659271) (lf 878288798419763216) (lf 9224281871739832057924) (lf 14429659271)) (node (lf 3825639465) (lf 8855419025868775440412) (lf 3825639465) (lf 3825639465)) (node (lf 120410953392339) (lf 270356) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775440087) (lf 882783596853755918) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10551816850933027127310) (lf 6420169578360718196752) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8523341883) (lf 9297978760649094119464) (lf 8523341883) (lf 8523341883)) (node (lf 14564368537) (lf 1107976776456257574) (lf 14564368537) (lf 14564368537)) (node (lf 17114816735) (lf 1125990074983677972) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 110512261243017) (lf 3457325) (lf 135250265948186) (lf 110512261243017)) (node (lf 1342130966965354539) (lf 9297861658262689251352) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8486466157489704943750) (lf 9372062994310682837068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1827037) (lf 765686706262409224) (lf 1827037) (lf 1827037))) (node (node (lf 113811198697611) (lf 3440993) (lf 9224263840848648126502) (lf 113811198697611)) (node (lf 11879702697) (lf 7895918118056491204636) (lf 11879702697) (lf 11879702697)) (node (lf 43435743043599) (lf 10805673996) (lf 43435743043599) (lf 43435743043599)) (node (lf 202318730371152) (lf 945832893064839180) (lf 202318730371152) (lf 202318730371152))) (node (node (lf 84628054252200188107194376) (lf 963877533110681628) (lf 9224317901636362715206) (lf 84628054252200188107194376)) (node (lf 9150418326558640242840) (lf 7895981169550786134046) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 134704738771155) (lf 882794047985975322) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153058410315055288) (lf 91268994875406) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 270361) (lf 7895918111459421437968) (lf 270361) (lf 270361)) (node (lf 17114325151) (lf 8855401018067335692328) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139083) (lf 1157559256062263338) (lf 138003542139083) (lf 138003542139083)) (node (lf 3219847) (lf 1107978974740693012) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624500363) (lf 3506497) (lf 7453250307880231714852) (lf 13624500363)) (node (lf 11068316686594672459788) (lf 9371657641756916432920) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 936859236700815496) (lf 9372026973210245202010) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 23757471850) (lf 9224065665972369047560) (lf 23757471850) (lf 23757471850))) (node (node (lf 82208726765350394861289480) (lf 3482023) (lf 7748515309948968140842) (lf 82208726765350394861289480)) (node (lf 64324987297813) (lf 7527046286976412385308) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191291231262545068174) (lf 882794047180668942) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 7305658327697637818380) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107389979) (lf 954870335869190202) (lf 9224480033421971603530) (lf 6107389979)) (node (lf 138001528610987) (lf 7822257243650597011486) (lf 138001528610987) (lf 138001528610987)) (node (lf 12618104422856315822150) (lf 1157562553523453978) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 114248139087094465260372026) (lf 9224263827654508593166) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 99517413499013) (lf 7822194185559232315408) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564849) (lf 7822239238048180518958) (lf 1564849) (lf 1564849)) (node (lf 1810525) (lf 909835987185123398) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 1107996566926999572) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 1597573) (lf 3457297) (lf 1126015363751493652) (lf 1597573)) (node (lf 1026915284316102788) (lf 7600842263873569800208) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1548449) (lf 7600959373956556062766) (lf 1548449) (lf 1548449)) (node (lf 8389369941) (lf 13288874054) (lf 8389369941) (lf 8389369941))) (node (node (lf 42334217707533) (lf 3227973) (lf 9224137738959569895460) (lf 42334217707533)) (node (lf 95119232770189) (lf 7379454317788934766616) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033081294923) (lf 88520082333708) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007269) (lf 7231871349203642138632) (lf 2007269) (lf 2007269))) (node (node (lf 97316511015053) (lf 3252619) (lf 7453376411968333201450) (lf 97316511015053)) (node (lf 12685058213) (lf 7600842270470639566876) (lf 12685058213) (lf 12685058213)) (node (lf 5436448841) (lf 1157536164438687758) (lf 5436448841) (lf 5436448841)) (node (lf 13724936101522781667380) (lf 7305676342096147333132) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 120407060603019) (lf 954875284275494988) (lf 9224471030620763357266) (lf 120407060603019)) (node (lf 138001260044443) (lf 8043681222930297585694) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577667287) (lf 882795697723179044) (lf 16577667287) (lf 16577667287)) (node (lf 139654890217690) (lf 9076743918260092289038) (lf 139654890217690) (lf 139654890217690)))) (node (node (node (lf 1171591) (lf 3408159) (lf 7453232287984164061210) (lf 1171591)) (node (lf 1035927981128999046) (lf 7600977371862391160848) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 178125984563269) (lf 9372026952319524274228) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087639) (lf 17248698450) (lf 6376087639) (lf 6376087639))) (node (node (lf 112711552868493) (lf 3244363) (lf 9002956954059747770404) (lf 112711552868493)) (node (lf 34637770711055) (lf 7822230218754297856024) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 891801246032773128) (lf 1679437) (lf 1679437)) (node (lf 16175112397) (lf 9224263824355973709832) (lf 16175112397) (lf 16175112397))) (node (node (lf 5704458261) (lf 3441021) (lf 9224471008630530801706) (lf 5704458261)) (node (lf 1564855) (lf 7896107269240841109532) (lf 1564855) (lf 1564855)) (node (lf 8855378520966094717072) (lf 93469293232148) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827109511255) (lf 9076743917160580661260) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 103914386186381) (lf 6641512492847125954576) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058221) (lf 9298239963929923944478) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 909818389160312865) (lf 8120901717) (lf 8120901717)) (node (lf 16980598973) (lf 1107970178647539732) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 110510650499207) (lf 3408169) (lf 7748524308352129875994) (lf 110510650499207)) (node (lf 792726454291169416) (lf 6420169582758764707864) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 179225630408775) (lf 9372026955618059157562) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587295) (lf 7305541231908302716936) (lf 17114587295) (lf 17114587295))) (node (node (lf 1215997190170869775) (lf 3359063) (lf 9224137740059081523238) (lf 1215997190170869775)) (node (lf 1450033) (lf 9372026936926361485336) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 747686058225090572) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734767) (lf 7453124193896525578252) (lf 17114734767) (lf 17114734767))) (node (node (lf 14429905031) (lf 878288798956634136) (lf 134153572876356) (lf 14429905031)) (node (lf 8120639513) (lf 9372080982320913285148) (lf 8120639513) (lf 8120639513)) (node (lf 1744981) (lf 135250735710228) (lf 1744981) (lf 1744981)) (node (lf 1144050661371723958) (lf 1098956382188765198) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10671579279) (lf 8855139796094808195088) (lf 10671579279) (lf 10671579279)) (node (lf 8523341871) (lf 7822320299542938452008) (lf 8523341871) (lf 8523341871)) (node (lf 1794139) (lf 891806195512819754) (lf 1794139) (lf 1794139)) (node (lf 9445881521099733975230) (lf 945847186716147732) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7379454317793767399558) (lf 3506485) (lf 6272640672762163413028) (lf 7379454317793767399558)) (node (lf 102816082649227) (lf 6641539518842936737816) (lf 102816082649227) (lf 102816082649227)) (node (lf 99135164195684672269221896) (lf 9372081009808703979598) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1810649) (lf 9126969352) (lf 1810649) (lf 1810649))) (node (node (lf 7600770206283894702214) (lf 3162467) (lf 9002956955159259398182) (lf 7600770206283894702214)) (node (lf 16174686381) (lf 6346436651858344083484) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300559) (lf 88520215658510) (lf 114912858300559) (lf 114912858300559)) (node (lf 16174948529) (lf 7231817308207136849932) (lf 16174948529) (lf 16174948529))) (node (node (lf 972878685320454280) (lf 878304192522305566) (lf 9224471024023693590598) (lf 972878685320454280)) (node (lf 11585104751533025091610) (lf 7822203200455068467230) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 134705007206597) (lf 909815645750247450) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827377979451) (lf 7748398200965493506062) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319057) (lf 7379454313390888255504) (lf 1319057) (lf 1319057)) (node (lf 516129) (lf 9372080988917983051816) (lf 516129) (lf 516129)) (node (lf 138003676356811) (lf 891820489163980868) (lf 138003676356811) (lf 138003676356811)) (node (lf 3449251) (lf 13153894420) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 106661890015364) (lf 3375385) (lf 1108019656671526932) (lf 106661890015364)) (node (lf 30239724216359) (lf 9371729694952907980816) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105529) (lf 9371873826633658515502) (lf 2105529) (lf 2105529)) (node (lf 8389369885) (lf 1157562556476244038) (lf 8389369885) (lf 8389369885))) (node (node (lf 1207006484530167821) (lf 3211591) (lf 9076680879959936892964) (lf 1207006484530167821)) (node (lf 97318390243469) (lf 7379472332187444281368) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486246156383649867) (lf 725156514947497992) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16443547813) (lf 9076545756577952743432) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316510998665) (lf 3449251) (lf 9224263843047671382058) (lf 97316510998665)) (node (lf 134702859460773) (lf 7379508363183486566428) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436416017) (lf 10805690382) (lf 5436416017) (lf 5436416017)) (node (lf 136905641205941) (lf 107761535320076) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 120409073868939) (lf 981901280086278228) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124077) (lf 8043699237328807100446) (lf 4094124077) (lf 4094124077)) (node (lf 14430134471) (lf 909817295487451172) (lf 14430134471) (lf 14430134471)) (node (lf 138555311210682) (lf 137448483930126) (lf 138555311210682) (lf 138555311210682)))) (node (node (node (lf 1630343) (lf 3178789) (lf 9076545766473557393434) (lf 1630343)) (node (lf 22542605918217) (lf 7896134284241535614992) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840344261) (lf 9298086854736732602422) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523604055) (lf 1157562557281550418) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552966797) (lf 3391821) (lf 135250937036836) (lf 112711552966797)) (node (lf 11879702699) (lf 7896044216647034552344) (lf 11879702699) (lf 11879702699)) (node (lf 12249052440094493458500) (lf 10805641224) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16174915757) (lf 9224281838754483224584) (lf 16174915757) (lf 16174915757))) (node (node (lf 29139004497941) (lf 3359103) (lf 9002902928456405270596) (lf 29139004497941)) (node (lf 12819292327) (lf 8043699236229295472668) (lf 12819292327) (lf 12819292327)) (node (lf 5839167571) (lf 108856349040660) (lf 5839167571) (lf 5839167571)) (node (lf 65428660084791) (lf 137448349712396) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 846764701413228684) (lf 7822104113566684741648) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16980091053) (lf 7527046293573482151976) (lf 16980091053) (lf 16980091053)) (node (lf 8120901657) (lf 1157540564095877158) (lf 8120901657) (lf 8120901657)) (node (lf 14093889002893577470014) (lf 882795691481792532) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 92918464454789) (lf 3162411) (lf 9224263834251578359834) (lf 92918464454789)) (node (lf 1400875) (lf 7526974227183351070744) (lf 1400875) (lf 1400875)) (node (lf 113812943986823) (lf 8043735289215570313288) (lf 113812943986823) (lf 113812943986823)) (node (lf 761945) (lf 5682236760618164142088) (lf 761945) (lf 761945))) (node (node (lf 87420906365067) (lf 3539287) (lf 107763280150566) (lf 87420906365067)) (node (lf 7583703087) (lf 6420178592157042720796) (lf 7583703087) (lf 7583703087)) (node (lf 13758931085) (lf 882782501436162060) (lf 13758931085) (lf 13758931085)) (node (lf 15503843503) (lf 9224011624975863758860) (lf 15503843503) (lf 15503843503))) (node (node (lf 117659959230598) (lf 954870333587488792) (lf 9224471022924181962820) (lf 117659959230598)) (node (lf 16711622839) (lf 8043537107742221467678) (lf 16711622839) (lf 16711622839)) (node (lf 64327135158341) (lf 738678859909857306) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515448) (lf 7305604285601620901902) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12819095695) (lf 6420178585559972954128) (lf 12819095695) (lf 12819095695)) (node (lf 12819325087) (lf 9298059825442386935848) (lf 12819325087) (lf 12819325087)) (node (lf 67626072629275) (lf 945849385739436065) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056889) (lf 1125991174495322132) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11476770955) (lf 3522871) (lf 7748380198661611896868) (lf 11476770955)) (node (lf 102266125508746) (lf 7600770210677578252312) (lf 102266125508746) (lf 102266125508746)) (node (lf 119310502125765) (lf 9298140914424935563348) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 6051225685288554807304) (lf 1777873) (lf 1777873))) (node (node (lf 7600842271574514024582) (lf 3309923) (lf 135251071254566) (lf 7600842271574514024582)) (node (lf 8855234388183685070992) (lf 7600815248872875294748) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 113813078204559) (lf 738668406630522894) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 9076491715581447454732) (lf 7852679251) (lf 7852679251))) (node (node (lf 50029859676187) (lf 981891931754414110) (lf 9076743951245441122378) (lf 50029859676187)) (node (lf 103916399583387) (lf 8043591150937750011934) (lf 103916399583387) (lf 103916399583387)) (node (lf 1098997070630109380) (lf 10335035418) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727731871803) (lf 7748515294555805351950) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1315079681447624741) (lf 7895963147455695224848) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 466993) (lf 7895990184446622285868) (lf 466993) (lf 466993)) (node (lf 138003407790235) (lf 945863684692525124) (lf 138003407790235) (lf 138003407790235)) (node (lf 3383707) (lf 13288128532) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 11074117765) (lf 3490073) (lf 7305649328194964455450) (lf 11074117765)) (node (lf 161631833489447) (lf 7896044212248988041232) (lf 161631833489447) (lf 161631833489447)) (node (lf 9445588753034933305504) (lf 9298122879135705120814) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853149) (lf 13557309514) (lf 14832853149) (lf 14832853149))) (node (node (lf 95118293049483) (lf 3342663) (lf 9002902910864219226148) (lf 95118293049483)) (node (lf 12684992677) (lf 8043555118842196099096) (lf 12684992677) (lf 12684992677)) (node (lf 113813212455051) (lf 141296371138568) (lf 113813212455051) (lf 113813212455051)) (node (lf 1892519) (lf 7305793433487435923464) (lf 1892519) (lf 1892519))) (node (node (lf 7674638256168252850316) (lf 3219847) (lf 9224281857446180896810) (lf 7674638256168252850316)) (node (lf 1396180759832100919) (lf 7600896313666168111132) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 16174948559) (lf 1157562552718147598) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 108861046964236) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 981886983818403978) (lf 1135024766928781398) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4094074909) (lf 8043735266125826129950) (lf 4094074909) (lf 4094074909)) (node (lf 16577650887) (lf 17248321572) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025499227619388) (lf 738675003700232212) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 40133852274697) (lf 3326245) (lf 7748398207562563272730) (lf 40133852274697)) (node (lf 97318121824421) (lf 7896161305839299887120) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377182341) (lf 9372062982216054931510) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967070935) (lf 16778535034) (lf 14967070935) (lf 14967070935))) (node (node (lf 7527046286980976582794) (lf 3457359) (lf 9224480012531250675748) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 8043681219631762702360) (lf 11745452199) (lf 11745452199)) (node (lf 14027432139) (lf 1125988426656464904) (lf 14027432139) (lf 14027432139)) (node (lf 138554573095084) (lf 9224317867551502254088) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 10671562887) (lf 3506559) (lf 111063828348996) (lf 10671562887)) (node (lf 3825655849) (lf 9298113862040845713436) (lf 3825655849) (lf 3825655849)) (node (lf 7718232147) (lf 115454224113684) (lf 7718232147) (lf 7718232147)) (node (lf 140204444672231) (lf 693632409685622798) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 990895282853224588) (lf 5829873768000938803216) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341815) (lf 9297942731852075089960) (lf 4228341815) (lf 4228341815)) (node (lf 14564384921) (lf 1157559255793827878) (lf 14564384921) (lf 14564384921)) (node (lf 17114816759) (lf 11006148628) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 92919001391241) (lf 3326251) (lf 9076743924857162055706) (lf 92919001391241)) (node (lf 1342104577880981547) (lf 8043483061248158040088) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7896134315035445444742) (lf 9372026963314640552008) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 729121) (lf 693629111150739464) (lf 729121) (lf 729121))) (node (node (lf 113810124972175) (lf 3318163) (lf 7453376409769309945894) (lf 113810124972175)) (node (lf 7583703081) (lf 7526983236581629083676) (lf 7583703081) (lf 7583703081)) (node (lf 44535523139655) (lf 945844441829752844) (lf 44535523139655) (lf 44535523139655)) (node (lf 131956832059566) (lf 882782497342128140) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 48932092846089) (lf 918841536836894748) (lf 9224281872839343685702) (lf 48932092846089)) (node (lf 12416524441) (lf 7379472335485979164702) (lf 12416524441) (lf 12416524441)) (node (lf 102762974726248130400632852) (lf 765700457674129434) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410315284696) (lf 7748371179367729233934) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1318945) (lf 7526983229984559317008) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 9371873823335123632168) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439179) (lf 11408850977) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 945849385739436052) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13624270987) (lf 3408193) (lf 9224119724561060380708) (lf 13624270987)) (node (lf 33538124898317) (lf 8855148807692109463576) (lf 33538124898317) (lf 33538124898317)) (node (lf 119310502109321) (lf 9372081013107238862932) (lf 119310502109321) (lf 119310502109321)) (node (lf 1712289) (lf 84671522357256) (lf 1712289) (lf 1712289))) (node (node (lf 44531361898509) (lf 3408241) (lf 9224480013630762303526) (lf 44531361898509)) (node (lf 1523892) (lf 9371702679952213475356) (lf 1523892) (lf 1523892)) (node (lf 14966972615) (lf 765700456868823054) (lf 14966972615) (lf 14966972615)) (node (lf 2007157) (lf 9076536751577721241612) (lf 2007157) (lf 2007157))) (node (node (lf 3959676955) (lf 954870335063883822) (lf 137452510462026) (lf 3959676955)) (node (lf 12819325083) (lf 7379535385880762466334) (lf 12819325083) (lf 12819325083)) (node (lf 65427317907539) (lf 1107974029354909722) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827243499579) (lf 7748524301755060109326) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99517413531813) (lf 7379472327789397770256) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788214909369626001440) (lf 9372080991117006307372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029609626) (lf 1098986069003108385) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 945866977925742612) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 9597689991) (lf 3440925) (lf 9224110711864247484442) (lf 9597689991)) (node (lf 127005875314855) (lf 8043681215233716191248) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 9372080992216517935150) (lf 1728707) (lf 1728707)) (node (lf 16980353229) (lf 1157560357721391178) (lf 16980353229) (lf 16980353229))) (node (node (lf 95117487743109) (lf 3490121) (lf 111061680865316) (lf 95117487743109)) (node (lf 1433647) (lf 7600842268271616311320) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 765700456466169864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255266891) (lf 9224254817156718952456) (lf 8255266891) (lf 8255266891))) (node (node (lf 679957) (lf 3342715) (lf 9224317886243199926314) (lf 679957)) (node (lf 16577405111) (lf 9371783744745506291740) (lf 16577405111) (lf 16577405111)) (node (lf 14027432081) (lf 141298250317844) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982617780) (lf 7748542315054057996300) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 85837127537679366701088780) (lf 5829855753602429288464) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107381) (lf 8855419026968287068190) (lf 12685107381) (lf 12685107381)) (node (lf 5973401673) (lf 882796790993436705) (lf 5973401673) (lf 5973401673)) (node (lf 16980599029) (lf 891797393312530452) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1188989886728896521) (lf 3260711) (lf 7453367395972985421850) (lf 1188989886728896521)) (node (lf 97318121808009) (lf 9372080975723843518480) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670170696942895236) (lf 8043735281518988918842) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038159) (lf 1157562559563251828) (lf 14967038159) (lf 14967038159))) (node (node (lf 25840603766799) (lf 3391829) (lf 7748398214159633039398) (lf 25840603766799)) (node (lf 12819226791) (lf 8855364980474223640600) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 141296639574028) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734823) (lf 9224470989938833129480) (lf 17114734823) (lf 17114734823))) (node (node (lf 14429905049) (lf 878297594512916496) (lf 115461874925636) (lf 14429905049)) (node (lf 3825639449) (lf 9150566931048665137180) (lf 3825639449) (lf 3825639449)) (node (lf 981902380739748034) (lf 1318932) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905775440055) (lf 891790796242714638) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10551960966121102983182) (lf 7379400270195359711248) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 4228309039) (lf 9371765736944066543656) (lf 4228309039) (lf 4228309039)) (node (lf 16711885001) (lf 1157560355305472038) (lf 16711885001) (lf 16711885001)) (node (lf 17114816703) (lf 765703198936973332) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 6198790635083801870468) (lf 3506477) (lf 137449289236506) (lf 6198790635083801870468)) (node (lf 1342130966965370923) (lf 9371648634557661675544) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 882780298318872584) (lf 1827033) (lf 1827033))) (node (node (lf 113810124955783) (lf 3473761) (lf 7748542329347709157414) (lf 113810124955783)) (node (lf 11879702673) (lf 8043492070646436053020) (lf 11879702673) (lf 11879702673)) (node (lf 52232104534031) (lf 17248124940) (lf 52232104534031) (lf 52232104534031)) (node (lf 1657395039200477232) (lf 9395404812) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 12416393353) (lf 1135014318951071772) (lf 134153707094086) (lf 12416393353)) (node (lf 1531963) (lf 8043555122140730982430) (lf 1531963) (lf 1531963)) (node (lf 121510330785989) (lf 1157532866709061658) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410180837560) (lf 9224119712466432475150) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 270353) (lf 8043492064049366286352) (lf 270353) (lf 270353)) (node (lf 9371806279240076607646) (lf 9298122875837170237480) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 121510733373595) (lf 1107978977626996778) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 1125993373518610452) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7453250302387237781643) (lf 3522881) (lf 7748398213060121411620) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 6346436649659320827928) (lf 97318390292645) (lf 97318390292645)) (node (lf 972888033719779464) (lf 9372081016405773746266) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1892581) (lf 6125057697579801018376) (lf 1892581) (lf 1892581))) (node (node (lf 82209907429036952849072140) (lf 3506545) (lf 107763548586026) (lf 82209907429036952849072140)) (node (lf 11363716799950966136868) (lf 7822194192156302082076) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465229) (lf 882783600947789838) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 7748380185467472363532) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87421711769739) (lf 927851487487967304) (lf 134154512400466) (lf 87421711769739)) (node (lf 138001528610971) (lf 8043618172535514284062) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441748167) (lf 747687700647411745) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140443) (lf 7748542316153569624078) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 125906229502117) (lf 7895981161854204739600) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564833) (lf 7896026214343152943150) (lf 1564833) (lf 1564833)) (node (lf 6241869901) (lf 1157536168196784198) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 1126010965704917012) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 1138823) (lf 3490065) (lf 16375513108) (lf 1138823)) (node (lf 1026919682362613892) (lf 7895990169053459496976) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 2105533) (lf 8855337970971087274030) (lf 2105533) (lf 2105533)) (node (lf 6241820701) (lf 17248600134) (lf 6241820701) (lf 6241820701))) (node (node (lf 42334217805837) (lf 3293509) (lf 7748515306650433257508) (lf 42334217805837)) (node (lf 11611234469) (lf 7822176175558769311768) (lf 11611234469) (lf 11611234469)) (node (lf 58829174317131) (lf 10805583892) (lf 58829174317131) (lf 58829174317131)) (node (lf 1876165) (lf 7453232278088559411208) (lf 1876165) (lf 1876165))) (node (node (lf 114908697059469) (lf 3277175) (lf 7748524317148222898218) (lf 114908697059469)) (node (lf 16443220149) (lf 7822203199355556839452) (lf 16443220149) (lf 16443220149)) (node (lf 7583965261) (lf 945844441963970574) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028053) (lf 7453250294686092181516) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102815008776331) (lf 1144026468625399884) (lf 9224480037820018114642) (lf 102815008776331)) (node (lf 9224227824150619963546) (lf 9150485867354883948574) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804653068499) (lf 1157532867380150308) (lf 135804653068499) (lf 135804653068499)) (node (lf 139654890217658) (lf 9224317870850037137422) (lf 139654890217658) (lf 139654890217658)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 7748380193164053757978) (lf 11208351879)) (node (lf 1035927981531652230) (lf 7822338300747308433424) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 178126521434181) (lf 9372080995515052818484) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087631) (lf 1098993765584617505) (lf 6376087631) (lf 6376087631))) (node (node (lf 95118293049477) (lf 3260747) (lf 9076743930354720194596) (lf 95118293049477)) (node (lf 11142112670088899641358) (lf 9371765728147973521432) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 44535388921925) (lf 909815644542287880) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175112365) (lf 7748542312855034740744) (lf 16175112365) (lf 16175112365))) (node (node (lf 3557007381) (lf 3473789) (lf 9224480015829785559082) (lf 3557007381)) (node (lf 16577454263) (lf 8855337961075482624028) (lf 16577454263) (lf 16577454263)) (node (lf 1728595) (lf 141298653020180) (lf 1728595) (lf 1728595)) (node (lf 69827109511223) (lf 9224317869750525509644) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 121506572230797) (lf 6862873421732043227152) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058205) (lf 9372026940224896368670) (lf 12685058205) (lf 12685058205)) (node (lf 5973385241) (lf 909818394999078950) (lf 5973385241) (lf 5973385241)) (node (lf 16980549821) (lf 1125984577425457172) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 110511187370119) (lf 3424553) (lf 108861986488346) (lf 110511187370119)) (node (lf 828755251310133384) (lf 6641530511643681980440) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 179226167279687) (lf 9372080998813587701818) (lf 179226167279687) (lf 179226167279687)) (node (lf 778333) (lf 7748263089678137262088) (lf 778333) (lf 778333))) (node (node (lf 1216014782356914191) (lf 3424599) (lf 7305793449980110340134) (lf 1216014782356914191)) (node (lf 3288719405) (lf 9372080980121890029592) (lf 3288719405) (lf 3288719405)) (node (lf 14027432077) (lf 765700456734605324) (lf 14027432077) (lf 14027432077)) (node (lf 16174932143) (lf 7748272099076415275020) (lf 16174932143) (lf 16174932143))) (node (node (lf 100066162573446) (lf 878296495538143256) (lf 135253084520516) (lf 100066162573446)) (node (lf 12416639157) (lf 6346436652957855711262) (lf 12416639157) (lf 12416639157)) (node (lf 48933972369477) (lf 137449758998548) (lf 48933972369477) (lf 48933972369477)) (node (lf 1117028512710705334) (lf 1125977980355641358) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12819095707) (lf 9297861653864642740240) (lf 12819095707) (lf 12819095707)) (node (lf 8523341855) (lf 7896107275837910876200) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694859) (lf 1157533967294447658) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105473) (lf 11140382740) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7379454317793767399556) (lf 3359031) (lf 7231871364596804927524) (lf 7379454317793767399556)) (node (lf 837765199746654346) (lf 6862900447727854010392) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12101460473106039095304) (lf 8855401042256591503444) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810641) (lf 1098953083653881864) (lf 1810641) (lf 1810641))) (node (node (lf 7600842263877932630150) (lf 3195235) (lf 9076743931454231822374) (lf 7600842263877932630150)) (node (lf 11879653521) (lf 6420223628153316507676) (lf 11879653521) (lf 11879653521)) (node (lf 14027448519) (lf 141296773791758) (lf 14027448519) (lf 14027448519)) (node (lf 16174948529) (lf 7305604284502109274124) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269787) (lf 900827138461597726) (lf 9224480031222948347974) (lf 1269787)) (node (lf 12685107371) (lf 7895990176750040891422) (lf 12685107371) (lf 12685107371)) (node (lf 9003002018649834406084) (lf 1157536165243994138) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727732068411) (lf 93468018163726) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 1351717) (lf 7527028265980833103888) (lf 1351717) (lf 1351717)) (node (lf 499769) (lf 6862972516317008347180) (lf 499769) (lf 499769)) (node (lf 138003407855819) (lf 1157533969039278148) (lf 138003407855819) (lf 138003407855819)) (node (lf 3482023) (lf 1126007667169984532) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 9463472261) (lf 3408153) (lf 1126034055449444372) (lf 9463472261)) (node (lf 1324087980348211239) (lf 7379508356586416799760) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1450145) (lf 9298113871936450363438) (lf 1450145) (lf 1450145)) (node (lf 14832853205) (lf 945866977925742625) (lf 14832853205) (lf 14832853205))) (node (node (lf 86321394720907) (lf 3227975) (lf 7453376408669798318116) (lf 86321394720907)) (node (lf 11879686309) (lf 7527046284777389129752) (lf 11879686309) (lf 11879686309)) (node (lf 1486246157188956235) (lf 1157502079175065608) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 15369543845) (lf 9224119709167897591816) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697043081) (lf 3473785) (lf 7748542331546732412970) (lf 114908697043081)) (node (lf 1098981675520925860) (lf 9297978754052024352796) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7583965201) (lf 17248141326) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 9224254819355742208012) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 837756402579759242) (lf 1117009268907638868) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094124061) (lf 8043708244528061857822) (lf 4094124061) (lf 4094124061)) (node (lf 16577650899) (lf 945846087204503585) (lf 16577650899) (lf 16577650899)) (node (lf 139654822838458) (lf 9076897040647423164430) (lf 139654822838458) (lf 139654822838458)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 9224119719063502241818) (lf 13356032135)) (node (lf 89462576903014139050622984) (lf 8043708236831480463376) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 112713432342661) (lf 9371873831031705026614) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376054815) (lf 16375881844) (lf 6376054815) (lf 6376054815))) (node (node (lf 6346382602072256233604) (lf 3457357) (lf 137449960325156) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 7600959361861928157208) (lf 11879702695) (lf 11879702695)) (node (lf 12249052440094493458444) (lf 17248092168) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15369609389) (lf 115457848393736) (lf 15369609389) (lf 15369609389))) (node (node (lf 46731190542357) (lf 3383707) (lf 9076689904751377694788) (lf 46731190542357)) (node (lf 16577454263) (lf 9298077833243826683932) (lf 16577454263) (lf 16577454263)) (node (lf 6107603027) (lf 108862456250388) (lf 6107603027) (lf 6107603027)) (node (lf 69826975031351) (lf 9076897039547911536652) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990879889489084556) (lf 7895891089861657165840) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16980091037) (lf 8043555127638289121320) (lf 16980091037) (lf 16980091037)) (node (lf 14564384981) (lf 11140382753) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634616894) (lf 891802890870751252) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110510650499205) (lf 3195179) (lf 111061009776666) (lf 110510650499205)) (node (lf 32438747504683) (lf 7600761203478323494936) (lf 32438747504683) (lf 32438747504683)) (node (lf 127008023060679) (lf 8855392028460266979400) (lf 127008023060679) (lf 127008023060679)) (node (lf 761937) (lf 7748272096877392019464) (lf 761937) (lf 761937))) (node (node (lf 96216999387275) (lf 3359067) (lf 9002893904764476096550) (lf 96216999387275)) (node (lf 3288702993) (lf 6641539521041959993372) (lf 3288702993) (lf 3288702993)) (node (lf 14832738445) (lf 1157532865769537548) (lf 14832738445) (lf 14832738445)) (node (lf 17114456239) (lf 693631310173995020) (lf 17114456239) (lf 17114456239))) (node (node (lf 117659959279750) (lf 1135014318682636312) (lf 9224480030123436720196) (lf 117659959279750)) (node (lf 12416622761) (lf 9297915704756752678942) (lf 12416622761) (lf 12416622761)) (node (lf 46734814781461) (lf 747686059164614682) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259286072) (lf 7748326143371455447054) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14966579343) (lf 6641539514444890226704) (lf 14966579343) (lf 14966579343)) (node (lf 17114325179) (lf 7822347321140702724136) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357961290) (lf 945849391041364010) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056881) (lf 882798990016725012) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13624254603) (lf 3359035) (lf 91270471270436) (lf 13624254603)) (node (lf 102266259726474) (lf 7822131139562495524888) (lf 102266259726474) (lf 102266259726474)) (node (lf 110514274869385) (lf 9371927890719907987540) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105561) (lf 6125012661583527231496) (lf 2105561) (lf 2105561))) (node (node (lf 1187857) (lf 3342691) (lf 137450094542886) (lf 1187857)) (node (lf 12550856885) (lf 7822176177757792567324) (lf 12550856885) (lf 12550856885)) (node (lf 14966972619) (lf 738678859104550926) (lf 14966972619) (lf 14966972619)) (node (lf 8255365235) (lf 7748371178268217606156) (lf 8255365235) (lf 8255365235))) (node (node (lf 3959660571) (lf 1135014319085289502) (lf 9224317903835385970762) (lf 3959660571)) (node (lf 138001394393259) (lf 7379517371482252951582) (lf 138001394393259) (lf 138001394393259)) (node (lf 1098999269653364932) (lf 10805788698) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69827243696187) (lf 107761669537806) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 160531650773029) (lf 8043537100045640073232) (lf 160531650773029) (lf 160531650773029)) (node (lf 466977) (lf 7527172396562072010796) (lf 466977) (lf 466977)) (node (lf 9224371956933029675210) (lf 1157540566109143108) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 1098987168514752532) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 13221601413) (lf 3522841) (lf 7453223280784909303834) (lf 13221601413)) (node (lf 161631833538599) (lf 7527172381168909221904) (lf 161631833538599) (lf 161631833538599)) (node (lf 1614019) (lf 9371909855430677545006) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 17248632906) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479093899) (lf 3375433) (lf 9076689887159191650340) (lf 112710479093899)) (node (lf 11611185293) (lf 6862972505321892069400) (lf 11611185293) (lf 11611185293)) (node (lf 120410282221707) (lf 725164211529007112) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781959) (lf 7748515291257270468616) (lf 16577781959) (lf 16577781959))) (node (node (lf 7674638256168252850312) (lf 3244411) (lf 115460130095146) (lf 7674638256168252850312)) (node (lf 11437512784544570728486) (lf 7822257242551085383708) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14027448465) (lf 88521021014036) (lf 14027448465) (lf 14027448465)) (node (lf 134705544077493) (lf 9002902897670079692812) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 981886983952621706) (lf 1144046259834699888) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8389107765) (lf 8043744273325080887326) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571270) (lf 1157559255659610148) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 747682203089190932) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40134926016521) (lf 3162407) (lf 93468823470106) (lf 40134926016521)) (node (lf 101716168335525) (lf 8855391997673941401616) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 9372080996614564446262) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070927) (lf 17249026170) (lf 14967070927) (lf 14967070927))) (node (node (lf 7527046286980775231620) (lf 3277139) (lf 7231889380094826070054) (lf 7527046286980775231620)) (node (lf 105015105904783) (lf 8855337958876459368472) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082829) (lf 639588115115261964) (lf 114912724082829) (lf 114912724082829)) (node (lf 131956697825452) (lf 134149546344456) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 12282224793) (lf 3539327) (lf 9002920942854914785348) (lf 12282224793)) (node (lf 3825655833) (lf 9371900838335818137628) (lf 3825655833) (lf 3825655833)) (node (lf 7718264915) (lf 115459526115348) (lf 7718264915) (lf 7718264915)) (node (lf 140204444672215) (lf 747675606019375118) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1302559) (lf 6198808649475800924176) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 7379508369780556333096) (lf 4228341807) (lf 4228341807)) (node (lf 14564368585) (lf 1107976775717404705) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889951) (lf 1098968476816801812) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 110511187435657) (lf 3391789) (lf 9224317877447106904090) (lf 110511187435657)) (node (lf 10994736881380318609451) (lf 8855139800492854706200) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 8486430125394151096454) (lf 9372081006510169096264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 663585) (lf 738665108095533064) (lf 663585) (lf 663585))) (node (node (lf 113811198713999) (lf 3375457) (lf 7748524314949199642662) (lf 113811198713999)) (node (lf 7583703057) (lf 7600770212876601507868) (lf 7583703057) (lf 7583703057)) (node (lf 44535523106831) (lf 1157540562351046668) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654084542638) (lf 891789696731086860) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 10330573028833030774804) (lf 927848736091652124) (lf 115462009143366) (lf 10330573028833030774804)) (node (lf 16711622825) (lf 7527046288075924013086) (lf 16711622825) (lf 16711622825)) (node (lf 102762974726248130400518164) (lf 1157518573057687578) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315284664) (lf 90169483231246) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270367) (lf 7600770206279531741200) (lf 270367) (lf 270367)) (node (lf 12819226783) (lf 9298113868637915480104) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139091) (lf 11409825834) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105585) (lf 11408850964) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11476885643) (lf 3440961) (lf 7231889378995314442276) (lf 11476885643)) (node (lf 11068316686594672508964) (lf 9150296712871999160344) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 972891882211819716) (lf 9372026971011221946454) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9445732885817342951584) (lf 9002704737087451774984) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 26939175854089) (lf 3441009) (lf 7305793452179133595690) (lf 26939175854089)) (node (lf 1523894) (lf 6420241642551826022428) (lf 1523894) (lf 1523894)) (node (lf 13893165199) (lf 1157518572252381198) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867123) (lf 6272640659568023879692) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6107160603) (lf 954870335600754742) (lf 9076897073632771997770) (lf 6107160603)) (node (lf 16845889723) (lf 7527109338470707314718) (lf 16845889723) (lf 16845889723)) (node (lf 65426781003847) (lf 1157560354500165658) (lf 65426781003847) (lf 65426781003847)) (node (lf 67627146502203) (lf 108861181181966) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 99517145063557) (lf 7527046280379342618640) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564861) (lf 7379508373079091216430) (lf 1564861) (lf 1564861)) (node (lf 9224362949183415074970) (lf 1157562556342026308) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293453) (lf 13556596756) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1122439) (lf 3473693) (lf 6272640667264605274138) (lf 1122439)) (node (lf 127004935774343) (lf 9150485859658302554128) (lf 127004935774343) (lf 127004935774343)) (node (lf 1613893) (lf 9371765743541136310324) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 1126010968322555978) (lf 14832738461) (lf 14832738461))) (node (node (lf 112709673787525) (lf 3539273) (lf 9002920925262728740900) (lf 112709673787525)) (node (lf 34637770743847) (lf 7822203197156533583896) (lf 34637770743847) (lf 34637770743847)) (node (lf 927853687049044106) (lf 882780298318979080) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8255266859) (lf 7748524298456525225992) (lf 8255266859) (lf 8255266859))) (node (node (lf 679963) (lf 3375485) (lf 134151828045866) (lf 679963)) (node (lf 12416639143) (lf 7527172387765978988572) (lf 12416639143) (lf 12416639143)) (node (lf 16174948553) (lf 91270269943828) (lf 16174948553) (lf 16174948553)) (node (lf 1117027413064843444) (lf 111060070252556) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 85837127663781805736280084) (lf 6198790635077291409424) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107373) (lf 9150566932148176764958) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 882796797234806822) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245789) (lf 945840589646282772) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1188989886728962057) (lf 3309863) (lf 7748515301152875118618) (lf 1188989886728962057)) (node (lf 101716168319113) (lf 5829873772398985314328) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172895966150788) (lf 9150566947541339553850) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587351) (lf 1157562559697469558) (lf 17114587351) (lf 17114587351))) (node (node (lf 43432789811215) (lf 3424597) (lf 93469628776486) (lf 43432789811215)) (node (lf 11745419407) (lf 8855392002071987912728) (lf 11745419407) (lf 11745419407)) (node (lf 14832738507) (lf 725164211797442572) (lf 14832738507) (lf 14832738507)) (node (lf 16175128783) (lf 9224479997138087886856) (lf 16175128783) (lf 16175128783))) (node (node (lf 12282224775) (lf 900827137522073616) (lf 9002956971651933814852) (lf 12282224775)) (node (lf 8120639541) (lf 9298140883638609985564) (lf 8120639541) (lf 8120639541)) (node (lf 117661972979906) (lf 2105364) (lf 117661972979906) (lf 117661972979906)) (node (lf 136905775308983) (lf 909805195020632078) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10551960982613844549658) (lf 7600761199080276983824) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228309023) (lf 7379535391378320605224) (lf 4228309023) (lf 4228309023)) (node (lf 14564270233) (lf 1157562554328760358) (lf 14564270233) (lf 14564270233)) (node (lf 17114783967) (lf 882796790993436692) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 7379382255801213173892) (lf 3359023) (lf 9076897047244492931098) (lf 7379382255801213173892)) (node (lf 102816082665643) (lf 6198817661073102192664) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453701) (lf 9298122896727891165262) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827025) (lf 891787497707831304) (lf 1827025) (lf 1827025))) (node (node (lf 113811198697607) (lf 3490145) (lf 111061815083046) (lf 113811198697607)) (node (lf 16174686383) (lf 8855148809891132719132) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720590862) (lf 1098966829160628236) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1657395039200477232) (lf 1098955282677137420) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 14563877001) (lf 1144021518205829148) (lf 135253218738246) (lf 14563877001)) (node (lf 34638576050203) (lf 9297933719155262193694) (lf 34638576050203) (lf 34638576050203)) (node (lf 134705007206611) (lf 891797393312587802) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056315) (lf 7231889366900686536718) (lf 2056315) (lf 2056315))) (node (node (lf 1319071) (lf 9297870661063897497616) (lf 1319071) (lf 1319071)) (node (lf 516157) (lf 9371909852132142661672) (lf 516157) (lf 516157)) (node (lf 122610245066955) (lf 1157560355573907498) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 891820483057057812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 3547567) (lf 93469494558756) (lf 1155085)) (node (lf 97318390292621) (lf 6420223625954293252120) (lf 97318390292621) (lf 97318390292621)) (node (lf 972891882211819656) (lf 9372063014101892137072) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1876163) (lf 7748371176069194350600) (lf 1876163) (lf 1876163))) (node (node (lf 82209907429036952849072136) (lf 3539313) (lf 9002893906963499352106) (lf 82209907429036952849072136)) (node (lf 11363716799950966136852) (lf 6862972507520915324956) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436465225) (lf 891801246435426318) (lf 5436465225) (lf 5436465225)) (node (lf 66528305913909) (lf 91268860657676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102815008792731) (lf 1080973874818842696) (lf 135254024044626) (lf 102815008792731)) (node (lf 12550758555) (lf 9371783745845017919518) (lf 12550758555) (lf 12550758555)) (node (lf 135804250415315) (lf 747687708901818404) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204713140411) (lf 111060204470286) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 125906229436549) (lf 6862972500923845558288) (lf 125906229436549) (lf 125906229436549)) (node (lf 2105535) (lf 9150404811357684154414) (lf 2105535) (lf 2105535)) (node (lf 8389369947) (lf 945864784204152902) (lf 8389369947) (lf 8389369947)) (node (lf 3293455) (lf 14093533204) (lf 3293455) (lf 3293455)))))))
set_option maxRecDepth 524288 in
private def p35227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30cc61b87c70cd2104c20381ed177a0d0c16a86f712f21d44484890b0fc61f9449088f70dbe193c287879b14260e6c05292a492f3307c0f387d70fa61acc35a87d10faa30d44bc866f082610342d485ad18522a9c0b2929500a6003404c82f704c6481260fc6f70fa21f5c61981ed177a0b543ea8c3506861f1c3378413081a4adc3a886530b5a1b7c55388f702ca1f94018884704651bde3eb87d30d6a09c435987d10faa30d461b866f0cd2103420386f50df61bdc37e8c31183e15c418784bb05ee47ec1ae8dd91c2e1a848cf825aa56f1f443eb8c3305aa1f5461a83430fa61acc35a87c70ce6104c208890b121e1f943f388f710921b7c119850f0062284c0528118a56b4acc21447d98fb220b40f9442388464ace4449223a41a07ca0f6c7d70fa61acc25286b504e21f5411492230e321c6c2a2856105f207d40f652b1a44a0852957c833254f235444352238fa21f5c3e986b5081a101c95792a7183d07b66ca8df303da20d641a922308514abe3e887d5186a1f4c61b92ad8dfa38c2955c69b0d054aa64868924a54f07d418748178fd6205a952c1b516214a8e0fa8242a54310ac38c529f80e246ea94ec30f05e54a6e33d88812533244c47252058fa61f5c208840724094a5e1bf82f6a52b19bc209840d003e0592949c37f05e14a4603b800ca51f0e0c17b528d8dde19ea945c68d23c94a260388196a50f1a4436852858fa61f443c352838706063a940c69308b549fe0e28190a4fb01ac00651e18956478293dc6730cde005c0078480a4f300f493bc8370fdf244c3f75275813606d290ac7d30fa21e142f587da9083210490a8446805f10441ff802f00520b0a939c5450a8149c62c6845aa4df01c4006526d85f607ca935c3810f0d49a63eb87d30d65499e1e6818703a549963e6859f0c4a196222dc41908b5491692281a29e071f443694ef99e060a8477c526387fe19840e952618306003292fc06b0165497632c87af125a235a92ac1e10c2a495292dc1e107420f2420a52598a7e17c292bc0c1017e298a92ac6370ced494e2db856a88db105c2898637249e11b433b84930b6e10fa928cccb199e1052927c60f0c2210fa68ecd1d1a361052926c49309f52a7653680bd1539467643a83f4980b19ec8ce825888db144c236867697032e0406080bf16c12e065c080bd1809492e20b843c88db11b427d444d88321134006524980d602ba471c7eb11c5491e3f2890aa48b196440d892311b148c6918819a90af248c42b524383c2187c05681b2917b248c45e48df8fd2237c32c52418cba13ea42ec60904f612c442e88b191c222c2496c92f125948fe85485c9214148f6124802f08fd48ee2de875aa47329e437e8a7699870b841d281f51983330c6608414a46f0b841d281f5053548d61d282e1082948ce2158480a46320841fa87e910f5366e68f8d21082936666cc8d9b082948be017800c9a4f34946938414a45b12348efd1df04b544a626d9128a3ef19ec8fb8212a4571a4c34151a98d221a0a69cc0cb18fb20ec3fec9050ff9311e20d84a2922f1ed4348874890df24bc43748c5870209ba3d9c7c90f65224e491881a8eef0fd447c88fb10f11dce48289168ee324bc462476b8ce6104c20880a502291da63e987d10ed21dac3b9877718f91da63e987d10ee2310c3b48c468ee31dc43b08c408fb7082c3eb87d30fa210441ff87850f0e17141ae83811a721b4436984d3053a0b0c07080df09ee13cc3ed8dd90d42385a3efc8d511251f6e3ef8dcb1b8e124445187db107222348d447df84ba213c42987db0fbe20e444688a9092237f48d4c449042e15cc188814e9a7334e46b847dd8fba46a2914c2a104b9479e8d98d729a731f4c3e887851a7219f43c3838106ba17148f35227842607c4912d1ed106d47ce03491f2a3cf1f5c3e98e171bb21a848f387d70fa6214c3ef88a9091e12943594d39823e34e23f0c7e110a934e63e987d10f0a179c69c52238fc22222910c6a1243f124490ed1df04b9486e8e78444a4331f8442052179082112490ac7e111291fee48a87faa42700441025211802646d28f1d1e30cf5483e48288a4a41b1f8441a520b88361a0a904c6870d05481e3eb87d323e934e66b5811b1a71481614d86b4a40707cc900d1ed109947ee3eb87d323f547fe00f800ca3fb007c12448b991aa22e245bc8f1116d47ee14386b4a3f319ec8fbc839122a239a8fac4bb0d6547ce00b800ca3e304c46a151ef8ac21c628f6c913105947ae8ed848ea337466c45251e98206007403480e6a3cf096c60dc2710d691cbe3978c1aa3cb1f543e983090e35478e47691dd0921478624791c9a39210928efc85323bb235445451db915219ec3ef88ec84231f6c41c8210a3b31f6c41c91d7a3820bda8eac069005200328e9c49123a311248e7d1ab1145473624791cb8852472645091c7922622028e2c7d50fa2162c3a151c386220bda8e0c311042d46fe42787db1072084a8dec0692377009400651b9833202328dbc069236b007400651b38dd219ea8d8d19704b946be33d8449235b239c8d5c915111946a6428825aa34f19ec8ce825ca34b24144285199a33209728d1c8e90cf546862c68542a33f19ec8cec851233724144745199842e465e4279195922a20e28c9c7d70fa20ad43695191823e374a8c7c50b05aa1b728c6c44b08ed) (ReplayFast.packedGroup 6 0x104c208840d02ca03dc51d8115017634fc66e8199037503de07d87d70fa2265c16982cf05962f8c5f98c1900a248dc130800c81e721d4412880f0fa61f443eb8c810736076407d87d518fe1f1c339841308220cfc10d8ac5037a19242cf8c77027204f45d381ed077e0fd40e180bb022a28ec07b87d70fa20f8c07981c302722e9a07bc7d10fae1f5463f81bd0b5231542cf8c770c92203c10d8ac5067e21d441287d319020e6c0ec80fb0f8e04e409e8ba703da0efc1fa81c305a603dc5f1805b191d06f63e887d70faa31fc19f87d319021bf448487c70ea103d646c88250fa61f443eb8c810c1a076407d87d518fe1f1c339841308221ca40f68137174e18bc32c81bd017603d408a8a3a84370cfc0ec85ad025a055a07dc7d10fae101c33484130fca03ec4cb821b19d6003403581b1168601bc37a821f174e01fc189832903d933ae3f287d10fae03ec4cb8ceb001a1f443eb86690826101c034806b00de06c46888b4299d71f943e887d701f61f4c64089970faa31fc33786690826101c37d8c730ae200348f9806b00de06c46758b429b6b1f543e8869925d52126117881311f6212268ac1db25c533ce3ea87d323dd23061fa815910ee1fb648688108fcb00543f2421f918203ec3e887d7132e003400b80150fda2b143e98c810faa31fc3378669081a101c679821e8fcb1044206800f0496003c3f687e499e74a2c46080fb0fda1f5c3e8899708221034006800f24f6092c9694c1f90ee0fd2460c41300d24b7a10dc0fb0fae1f444cb88c1001a1f5c3e987d1082610441ff806d00d201ac10d82c324c630645d380bd1476024c04886b891831fb4208840d002a003c12087e5a4f64b4a10fc571061e31cc8f88c2484371f4c3e887d7190219a4330840707fe01b4034806b00de33cc3ed83870bea3454622876d18f503ee07d80250ce6104c208801f022d03ee00f80fb0fae104420682490436087c781444d8fa21b4207dc7d10fae28ec00380010fda2b140ed807f17c600cc169801f25a623043f28803020203ec28180bb18c611346da48c180661f443ea87d718fe0d142d681db183d1fa63f488c09b6b1f443eb86730822104c08b8a3b0cde1984281850d0a12318c62a81fd09f612f423c47eda52a1fb2436c7eb10d91fb6979807f0fae1f444cb87d50fa6104c20883ff001a01b4034806b00de466c9318b43174e33ac688831303da04f463b862f0fda05ac62282ef06521c6c161867d0da51fb63e987d10fae32041cd860d03b21f1c20383ff0342206441087ed0fd2208c49481bf0f2e0ee43af838718890c4e3e987d10fae32041cd860d03b21f1c3348661077e0c4c0d0881910421fb43f48823125206fc3cb86290ebe17d463d4313877e1f443ea87d718fe0ce43e98c81073618343e386690cc205b463d85f50ebe1f6c3cb8313123e219e49788669a231f4c3e887d719020e6c306841324c62e9c3ea8c7f0f8e19a43308d731a2205b40dc8c7b0bea1d7c3ed87971b6a247c19487ed03da219c19c831299d71f443eb841324c62e9c3e98c81132e1f5463f866f0cd2198437a86fb0dfa31cc612856b19d6053c2a1832905de17d462287db02d63542675c7d10fae104c9318ba70ce6198429d858d18f613ec0b68c6319d6359c26d8d62a5e719bc209840d001e05928cdc6690826101c8cd52f18fae1f4433986690826104420384d1092e01d403c849518f604540d9926318c628ec5a18ba7017e05b467552ef91c22052962c07525894bb63eb87d10d2a0afc36952eb86621d12974c39b034525e637e8978a5ab4b546f948d78cb203f43f388dc900b4b9c46b47e78fce2012469c7eb11a54b9e4978822a5534aa445f40d181a20032972c07b00194b8e0ad92bb0345240e48a8902a5c31a3438d52df80d6498a96ad2d5195d4b76037800ca5b71a3410352d9806e32ba96bc7d30fa219cc337848118ae00d465752d588c6381a969c7d70fa22b145f18c55007232ba8f8c6fd23e14b46015800ca59f4abc21252cd88524abe95781f0a59701cc8da52c9806632ba95fc00f001946b68d6867aa47b009408b519b80d606c2024c6730cde104420680492479316e3e987d124d5308e33d919b091907f60fe868524d107f661182f90fa61f5c35c82710fa21f5462d8c5d1c621bec0fe92690d0e4ab66ca92b51be507f63e98c230fae1ae40fe86b298471f4c3e887d518b6317461192bf25594b1e34486b2a58b009c00652c3884a4b0695781eea57f1f543e992bd8d0a1c6a95dc81b1246203a95cc7e711f14ade37a830e921f1d44234890f113723ec44d52a580860032902c7eb1095467e94a800c986b47cc08b4c2980f2003260fc81102b12ef62238aa7884e1bde8e3888a8b4b19bc209840d02c907b63e887d5186a1f4c61b866f0cd207b434386851c621bec2b88c3083db1f443ea8c350fae1f4c33786690d6607b437b85a50b5230c4614842b0ad1284e16b850f0dbd25e61cb879a8def07b43eb87d30d661ad43e886690826101c4bc86f7162202b40da46f78fa21f5461a87d718661f4c61b87c70cde104c206860d07361e6c37b892107da0d0c1a287e3177a2a9c47a81650dbe016c2858c2892f31f443ea8c350fa630dc33786690dea1bec2b58c308def0e6c30687510f362424327c923124107b63eb87d30d661ad43e887d5186a)) (q (ReplayFast.packedGroup 6 0x200e47e874d91c2201a36fc1db02b115d647088fd14250fb647b8a1280a3024c00640498fa61f444cc84130cde19a4206840700a206c40da806b00920fb40b28ac70aea315c6578035147a026c00645758fa61f442098049080e19a402881b5036201ac4cc927b00190fb602484070cd2104c02881b5036201ac3e987d113324afa024c01f0fa21f4c94a8ac7082619cc337841107da315c024847f17ca00a49648117147901463e987d1082619cc2088051252a2b1c36f83ed0aea315c08c8049147a1d2e9648be48dbf007c02845758fa21f4c0289295158e000400384130ce619bc208833907da315c23f8b1d0052045c05843ed8fa21f4c94a8ac70672107c3ea8c83068a1bd407987c7082619cc208890f006a48f451e43398fa61f4420986730cde104424092d718ae28f496a8029022d01463e887d30ce619bc19c80510902315c3c592d480a31f4c3e887d5190601442d6834500622b145a24051867219cc33780510f1611da028c7d10fa628ec5a286f50faa320c07987c718ae142c2d4805117ca0b541a187511216243447b86de80a334fc3e887d3158e309c4cc805100aa003451e83ed023635c21f6c7d30fa201ac03b8cdd246e02045fa43398fa21f4c5a281d90dea1f5464180f30f8e107c43a874d18ae142c2d48d3f1c4a2d04018890f08d20f841f6833906860d1444b889d113230dc5f28ac7125e23844868055104624444018a3d027a04dc3a5810118f22ea40cc8575037d2d063e987d11332104c339866f082210340b28caf158e00d451e8c3502311d363e887d3168a19cc337874d0f1611fa58ec6850faa1f4c950474d8fa61f443ea8c830e9a0d0c1a28be500b62b1a3a6c7d30fa21f54641874d158e16b40188ac583b21bd43e387511222238440a81588e9b11bc018887503b21a1437a87d30fa21f5464180f30f8e015c51e82d70a1e38947038ac50e9a242c38c890d0856200c62e808302012b163e987d10cde198439185770b2e31e2487c50b0b52243a51dc6850faa1f4c17c871a932f49f40d849218fa61f44339866f08221034125847f12132f9496c8c56915b16340a448758d1633ca431c5450e312176306839b0f36067c410c9291037238441047eb88de018a3f2c41924551f8e3eb87d30cfa1ad217ec6850d0505e617e8b41163a05e457142fd85fa2dfc0b68c428f171064342922a8e9f33746b881991a7d1bf620c91a08df71f4c3e8878a8c5f1f4c3e886690cc21e1c2fa459f8fd620aa281c7d70fa60cfe34286b4862711bc03042fd82e605ac5d1421f8d161a0a10dc36304b507f63eb87d101f71a4c36840f38fae1f443348413080e03ec07981b5168507e64408428827314ec2b440f58fae1f4c35c40f38fa61f443eb8c81073618343ea8c7f0f8e103420380f30fc6248407a89790f364adc61240f58fa61f5c34486b30fae1f443e98c810faa31fc1cd80f30fc6248430687c70f361bec639813901ea004407d899708564bc48ff41bd80e6003209dc68f087904e60f380f30fc6218c3e987d10fae32041cd87d518fe34fc09d8139184a1bf419f82fc827703d400880fb0fae1f444cb86730826104466e801f033201846b8926f022904e60fc81f50fa61f5c35a40f780ea003207ac0f30fc61f443eb813b0dea03d409c80fb0fa21f5c33984110826046451d87d3190218340ec80f30fc6206c09d86f501ea4ba404181fd01ee31cc337923281eb1f5c3e880f718e619cc208841301f6046451d88ad0fa63204306866f0cd203d42b8841f085607f40418509096104ee3eb87d101e61f8c49087d319020e6c30687c70f3503d63e887d7082610343378165158a04b46128673082203ec08c8a3b18aa4b4c07a81f501022fca09ccc550fa21f5c3398411082603ec08c8a3b0cde10340b28c95006a2b1207bc7d10fae24843e98c81073618343ea8c7f0f8e1bec3cd40f58fa21f5c3398411082603ec08c8a3b0cde1034647803502ca2b12079c7d30fa21f5c640839b03b203ec3ea8c7f0f8e19cc337866908261044407890901e6309407a8ac50b5a0d140ac8157006204bc08c8c73147600cc01a8be318aa03dc0f381f517e6020409c821b0ae104e6167841f085607f4284885c81ef1f1c2068407043d03d648480fb0fa21f543eb8c7f0f8e19cc209841101ee31dc2cf81391476046402a8be30686337469f874f033203d209cc7d10faa1f5c63f80f718ee03cc6128139037a0d0c09d8be2837b1f443eb80f3184a03dc63b887503b21f4c3e887d719020e6c3e389090faa31fc2cf813907ea23643378413081a101c0b2813b037a004410fc30f04371bd43a841bda52a104c206866f02ca03bc3e887d7132e018400687d10faa1f5c63f859f0fa6320430681d901f61f1c3398661037a2e9c31783c30cb23064284850303fa318c97880db092a11bc27d41bd8fae1f443308413026e07b41da83bd188a306406c92668277104c206866f02ca00c494a87d10faa1f5c63f859f11b220043e98c810c1a07644cb87c700b6014462a850d0cb2499407f862f18f602ec5d392630312003209cc0fb0fae1f444cb866f0826103416982cf05962f8c5f98c19246e09840b28051233d03de3e887d710ea1f4c640839b03b21f5463f87c7027204f409d8ba703da0ce41df83f50fa21f5c0798c25104a076407d86730cde) (ReplayFast.packedGroup 6 0x24843eb87d10cd2198420383ff0d2a1b5c6d4829d0fb60e1c2fa8e210ed20d8c12e91d9109d2b1e51e8908958b19f43eb87d30d6a09c451e89210d42120c33e87d70fa61f4433986690d22265c36b806900e20a7412c86b310a6214425284d111aa241445488e9091e17143c28ac50b9a172471f8e2d236621d471e4ac59af635dc2e391b31ad621d46b94a259406289406189d4947b01cc339807b0cfa1f5c3e987d10cc21a4c27d86d704c3098435a4a09947627740618a08947702fc0608b689433046c69349218fae19f43e986b3124212ec6e584a50822103420383ff0d2a1a444cb8d991bbe01c46ab87db1bc6173434e848f114a241447491b31bb621d48c849978ce619844cb49218ce61984490806f00d2265e484869309f5248633e87d70fa619cc334892109a21aca490c075121219f43eb87d3121f1254359490b97022862484c7d70fa210441ff86d70da2019e34a82c280cb019c000806491f30764097834102b51c46388868291a70eac0da489f85c6045244bc63f0b2d1cbe5ff872f1825212e19282f7079a051a23ec52305d6045a23dc47b0cda11f2415c5112499208e00781ae902b146430886768dbb1f3c36e48118a420452404c7150c321ea20dac1e10369201e20a8301053520160a7814b003e0d440b247c787361e623a7c68708751696343843e8a1716c431e85130ced0fb6210850509610d0e01280e28673196440281c283fb06fc2e888d3105503d60ec83990102068a079c7cb0c0a1c043cd405180de1272024c407081a19a433784130fa21f4c4cc804900a20d0c07a807301e607f4563857106720fb463a81b5168a04cc613830f0022467a0fec1fd07db0144079801d01ea01cc1a180490fa61f444cc8d43001a004444b41fd868601243e987d1082619bc33484070ae20ce40fe40f3868601243e987d10faa320c20986730cde19a420884070672046451e81dd0b4a2b1c1a285ad01e6243440881570ae207f60da880681e71f443e986730822104c19c8119147a03cc3e383ec81eb014401280f503fa0144034874e867307f402880690fa61f444cc91b5081a1f443e9866f0686104c0b28ac703fa01440348999067200320fec343001e005428540f5868601243e987d10822101c07a81fd00220a6c44b8bf51b2e33841398dda83fb19a4339834303fa1344028807501ea00743a7c7d30fa2266400641fd8fa61f5c20884070e9e1ae207ac7d30fae104420381fd01ea1d3e963829a83fb19cc1a180510cd213443a784ed03f91d3e3e887d30ce60d0c44f46fb908208521a1c6fb00a21f4c3e88999068600648dd46fb8fa61f44334805100d2101c20986fa887b1a1c21e46fb80e206cc3a78b448c5f18bc37d480798ea04bc5a2474ba582109a2d4c29b09a21ae22bac06d0019142e02487d30fa2104c3378669081a101c1878165112e15c46138ac71a8604c463a405180a20d0e0248e311b2a1f4c3e8840d080e20520acc68923f501460ac880700921f4c3e88999082619cc2088343147a045c08a8011101238c4285868f00a210ea1a1c15900920d0c3a587d30fa20d0c01880f30a1e056422087d519061f1c62b85a908ce15d444e480980921d2e2378e310a1734fc4118df28a0f1a5c8e243438686005469f87d30fa201fc4048c57082610343378165158e03bc40380490cd2142c5a2812f18ea15c4283874a90131f443e98413081a19bc0b28ac700921f5464180f3006a2024658882319290d0e3e887d3082610343378165158e079c0248669080e06d44258b45025e04b463a8c270ae20d0c040808317ea31740fa842b12110d0e20f87d30fa21f5464180f3081a0ffc64788090066315c5f2842b198603d20acc3430fa21f4c33984110826056408b8a3d1a1e32bc0788cdc913f19bc23c92d518ad212e65e8c9501e2339a25ec4bd00de02c21a1c7d30fa20d0c5a2807f0ce610442098159022e28f43ea8c8301e619bc2068165158e212c20f880908fe315a404c5ad0a1e0b5c0ee8035020211a4404887f113d212e3e887d3082610343378165158e0124339866908f215c462b8c75006a04bc64a4343900e1f4c3e889992336003405480a706862fd2285c7d30fa226642098669080e265a283c0490fa61f442068407168a04bc0968c75184e10ac18781f501710d0e3e987d704e21ae216ac12f0c0e34520acc50b05aa03cc3e987d10f8e104c339866f0cc2104423b81590dba143c2808507147a319462e8115097a13ea0acc50b009238c416a80310fa61f443ea8c83081a101c47c88ff11f621fc4258159158e016c5f283430466079c40acd3f061e0bec61341599026322c3e987d10faa320c1a285ad02b10b5607987d30fa20b5416b8be500b228f2285c03100921f4c3e887d5190603cc3e38c570a1616a440a8ac71c6234fc4118469113a238447e86dd231e0b5c5f280551479208e02487d30fa219bc334841f0aa6208a44bc0490fa61f443ea8c830cde19a42068407061e15c461386ff18e920563e987d10faa320c3e3834518ae16a401881db02b2205447080f30a1623f436d4807803e201a411c57118e9201e01687d30fa219cc3308d0f1c0e201c70b84fb09b63192403c7d10fa619cc2088413022e28f44038c57000226646878caf12424b54078868f087612f466e48078ce619bc00f802d08fd))) (q (q (ReplayFast.packedGroup 6 0x235444384288fc719bc33487178e2e15c2317c3830f0d104e5c980bd1465095e5c880bd146107b6009857080931a5434981ed0c5e10441ff804901760b0c3eb87d10dae265c6d98dd9186a134c4838e370d3e104c58e8573186e095c37fc31104a5104e6ec841323862482317c6951b661bfc14e862f0fc609b417b82f504e20c4417c82171072245441781591681232645a88fb11911bfe37f86911c65128e2f484a28dff1a4c37f490783da23c63e987d10bce1e12440c8f1120d1bfe02480bb0c5e09bc0f687d70fa21b5c13586810cfa1f543e9866118860c44177871b1c62309c37f473191e2246237fcc5b1c6e1bbc70380490ce602ec33084fb09a619f43eb87d30892222c448891311e2220448387310d66481c5628df3094a1bfc2144c4385e60be4562c673009202ec33084fb03da1a0433e87d70fa61acc562882b24e5309e2b98543105649a20f6c69303d93066011800c83db1a540f64bf380420032484c0c10186276a3edc22923ed1c9e7038c191c6507b634881ec8827101c1ff87db070d07b67198bf3009202ec33786610b2e19f43e987d1132e242426981ed06221c9c61b8c43188a0a8410b883f1072235448a87ff109e032c0db8c2718aa104c3c38c570409104e209866f081a000400881650291315e02482a104e2096434f8e3698ab19f41ae82ef04aa09c41014c278cfa1f5c3e98c270d6931166d185771b59310e6e985771b8d1c9e3178681082210341218727049130de0248e071b6630d43b441ed88220ffc02480bb058607b461acdd9054236ca613c67d0fae1f4c2088407053613043594bf382b219843178669184e0a743668c3704da0e041bf85f3188e2fcc1888c350092381c6d98c431c2d2fce20980490176498c330866f0b2e2fca621c4db0ed130de613829d04e2097c17b831105ea0be46d98d95042e20e448a882f03e530d660c8e06984f18bc137837f16853096000814e911b07cc416c67b253220b2024c69300921f4c3e8926b1119304e1bf8854911b01244468d0e958b19f43eb87d30d6612945624b4183e63652562c2710cfa056490392ac911b1a4415d8ac50c5e09bc1bf87d70fa21b5c26984f3111a38347048e011ac637f437785cb0d3a478a446cc13111a2d0460cc5771c492d065a08d76982738b408f8d7a8fc7097c3f14ac58d022b142a1862f0fae1f44334866105761b5c13784f306fe17d25ffd29b08512b1631785730fae1f4415d86d704de134c279837f158a38347048dfd1ac61bbc34e85cd23c52b16562888d8892223448a88a31ae2385c5fec69d0b9a12425fac4ab08512fce209866f100a0bca48ec0251239012634a80489687389408f8d709683047c714404980921f443e9878707061f6c6d942578cfa1f5c3e98e070892223448a884f1836095a58ec681158f17a42a1491d838a053a42ac32b05ed1d9e42a877b10e62472024c0490c5e1a0433786610d221a4c5638cf709e6128c3b387d709e618bc340849f08220ffc203867d0fa60e1c17a8025001a1ad426081fb05352b1e3498691009218bc340866f0cc2343c27984a3158e1d9e2f487670b2e062c58e48eb91d619ea58ec62f0d02104c3398411004a052400680e525e6012c08c4ac789e61a543eb87d10dae0a74348840707fe0e1c17b8311124236fc6a88dbd0d3e0d8c37791a6958b35ec08d8d48924338dc6b8869f06c64662397d1f904291c9e00891fe809301246ec425386ba0bda024c04904a507b63ea87d10e5e07b4393872517f907b63e887d50e5e07b43948c1691d30094428c1c501d91da690b82168093385c02486cd053a265c34886a11c6e248412e8851120a23a43b4492186ba1d9e3178681082619a42038025038a00343b380e491df47e410b48e791de19ea024c0491c2d22a6473867a8ecf49d40c740498fae1f4436b84d31c6e01243b348a58ae611223b3c67d0fae1f4c35986b5094a09c448740498d421d9c3ba876d00911d9e24888a5120a23a4350867d0fae1f4c35986b5094a09c43b3890e8edf005410247678cf61dbc3b380488ed34a3471942538cd2198420383ff070e17d412988a91bc6372c6ab87690b9a19f43eb87d30d22377c37786b3094a47aa454ce170d2219f43eb87d30d4238dc35986b5094a09c412c885310a2235448288a911d2123c2e68920947b003c8ff42539bb219f43eb87d3132e094c35986b5015618bc34091ba92434a346bb4253853a1f5c3e886d709a619a433085f5080e0ffc1c3867d0fa619cc35986b5094a13441388253121e38846b387691681243e350922c84a71044203867d0fae1f4c14e87d10dae1ad414d86b3094a134c348825323ca2b1c47688d51152123471083631acd18be31780bb147a19f43eb87d3132e243c484462f8cfa1f5c3e98ac50c5e2c7403880750d2a36a43ed86b5163a01d403486730cd21f5c33e87d3147a101c35984d104e201c4562862f1ace248433083ff070e17d4710876906c62d0612d8851120a23a43488e1d2366386c08f88751c252c76562862f0cfa1f5c3e9890f1a0918be2698a3d0906265c03480710cfa1f5c3e986b50d2228f449086a1090619f43eb87d30822101c138829b0d66129424688a51152241446a88e910a6096c1ae862f23ca2b1e56383631c7e46cc71e4ac7a3ce35da562cac5158e01d40388d67147a) (ReplayFast.packedGroup 6 0x115291ac30905e548ce08e8fc086170c2c96d4de79bce22aa918c5730e6548b633e8456a42f15142a040b9801e045205ac0b9000602d28fdc00f00c547ce1a68758a3e317142a051ef88ba08a4961492f89b624ba3eec7dd1061479e08d8fb4925f24bc22251e58b12150a6e9c2a11ba648a28ecc29d042d474e8d1867b241e4a9c24791c38b8a470a8e2c573088d470e2a091b58a8a10a20fec62903f946ce2f5854098ef117463b4a338ae628ca8d7c41d0d0546861ea82f6a33f175c2f08676a33716c429f5193802e10ea8c8c55d0a81463e8f68dda9f2b432c1508f6c9c53158429f4d71a34619ec90792a71ae1388629784289c3b06940c74e1b823a3eb2709c11f202938363d587329c1306440f081a70ced33ce8d28cf29c031c5c4294dfd823a3efa6f3c7e104b1378e009846f2495377e43783649bb708b40f74dd386ba475a37fd1a3234a1bfc12e4dcb90520fd26e3c4d311d136fe2e284909b7b134c8e9487186ca06fc41488709b5b0a8410b4da9a35a111a6d1c35d031d365e8d182a1234a09626bdc2a11aef08b48fb4d73823a3e5237fc6ff11dd35c6214852f091d359e15082589ac708e41004d5783c6077c0a44d5189b647442464d49838a0d0a6a1c36b05e934e61b88d388f431e3c3c687bd0f4210524bcc68f12f134e61be84149a43047c688c11d1f41341631083af036933de3dd86d099e70d7412d4ceb8d2a0abc11a822299cf132c21f4ce181e2022a661c463088d31de63b8456859b0b3460f4cbda40207ba3cfc79f0f1932c6194928e992b105c006421f882e087a647c11d1f2d322e347843e99070c2454e4c7f8d1e006421f4913805a10644894c7b823a3ea263bc4d309192a761c182f492f30064104492f891a1174252843a924704747e3491588de008c02f4913802a49f2486c11f2051240612d835d120124168d191a504b622341ae82f905e9240617a82f903e523ee26d844891f31b7495c865883fb075c0fe4807874a201a476c1d9248923860ec9230887b105c21e42d58b4e0b5242ec1d910b9237692b8a9c91b710c46ec44a380f2128a46ac5a711f11fae00987ea8627004c18943ed8c060fb23e3c7cb0f8d232e3e6897890ff0d3c91a47518f9a1d420d0c1d90341067e0ec819e833707640cd419d83b206720d1c1d903451ebe3e487ae8f631f243d847ad8f921eb23cac7cb0f2904060ee810081fb077407e46db8f9e1b6a0adc1db02b5055e0ed81568f2f1f2c3cb479b8f961e6a3c9c7cb0f251e663e5879890c321fc430489d91c2232a439c8e1113920a647088288ff321cc3fc47f791aa1fda3f9c8d50fe522d647d88b4915f23ec457485b91f6216a463c90d118d22fe48688be9133243444c4869921a21a2090c9230241233e49788ce8feb24143fa47f1922a1fc246cc913120119ee476867a8cb3237432c487b91b6196243cc8d90cb10fd643d83f4901721e41fa412190160482226c7d700921132469c41723e506fe0eb81be8383075c0e041bb83ae06ea07fc1dd01fd070e0eb81c29047078441140a7814e234a415c637105520263e98808913f1f5491d481183ca227a3a7c1e5102112f600b84bc8277006409d4397882e1d3a028c41b00a103ce1cb80f28b4b105c2d24a138f9e284a631c02d24e1317620b924e98b7077c933411983ca0462089c1e5022504460f28110822f079408b41b183c206c221dc417087504560f28114835f07840d741ad83c206b20d9c1e10365127e20d849e8873105c21c443f882e10fa29fc41d0a7d14f620e853c98af1a842474c558f9e463a21bc417086d116620c845888ab106422a44578832115a2a0c41d0a81126e20d849a82cb078c0b2449d88361272250c41b09411d763ea875c8eb71f543ad47598faa1d623abc7d50ead1d563ea875483a7077c0e947c58fa21f123d4c7d30f512b160368ac488fb079423e4c458756490a621c07b188d238e34a919290ef08c41fa8877108f2434423487d87ea1964471887c986f0fd443f887c986b07140724c278d2613dc014845a972301a408180b291d301c44744b438d3a15dc2e391d290bf24bc42f4b418fa61f443c2482d905a07ba472c8e50cf52c7603b837f04dd2a9e8ed84910b8a2a9c2a14ac7802611fa562c28b04d92a9e2b991ae946717142a1c41d0a8528c68e7849083f3244c0fc4997954e111248cc41b123124861c29284923301243414907838a4a2241cc00f24f910c641c8c130861221e2a68426907301243e887d70da60aec8c98839086219cc368866109f601ec20d837f110e17a417b85430286065a443cdad023a348241cc6730fa201243eb86d10cc21b4c15d84fb08620dfc14e84d31c0e0bdc188841b0ed215cc56387268fff01243ea87d10e8a1d0c18885730ed11f8e69c82168e2f23543ff44318092464c6d986730fa201243eb86d10cc21b4c15d84fb08361a0c33786690fc6221c38b80490fa21f5c36982bb053a2d0c3e991930da219cc33084fb08361a0c2188838910f012433987d10fae1b4433086d3057613ec20d92088fc701243e887d70da60aec33986d10cc213ec20d9193053a2d0c341843109a614fc2b98e07053a1f5c3e9876906221f8c17b483985ea1f8e12f86b8886319cc33084fb0836134c252882b0a8615042188db30a8a15cc3f182f30622085c3b4883f1bce)) (q (ReplayFast.packedGroup 6 0x97470080ca889b1d8c5bf443180f609b2208c07b04dd103634784078d160c3a1ffc4db24350c4e08e8d9a82b30a143b740df90324b9c0df404991b22392017c5d31c2e0124017844d09a637640ac80df0a06159c2188e3082b300bc22684f7009237644718db302b2104420682431b2a134c781829d0fae1f4c34392690d6a12943b58407114646541098caf00460c4a06fcdd90cde37ca024c44d09a62464017824d07fe1a84781844d09a6106414e80490fa61f4434186850b52037c71645a98dd638e2283d21d091910c62838c2284cb0ca40a340df8f0a1e1c2e2835d243d00be017843104ca1a2434392d50b52003c226802f08ba174c78186730cc2104420684fb01ae17fc06f824300c117fe2e986730cc24bb427d42659e060a743eb87d3089a49a435a84d3094a09c421688da84c30bec0f8402f84ca00bc43a8e3e805f09943438f030fae1f4c718802f04c2174c70b82650d0e3764350844d24d2134c25287d5091900be2e98e17005e10c42ff8dd90ffe223c2228e06805f113401781591b2a099434392690fae1f4c35a8271094a134c20388a123da49b469f44078ba6385c246848b0d3a17145a08e36805f174c70b8265082e3c0c6ec802f080e134c3ff88310db600323eac5d31c2e1a8413286871e060a743eb87d311561f8460d82588db7006400b8d9519ba34fc217c27324d9101e781802f04ca01243eb87d30822101c22b86db003249ec21793068db73254132c5ff0faa174c70b82651bb21b6c4908e308fab174c70b82651bb21ffc4428df30faa1f4c34288629243141c48c47ff8d423c0c14e87d70fa64694907825926121232283c6e90dda38cc2838e248db709946ec85d31c2e3c0c14e86730cc2381c2ff86db0d0a38c422684fb057e36cc3ff8e330dd2246236dc2651bb2174c70b86a11e060a743eb87d30d6a1b6c35946698dd219ea132c50304ca38c2281c5d30fae1f4c33986690d0a140c359872785161342132cdf30cde10948e3856704ca38cc37488e48cdf174c70b87d70fa6129425586b9051633722b3c5d31c2e1a7471b88e30e4e48546d942658dea37cc2e98e1708621f4c3e8866f0cd2141c4908e2526261c9c2b38e370b8e31bc6368c4d0eca099461e49218862141c33486610bde24842f84c6789a61da2216c6a10859312e912821292333c0c14e87d70fa61a844738c230fc24c7a478c31105f20bca393c5d30ce619a43309325168213442f8838515891b6e2528271085b379c24643ff9e0601243eb87d108220ffc16184f70da1099621884190ba63c0c3eb87d30ce619bc334826504be1ae435a842d0902134401192be8b53174c3eb87d30ce619a426892c70b5117fe02487d70fa2134c36845d3a5d610c42e98d5d0d3e37622e9cd87199e19bc339920725d611dc48c86f50cd219842e98e3711e2159c2cb87272626312a2e9d2eb1c0e481c48c92eb199e361c22684f30cc219bc71b88f10b2e19a437a856709a6120c781829d0fae1f4c3e8845f1a1e1c9c712931318d631a463384490db6223c44888f30ffa22dc46780cb264618cc2ff811f0ba5361e78192eb086236d402487d70fa210441ff82c309e61b426aec9190dd64bac781829d0fae1f4c6ae86890d6a09c49814d5d92321bac9758f03053a1f5c3e98d5d0d72130446d8cdd1b2a09cc9814d5d92321bac9758f0311b609c414e8c04999f481c975843112323c0c14e87d70fa610442038dc3264e333c35c8271053601bc2508d5d265637dc3758c049abb10c46e1869f1aba37da667d327240e361c97584311b862464781829d0982333c139932d1bde37da996c4311b861bac34f9302a657481c6f7cb411abb17b42f38d5d023e37ba994c5710a7d4ace9598424a64f106c02492fea5d701243eb87d109d61b423b3c76704b938e602487d50fa21bbc9758e38923338c43428918a64b3c0c3eb87d30fa21ae412f8786a6471bb42a68538a643008c22c4e3d851601b41354e2d9c5a38f271fce25023a34fa716c6e90dda38fc2838e2c997b32f412d531f84b24c261389308a63b013c08c531b8c9e21e298cc071031e026c0715317a536109a98ac077070a09ba989ce250a9a38c2988c59508b54c3e95881eea61b050c075521ba4361232985c2ef04114c2625286b890c7218c21345a98fae1f4c33986690822101c2d4530785361ae2982c06f0982127a981d1a3234a096446d482d84e620b2903c687240d4c0637b8444a5ff1a243414caf995e08b46d94f0380921f5c78152fd869a1d6a97dc2dd022a20e408b52f9800e000c08a811305ce018a92cc6650cba16ec2da9258a5ef183c2fa52f5803210ea979c3d703a54bc607680e525d30b7408c52e38652088296fc14f028e4b662da8164a3e315148f847db85421f6a96bc57325a7151429f52c98bd6150a960c64303a54ade08d8fc6a55b107493e52a1883a49ba94cceeb252b046c76e528d874a0b6420a528b8d26115a6b5cedb0aa63c8a66bccd719aa10526b4cd6b1ad21052942c7150f1949d62a687048fb71f6c1028271180949ce2cb81489f9315347e4527187a20bda935c3051a85499e0028682a4cb468c33d920f0fbe24ba931cf4b08c63932923d2470ea1495e26d848ca49f118c73a4dc79b8e1122926c11d1e8549162bb8446a487047479e523d869e092291dc4d30ae6) (q (ReplayFast.packedGroup 6 0x174e08d8cbe847332ec9aa81e503c208e409189bc847332ec9aa8a851996102c202840f07fa337c9ab8239198a30849a985d3062232341078011106e4d646604239a6aa4d5c65d8a851996102c0f28405081e0ff40f1935b191a08e40328cc124ee38cc10c9352a6b732ec9ad935497732ee40d1535b8246174a9acd1c723da109c09881f0a6af07940f1822900660194646535583c607845258c210002099293bc12f025a2cfa610cc211975337e000800303ca077c9aa4c21a4ee4d5c61081e503c60194542801b199600040ef814902722ac42a9813319be0c2455141398ce219ac09c535783c6077c534800303c2064455a816d197d49de61081e503c601946468cc5150a006c93b80010ce2077c335812f025a05242b9935700662f1437d85690b1a33429abc67103ca19ac50d8a0f061215c293bc00103be078c93b4c21998a00040ef81e31976308493bc311028d30861148001000607940ef81e3184226a4534927726ab0a7405e80e3197149de5428ccb0816101420783fd24ee32340088cc1041e20fc41b92a723da109c09981f0a4ef00fc93b820e984308a45428ccb000219c420581df080a19ac20783fd03c604bc0968b3f198207dc6108569029215cc2c686fb19a1174e0188a851996102c0f281e1081e078c4de8a4b00662bac719829d26a60c4410c8241198a07dc1078cbb161a20fc09885d2a6a7078c0ef8001028d38ce0f081df15a607944de80010006038c7194a858002000c20581e503be078420781e30032004c00b8c8d150a26f45698a4b00662bac0a3824104320d0c719d35316012a160098017191a0ff4207840b080a00646608a85045a38cc6624a85802e32ec0918a84a6a702f465c4a8580260064000840b081e078c542935184ca0902719c01704160004719534f86d61e1a06bc51701ad4d361a783470449246600a8297041103ae3078635123103a6074800701d54d2e03881c5120e4d260c793478c2a06d29a2c05d00c61484408534385e60e7417b5341868e4cfe3448206a67b107420c841b0c7a13ec3368596878702f41e181c2a677105c20c865f0cba11da99cc34905b608641245337803e053a99ad33505ee0f340e993338b124cca99ac3d30286074c999c63b0a850a562db85af08b10a4e14a828f08290a361468293082920261d4880889db01d4276849ea663193c422532f8d321a0a996c4f3093d1d562d98754a65700ac1968226a64f0054260829701654c96347820698d70f6c32281d28567145c08c428584d6000c00382230cfa0812141c26d04de0a0c13e82b308290566142826b04da31ac0ac40d785ba035c08a531f8c721e0c3e2531387a20f24208531187aa1f1297ac50b0c7a04ec2d78676991700643478c8b09424bd42db86370c1e144c33b52eba4b6310c22b845b102b18d440a528d89561092320c64125e5056600a828502b24a349758208a61301dc1365307853a09aa976c007000209b4135820504124afc1ce92eca5d70e749755303886209ac976c3cb25d70b6c20a52d58c3e06d2963c61b03694afe104834f04094aee008823f04094abe008823f040d4a36142801502b20d3c104527d8c82074a93dc6170ced49a610283a5040d49762ca814ca4b701ec24f5255873a0822912c3a70411358e0088d62a43f1d143a485b30eb948762318424a43718dc31e8542a42b179c2a1520784de0e7c13548158b6220528f9c34d05fa1d728cfc28906de09b28c9c61109a1463e1e48f03869238fe170839f082938e62a984269c6f147c23f423983ca078c01082389c6709946624e319a9e066468f4239802208e2132c1df03c60992716c1df03c20dfc0c7423984720172657c697195d389625284289c2f463c41b4abb83ca077c0f18abb135e02fc5384e0980320ea435488091915381e35a86b7075218743d44e01803e49f26fbc5af1be718f433b4def8d221ed43a14de7800246ac3f89195088e00fc10a857302a20c440a64dd98bce12826e1c0b10bff0eac0d841138232044c16e85fe9b6b1cfc8f94db38b661d6a6cac58f0a7d361e1ab875c9abb1834327889310ae1e640d0836304f10b4616886dc9a7f18fc1ea87410f8934e625d849e95f317041ac816493eb2be4041808713e92be657c80851379343e175811899bb16c42df814c999f003c0da4caf805a4c420cdc3e107be066c5dcd2bb02ad2ba62e0875c95032a045dc812f15d131be2f3854098db13348c94c6b80da09ac1e5826c98d3184430b8540989b02dc05882e3022d00be017928c8f4300bc3d04c41805e382261ec02f233d30ee0178d38902b00bc40a450b805e142a403c02f100d11b6017846c986b00bc92a487f805e21fa60dc02f24b519de0178676882b00bc20a4b91850209aa5bfc4a509a6127a435c82910d51f463e88ba08fbb1f740f94b4185f21f6259fd2af084d2cb6269844495f718cc1e3925c92432cb45c6816b18751d8e3b18afa82e72b2c5ae817316a5246629d85f091c702fc05e842c91b70e1413648758b8e47aa431c019040920c637788e68fff0d8c12e47d7872221f23eac45d08891f4e0388c348fa331040b58b3e8edf01dc0cb476b8d3a173437591ea8ec705b45ab46db8432051a339c06d016519be0078b908cc3477441945ff80e609aa2e9d2a7084d16a600e92a08acf01e42f484a08a07) (ReplayFast.packedGroup 6 0x7843ba87650fa13ede08d811f1f651e7e308879e9e0718540d84e339c663edc2a7908a9c6715342a88fac9c130da417a4df784e607ba6d7cfd7023640da6abc681003a49ba569c1d903ba075c4da805715a534761a885bb02c932ae655822d1b5d339e0c08cdf8c2a06ca665c11523f6045a660c0ad25a9321e1a9870f0eb9159617181188ac7158c2b2867698a712ec2504c4b857609ba610d281102a4a2a22cc4590a26116a3eec6790fb9307e40885170a461b5a5dcc4a10a22311a5c4c79d0f192e1e18282f4970b004c21c4b83852e1a2448c84cd0d6e382435d4b6b88de4c82551c00324fd2a1e1bf8430950b19143e24a2386121c82510c0112595287e2f48542943b0adc1558414941f005c673492985ea23861a382f6917f1a2497648ad8792082478192da904f144463485431bee1502243c425090e111209dc41702750c9e1bb832705ed207e00791b6903b34e431b84a0903700a4072481983ca078400a80b08ecf27ac01a8a868e971ed4943474186124b6a36dc3110295194e032805f0022090a1f3c1e503c6003c096805e87c7051c0a5802d0b2d0f7e01280e4838307046ff43c38ce2079433a81e300ba019400984768663341c2f48ce8825b008c33881e50cea078c23b812d00c908e622e805e838317a46b041bb845a312c6ed41b9845a4b0a0cfc40b080a103c1fe8cd70bd232fa0cecd6108c6325a0cdc46301f105560ef81e3115904e66e28463193904ce62b86a123bd037e06f819e825b102c207824b0042090a07cc67103ca077c0f0866b03c6000454280f9137a26a44e98133025e04b450d8a0f0ae21c3c38a86f5143e28841a285ad073618346ab8139143a05b40d09247103904ce0f281df01f2274c0f189a903c226f4542800100060ff46ab81330272286c30385a7028e05540ce81b9037e345c319818f0336288a0dcc1e503be274c0f081691379068e3f68c1e833b209441388930fda068c1f3815683371d0498f415587be0f845dc413383ca077c4e981e1137a064450e816d1a2d03e611c800f002a2a1400080030816101420783fd0266324c6438d2b1a3a03e401983e302aa19343008607167e1d2c19e8395059e06740b4819b11c106760ef81e3170a07045c141558006000411c8015001e04cc07c83e3192600cc202840b081e0ff468e8a8502aa06ec0ef8d2b0ce219ac2d385ad167e1d2c5c18b87072a03d42b8870710361bd45c489290f350556001800104720054007813301f20f8c6498033150a34ac202840b081e0ff468e8c8703be07540f081e3033a192432985a702aa109c59f874b11060e5416780f50292051c8ca8819103e206c18892e70fce0fd41e180fd078e06e41078d171b3606440c7833102724c7c629419d8006000411c8015001e04cc07c83e3192600cc0ce43e3992600cc20581df03c2103c0f18aeb04821b6c0f081df15a6079407183e3160106ee11c800f0266324c07c803308160054207800103be06749a88b48833b1014205840f07fa347420581df080a103c1fe81e302d206740cd8819103a051c97387ed062206ec0ab80bd067a07c44179195041e09946cd40f983be07840f18a4b14d205a407c43e3817a339207cc1e303c2292c0998a850002000c0ef8d1703220f8c30380f887c7078c0ef8ab1038304e40a440f983be078400182390266345c0c880f90bd6005420584050cd6078c0e086f5061e1ea45518701157107062a2813303c60784525819d103e1f9c40e88bf10324b9c07c85271a2e077c53480030aaa1924329853f0ece07041f180fc8ecf077c0f081910bd2078c53486630cea02ec05f8aaf0b1a13ea07cc00303c2077c11c81331a2e063c0c881e314d2292c5428d2b0ce2198c0f2866b1a6e15a455886070a9a067440d89290ece17bc5b580f9017a02fc6928a99155e097c24980b48ecf1d7c3c08ab90a8f0e6c3cb40f98266078c0f08a4b150a08e4338866b0ad22ac4303819d112634dc69585470006077c68b818f06ba06442e28a69190e003c64981d50bda351c34f86f316d602f407c87670c6621e25b5c1df000604cc00081e519ca2c3627980e4826708e45428b0d03c6077c53481e11496003c00a8001000604cc5b5818f155205ac64b8d4d0002049c0948b3f04ca08b46a74b6b8002078c0ef81e11496049c5518ab585de051a099cab516d6078c0f08a4b03be05240a38139156204cc1778aa296d7078c0ef8a6903c2292c0c78aa902d6356a55ac1e303be29a40f08a4b03222ad40b68d5a961b08e40078015150a00040ef81e3161a32840198149028e0c4413285730ce2102c0f0866b081e367c12086fb15d63794097858d0ad22f12586c1230006000411c8015001e2dac0198a85176e19c40ef81e10cd6078c0a4857318420bbc58681311646109c2b488830b1a46ac2238ca49843077c0f0818f17ef046c64b4bbf84e207ca5dbc1df03c6051a5b5cb6b08160784207927726a22baa5b5c40b03ca077c0f0840f03c63264019814716d62b4c57582410432038c6108b0096d7078c0ef8c99028e00cc20581e5081e04b45df8bb716d6090410c80e317ee308605e8cee977f078c0ef814708160784207826505de09040c78bbf169205ac6a64239950a102c0f281df03c2101420783fd19964d5411c89d315a64d5c5a48cbb025a49dc5b581f71981))))) (q (q (q (ReplayFast.packedGroup 6 0x4702921c0af0166187c0d8521b84fe09b28fdc4cf0ced47ce31b92f69ca308b472851df85ca0bac05951b78286063a8cec37305ee0f44137508b988e127c31a86110be538b61a9875c9c031ae423e80b29be707840f280ae99170e9c1d28c8b08060e9c1d28117015d37662d785709b87127c31b85f29b6b3d446c3c11b1e8535760368b3e91c30c3c1c088e09a1f0cac9474cc1894a4b32657c3d1005d139e33e84e70dc21b443be86b8991702dc28e80ae990f0f2420a45ff8bfe02ca14ac67d052932161d081b08afb1e0464242958afa0a5429f4c8587461ea2636c5cd23d5312e6238bb91be5310632d865d0ae130fe333866d0ae11a8e33e86d10d461e1261bc53f0a86183c2b84c21a43613ea14cc299052210525d0c4631ca12e762758c471842127a5cbcdc301652e561ae82f4971f118c2134b8d8c1e185c2504b7d8d4212425b9d2431ee912de03784e3096e127a5b6c5810a7d1bde21386f724892da614e8212969b118c5de4b3f8cfe28f259ec38105e92cee1168ddb042609c49834b1b89d6127c623802d18412bee2f38dd915d3209c6234adda3e62a162dc853e9477183c33b4a2391ce0c4490c82148adf0dfc17a456d8ade19942b6492b823a3cfa490c381158924668e2853e91f313ac65748f588c608b459f48db8bce4c82460c65d0be522fe25284a0863b0c7417948b18d421f6a080c1db020122b60ee88f89127075c57d487d80024c6242ec06b18811136344844c90b71a34456485780f64c0a40ec41725e9202e645849e8f431bb493a435f81ea1e8216bc51106bd03f616b80fc90070d249a047eb897620723f3c00f1c01044e2b281128fa31f2c42e45478c1a151a123c68d14450916123840904891f1e14388be8eef01bc993477586fe1dba3a6c6a10919128e20e84a28e13008c3f547078c1a1f1a0bcc68902f119361d58cc08c9316e46434155805a0552323c689123118b61ed8a848bf301dc71645f786b22ba22d5c5b31b6914262918d0e89bb1a1c63644b180ee236a257c3cf263d029e30d80a6889b0a1c101820900060044135933905e50fd6102800304d90f8628b8114877701ec25043b588324aaa1b0c68d061a080a1afc6670cda144c21d84390d1615aa1a2c367143903f628780fd10064d4a169c5f90cb617da157c2af044d0b3e19582f284f7184c3d441a385b20b0a0bcc015052e08120b9c2db07a2086416140f5a6a203d40bd80f526a205c49a880f503be07840bb8ad0820316b41a288c081eb078407a8b1b26a2077c56e40f5a6a2077c5be908b02d6040413d80f507c20d840d18b3d0b5a05cc3e891b70f8e24943f686df26a22df40b581df03ca2774845810104f603d41db8b69076a2dcc018803326722d320b9d35116fa422c0b5810104f603d40d18b3d0b5a077c0f083bb02f20edc5b4835f03ca27741c781d50d8a2cec28782cf02e61ac45c680830c160b4c47e874d1162237c07e84af09ba1b3c5c742d383ca077c50989dc859f143c040827910ae23d436e427b83ca077c9a88b7d02d627740f087cf0f962cec5d086a90d562e3405a8083190904060f281df26a22df40b589dd05ae2cec0f082cf02e61a9c1658b6912da312a07ac1df26a22df40b5838f211607540f084050cd603d4324864d0b42169c2d68b97172a2cf41698d8702f230dc8ef875f0eea1c1c3d440f583be4d445be816b2116078407a8337068a0cf45b98b3d16da47ec0bc81010fa246dc3ba87c7123e24b413d862d172e1cfc61f427b8f5e1c8c61f4101880a19ac384878f0f5103d60f281df26a22df40b589dd071e422c0ea81e1101630dc8ce83f510b622bc95c892b112616ac28481010fce03d443e91b70c1624843548777167503d69a88b7d02d6077c0f289dd071e191c36e8b3b01ea1f443cc844d0d861b1451d8b8e81eb07940ef935116fa05ac4ee838f2116078435586a902e62e34040827b01ea49dc25847e783aa2df41c7919d0a12202c95c87e703ca077c9a8816b13ba078407e8081010605cc49086ad26a62cea284c1e503be4d445be816b13ba0e3c0f085090a1e248459d86a90d5a1f440b980811ab91e6e306879a96fb4d440ef816916f92cee0ef81e1167605ac5ce4c3f8ce2102c3ad4b3da6a22cf461f47d1a6a2077c0f087d0a6c30a1c1344b3d83be078459e470591ca2364382535f83be078c000814898971b043414c0980e6312a517c1e503be2e3c51780bd18114d763e2935b8d220bf23bbc2d70a1e1ddc9a9535589e6311a033c40f07fa019a9a9c2d70db923e616b850f11f14d460ef81e1032635ba990c06f098212821cac39501bd4bbe379888c8e2b1c5417a52ed8ac21502961c1df03ca0d0a943c62901bd2e8e26d82a108591136226876d0eca2e8a226c44d16f92e7e14e81e503be134c07480c119d124463278798917b22f42aa475192221d422d5d2ef0e9a16ac5cf4d878ce2077c1a0833d169a2db43878d86a3bf19c420581df126e24ac3d787230eb21bd438391de85a719c420587370eb5068e0ef81e1076a0eec5b991fb02f104061a082d300660fd40d1874d020147ee338840b0e721d6a8efc79717412e7e01a850d02b604060cc8100834700cc16981a302b52b760ba8adc90f721ec4638578967b2cf40b58b9ea36f05ac3068ba0a117077c0f081e314e605ac52a477583be) (ReplayFast.packedGroup 6 0x1dbc03b806d159e117402b8ad313b206b40d783a707420ebc30a89cf13a21e344ef89dd0e021db471d4acf83b207740eb8acf0cce06bc4da8ad90a3a10e42a84acf959e10f42a8c5511bd634d42a98e268aa32b5469485511be92b562a6854f1a812b3e0ec81dd03ae276456c8115080606b23b7c67f23fd19ce342923903b207740eb93d30ce61dbc4da8951008200340ec81d703ba26d4201806d00e62b3c08a83a50752148c35c476f8ce60e9c1d787208ce74f4c91c876f0ce62b3c0da86210e412b3e0ec81dd03ae26d44a88ad315b22b54567804100aa108400692db1592360c0f48acb04c60bd2339c1d903ba075c0368673136a2544966467386964f4c3398c1b158919ce13f810d0ce51dbe0ea93d3247204f41a582ef0a7e35643b78325243610526acc1d903ba075c4da895115a62b6456a804108424a446ac811f1bd51dbe0d693470edd4f4e91c801f03b207740eb93d300da00344a880a312754f4e97281d903ae40f428e84d10c3e18744a892cb10220aa435a503d83b207740eb893b136a003430f903ca473105c345924b087e11740238ad30c3e003404b903d80ee06ba42dc30910b537361d5841505c240f2691c2e30409297652e8dcd023a348a81ec2e300b937861d580950359354e0ed81d7247229920c9c1430325297620e8d23207a0bbc08d8d530fce29742a193d30a812976192832b05de076c0ec85e30bb217ac6f087c5280a501c0a181370a7e292452e88090eca296aa03c2ef03b607640eb8a3f15c62b4409e87650a7e20245705405874e06d29e9c14303264e9e1d392c6a07b348c81e811b1aa54b36020800ca07b0bd4704841d0fce4b3481e932b036a4d1c30d85408abf157c2a0503d838a050c81e8542a657076c0ec81dd03ae28fc02589b4a59b007c20e81db03b2075c8ff9261030e063451f813d0a85321e1a38c86995f1b8c70348c5868e4b3465788c4a64b1e745c487870c72183c2f842bd857a4caa91fc2f305ea0d2460d518f85e60bd4103918f0411489e1169226a07b062c99a501d85724f4a2e5d01d207a17242e5913aa07b450c2e69132a03b410c81f85c72079405e91f901d2032171c80b523fa47e17342e5909a9bb337642a0432380324c92110c3230441409681290e9204e173486e5025a74e172c2e39024a74f4e9c8174c4b971a312aa01c00304d5500603d826aa7ff18442fa53fd8d121ad29fdc3090d1a080a9fcc32b0e914fde6ca858f06560b3c99b93f59a3a052a9a8c6910da943969f982f2a19f01dc9a8818e9183183c460856a9f933f2486590cf0aa23efa7e4d0e51f923f12872c5530a9e43929f9c31b06a2051a9f8c18f27df0f4c17b4285846a0a129f6c621036524de4368936a7d7186c0d853e98c3e06ca971c02b25c5099e1bf807704cd2186430893685530bac08a428584fa0aa414253e780020c24179885b90b60bd29acc7ef045a4d6401f53e58a7e00043458814a7c70f4416f841499ef1c8438c85bd06a61d6a27ac69309ea33da2c1c02d0b064f860b28146875b1adc35983ad0c321ea2574cae90941312e2d78c4aa7bf183c2d786350ced205640a924aa7bb12ac24753db8a3e1aca40ac43f102a150293dd24b087616bc93d53d9823a42f2980c22d26012a1e1388a86a24f1a1489340dd81ba065a9ebc0a925a922b63e788ac91271f24449421b8d3e086a90dc06d24351ffe34f87fe922b004c48a538580f24e12993c079264d0db603b836c84cb00ac13253d5801e040c00e8060a5cb106c97251d5883247529e9c2ad08294f463ce8784a79f13ac940415980da0562840d09f0d4242029e6c07304d94b1620d92c4a7971e7435d53c98d661af43c253c58f224f129e3c2710fb14f1613886baa7874f0c8aa86a122194f0e34f869d22094f063ce86b286db0a241b6826ca77f0b9c08b53bd8612191a893c79d224d4eee35090dca24f1c8438d8b8d224d4ee614584c10d6d4ede3ce8720a76b426c34e90a8a7674ec4887869d22394ec634f86a122dd4ebe735869d1cc14eb6255827302654eae3c886baa75312fc2ee83baa74f172487053a59f9a1a747e151278b7215a23e6c7cd0de61bc489353a3a0c61bc49c953a18f66167e0e1859f126d4e7e0d38c4c913b2274432539d8b9a123a9cdd16f0dde45b29ccc30d04114e5e3908719272b0d4c6d95393a0aa1bbc82b511ba14e1bbc85447cda2361bbc88e41018f9a04029c8c67d0b2a1d1a9c7c3a1035947ee26391faa71b1a1488f538b8d0a3e229c4c68522b931de95391dd18ee10929c3c5ed26414e162f684a0a7071c4c3c35381820602c29bfc3d105854df63438faca6f71a1c7f2537985d60ba40305377869a1d72518c4db146223ea9bac37b04dd4c7e343931ea1571a2434290aaa6e71a1487553718d0a45f29b7c685200d45c63429170a6db02343fb8832965b2cb48f4536b8d0a1a248524f298d0a3ca2452c4d311494da68be868b22794d9e342905890ef0b2443b53658c3e06ba9b1c1ad26a70e849a8c3ab04d94d0602e874f00c548162a7854d1dbd23fe90288fea1ff1a1487f53278bda311a90ec46324394c7e3429144a633040c057530185f207c290ed30124394c1e114805ca607118c22251ef80be47bc02e52f588c638e2966c38104d94aae442920f091549de2318996a4eb0b7420a51c1853a)) (q (ReplayFast.packedGroup 6 0x1c040d681af074e186c1008439139e27542108a7796ea093c5b049d5999209cc6c149cf96f6093c5b2470196c6093c5bb435f80b601a40ee81d706be4d944ea435f83ae077402d809b008e01a40d683a113a2093c4e680db13ae01d409e81af13b6186c30a89d91a52277429484851c1d026e02d806903ba075c04d89cb03570eac0d6409b9bc2016c08481db03ae29841a58c1b00b601a40d68097874e0bd204ac68f0409016e04d805b0096010404a8047012e023c08681ab0696306c0eb835f049e2594006435f83ae0b420d5c05b012e0434047809b0096010411d83a703550b464b0800c8357016c04b809b0082012c047810d035608ee1a581d503ae10541e882d08357026c02d804b012e028c086808f00ae01040eb83f7075e06ac11d82d192c6003211dc047049a0b0c11d85bb167e003421d841d0ad108ee0eb843904760b442a8896b17e50b4620e8bf284772cfc3904097835a06bc20186670229016e04d834b03ba075c02d813d035a06bc4ed840307420ebc1d3861b0c2a27444ef89cf13b234a44ee87010a521db4715835f1c4d016e0ee81d700b6275404b861f001e02544e5893b008e09349218c8507ee100c4e8824f139a2fcc161405b801e07740eb80951396026c1a5804714ee27441d08c1b05de273c09e8c8513b60b4430d8615139a276429e89dd00b614a44e4820103d2363a02dc1dd03ae2764252805b0476274c21c842119f20a846ce4a77812a026c02381d703ba09344e5824f139a0f441a582d10806291e19482c285a312940ea93e314b206c204ac1dd03ae0eac168893b035a003c04a91fe8137076c0ee81d7133a026c168c3ab0142291c33381b2813707740eb81db133a011c126865707e60fbc1f2864b03aa00c4530809b14ce093c531817307a20b741618a5f04160c6420a83a714ca07a411788471ac6352c49988f706c61ec41688d5914f5026e0eb81db14c207744ce8945008e09341e483a105de29940d6809b011e04340068bf300860b0c52f820114c629760f48ced054235f2523c0a11021232e1278a628173028c9f4404794ba011c05c807700da01cc4658a4703ae076c0ee899d0552001c0018a7725f2199c28e81b307560ebc35c4a7783ae076c0ee899d055201643a79345080606cc30f8a598c421ae2523c8cb14ba02e4039806d00ee0f4c0e9865b035d232e52e80b900e601b403b804703b607640ee81d7147e266c1e98c6b03a60aa432f8643022a216616e86d68ea3060430a82799046003213bc05d0692373205cc04703b6077413c83d314ba02e4562826f04da0a2416c81d5082a0d241a682770ea2339c1a3801f028601740da8013014e18843b7c71d0a7a15444d6475181a6204433381b484ef0b640ed81d903ba266c069874f003e1dba05cca5d04f2011c0ed81d903ba09dc14587510172266a3a8c17f26c502e613c83d314ba09dc14081d5051210541a68c87050e011c0ed81d91286291c52c8859028602e400e80d5001a07640ed8a4f14a6195c32a83ef0062013c5258455088634b42338d8905f621cc3a8485983b2076c13c8a5d04ee0a040238943051647fc000804f038a1dbe0ec81db1496050c1f08a53149e115456c427794ba09e41e9804707e60fbc1f581db03b20754018826b0ede216406988cb1286290c05c836d190e1054523834904ee290205cc3d303a6007c32f80b90019232e06983d302fe0e8460d81d30692007c32d865f1996333c99d800c90b3011c1f983ef07d6076c0ec81d503ba00c44cd89a10742306c6438349134a09dc4cf476f83b607640ee82dd0556266c0bf81d30cb6321213cc04714ba076c0ee81d7133a1dbc56a827903b6011c0ec81d7147e0e8452e81d51836321c1a6834914ca297c42c8a6104be076c0eb8a7714ca195432883ef1196076c0ec81d7147e195c32a83f307de188435581b314ea4c5436e87a911ee1bd4923485987e60fbc1f5803104ef07a413b8859108e08ca13cc1db008e07640eb8a3f074207744ce8a5d07e60fbc1f581d5062200c403f8103021a028471e8c1b190e298414e834914ca191c13c8a5f10b207a44238ced045e085c63e80c48edf077402381d703b626740ea8a5d03b228fc69d8ac504da1dbc1a6834703ae076c5328a7703b228fc32a865107de3504465ca791aa6232c92389249ab31b1453a4d41875618840da4d3b87a20f241374047808e297256ac2e3159f0b74135476f84de09b416e83ab0829011e09b834b03b2075c023801f0ede2b3c56a8951001a01dc69d42a98a460aa269dcd3b023635b269acd2d0236357a56cc4431c052b5630d8ad500da04340508c1b04d92b560d781b50742433a567c1d903ba075c49d89b5001a186c03b806d035d1dbe995861b0edd011e09e81dd03ae011c029804b13b6274c0ee81d713b24cac009876f0c2a1504339476f80064d4c667467383ba075c30f861513aa27742bac4210a5237aa023c1d903ba075c339804713b22b644b5804100ae15d4006807700e634a4567457583ae011c0ee89d9008225ac2ba40478ede19cc56a806d008e34d42a84047882e492c023800c95ab1dbc3398ad500ee34d42a8924b087e015c023903c9a6b10748ff4ad58ede19cc56a8551027a14fa694c13d035e185429e4ad5a49610fc22e936515a51dbe339813d03ba075c33f92cb0a7e) (q (ReplayFast.packedGroup 6 0x173e00f808f00b601040ed81dd081210041a6834919ce15d40a193410026333c333861b0c4204543b74575838a06b2256c17f035910e60c2827784ee00321afc1db13aa093c54d8a9908422a7a079c9a31342093c4d340a3811e016c02083d3008e09340ea83ab014603cc168c01f1b9903ce0ea8047049a01041e9805b011e0eac0518ce703b6077420a82e3136219441f580a7199e06b44d6862102ce05fc4d989a70eda1e640a1891f135e233c07941838cfa1aca051c40905360044401408f826e010202dc041026e007c00781db03ba016c08180691272003202dc04107a6075402d80a1011e04340518183082a0ebc59f86ba8307011c126804100b604340c1808f0142007c00783d303b606140068277063e0b0a13bc947049e25220c2c94b0019060e18d8c1a80b7007c007804107a6011c12681db03aa077413b805d13420d240b989a3049e269c0bf8c1b18d6074c17480578c861b5a022c1db152a2a445498a8f151a12142218df88087076c1278aa915062a845568aab03d212b2020c047049a076c0ea81dd03ae016c020899d008a003c0d280a102060434530805700424dfc531824f14ce321c02181d703b629945308a5f0402297202bc1db0082075c022805b00d6003c4a2800c808b076c0eb8041008a004440181dd133a060c53082e303aa0eac20a83d500ae251402d929f183d060e022801103ba075c0ed8041133a251402d8047049a060c021926114ce0614465418384e201140088047100607740eb81db008226744a2805b03aa08041d3805714c6093c0c18a66808b016c02283a71c110616021818502e50116023805b0082075c0ed824d05a210e4530835f03ba26744a281d50b9e306c6439261069229940228a5f03d215d453445cf808e016c02081d703b60934168843914c20d7c0ee899d128a0754533824f14c6015c1a3834914ca297c0f4857514d201143a78185830a4a222bac1d703b6297c0ee899d0062117404d806314ea0074154443987560a6a1afc1d703b607744ce804d14be013c53480130002000c0ea803113aa0d7c0d483a1074e299c0cb8a65049e07a45318d190136035c53a8a6d0a4610e453793df14e21154256c4431b1110e60ee81d703b62674210854f14d6363c2f4805286bf076c0eb81dd133a013c5348ccf25aa0d7a168c1dd03ae076c020899d008e100c17182dd14c2298c1278a6705a2004c0278ccf13aa4b54534835f8c3629ac2108a6e85a3016c0eb81db008225140c1c01f24c102e6170829a81370fcc1f78c5511fe08ca02bc3d124e9014e28e84d08083026c682805300aa012c020809b00b602e40c182d1267e015a168c1d70c3606d420183ab05a201c411dc1150552147435c4057830602e402980570096010404d805b008e093411d8b851c124b5211dc13d03ae0d7c0da83ab074225845ad8b5f16b22d4c0c2853d16ba08ec2a885290eda14742688e2b00f2449a1afc13d0c3e18540d4853d047609e6171829a8477075c5ad8b5516ae2d742ba8b588307014c04d834b03aa0e9c96a8325082a0b8c067c2eb0d7102e6029805700aa012c020809b027a0d2c02d804703ae09c406783a7280a4b549a386670c362e1429e80b9040a19fc346929f24c2154497d89ce817307540eb89d5064a0bbc20a82dd0171033e02d8e0900a6015402582710402015c020809b00b6011c0eb81b525aa199c30d8b8513aa033c005818300e24bec05cca770e0210844e740979bbe247a029c09b069607740eb8053139a02e41d08096835708bc9988798830b061400640f38ca2192c3b685290ba102e61e881d5036a4b549f184150c420b6435c4053803e026c09e805b008e07740eb81ab01e6274c02980b881e706d430d92d508ba2e1407941ab87560e844e5824f13a103ce0eb81dd13b606d49a3861b13b214f433940b983ae077409e89db1276059c32883eb0c9649844e8824f01e6272c0c283ab13ba06d430d862113b2277c294876d0ba2233c48f87988137007c02d806b001e03cc02d834b013602e40d2804703aa075c0868c1b082a0f443f38965049e258a05cc06b001e07740eb89cb12c24b3204dc05b03ba075c050893b0fcd016e0ee81d700b6007404d80b9035609e4007810301c6272c14e82d9075608ea13cc05b003a026c05c81ab03ba075c0d683ab13962584025800c835702e40ed81dd03ae267453080a1035502e602d827101720e9c0d881ad0c3e19ba05cc09b00b6007405c800f020603ca05cc0b9035d03ce0ee81d71276003205cc61f0c3602e404d805b003a011c0ee81d7027a34a4067893b13b2276c006801300a619cc4e940cf84e2075c025805500ae080421c89d5019e03cc2108969001903ce4b5800c819f259c00640b98136016c00e804703b607740eb899d14ca04249c78a67049e298c1e880d7017203cc30d861f14de033c53540f38136016c0eb81db128a007413c40cf83ae076c1d78a79128a03cc48f8927119e22bc13c84a503ae076c1d78a7914da195c328864b0c2a127453984850eda34c42e7854f095902e60eb81db14da07744ce81d50172337c0d9841514d61274539861b0c420d34242871d1aa6386204dc05b008e076c0ee81d700d2026c1af899d019e298c127938f14cd0d7e04d827100b601a4001804703ae0d2c1af8109019e015402b8c1b26ca) (ReplayFast.packedGroup 6 0x7940ef890a81fb03f42608e1481fb107c13884a50cc619d4335848309a20a5c14586ad015602640dc83e501fa36046c5813919de13ec26d842d053a1a5436a413983ca077c013813881fb0f9403f81e503be4b4400483eb01fa04e615f80e281fb19d420f867108f21a04241866303ca077c27d86d5053a04e44b3893f12fe25f405f80fc827304e42168d0d09b638120dcc66b0cea107c24184d10d5a1ac4357828b052e09c4252866307fa0fbc0d181b90fca13ea0dcc41f0ce2102c33a86d50d221a4c3ad847707ce0fcc0dc86a10872096c1ae80f50b8a315c8e691eb114215148f6871903e61be4717443990a621348d292a723da468c21481f30df2151417c871f1c5d0fce6bf8d8119de2e8c6c543ef8cd619d420f848309a202640f281df07be129433a866b083e120c2688297051602ac04c827109a613dc961829d085a36041f781b98816101420783fd193a366409c81b887df09c41f043eb83ca078c8f743e5883248ba1f0c1e503c6007c8f7435f805a497207bc01d01ed0b4630b856a84ef0c04179423b8cce11fa119c61b190908c6184868d0e3d08be3478019047a348c0324219895647320d9c3cd27dd06ae1ba807127e106162dd814a82fb00641918e3f041105ce03a80ec826f1d6c6d98a8481e718643c240d98b6a16ec29f40d78b6638b2069c47708fe004c2d240d18b624632067c2e7023103369ad875c818f16bc30c867681370f2c17b409787a60532049c3a90f5102460e98063804a053202dc77f0f89015e00f8146808f1444268861d0d69010e20d8c288083010c09b81d90082075c02181dd136a011c56989512656007432b864b00b622cc048806300ad02464a880bb09be015a047c44309bd016e0eb81d9008200c40218047003a4cac56986570caa226402d808f15ad016e0ec81d712a2077406889b480af034456b404780860104023865707e607640ee81d70062015c02d89b515a601541548ac915be024456b83e101ae0b8c5668acb0126211c47b86dc81270fcc1f7823104660a841398cb68123075c0ec86570caa0fcc36e88fd10e6023e23380638886018a02bc043026e076402081d7008607744da8055021a2b4c0478057008e0934018809104164dfc56682a11a1502460ec81d715920fcc1f782311086211c496885f11ee07640eb8ac909a60fcc1f2864b03ba315456f86c70d862b3457182a70f621ecc34f872b018e1ff48d1405780ae023e0ec81d70082010c09b8063827a2b6a02bc57300ae010c02081d903ae016c5698ad7088601040eb81d912a21f9c69a405b826e010a02bc0430082008c22a845d026e2b4a022c6890409010e0238041008607640ed81d7147e050c529804507a607744cd8943003e003402b8a4305c6024408a83e10e9e197c28e8a4f08aa292c0e98a4d088601e40c48df9090a295202bc01f03b60764020894303ae28fc02380430286294c022800d03ba266c02d852100c60aa408a82dd148a093c5248c5b0c8a015a031c1d903b60774020899b00b6016400f894303ae28fc02380430286294c022800d07a6093408687e7012601bc0e98a4d0c76190c52a8a4f090a34040318a471489018e14e82a125c6369202dc01f03b60764020894303ae28fc02380430286294c022800d03ba266c1268a4b00c60b9c0b98a45049e292462d865f0c76190c08a8a55149e1154049806f088629342428df8808b07640ed81dd1336195c32a8031001e013402782a91482292c52b80451486026c1398cd8808b0aa452b82e307c2293c62a844311fa21cc233404383b2076c02081dd1336075c51f8943003a03540668a4f028607140068a53009e292c22a84431a690106047805b00820f4c02381db03aa010c1a383a7082a0bbc02282e30212025c0be80cf003e0612067c04107a6010c1d381d5068e105402282eb05c6016c66792d514b1025e0e9865b03650116022808f00820e9c0ed81dd008e0bbc1e981d5068e105404b82db0147007c02e409785a203ca022c08f0082016c1d38ce703b607744d883470ca20fac1f28011199e0bbc18781ad0c42269c37a816713661db404b87968087023c02080470ca20fcc1f783eb03b6077401880a3003e011410580cf07420ebc06981ab008624e44d289a1134e03cc4cf89b301b207a43a8822f136221143b689108087034c06783a10082050c0e280428357034c06783a1008a007c051808f0082011c0ed81dd043203cc066804d0871034e06783af0742100c05180450416007c047805b00820f4c023824d03b60774069817301e60454026865f087205f40e940d38082023c02d865107e60fbc1f581db03ba00c49a08003000a1d4411d89a51342269c4d8899f136607a43b681aa808b016c02084ad0aea12b400f80a3011e010402381db03ba0e841d78143038a010c49c80f301b21d4400680131046186c29e82768087007c051808f00b6010402381db01a603540668439000a004c008804d1046013c30d861f08aa010c3a8849d0089010e0ed804306be2a5a256c0a3011e016c023824d03b60774067840307420ebc9bf823b01e5033e02081430b9e007c051808f00b60f4c02381db03aa339c25681ad082a05f40c28013199e4b5430d86210a7a033c13bc1db03ba26c44d389af135a26cc29485510eda2e247154185830a09dc16e82db00b9)))) (q (q (ReplayFast.packedGroup 6 0x642010c26500410c4e34a92fe81471a8412c4099862636aa010c44f0132008400386710cc6077c0f180a30d2249ca256c32b028d008634d86af08a21a6c35780a30042102c33e8099089e101420783fd0e020c4425687279b361c7608d8d4e895b12b43508dd68e0302640038bb6895b001c00181df03c6052425686db9a5e046c6b044ad8ae619c40f2867503c608e4103805d05de11fc07a85c50a7604ec0dc8447111e225490792190922085c269829d261a12b20dcc1b91be108e620581e5081e078c114824904721bea34dc69b0132001c00183e52542343234dc099000e113c13881df03c602ec0a38149062215cc34d807d0d5e375c36d86a10ce6368451888fb0b8a223c67980f48db7369c70f869f0ce51abe1c185eb01e91a6e14b80208ce7359c328d1971b59028e010809900164bfa04cc44f0ce2198c0f281df03c6028c012834307be1b340a381490656165c20e809883470a74633413383be078c8d591950892085c2b986da814704cc22881331a06375c6d382a104e2077c0f080a31b460952051c1331a06375c6d382a1089e37ec1fe81a3004207940ef81e3109e46ac8ca8dad04260c4411480a3194e052c2b98447054700e401b89a2814707940f18011014504ce6eb844f0cc619d427d83fd0346008433882a30266129440c8cb90d1212ac67d84170ca104ce010844f07fa068c331867509f6375c15182710ce61714099835d0caa077c0f0818e8ce7077c0f081910cab33a4229c11b19c90a8e350827103ca078415184db1b42359c150885323ba195449e89bb0ce6114c62b46738ce219d4252881919a21a2425586511bc919563508d6710a6477415084db03be078405f8acd08a6123c252808310323342229c5c503be07840b881911ac10a8e350827103be0784151865708a6243c216835d054205bc32a44538cae078c0ef88dd04e2129440c8083198a33446b382a1109e46ac8ca84528caf077c0f08b05017a2b5a151c6a104e207940ef81e103c628144eb89ab137e0a841518da10cae12943058819198a1a242558d9f003210ec22e8445111e4694907825b0922048c0b4838f250d195e0ef81e1121e0d740b58655831e353a328c019087647fc23f4467803e017a229c2130faa4d5a108c211109d1146699811b1ac90f9633184050cd60ff41f2444f8042106434992fe87d707940ef84f710350f961c385f501e9092e1f28d2481334bfc010406783be078c2278451029100860f281df03c2101420781e30536008403384170d0e005c26e80b1000e1a0c04c83eb0ce219d423f409983ca078400b80b1082e1a1c34180070816077c20781e300ba090c10e805680cf0264010840f080a0a6c338840b03ca078433a81e30496114c0588007001601a4341806700be017423b869b0485019e03386710cc619d42408693037213ec233461d83ca077c5048a2e88a7103c202829b001e026403f86710cea120407c81b91a7a04740aa8e2284970264010840f080a0a6c03f8671081607940f086750cd6078c34284530162003c12584810ae20c3c07c8d931c5e32b469e82fb0aa62a9401c8a808bf328646aa4453881e101414d806b1ade0ed608d8d3c825b2e5412d40ab9a9a046c68d40998042103c202829b04e202640358d5b023634aa04cc1e503c202c40008d2b03be078404c81910236356a04ccd2b1bd23704350866303ca077c0f0866b0b8a046c6ad818f06ba096c04c88530bde477424884d302aa03946f284db19f502660ef81e1250500862078405053609c425282630d5e02ac04c84cd1b0a008465082651b3e08b43f28dc11bd204b41ae80f505ea171417c8c570cc207aa096cde51b8237a448784d309b60f7c67d40218ce2079433a81e3025a00841da847700bd04b6096840b03ca103c0f18439848601721f7d26d0aa620d2131c26304e2129422983e104c60fbc21c8265050e0004357841b0d060f0e205840f0d260f0a229c3ef050e346c08d85f88787090c1e1426387de10e414384a504c6124c07e845304ca364c6d8827103ca077c1168ddb261e20cc18887f705ee097c0748cdb19c23432229c3ef08a615d21efc1e503be0f7a2fcc5f91a9915d62fc8d6e88a7046c649443987de107c33a866b0e4d098e1f7828b07de03d413182870d5e10e401284391886077c0f08191083e19c433a920b08a611e40dc8cdb195a34340f281df03c203c44de89d302d235ba294c41b235110e620f801b25c90fbe20f81df03c2101433a866b07fa03f426886af0d620fbc24984950ae90fbe207840501fa0a6c3358675083e13441f786950a510fbe21c81e503be187400180e507dd192e01c89ac8c3f33942e7c11d1a0d0fbe21c83ef0cea107c33884810b9d187621c83ef0cd619d420f80fd09a2106c3578671001a01d490584810d2a173e256928b037110e601584388a53106c97f443981fa19ac33a841f09a2101435786b107de001c0ef81e107fa10e429484930aeb03d40c883872416154636487848a53107c338867509020094256c3fd0346119e686813983ca077c09c443987de00b40dc43f38d2e1a0a1f7c0fd0cd619d420f84d1081e101414d86af003e004433881e503be19d40f1805f08ee482c1f5c44f029103de20d80f687cf0a8410943e5823635520dcccad08c6381209ccb810272280406189d28273) (ReplayFast.packedGroup 6 0x78c4d1840b007209244f1403b84ca036c0f186710cc6077c131831107c6051c20783fd0586001c30f803b080f1124269840c80770c440f186710cc6077c1f180db081e0ff413282c30296165402b8147000e03f439181e5112a486420380f10076375c15082130072268a203ccd5023a32ea01dc88f0ffa222c3f781e503c203c401d803d0682083406280c9137618c41df8169037e21ac18a426384ca036c0ef81e304c60cac167835f00ae101c30f440d88361a44341849f0d4a1b52203c6710cea11fc20783fd0586101c0dc852908161014206440783ca077c5088bf9017a2dba07ec67103ca078433a84bd189a03f423c849319f606e409c4263881e0ff413282c301b6106c338866303ca077c0f0867503c60f8c131806f097a02c400691ff01fa124c01681451b82367c67d8ca108f22aec1508139006a281a131c40f07fa099416185cf0c3e036c202840f05361a24338866303be078c203826302921f942cb4701823a047c68b4263800e127c69c82631bda0474695440783c619c433181df07c6036c20d826509a6126400691ff005a051435784070ed20a843808dce880f07942038dc48e031da4150811d1a49173e0f186710cc6077c1f1840f07fa099416180db083607940f085cf19e233143808493093200348ff8145193603c44e189fd010e28a2380c41b04ca07940ef8657092e00348ff814519361c0407889091459173e0f186710cc6077c1f1840f07fa099416180db0836173c021800d092e126439287599a0e047c67447258cae335408f8cbe8caf07940ef81e10cae28943928be901022c0a392c0bd01822e2a2e7c40f07fa099416180db03ca077c0f0802d003e05142e78cf5198e327438080f11212270c4fe8a2d010e124c51445cf83ca173c67f8cb919221c0439289fd049e09cc50a871d19dd1c960f18725152600d401986fa8e4b07841278273010233bc58c871d8d124c2a380c1e503c22c24503808117d9173e0f281df03c20a845848b67140e2fb405f80810ed233420ffc11f1ae9036e132866303be0784335802101b617c42f79283251e01c4035831103fe173c357cdab023a347a2e7c40f07fa0b0c35785cf0e0204746e747018b8a1a846d6883f23ba315c24884d30cae1b3608e8cd48d5f17142058405081e0ff46728d27197636b4350883f23ba315c24884d30cad07fe708811d1a65036e70a8155004209942e2840b03ca077c2028675081e0ff40f180db1b8a36640ff8c21058633d426d86af09161f544518573235646540a58149088a0c4400f8215193a00dc01c89aa8d5f07940f084a50cae02d466341ff87fa102c2028265081e36640aa8dc503be078c0128149028e15cc188819b031b01c412540db82aa107401086710cea063401280db03fe3344034881f11a637cc12bc479037203e20ffc0db031a00943508155083a17140f281df04ae0d0c072800d053a134c366849124421a0c455835d0fc20bd405181ff04e6362a12bc15501b6063403886da81b7036c0ef81e3031a00940a38311029214ec2b986a102aa17140f2819b00061db412b8dbd01d1095e14e8217107e1f7c223845d087a06e20cdc02503ca077c1a181a301c9036e0c6802502aa107401082651b42036c6628069103e234c6f98c9b0336367a06dc265031a009420e85c50d5e036c12b83de81b70a7435084d301b61b342489221001a1a0c455835d0fc20bd405181ff04e635fa357c26503be00940f280e304af01c4107c71d1a3d0636350815503be008413285c503ca078433a840f07fa078c61082c3031a083c12b8da11a9e136c518857326be0524003801f1be6326c66280f1137e05a44eb42578d4205542e281e503c20a8412b86af18ae129432b80b519a11abe45188ab232a104e3f08dd284af171426d84910266228a107c655031b008420783fd04ca0b0c686866307fa077c9fb86af0f8a19d40aa8c210d42107413285c50ce2102c0f281e10cd6078c0c6818f06ba083c9af814b249247fc1888823106a136c91082a1082636e464d8cc50e4a1c0412b84d11c521d6241acda10ca3194491448238d4207945188da1080f334465282a101e2281a107c6a102aa077c0f0867503c615cc5188da124520a844278853232a085c8ee831118ae051c02b84a50cae00046268cd0831b077c33a815518421a8413285c50cd6078c001800700d606340a4814705ea15cc29d8311041e1344203846702721a6c3808a311949101e338867508ed083e2058405087a083c63f8407087d083e22e85c50ce2079433a81e3094a315c451847f260e46548d588230542083a411c4471b41206e34386ba833719c433a8441033503f60f281e11be603f4058419b88f2066a233c1e503c6119a40cc1e503c227d458f8a1701022fba3eac4db11f6473c24547b189760e5a3d4c4330a811e5e0f281df03c6007c00880570292017418885730471194e20581e5081e078c00f86528edf08b4109476d83ca078c02e805f0452117437d47519966163c654474f8ac23652256c1df03c612b2395cc93023a32a2380c1e503be195c0788a248caf07940ef86570e021cac04389cb018627ca395c1e503be07844dd80c313691c060ef81e1010a02fc0418aca8caf1c0404186568e0307940f089f9010e26fa34dc40b080a103c1fe8c8d19a2118c928444f80e2)) (q (ReplayFast.packedGroup 6 0x134401086630cae13ec2258652813309940338021007603d40ef81e30132015c008871c8133019c04c8021007619c433181df03c219d4335840f07fa06e40c88133088211e40e08001004a37cc16184fb09a204e434d86570ca904e640c81391971070604c867103be0784033803b0372064409984410042198c205866b081e078c0a484ad0b2e15042b8824927f506e60338021007603d420581df081e078c0018007028e0bbc12482008267019c010840b081e04cc1248689040505ae6e28dfb19fe1a8441a4133807603d41fe8067013219c4331840b03be19d4335840f03c60bbc184814b028e160c2b8802509f637ec67f8d610a820b0c30e85c91bfd036e35084db054248a4099884e8133019c01080190d1e0824102803b01ea077c0f18ab50816103c01591fc80cf00ec205840f04ca019c0038001003e092404c874118a619c40ef81e1032219ac2b88541017b1c0471140998ce2019c0168675003e0264003803b07fa077c0f0819108fe102c132840f04920b0c62981b9195a02f407c8db0817b077c0f08b4915d62f2405e816d19d102f60f281df17622d2405e89e480cf099401d80f503be078c2568149028e0bbc06d800300de019c0b581c1081e101414d849b03fe482c35f86b6806b2ec44f1803514fd07fe33886630cd61a1434385710a8213ac2cb41c18816103c124933e82d700ec06d807900ce126c0ef81e3028e000c18881490ae609940f2846700ba112c36d82391b61019e01d80db03be078c0018149095a099420d86710cc6102c0f28675081e05ac329805d0486019c2cb847708561502033c06725fd067e5da8bd301862d3a0cecbf7192505ae06d8495007603d41fe840500f20e1c0ef81e3028e0bbc25681df03c60524338840b0eb605ac3ce92bc82d712ec33886630cea19ac2b884810a824a2c2cb40db807603d40ef81e3028e0bbc0a484ad07fa099420d86710cc607842028191001a0e1c2508c4709d6165c06d854081f308b46c940db886619c420586750cd615c43ad80d10ca606e407c807f00361e74970409983ca077c04c403b83ca077c06d803b0133009403a8b0c8077036c13281df080a0ff401d93f70bd2179c1c382f7041e05ac0038001003e051404c416b81b600ec293816b0076083c0ff826501b6149c0aa85e70bd20ff4202838705ee0c440e0840f0586106c0cf819d001a01bc24b849904960a846d6883b234a098c32b8e3504e21a7c6b3419d8bd20ff420285e7070e0bdc188840b081e000c2fc82a11b5a1da441f883b09a61f7c8d284471c6a1ffc0ce8d391ab5067e10781ff0076099406d852702aa179c2f483fd080a0e1c17b83110382103c16187970eda003c14d8331033e0f8e08d8cba86630ff42028387066235546bc8d4d0d3e09cc33943318816101420783fd0236349c6a38d1b05420d8c1398be6841f00ec13280db0bd2083a0ffc26501b600ec0ef93f70bd2078c2b9935f0292001c00f8099041d07066e281c119fe382c1b181fe813317a41fe84050bce0e1c17a853f1012198c3e2840f0586092c2f483fd080a179c1c382f70622149c04c816b88a60cc204cc5e907fa10142f3838703ca07841508dad1076469404c816b04c60f8c65a8d7901e205bc4dd43e383ca0d8c64b80f114161d9450642638bce149c0cf87ff19c505ae15081e503c2300c60089ff15fe48a412a87610102338a01dc1e303be00ec2b98149005a052c19580db1c46098c0b58ddd0aee3712131cd130aee33fa0b5c1e303be15cc0a4802d000e052c195831104ca07840b585ed031e0d740ff8577023a35120ffce0b0d3e20d20b5c1e303be15cc0a4802d02960cac0ff8577023e358204cc1e10cea1304626403b881e0ff413282c301b619c4331840b03ca077c0f084050cd6078c01d800126be12b40a385970622026448a8011001e15a414d86af02d6373c6838cd71a6e3644150827317d62a2c0978af682d7000c2058405081e0ff408e82631a4d048657e808313f502660ef81e3007600040a383110ce212b4331935f0b2e036c132840b03ca0784202866b081e0ff409084bd002a15a404c840f0816090400183fd05861cac0b582631a6e364411683e30542341a1f1c1e103c62ecc53f812f15cd098e0ef81e10e02063c1ae83e28243099406d803b000212b4338866326be165c35781df03c6051c1888003081e0ff416181e102d604846488ca9054236b408f8c970bda063c65a835d04c505ae33183fd1b9e047c6aa85ed0f8a1a4c27586d88243077c01d8003081e0ff413282c301b60784090835d031e1c040b543c781e209cc4f9416b881607940ef81e1080a103c1fe8d0719ae35a415080f1137605ac4e6412183be078c0008147095a102c0f281e1080a103c1fe84071a0e335c15080f1134626ec4e689ff095e28340918169024218cc1e38825037d101e18883e3823a339438082a10bda36b46a382638d3e46c201dc26500761aba07ec2730fb900ee13280db03c619c433181df04c60c441f18057029616540a3840f07fa0b0c003861f05ee0d74391803b0ea23274652840703be078444791a524521a7c08f8cb52506325a01dc26501b6078c338866303be098c18883e300ae052c2ca8147081e0ff4161800701fa187c0f286750076371466882a101e2103423f8a00881b079420783fd0586) (q (ReplayFast.packedGroup 6 0x1ec2310c5590481187e2f683850f19187637891ad2489180610b91970145103e2b0840e819f145c06745f98ef609743d5829d0db1174e3498c628b9f144c12045c9838a051a2c5ce57023a39fa2c1c5b72335025e04b81d28aeb38cc84390a50aa63eca2b8c11f1f31158e1fd829a8a8f20842a3450b838a063a283c00b245506e60a4814f0b7606e225ec025038a0522256d3f70b1e21540c58542893309cc0f944938c420ebc0d8442b8c7a10ec288842a88f314fc8f9854288db158421c446ba7461bcc9c944678b8e478a22cc6ed11f6222c44891ab238e22dc454842909124c8a21cc4390a7d114e289851f0e95114608e8faa804300848c7444f8042216a225c02127cd10e601088148867008480e442b804249ea063c021018d10560108c4a881f00849f2440d80422ba2205c0211189101e01093de880b0084643417d804205f21fec02116350fae01091fa82b300840ac43e580422bea1f1c02117390a66010829887c300842b1434580420d12146c02105190a0e01082828527008414943df80421f1a1e3c02114390f0e0108826876b008442b4399804238fa1cac02110390cc601092ea86430084405402f804200ba152c02118790a7e0108c3a852b0084285426580422012131c021100d095e010846c8497008443f4241804219da11cc0210829083e2a691cc840300b4010867d08b618dc22c853f052a28ea0ffc70b0b7217dc3ae8321029907ae25981eb03db000c24f41eb88d612cc24f843b000e48b20f2c07526a9078e0528564812b0a3c174809483c301d43f541df80e2072c97841d5822a204456741c186564cda0dfc14903730d2c0b2419d8d1e218a0cdc58b2591063634384bb1a72000c21d416d802603da0b5c5c7091d0556139825882a71a149e541398d42141a099c075265903e63ec88a081eb12ac62b40df84e6036e9018d66817b1b1c35b40ab86ba1f72044c16901110116143804481330e0417b4083a4f20852010c3b50aea0082033c22d03e100ee42082168043019c01d86710cc6077c33a808310ba114404186750cc600ec33881df10ba09942058405081e0ff439380670106008403486750cc600ec33881df10ba03d40f18007028e0c44132835d013205540b5824b01b6195204cc24b0d4219443ac408384ca020c6628cbb013233440aa86cc8133020c0338cd3198e00ec07a835d01b632e405585d2804309940418067004200ec07a835d03c6026419584ad06be00040128df3197233446628cd301b6331a04cc2650106019c010803b01ea0d74338866303be078c05e80991be633446628cd3198e036c65c80250292003420e8596813302f406f806703be00ec132808301ea0d740f1800126be051c2b98311013219c433a801704ad02f60ef81e1007606440aa80bc81bf077c0f0803b0322020c06f841923fe003c1f18cbe81bf078c0ef8067003e05242b98057062212b41328083007603d41ae86710cc6165c20e91ff001e02666688cc519a6331c06d819b1971020e04c8067007619c433181e503be19ac0f180df004a052405583e504ca12b404180f907be0d0c36783c307d61e142cb841d0a8247fc38881ec81f3037c132808303c6009404c840b03ca103c00184388157077c0f0844e8107077c0f1806701be00940a38311007603d41ae80f9053a04cc0418ca719361a848cc40839b6204cc20780f9053a0264205824103be078c06f8025028e0c4401d80f506ba020c03880ab04e608b410882548107077c0f1806701be00940a38311029215cc04c8021007607840c883df07d6066c2698d8b04e608b40414133881e0ff40ef81e301be00940a38311029215cc20584051b3206341f5819b1b8903e60ef806701be009404c8021007607940718071049607940ef80e909a6103c2058241015609cc041819d03ca07840f1822d1c6226e40198a42810703d41ae81e503be07845d78b4715ca2784041816d121e359206fc0670132008401d80f506ba102c0ef81e1081e0ff40f181390266037c6488cef19ea099413986a105860904678825b045a21345d78b4715ca29f45d591ed0c5205dc300829f02460e540f540df8266026403380210076102c0f281df03aa0784202840f07fa078c13282c3048203e46448d99193a360411680f113de26dc4cf89c913c62784300839902da18a416382a501be06fc0a98dca81f3103c04c840b0266099412083fd058604e4033802103ca06e46bf8c99054203c407c89e2837307940ef81e104e606e464d82a113e62d4457b808311c506e60f283c7054236c2099c1330132102c0f2840f03c6007c009805d04ca090a09cc0671c2904ce03f809900ce008401d80f506ba079433a866b081e0ff42688265058604cc09c865709a607fc0dc8dc91b4e329c0e08d8c837312ac0dc41ff83ca37046cf8ca11b0a070615083c68373103c205824103ca06e46bf8c991b020a840788a028373102c0f28405081e0ff40dc8d99193a08b407889e6837309cc4874139881e102c120866b0cea01fc2688021192233bc6788cf51a0633ec139822d09562eb2099c40f07fa0994161866b0cea019c03f84d10132008401d80f506ba07940ef81e1026633bc67a8d0319f609cc9d684ab07c227dc5f48763121e000c0c88b9e8267078c0ef8067003e052420783fd04ca0b0c335867500fe) (ReplayFast.packedGroup 6 0x12f61ec802e87e31a143ce871912160d4c02083a503021acc14f82d507e2105c20d9315015a0a6426883830f3d0fc6005829302f24b541e783db031d02b600583fb079e0f6c14d80ad031d0b5620b841b0f3a1e1c9e8837d0c220a64268429f8f3a1a1438c890b0c5e19b41a9875b0e724a3a0c0c79d05ca0a7c11c81498f7a1e1a020c6850f3a1c6448583530dea1d7c0a986b50a361c0420d800b000a106420b8009083a27440a489cf0d8619141ed89d90f1a1e7c26882410be201fc2cc85c10b7a059c25e8181029a02bc371885f047200c4020838912ae151c4c08991131626544a782d50c0e18ac27f812f07e223b24abc95912ba256c4a9895713b71f2c30287930c5613fc98d49d98292054c380841b083a273c1ed86850f3a1ad438c890b06a60e744ec49cf8f3a1e1c9e886110c76062c2f841498d0a1e7438c81530d6a146c3808419083a2744004890b0f3a053c0a485c1139e1ce497e49d18b6624fc9e887378e6e225a49fc6110c6a090239ec5bd08ed1c060a989d127a21844485879d0d0a1ad428d871906a60bf449f875b04821cf439d863b04c9155e302855725521e4a1e0cb33168a2b845858b0f07821c0249fc6850f3a1c642d985c10cba27443c3890b05de0e0c1bb893e93a31a144e8868293b31b8c11c49b5936a052a4ebc239080a0f340a549d589fe198a4e9c62b09fe1f2c33149d18d0a1e7435e86b4939f0bbc3c3413b80723a6202fc475027616ec02f49cd8132102e2058b3c939701dc1bf8b1d0ea209b21f9c41907e527261818307047126ee00791d4937317ac8d98a9d07064a124dac63b012126c62f3849a8b6f12ec34387b10b6e10fa4d6c07500520f8a3bbc06f002a05e49528776934f1a240ac420f8956083a18ec303063926961bd823893470dfc40349a1857601cc13581e301cd2676014928a92ff22249068883232a25f610a88f103e1259615091bf1acd0cfe3ce833e92c710748d448c3800611b6345846c867b08b47e3415782620cf42aa81571185258628688789297126c24f80790be51826304894b0c0a181c597494b8c122cac3068c588c13180c304860b1669035620c841b01aa13ea4a4c11f1f41251e8448e8108c6424a04bc097029122be28283ec86b317041ac875a87db180c2d18659115e0fb2325c9450c96286a4a2c03700662ac21e2c3c50e01250e1c1893f8122052a49ec22d1d2524ee1d393d68a8f151c0d0493980560ca4157491da3a2122a488c241054a4792487c4b30481242e34293b6921316e432492fd05e516ae20e8def26b646a42d5891691ff1a443a348f78de62392471c7a70e3113862ef91e4855f0abc17943e18bbe10320f5c4e103d507860f0807507c2139469c4231a46a4bf411845ab8cfe19f42d58adc91bb01d41f248d3837214fa465c55d0481231608d8e5a9167144c29080e4914b19f43a3870d05e5226668e82f28f531a2c2b084370f52492a448c58102be053230dc6570c360e8632b8907074206d2233c69d08cd21fe01288d290eb053457c874690d71a7426d846684230a84108922890c70bcc17a835d06221942430c6350be9124e05a86bb24be124a42fc47d022e217628e86b690b71a2498284c1052e1ddc279847d0d6d216648e81470b0a059242bc8e9114a2472426c847230a1bbc8c148478de61bc48c54845908a4534379913e908b1bac37691429087046c7ea43198236415a13bc31904ed2106180802e904f19b492040e18c76209c2f982d300ea0384308849e906b0b64982829a904f18ec979482580d207144128239053e3872412c069056204141a1443d8b7e16ec3368665087a1342202c39d0809208e31b8511048120761fb840305851c46348871090330e04403c2f5100e0bda40bce3d27721b1c98248158a8214fc2ea857f048106460cb819107424b5216bd321260a18dc26080170f621a1c16b85a50b6e3174120480b85b60b0c1fc8248814709cc05143318d2613ac1984807868e10442189313005d201634e8c6c8fbb19fc136826b04124afc16d86548fb312ec09947d58b120902067c343019e03b23e3d24f208d1ece03d83e48f371db433d479789b62a9a3bdd2b103e11db63ef92a7088e15cc96984268ecb1a7489247638282065a053c077236617ac2588385014e0652381c463045a4b3a2c6c7df254e11145bf8424882b17a420a85428163041c05842018b1a0802024c0490e0510562f480790829030610980c100791d868948f6c840308042a1475d85de4e0a20ac4150a811d66256933527ed1d4617a8929005d1cae03b928f081615ba22dc6d908b61eac918472785d20d2411c4725803e010a38ed2ff05351c463da86d28e17175c8c84317866a083418b408f89fe023a380c63301864e82153c7b310c20a9a318c37723421e3a0d0c60d073606821dfc3bf0c62070a36dc2dd02291b361ec87c48d5f046c7e04507887e2b1c21b44f589d6311c24d80070a0e12fc25a86a525024a2c27a85b104811a6e41791ab11f519de33c8d50889f113c91a467586ae08e2338c3cf26b919ae1cd879a8cc70764306931b0e0d0bae175885882af205c0ab43398c620ce232bcaa3253d078e28e81e2811f18ac04742cd8f9e0b3202dc3cf00b50abe11382af269a0bdc32ac39d079608e2329c6f310e9119e379846684af34e43438c5304ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f6347817c862f106c3bb40d58c86035216ac01f11210b36376884685930f7c972409580320252068c51301a10b161b38b86857b13dc4ce42918c22208a13cc6130af9099634a82bc80b3148402c93be84970f7c00641f580321a3c2d288090d75076e00f80250a7e4cd49fa41d98d4243820ebc63d0c7e1b620e9ced102363b8a0e1c63d0c7e1b420d6c7b5243d067e26380b28333148c42e404181ca13e402041818b7605320a4c11d214504ee853812f823a3ee2061c403036102b61528542808313a412040378f3a242c342871906a601041d2803705ca08e41bb879d0291024631d83cd0316074a01cc11f1ce900de48586850f3a1c641a980c3015a1d6c32e939506b200dc1e782ef128500de3ce86850d660104485864d01221a0c1238719015a4e5429f81c306a6030c25e875b0b321974336866519ee0d6425283a504e20be437a875f0f1a067c26091f5082217b414d923704f20b1403286950d2604ec0c0829f025e251c0d681991c9200e401b81f4835b32ac0d681f5149e294c528850d0c560a4452d41ad807207cc9b68e48825f04bc52589bd164e2c845928b2916462c0458981db06821f3c287862b0c0a0edc3eb412f825e1f2c33581ad062e26a2097cab9025e31420d6c925124e1fb495c8a13156e313c01988d4830306040d689e5179a2f1c5e58bc30c1a09920d6c1ad059a14343e5866b0cc6249c95c8a1317b618ac5e841ad93da27a44e989f08277019409d81ad05aa27943e382c8835b0a7c0d6812f03ea07643e3854f256640620d6c64b1ce239b43e38422827701940c081d702761e540d68391162d04ee52d813b1651075e48f892710de4ae40eb8a1318aa26f20ebca5703ae04ee3e3813a83032bb457589b715de2bc4579862b09fe07740c0419f8c9a14fc25e83a50ebe17c40b3928f262a0f54125829904721a542688279058a107c032819f0592077416a8aed15d62bbc57889db15e50b5616687d1073619ac48f892710de4ae416a8a13025e2a2216acbc117660edc1b242cd97ae2f745e98be10c0e0992164c9b7133e27ac4f8812f0aad067e14f82c903b60b3416a87cf062e26fc4de89c71382270c315819e862f04bc51a8a2b1472286c31589d485ab27140978a36859b0d0401986df101a203c409886f0c9e226c95c8a1303ae143423282cd1662110c59c42cd8e0e04bc63841d79872301c0eb8b26859307d40ecc1d9128a00dc55c8ab3156e2abc30282658c5622b20fac9af133626ac4d489d3136507660ec8ac11586295c55f8abd156e1f2c30287070c56193c0fa41d98a1e1b7447988fd10de21cc2348aa91532292c0ebc3b7071e0d920e1c0c301221b2417e419f89fe0a42061c90b0d0a1e7438c8353008202b49ca878727a2030c1ac83a513ae0fec17789b481871e7431740ad8f3a1a14359890b00820e9438c83530ea6099405682390f721e1c9e8837d0c22030c6ca85f08187242c342879d0e320d4c0208091265e1acc3a98265015a4a8c1d282390f721e1c1be8c4527a2184441183cd0caa10141d987230dea1d7c3118635033e0b2416681d70b360f040ec860705aa070c5d48c1d1902030c3e785010671070e3e487af126624d4463882911be15ec26b850103862e9216acc2d18ca302c3d78937062d075e2cd81ad123e24b497388670ee21ebc19a82d503ae070c0c0857b062e135c60642d58f962b8c5d382d517250cd63e58c2f16220b5461942cd874a0d4c11c83b30dea0b340d6891f125a4b9c3d78c611736305c06181c2859b30545cc8c79078a317a164c3a506a608e41d982c9066a0cf43d78b37182231d4639839b062e21a40ec82cc867b24c4499864f10d20c5c5838707181d0b266188b7117f60f14615419f85920cf43d78931126a193c41481ad17762d3c0cf83bf17a50cf65ef8be517aa2f8c57a859b0f960b56280866285932f645a58bb3078a2f3a132c4b5097e09042f287b727a102b6342879d0e321d4c359890b015a132426182410f6e1e1c9e8893f0c760bbc132429f9cca0cf47da40ad8d0a1e7438c8091015a1e1c39a82fc8523166c0c040ad81220bf4342879d0e321acc39d8383015906b6302879283031f2c302829e815b010414880910d0a1e7438c853f0d06151c39a93d08123242c342879d0e320d4c20d8419082e10740568181012206b2153c6650cda13420d6c78d0f0e18e42f886650f6a1d6a0c0c73d0a324f6a048c79d12161a1438c83530082002c0c080ad083a002420c800508360e940d683cd0526092c14c823904f20b9417780610d662be44e78645012216cc39b41ad8f3a242c342871906a601040058181015a002400283a50dea1d7c1f892370b7a06b4359860905ca08e4202865507660f3c2e08af906b2018439182a901760a9c2d1837b059226644c182d5130d0b26319859f0f590a9e4c9897712d625d44b88633041a0b2415345a3825225444a9895f12aa168c28288928b8300240a345bd8f3a0d4c005818107e248dc20e8009082e001420d83a50a8e4f441e7829305de09e40308af9028d151e30885f10cbe13421f8c37705310dee4b5896f12d2259c16ac5a30842155a14fc8790c9e1e4a0fac1dd0b3a25820c0c3a5050208e41bd8787097a09ba056c90b00820e94342879d0e320d4c0c086b3053e0b5425e931507e20e9412581f50159) (ReplayFast.packedGroup 6 0x115c2d8849700f601bc20d86850d661aec371829b019a0cf207dc33109d61a4c36a80fb0c5a1b3239cc7c505861b6239bc11b053d174e27585d28767177c1d9473582363f8a399c4bf096a090238ccfe30e1b046c81f47079ce61c0608d8e62866300b419846f78de21ba480046df8dda40322b8c5711fa91b7608f85e5823a3e6a2edd0fb09eb04747e744e7823a15c2198c69308364bfc19843e3823a3e92198c7e509d61a4c22b93cf0b620f8c19884f50bca125c2ed82410a3e139c36a8835074a350a33ac22d211118b627581c30c724f3c0038c4685a31a443164235846a08dc11c41e180ea12ec2db8c53087e31740f0856a825b10a495a888505f2469409641a18e0e20840d041858b5e0612043d24b05a210ea042c2e10ce9020604089c1010a2caa040c081010e289a0e7c07502660794279861111d2148c0e785f28d4708048d7466b8aee23ea331c6e91099194e24384ab09150aae15582b7005e19549e6464f809e044a321c367074a09a2319d27d029918be37586ef1e5d035e06b8744890f1664243460991ca239c8f6921912f917de28884d08b7b1bbc34e88e686bf0cac1af45998c1208040cd454f8f4a4d3a295c54d0ded066e157819a83ff0d9c03981fd972208e20cdc1fd1dfe18242cc8f1f1e2a066c76484db03fd066e29580c5252a3bac29e819b1e1248642a78557842e134c2fb41ff83fe155c79545998c12122620a9298885b01ec20641fd9dfe0c4417982f9018a1bd43438f151e1a18240fe853f0a8a23d42168e4883fb3c5418882f706ba163c79586e909123cb404c81fd1e123b2446e8f1f0d421662244c5730d0e3c3424492988b33239c8d3820d0b311226375831105ee0d7429e8489082a3c242cc85bd041a469a304c57d1e411816375869f11c917f6188930e8bef0a74474435f86be17dc9c845c18a8a2ef22dec69f0d3a3c1a2cfc3f708060dac1f8450380060e0c54e93850bda24ec0ca44bd89b62d0a0fec75f1e120a842cf8f1f09b6140c2de82f7107e12f418891dd0b821f8c3a68b7d0aee05d41dc85fd03f9140e350835d0706488428181771dd5167e784859f0b8212f42de8383253112f678482a1107e20ec41e91a51102097478486a11e3e19e495387df0b3e181422484470706134c22e8eeb031a047c25e8f0c8c0b167c17b84490622134c39993270f563bac3c7811f0bce3c822e0c35d0b7a20fc3ef88fb08923c7c2699327253116f615091d68b5701e41f245a39c524bb42b985c5146112262d18f1f09123c840cdc53d1e121a84473852b0dd21bac78a8f2b03363cb2244c88911764c8c3768e210912239a2d1c889117601e420a8f212646171445f8e208b3f15cc2bb92151e4112f67908c6f097a26c22bec11d1db914ae06286eb0dd21bb47968f2b1e4214ac0ff4557818a1ba42a78f090a7a4a622a7c6a1154d07fe3438f0d0cfa36542c78545132e118c724801f03fe0cac3a3452b89a616ac3da874b0afe1a8c37082a4890f19fc33e92ff1de110b616a8c36818b10b479480c5271a01b42e0938921560abc59f93730a56155a062c0c50b7a4e2c15085c12712153c10b8311090e155c2be91710d42136c2168f290cfe0bdc1ae8503244205dc3f393668a9f15f48b886a10b7a4e2c2e0938909b620fc8ca87df23ba22a42248b7d0a6a15cc2e2854326e1121e2e093892156121c1169219042510b62de938b0afa45c498f90ab095610b42cf938d04e6153c9c480230aae33843fb862e8b3f10b42be9171263e12ac2de938b0b464e2426d801f243a155a216c54f2712181415793730b7a4e2c150842c8a9f16f49c5857d22e24c7c25584db0b3e1d342a7459f8afa45c42de938b09b64c7c45188a12356471c22484290ae615142cf442d8afa45c498f84ab0b7a4e2c855867d0d4209cc051842d10a6136c63b93888b7b031433f85bd0aae207c79486090c5e153e2a7938c8c5f214c419857d22e242ac311c6a10c1b09cc48046098afa45c433f881f1e524c7c25592a723ba10a42a2854f271a315c2e28e210a824dc22a7c53d0a9d18169c685a38b46047c29e93668be320cc41f8b3a8b7b16f49c485c1a6de04742d145bda15614ae1168599090f4c7c231857d22e2225444484871986109c47385730a8a14ac29f93708b4708049b840f1801e108a062c2af26e5022613980f11bb60a8441788330ff61fdc04480c48b3f14fc29693708afb15f42a7c54f26cd166690c920d12f915f620a9371023a4dba2abc6851d6d153e08d936e855f00ac19482ae8a7b01dc8ce89ca86fb19fc33e82cf06560df2157c67d055d148e01280ec8a1f0d3c32a450d80aa015a280c351005d135e1a88164895f4d4425744c786920d3c17944bd8a8a3892232c4c102650d2e1a5835105e511668fc8dac8847106c96e437d8f6a245c8d4837d0e890fc617b878d05ea0ea41a38238879f2ee425084bf04810f1627882408783156c2bf853c877f13bc12042a38d3e1a8489d4035898202da019c035054628040198a9887671754120439b8e361c842dc92fc872308b43bd40cd8802033444f438f9d8e09cc7aa437d8e1a035a067c025019d0dee2a6845886cb4c9401b41db83b60bca0abc5a702ad0d6634e865283bf197c0ef41bd805206f20fac1f512f10cf634288e280bf004c02f433980161f7219ac37527e1)) (q (ReplayFast.packedGroup 6 0x66e688819a907b171c221c67b254e22e444391e308864c8a106c83d1ce907c610681f090c3118c9ac483d903e3d422cad04d0dd641221f9d0570dd6414a1afc35f0b2a0cac45283f281af1ed406b419b8336414206bc2cf0656035c9fc419b83361ee62c787b88fa74fac2a047a98d0e10aa39dc01311ce483420b90471f42416439d87971ea11cee40f92cb1dd610bc81b46a38ac21ea471484370c6a4ffa22bc5611c524bb439d886081570c44055442b8026008c5b5846f0856115a2fec5fd01550f8e116882c8337066c100c4172411066e820819b07c6066c64782010336149c235904f0d461f4c08e8f9d08431a7447588b70b8e15dc30e853908420d62351c6a30402066c293846b209e417434e811d11ee471c20c880d1caa008c41e845d110e0bf47d1483d907a115a434c4ab18ed20f626984668fa704747d346a39ae6066e0cd905a8817150429f86350fa5066e814840b03364144100904f10d2413c20e883d062222a48ca841d0eba1a0c24391d91c79066e205820120a2406c20e904f0d4620f40cd88698d3a41720cdc8e7241a107417982f90d061d74033819b1aba39d2433c4ab17fd21060368a3c8fa309c41344713801e1f42205c201209e40a4420905106221074351883d08161c4a420d01b20a240dc205841d106a20f617e845a906b239c3f0920d1152465420e82f31ba60be43ae80671079194e17982f70b3f0e741c383f9061d116e37486ef20c1102e34e86a120710806820905b0402116c827901b081640a480d865320b21534188838110820bd456282f9090e12ac21492b5110609c48ca91d904d1102e8278867191e1bc4188903720b21a8422c854d1ea22ffc25284ab1dd60c9418d82990cde20a473a4201a0b640a422d904f2036219c100884107022b142cc84ab20a2116c351838105ea0be418890470e061dec73a8229081601cc003800307022b1417a88e10806167c9a085d701b204f4994475d8956474a100d0290622080482890370d422174389c8a91206465433d9047042e1db4553829d09a6110c70686d8840320d410090508ca721041c0840b05ea01b417c83470e261d74183878d07aa10cc11c85c504d20b9413886d503e6134c41991dd0ca5219e3ce82fd0d0a0e6c20e82ef06c9217e20e82fc90831a0c005840a88b7416c22d88412051211e647902690833444827901b106a210404c868305e60bdc17c835d206e1a84423885d8dd24162423c8e7234e483415081f300ce3d441398e75103e066a420c2fd106b107482840ab85e60bdc17c80aa88b720d482d9029209e406c378809905e60bdc17c835d206e1a8445488e7234e240c906829d054207c47a8820d09ee00a422d4835906a1a8c82a483d9ea23bac40f8e74906b106441a8201204d20d620c82fd209e20d441e86e908321a0c04c82f305ee0be41ae88410d4223948d391ed053a0a8403381f31ea209cc73a84f723d2121a420c6a3206920f620c820120a520d620c901904030804341425384a6469a414c22d0e5d208e17c83908c83051c320814c9043272417a435f86be0fca40ac019089d0aae155826e83ff0d141b981fe90270d24121480f8022113a295c4630a55203611688a911ca46548f687fb842a23c403347a78d1a0c2491a82f507360f243c087a7089a0e1a3f6d29b25e906e631d81b88f73150c29f832b27ee245c3dc47d3a72e150401b87d28fc701cc4e647dd8d261a8a3ebcc4125ed1f4e30985f48fa3106460c44758bae157a239c47508e5192632488fe8f9f1a443da8def0b721d0a2bdc4310122310a047c59d011d072e0e580e4811f18ac221808f119215ea1f6c44307da14e23e5c0d90b02025a3e4c27312c901262a680488f8b40cc08d8fd28f734ccc97b47b7850e07d23a1c74326ee1d223d7d27110810ebe1d793ec8d8f1b1c35c47ad902a177c2a047ab89360efe27183be831b145428f818c852b1a2c2b08e29052a10da272c68707590f1627283c48f3f17548c847958aba0ecc12086bf0a851e4e24f84a109c60eca0dfc1bf029d188630b86208eef00943e941198a8614fc2f18620809b0b9c28e809f009a04623b8c02501cd1d4e2ac83b28e97004c64a45198a3211da39ec5af1195108e00a84228733201c263836706e60e641da473b8d164e5c30992ec8e731574507447388e609022e7c4b90aba26c42e7843a897312e44874705818e1e3235fc6350c7a126a359c293046a1aec1d482088d4f1acc35f868283db10dc21f851303d919d6261847300260e5a16ed29f00e223a407282dd2639194614389788c5b158401b46298aa61c122e9c8e10752190c365934e87731adc14983d107aa1b5a1c6c6a1054218046d686510fc60e3441f83b923ba2df43148870882748642094591823e3e6a275ce990cea433224bc6f320210ff608f9042819b13ac0668c470d26001c22b93cf0b62126c2c88732819b1a4c20d92ff01990cf642190348663046c80240fb8236400a066c5d307fa001c037807900f6125c9e78635066217cc30980cd067a0cc42758693135a23e407d86e305361aec157873907f20c9494e433d86620ff403c85d3000e4f3c31a85f309d61a4c309849700f626b419e86bb268634fc36c82af10390cf6349841b0d061a9c47c80fa819b0cc41fe80790ba6001c9e786350be6184c30784eb0d26) (q (ReplayFast.packedGroup 6 0xe347c0895f249a0e3606481710afe4a3c18888e30e561d7c4b0911705420e348ab872b222e4a3c188860104e63c8403587130b0e3aba4b0c0c902e215fc94783110e561d7c4b0838d12cd258606481710afe0e0c42a8171019215fc947831112d625844b4496b8de21bb48af80c50fc925a63958967823a3f5a0bac79d02e92586350845892bf03240b8857f11c645a44aec11d1fed256e8e5874c92af4d240cb437b8aee0dea335c66b0de246b21c6c4db071924ce08e8fd0923b04747ed47638ec60032471c5eb13722a7494783830f1a0d1c0ba470f8e1e00da42ec11d1fa51db6009868710b905c60b88d868917118c3b641778d4209720b8c17712662734036838111c6255c26d811b02e23b742458fe50ba64dec8d7448b89562474245816f8ae6228429f91c7236905a60b48ad702de2de20bbc8e312ae136c0bb890092af03244aac11b1fed254e89b86e9227123ce121934091c722443ee89328d37105c34391a88a2b145427d42818d360a0244cc43326ea08e20bac7a5061d05a60ba8169162905de15086a10ed21c5c8ee80cb02ee12423fec687086d07060e08c6b27f10ebe08d8ff485031a843b4417b84e6365a0b8c1670b8a05ec0bb81710f1e1e3463583af15a109a61c08281055a09a206ec11f11e503263fe80c901ba0f9403c901a8dfb179c37e47fd8192479a380c11b1f5d1ac608d8faa81bb032435888e30c3e4062064c0c901ba032446e87010d62414232bc7e71c9d032630f80c90e021ac432b90508dfb150c2a0855d097616bc3d546578bce150c2a085af2082157425d87aa8193187c38086b10dfa195c82885e70a8615044a883e50ae615142698003000e11244cb888f112a11743fe92191ea20a841f38dad0192032c114831101de06dc0a3806111311bf638086b10dfa1ecc81b46fd903240d232bc61f0e021ac432b85e70dfa411a4a8d215136216042c487328caf033482240a9a53e02a432b45c3884a10a422e85450b85253e0669030928f1bb446a4943845a4c3a281c025128503762f6932700ea106c281838301ba49ba2c3ca9d0b0e4a3a4a2c273045a385c1f346b18c3e04744a28fa08c3f01e430f44b189624e1230fc5ed0836140c9478383001a04fc0cb40ab84e602aa258c4b10d62187a4a2c52711c5250e27989a1026524ee231858c926f1a94368437d86fa46a2498c11b1f65238e3808fb6867f2724371833e8ed320fc4298dd28e031da446d88e3023e1c0408d82d71fc51c06380806f12611c0607888db0e01045e40f8e5c818731340618116926b0ddc17b47698ed22374499c11f0d9124c611684630b1a24be419883f0ff524b614e80e6924f046c7f2492582363b4a48bc2f9244d243e487803e84ab09cc12a490f8fe220bc033490ba42a31bc2b985451699240e116930308c603023b4c81911c6047c48086c902361da41508f428ed3179c2a185890bce150c2b985410b5e3b74139876909a61ccc4d847698ed21124188888b16820bca480c1671b5d09561508254815719cc0558d9684ab0b3c42a82f906ba07cc900825491ff1ab436b44af895e1b5a47cc4bb00351b2608d8ffe81e7179c4d887ab0d9203ca2a8c5e70a8231a430c85511361173e2f385430a8216bc206800309761afc2e740f1803e03c2479c11b1fd523b608d8fd091c70334448c11b1fd920d639986a50385208e03982bb04d51cee51182f68d3747745be46998d26411234bc42f108d15fe2178d1120a110be45d869b0d3240a434b842f2082413c106905d0d3a406c2bf889110451a6e45d88f911761a4c106905d20b61bbc2179041209e1a7480d84570e76208a217d04f041a417434e901b11761a04348869520b640a4377842f206e20343ae8e7510823baa217d05d20b61bbc814869d106a0c444148459085d083682788bb041a1a6c82085d3939a2cf446185d28d3723e4349904720360e044e68099167a3024036831105f23d4477584db09561a6c2b9853f0a8615142e292ab085110be7a88e75103e1d74775420d8f7223cc80d88bb0cfa413c106842e90bb238c21c442fa0b6410481b86a11f4218b482c885d0cd223943ef91dd23da10bc775801710fe24bc7a8420da03622ec82788ed041923d681686e92055083681b885d0d421d7477588f911ce1a044068413041923b680d88f31176413c3af867d20b640dc35088ed0f3a00dc2a289090e360be447e8eeb11ea23e634a902891eb1a0447a88f9041923f63508273095604b247cc6a109b6104c44a838d0e5a1122479d04711e31a4c45d485d90ba416a476c8e523da1e7401b854512122ffc38d84a505f22efc0a948e38e1619d42ac8910805f00bc13742ab8556238618188df86360bca155c07303fe0aac17a47d188c64c0c9ac888a8d37136c3b4869b053a1f440f948d58826239a456c4631159232e375906291931f7c8ee892e918f133433748bfa3564c0a205c685081522ee49c819a8aff1d2c2bf48ad888a265c4478545241e36fc2a048a3a7e60c3a44fc41711271a2c8d4474b881e230c3a543c18cca19742fa83c08aff1a2c35192ed0afe38a23a1c6390e852246827905d20b21bac39d4823a0ba416473a86eb10191f3e3e7853e8b0f0c44411457f8b0e15fc23f86670be92206262843a90f328cc47d4873802e4752438c6f30dda4182437c0732375) (ReplayFast.packedGroup 6 0x295e2a185c10a8129561398ed892731a548d74105820a490a2a7c6d30a9e1c9a28fc69512711216378851e888719a422192a70a6612147104a53a002294608d9052949f1bc48a749838d3e260a31bc63703bd293608f88ba949704747fe4a498c2217ba523c103001e0172522c4d301cd009e01392c4948704747f94a41823e11aa426c0dd20891c868bf86ef2301198e75a86ef1d65125e331884d0dd6461a186c6f1092d0afe79286ef1e4d009e34a807509e60afc01381328447118c754404d861a1c82013c02701ce01341114a3f8d120a4c35b44f18be601d432f84f125e1196e32d86650b2e06fa51ec6370bdd1eb63d688e890fb01cc20e91bb06fe15bc0e28929120e063c2ec9405074e0f1c43e49ff93fe10ba51dc6eb0789266603b837f0ade24a44cc4a39883a2802504c463141128de07080e490f3104c140889510f10f16231879a80a310745008051078928d62ad8b6c94631f9c2174a1f80364a7a24ec42908921294269849c8153107405445c18ae6170230dc025083a01d400d800c80a310742f4805115450f1620e85e90153186c2a040518152069c50f80510b020f12517c0c90c3e404a516c11f203528ae37986f1216928a68d69302944f147414887768d631ac42174a258dda427a50ec6ed0de642ca50dc00707c90a5625d88c30f3e0a5250cc5590159284e5098ac483fb10cc0fe47958e661e4a009c4bb0d0e004c33a8795087d285e5c68506914b163c19588a48e031c0480a4a1589724272503ca0d213512e650384b894274c142608e3d26420a2c363c2790d8d280603a91ba8ea7104c22844b9a14610545004295852a34e2259c1e50266177c25984b90ea62db2508d229232e0f9a507c11f209d283608e8fb0941701ec8ff4a098b1a19ea503c11d1f692166167832b004a07149f9885892ef1f7c4bb4a05823a3eea3d6d2e90eed07b62b0868b03da1eb2496c0ef1259280e08d86ef1f7128068f3901a93ff046c7dd49fd80ea0f14399849e8997005c03584cb273d033e0e280ce837b134c0de49fb895635c24fcc11d1f851a663ee84410d3222ea4fbc27304b527d6889869f22f127ce0b890a28c2b01a43088615270101f6344864704120a1c03e49f1924e41024d9c9b3201927be08d8e5c93db0a9431849eb823640824f4c11b1f99279e377880c93cb1bbc8a649e3905a27864068e42932b1bbc4ca41d98d3e07624efc6ef1d590836471820c93bb046c21749db82363ef2314c2fb0c5127664db911093af26d483d47658eca444a4eac23d2425274e2558804938b1bbc4e249d18d2608024e7c11b1fb5272e08d900a938f046c7ee49c58dd245e20c9c19305ed1f5e2a187d70a7d270e114872e935f26bc7c986eb1f1d27068a586eb229d26ae37489aa937f0a1ca018044937b1a8434e9102936f1a7489149af8dd226ba4dac6a10d3a42124d9c6eb202126be3778f9093571bbc80749a9a042267e08d8fbe82ef0d740bb499d933a43c437790f2933b1bac37490f4933716fc04b49818d3a3f72438c4ab1301216e350869d218917e626985f88f5f12ac42d44218de210823cac5590f290b7601282dc87731a241dc40f381e631ba351c68b0d450126376804889cb12ec27243f18c620fc2309c65b0c25078634381e087e721c41f9464f8f5e0bd20f6c4b303d91486290864e8f7312b43dc481b8976206a331c7230cc5216e34e939c8673001419c4317862e216a287c2db0a1d035628b80d482e3079c0b845f98d3e17e243ac32b10e9266618783a504d9184e30980c70a81265637490b2932717642af474d8e560e322b2c11d1f5d147e37690b0837b47243a6404f8d2610640de84f7057a01cc15d80290daa039c135851f009e02742b249918dd242924b5c9c905e515f64bc8fb70afd045e08b8ed488173b7440f8e6482e315f40b888e3019215fc3dc896b081625544c8899310fe4a524c9c8e3019215fc20589269323046c49386a1201218b480386e91305102e4b580c911c615fc4c887130d42264c304811b0f724024374840b200d264e20e8171019215fc94a881f04161cda4c8c0c911c625542bf496b91c605c43f18dae92132da447445fd84e617f44c1471b823615fa205c6850f72107423a840b0f3a1514484855b0e36244417c8cc112d515f60b880c90afa20942bf457d8afa1b224c3c8b305b925ae17e879d0dc2060a311cf1f103e3aa22cccf09103e3a4a2c3c5990fc915f64b5857d02e2032408f89790afd15f62c380c902e2047c2bf892f0af9161e4c880c90b0e43f431186a1130e451a2c3c58712cd2646064895c92d71f8c0b846798cf225aa4c5c0710c01261e3788983a34623948d291ed0c19188e687838c8b0f12ac3118587254e38824c0cc770cf525f61b6934a92f321fc4af49778622215a16ec1c505b925be08e8e5a8a6722a48f191ab0a66112230bc6170ad125ae6b889698a6214dc8e64961823a3f82412d28f153a0d1c192882512bf0e0c54e8071038a4d2c1d39282925f4a3c54e8347064a2092311c8531066188a245c48b11fb08b449746f78dee400a0f8c31105ee0bcc1ae82f903e2469a3b1c4a527891c4e47e91f10b0d180620b92108b0f1a849ee88a1115647b43f0860c871b047c2bf43859cb6008c7e840a7870a01dc20e85eb2592029c3b1417192be03240b8857f11c6)))) (q (q (ReplayFast.packedGroup 6 0xba416d81050d6e1ad4267888110561df436b495390f2254c46a4aa395221782550ce6b0dd6399a3e9cf030fa52a7e37489c0910337642a1410580d200541468105047117863448015089e082c0108179052e32bc91e4473802a1a3c21c80210ab20c141808b83153e2a5431887390bc20a94239888095230ddc5484a9f8416131600a84c495373af43778eba95331ba43758ebe952f26bc43c8612952b08e414689d495271ba4375916695230c9417b4a8f864a2a361ba82f6951700443924a899e7a28e40e74a839d9216a47754a7f92c64622535d23d033929663ed8f408ad712ec2db87b1087e08ec2b547ad91623cf235ec4f30f59183e25d85b70f6210fc23f818d075916e642e910e8ad3499c3ce80370c2e054c9e081fb25c216e42b4860f0d7a4f42190c4bb064111b600c846c948f4a7c7cc4a2f80060f924c3c1c50052106415e84f7130d185e1538616944f03347e841f98c0a154c0fc47ad80f21eb424f4a0d823e3e9a367d00f1ff212ac36747ad896a1eb24dec33120ad101611c80010006071c4ab840525bd0a8e4de82a321f125de3ee9031209e03d477348f7a09e1a7473d4743853a25da13ec077086609f2394c65d0c6a1d0a089c0730a460d0c28b811284fb09bc13e826a811f118c74940498c8e05e417c82290b8e1a7c47b8467116219ec02491c71172221c991872f0e52023a311cf77103e3a8207ac4ab238603d219cc6231efd092e14380450672092a502c6890fb5280e06691329403443c3ed8f7c93ff0a3410249f5838a00940a341ad8d2206b24f9c2c1039a038a4ebc29d05820ac48fb8239045249a2262c68f099a0a5c0bc92bf0d6e025412440b180d2131405849c59e361bac78b49b5a2b61bac8ac47b38f661bcc3769178936714f452641bb80ee2c741bf829d04da09c40dd49ab8fce413a4a3c11f20b9235e535911d0dd6446241ecf230dd63c9a418c29d10ad1ece8b786eb22d51d968be86eb23011d4e7c186eb1f0d1d363ed8f748e030c9414946cf8b8e315a34dc02924dd192608f8f528c2b1bac37990a486f3105c94f427d84fa0de411c40d78d3a035a03ec00300f9184e4e28a7e8bf319241794505935626ca026c68d0099132e3368a26897b199c26544978eca27d2166c2cd092d116600e8a4688a3106c500442b801e18521f6c6670c250df628f906c850314141f641dd83ba235a106c11b0419026604c8f5681d7171c34f86f311ce23ac23387e10e6217e206bc6f310790266075809901ae0a0483e909106f7033429e8fb70d310a0604c80eb0a3e41b414089f321510a0604c80eb01ae4244066909b0d42147c836835f1062429a075c51f18f6035c2b2869308320bf4075419b8d1610aa075c28101ae066c075872b1c250a0606b819b212a03ac064908f20f21a844a3419b81d6032450680eb03360a04350845085030a041af8484850303ac064811f023a15fc947831108b23eaa075c37b01d6281450e869d0ea6239a075ca0d019a159406bc0992146285414080d70d9e04747dc866b0d423eaa06bc0d7142a0a0424186910f6a00dc9e893f91a1e03aa1bdc53d14590a0608e886b1f7504ee2e3828081af026428f813b0d360df409d851f01ae419c83884bd06f6047c687901286f70dec83944bda0d6047c51740d786fa04ec0648a15097a035c4eb87010d4242041bd908281af1a4406b47018cd642b21bec13b0132147c1be869b93e641b21bec4170276147c34d8a150d9e4194350866b06fa41ca367c4830e991a6e25e8a150d36121453286a120fd12f609d819b81921d3209dc0990a3e04ec0cd84b9117e12f2358c69f11a912f650e88e724321f8425e906b1ba641ea25ec8e70fc2486426d846720ea374c842419ba0da4294854907d0dd61a7c25e413b8972147c04c813b0d621a4429e811f03351ac685290a90dd614f425c909b276a405c2ebc4db23c512f646a907c827712e404c8a070276428c25e90ae835f14f422b416989de310a04cc7dd01322a0c83c853d0e010266541851f136a026406487b320c902664da8a830d6226d450a84db14b2029c99a809907022cf4134834707e21ef42eb8921070206bc18786430f4a4d3c36781688d63238c35847bd8f3a1e1c3de8820936b1d6450189b5142a14f4241869d13fd26d64da8a1494072a0c50a84830f2e2a2429e842f14063eec241853d13b92a2684286ef21052a1634e87969507147c3ac87dd1506425c542909911c61c02542c7dd20d21a7c20985bd14292a0e50a887920dd20c6209883090f31a8426d8878932b265485a86eb21612a067bc86ef1ef529fe8bb86eb22f51926324853e94fb1ba43cb4a7b86ba03f2476c8ed206129e61af916c94ef0a741294a4f8de6293a53ac21b1e9d29ce932910e94e33ad43758eb093032604537c69f0d423ff24c0c9811fa529b637986f11f2529ae37986ed224929a608e8fe694cf04747704267853a09c413349d7a0ee1a84335908c917f26d44eb869f21411d9624186a10ec917fe03c8256894722fc2ff84a294cb136c2994a63823a392a43dcdd110f517fe26985fe917f17a490b8b8e8bff22fc44145c198de170490a40c3818617fc6264a618d2a0802509ceb908c64522249c4db17f9016602c8492902f205c3428a1294bf005c2364a5d89764e1252dc11d1fd1296605387b30afd) (ReplayFast.packedGroup 6 0x1340b381450cf6235495391dd044600442d483b8844719ec8ee92a7078a1e6c11180f51c910a8e37586e914fd066620e868923521bd415184770331096e0088d568333051420e8689235201340748953033200440108301051e2a3c11c4199a34646947b78071004a02a40e2934b0bc61764469835d0b02096c120804104e2066223bc6f5153d0ee654180f51efd0e5637586e91e650b26256804c81d30c14704404d809a1f748238083009b013400c868f00420c0418280e90592013426f80e9809a0e5437e83b9209e03a481b88791ea10e560268019089e13fc02680190d1e00841808305087215642ae844f04160a3c11c83950cea090400f81b30b120c940a7439580321a3c01083050602113c1478239083a4bfc21c88090ab215743ee8479098609041ca8249033a1f0c35686d70796193a147c28f195d0ee602680190d1e0084180830508ee0ee4164c38105910ee602684770dfa03a408d8fd71fee21e47a140e980321a3c0108301060a10e42ac855d01d21b8426184e9147e0a961dc893481d30904152933309f21eec31880e9047111de0268019089e11dc27fc0190d1e1f74009860e88ef013423b84df80321a3c0108301060a113c20e828725fe381c04a86c104720dcc9b04477809a006422784df08ee013400c844f0d1e137c27f8497083a046c7ec91a9201a1414263c5cd0b7a47ac3f084c689ff046c7fc44df9396046c7fb811b1fae1a74375804d234620148d284c7894a086c13881f488f310ec71b818288ef046c80743958d1e006421c855d072a11e213ac4ab0d3a09ea026c04d0fba09d4823427b8aa61bac5ff404d809a0bac13a804d083a09ec00892cb101e282c82c904f20ba3d44216c6eb150909ee263827b009a10b413a841d20b21a348d487a684f71a2402684c7058a10b437a827b24160a1c23b9400898f1f7426382750f8e051402684df07da416226fd04f0dea1f5c2b984471116471c71c928d1d9d131e13a904088ef1b049fe427584ea020a123c545048d11ce16f865484eb09d4026811b07da401a22dc4631d6d0fb6184844c84eb013413a82eba4d60e0459e8301059310cc9b04275809a0bac20e801114160514164827512a90b2602682eb083a0044965811b1fce3cec3758a8505923f82175c145009a249c175811b04ba3fda175c2750fc6046c76e84ab1cca487426d8f4284eb046c76e84ab0ed6402a12ec399058a11344df830108650136026903712020136026880f00221f7420e825d05d609d482780f71e9a116c3ee85950d62413213ac7dd2076203c8248f9d0aa6051477385270d4212ac10c842912b617143138885254e150c2a08881234a30fc2d785fb07da31a4239875f0f1a17441ae88d1119e096c91488b5123e09d426f879909fe11dc62444738d42165433d42eb809a203c12e905904ba0134407841d2082131c2398fa110f21a840a280110aa62a0c2558bff0dd20bac82d44c7809a0974820880f00220514263904f002203dc2f085510dd641722a8c8d51ea1131e7758fa109561a842a98bff05d6131a239c45b209d0976026825d101e046c803445b8bce22042a892fe84bb013412e83eba4d60044548868900420c041b0c2390526275212ec04d0022051449392950236097434f900a84bb402c37586050cf623548e391dd1e8603d407b8ff683f31a4497f404d9b5e1f7412e904704ba1f74820804d0f8e416418482cf06c101360a2804d04ba410473a81f90dea4bd42a98883254e46ac66185730a8648543e785c5209e1a8410c86691dd90976041825d124e03bc08d8463083a401c34691a906c31e9c52b425d809a249c077811b03f3118c0a28edd03f21a842e08ff683f3118c1e2890b0dd2295c2e291e10f723fea077c11b1cc9013602690371202013602680ef0fba411a077c04d01071f74448404d84160fac38281f9009a21d4830404d88e60fac38281f90d3e0004465846300061df422d923506120c4419282f506ba0e1c1cf83a306c20134114855b042a379c37d8083107e213c2b980ef0fbe09740df9303053a291499a445ba0be116c1e248cb841639dc43ad23506120bd41e4838708061004415c39f04920d820fcc14503f2417434f8a3a83f339547208e7b0d3e1bac0fc879b11aa129425592630266413a382d04107d711cc0008003124e0fac08d877d0e0a1a7c537840d0f4e403a382c77d105648d434683090e0920ae733850507890fae08d83eb20151df62c7869110e90fae37583ea8e0b0c9417a838707460e6a239cdaf089e05143ee89f108e61c1482685950d3e23548d188e51e9a483c8e3845112ed1c163ee844f0e0a046c7f747058fba05141758a93099e0d8c34f87dd0cf623548d392a723ba0a7478a80f502362a247f444cf82363fca239c9f105d6113c23984cf1cee418482f84630d3e116c3cd44cf898e133c2f0c69f20b9133e3ee87c70f35131e22d88ca88e727c4175844f0236141408d900b07d71a7c1e28e6485d71ee451c875881d30ac417580e885d346cc2f592c9187e3104382423d87962a520a2c317083a05143f3814508e6005422781790c8e0a5c11e823f060a08e43e98a91083a207c99a87d70b121604192850d07d602d20a2c0150bc20ba494792ad028a4b22174c5e124d62a8c3ee8473002a113c105868902f2191c14b84c7247a)) (q (ReplayFast.packedGroup 6 0x13402f8049230201340f3869f010e03a4375936a810f0134043869f009a03a620f85a922f9021e29482cc80bf017c18b804880bf0124241804d01d20724501802300221a3c0f5846f02da378c043805f0b7608bc08a41c981d201340e49005063200443928048839303a40088049009a1a7c0e48fe309fe1a3c0f08a58839301340e480e90e1a1a7c0088049009a1a3c26f87b10976078422e843f03ea1d3446082710936134c222888f234a359c53a41c980922a2c074c049019a012402681c901d23f8a0e4c04d0392450c18c804900f20c820e4c04d00920724026804900f20c8489e41c9819e03a42a8913e81d31a2400c856a819f046c739404980923f5c08e836100930134024830901d208647fa8a6f089e48d417a8003002a0044188835d03924fec11482111e7e047c067421980924ef402480e9023a0c2402693b1089e000c008923505ea0c441ae81c927f608a41088f7d0236033e067904e81d30124164821901d209ec0e493fb20161a8491a831106120bd41ae82290422113c37985c7023e0a8c25593dd1142229c8e387310ef21e4412384288547004400a80031d823b3c067d339019d09ee0268ffe81d34ef40268fe30d420c242278003002248d417a83c9023e3e6c47080e9052608e49fd82db10c6033c79d4219823a01249de80490612082c2278011246a0bd41e488e104320e1c201882a8433113c470923506120bd41e4835d0622004400186a1009a03a411c81c927f608a416d8211019e3e020e4d23506120bd41e488e1052501260248219002a475402681c90f66178453788d51e7d072610c8015009209ec0e491d5023a0a8c8078f450de61a8400a8a048547047400a91d50dda1a84473802d08263d1a016c6ed0d4219ec45c854d0b8e119c99184d30ae64c5c22e802d08a908662fd804904f61a840e4811d04323b7c80786cf0de6476a129c35f20210866376854d11d64c5c4fd88b708ba3b842e38467005a48ec99141c984f60b24151404984f60b2410c85fb002a094c08e81c91fde3fcc37686890091072600a820b0c0a403c34481790c8e0a5c1828301051e092411c886b03923d12302c6a1002a1bb406b811f14ca110c33d8fa71e8e40443ef86890c8e0c044eb832b10ad094e3508015009a211408e8fdf1fce119c43584d31e76047c7cd91bd11d219fc14e89d70636094a0e4c0690206007416081c8843309ec16482190bf73fdc2f0c11d04f5086635082a3023a086476f900f0de627ea10cc6ed043227ec77042198a9a171c10c80d71dad0a8e08e8fe484f701347ff827b0546013408d891320a117468d48f248b8301c44c3427b85920a8c026827b1ffd165618092ae84f709ec026917c84f701349d88595009a17048c086eb04f6129400a8689052e1f6c3378f808b831d942d4c3791d5d1656026913c8393038c0e49242854701348b4804d05924ec47ff9181009a45f40268f21054644f22a8c6050236471c82292f5207d0de68ab87ed22790b261bc82c912cd0de61648361809a445a164c019089e0de41b082c9082e006402687b30d1e0474537811f0fb6413c34d8f3e85930de41b082c914b50de61b082c906f20064026835f059a0474347841712921a6c4588f4286f304747f986f300321a3c20b811f1f3a4a7c3d643618032113c02693b10592006434784170aa20d847fa8a01253e0de21b0c2c9009a15449d885951fd640141af85a906c2400a2dcc11b20891656164804d2762154400c868f082e16541bc85a9809a4ec400c84170d36006434787db1f0116563a6929f1099154602682cd06be26d227fd0050dd6400226fc04d07e7046c1f9449790fe393a164c019089e013416485b9009a0b2424b84c789ce0cf224bc2c90032105c0b38497098e3f74523886b1e71131e08e8497809a0b2446b80190d1e4ecc20b8a73253e3d921b0c4c71f3d0b261b0845b141e116c02683610f66006420b849714de4a7c1644497823a116e1b0804d22d10d861b08d2106c201347ff804d06f3046c82843618d420d8422d811d1e8600641bc445b809a0064350836106f23e021b0c0190d1e0662164c0190d1e1f6c495425b823a3d1a0ccc8c90ed10516763811d1d8101360a2804d01d206cc29e819883670e0c8d985eb25924b1c0c94199809a10540d981990fba4f0c884804d05920c2417a8375132603a40a2825a866b1a241b042c9809a05143ee82c922ba12b43ee8a930cf64a9c8ee91510fba03d478a42c98fba44aa111c0252696071455a41b38d1e006402680e9028a10e4963855d044606ca0ccc1990d1e006402680e9028a10e4963855d0592088e33a822302310b260cc81b38032013407481450d1e10e496380211a3a1a3c00c8021060210e42ae82230232130c0fa81b30525088e00c868f00420c0421c85590aba14ec2c4819304820dd4261829303e906ce0d98325029506660268415009a03a40a281990446447c4c981b5089e000c19a830904b60bd2111c223028a0c2402682f506ea264c074825b883a2384346823905261b8c9fd8a3f05b61344023865f0ce21b5a111c199092e0b2420e92ff228a051402682230c262a5c12d84790152171422d91e088f318bc79843b98602237a0ccc04d082a05140cc90fd13b23f5c784912322220a8e255827a83331a240cc82a304461a7c35091748447) (q (ReplayFast.packedGroup 6 0xdae1ca847886af00141268653062210bc4ca835686cb001412683230ca60c44217832706af001410587370e5d0c8e43f8322864f2a6454d4323931601c401280a9038a18dc2ec88d30a76160412084cb11661ff218cc98b00e2009405481c50c6e1764469853b0b02090402084e9099622cc2848523086e1b3433e86d085db0bb418bc8a512c50c2e2418301800a2852176c7b9000a03241268415058b0cac3294297800a186a117ce95045e2032125c273261e08b408d8aa0845f44b437591308433117429241fb802a06b4346828d27322a520fbc7e71e6905ae34e816a839714dc8f040ed805213dc07641bd80d6040c00e84f90395044e0e28112835b08fc185417d86aa080a0b4c5df02d105b6008824a82a70064437413f8a121b5a082c0f11d39021604280598d1e00540bc8297099a016426e4085852e231c262404d8fce3d4a023c069263100ee2e28a56800b013401d8689008e00141c082c5050e4d8417b83f5069210ca023c309008e20548938003089d011e184879d25c200dc9de8c830d120d941bb836b008e185c0a980850ad21d02023c32306ae05f2002c005062e011c002803b0c3e013426380050076187c18c8d2100762a441dc829324d608e437193fd00a612943448529019a187c02687190e0e08bc4268463243a10942698883110a4a9c8ca87f50cf6041417b8311042e09447ff905123723c82082c7810efe311c36b800305b60812029c2390dc628fa002c005008f0fac01d400586f20c6400281790452191c1808305052e005401d86890fca082c91e83fb0dc60b6c9fe86b7094a011c0298105141e1c4419386a1023e1cec350835d0efe411c50886d724c606f47a54053a51e0e0c0358311042a20fc8ee895d0d42123462b84d30b8a1b540cb8681027e0032023c03b0d1205e41058647247a1b8c16d87110fca01348b4804d02d9001601d8319009a00140d680030002011c18c803b000a06b410c868924d6000c9478a9d07060c4418d81fb03ee101437193fd0d6e1e8c68284a500a6065417685c5053a085c41f91dd18ae257210cc03b0002000c0268219008f49ac34487e515220ee4344823905261b8c9fe86b70f460a9c029804709a2059432f8597012e0ac40734219809a00ec344926b00064a3c54e838306220c6c0fd81f7080a1b8c9fe86b70f4634142528053032a0bb42e2829d042e20fc8ee8c5722d106b610c81ad141e0c6401d800504320c9c34486a1152249ac164823905261b8c10293fd147e08a416d80470dae1dfc39d41ad8432257401d8005064e4a3c18882c90d121a840d64327823a084210cc04d22d2013401d86890fca001418c816d8d4205b475741ad95220a4c10c40058d1246a434887b5000a0c9c1648293035a081499c854e863300ec344804d00320c6425d8115059231743d186310526206a18cc31906f301341514319863234841bc86a112ba0c621bcc68906321f941bc811d1fd90de601d80190d120c6408e89791e8606647fb43618d12165419a829306d60c143d283b08633013434487e508b6455a164c30110060bca151c967222d09ee00389cc84eb00544ff425395222a52123c35f1e2508be37b822f0dd22942117c11b20a908664e1820484231bc436f416da2fa45fc7ff86e906f100ee0b683ed0075083e1d7904e83eb1b24828416d80760a1c1ef8689039205b4a008431058a07ac0fa8203076a0d541a4864083eb1a2418084731c0d07ae1628287280207ac1e3416d8076084414381c9134e01340fa816d023e413c08e8fa71f463b3c34e85c7041d05b60b6904f1dd23e7c82b827520a508463448287002216541048305066a0dcc15c936083eb084408f821100760a1c0e4820b03ea1792108c04d00760a1c0e4821104161cd40fac689050e07d2108c689050e082c81f81f58ca206747038095247907ae180844c83c31b7438c41c986fe4c220b6c11b1fea400476d900509561daa067cff5010f3b6c4e99004807700ec4b3804d0076445a024c6ed0de6403a01dc049062e0124066803a80bf1bcc3788252807705b4067830900be012404381c91fce3fcc227923500220c447358463059e40442bb803b023e0a847d386bd1e8d072604380cf06121a34024869f089e004491a82f5079214a41cd886307460e1c35e8f4282db2054067c087019e004402f804901ee05b43928a0c82db1bcc34f88d51e85033e02480cd00be01240678019010e07248078fe71cd63fcc295816d2021072602f8087019e01247f680190d3e1bcc7f28003141239920b6c6890a51038635e81e50266073c30880e109e1033e02f80490836033c0b68087201e3f9c7358ff30a5607e4808416d80921a3c30741158876494c21f40cf8d12021c024805f08a21a7c37987db1e85021e08e805f8092017c2258423010e01348c0408780be203c02680490d3e017c184868d246a0bd443183c90a520e6c1d183870d7a3e0202fc049019a0124026805f010e401418c80491516017a043c04d00221a7c04384ff01ee23547a04087810e2a2c34f8011009a046c07b88d51e9d021e008804d0e4a0fca02fc05f0092013404389bd009a1a7c0b680cf1f3e04541b18075234e0a847a040cf809a16e4026869f14a21fb4067416d809a0fcc27f4087809a012402f8079010e045680284ff1cc63fac34f8a08810f) (ReplayFast.packedGroup 6 0x44f43798105050104ee52791410dde450a08cc41513e1045606f809f022a046409d4155a2ae1bcc8b0413b91aa106c002809910c60be416b868705021bbc37981548233001404c88630f3e05c41268005052a10540498653062219cc138881a822b04541588119000a02644c182d71d910466002809902e2096c002809902e21bcc37787531f0a1a2c2944115800a02640b8824d022a0a5400984150ca639445114115800a02640b882950d0e258c4d740df813e028c89a800501323dbc895817110f2037c534914281bf21e409d913c8147027c0518119000a02645b980df1fda005c20b800501320474426806b0fce3a7c25e822d12ca2844138835d0d0e133421f81150e2a380206fc17101be3fac7f98ed70de605ea06fc863023a0be406f8f1282333ddc46a8005013205c443182f90232297c0cc91650eb22a4a0ccc6ef0dd61d648b141198542489c0b880db04e639143a589c48147027c051811903322354158c005013205c412d4199823223540cc41f79b2e21ac52a413b89b604ea0ccc11903320ac47a08417000a02644068e4b023e07da158c199000a026420b880d023604741584199800a02644c181448233001404c817102320a0400b825b069604748b7868703310d2e802804906963ff2140c005013205c412d886305f2036c1398a671e4d096e12d8f868233105c002809902e21bcc3758281002e046443182a105f2489c1b193690236066482787e71d4d0d8e7fa84ff06971a2c0cc42b1892e1f9c7a742818dd61bbc3798417000a026408c886305f24da40aac0db04e6174208cc6f30dd61bbc20b8f8311263e12051c0a302aa235400b86870872297c26e845d0cf61f7c22385730d0e1ce42668687000a02640b883ad0dc204646c3842e8437046c51841558146055446a811682ab028c46a80a3000a02644c18ec8825f1d644d740a38146001404c8171022e21e48ba4117800a02640b88f8c81471a1c20b86ef23523e2c43c9172813f086c09783952256028c140817100ea07942798133022e009422881cf013e1ddc51b411782e20ac452781cf07920a7401891a3234a055420d811d022d0ac68a0817122861bbc20d81cf053a0ac4785881f1aee3a5a158c27318090a060518171049a0b3c1958855004a073c1ce836307960ac41a58238814744f44b0913d07e60a042268171149e0934051835980d2040c202834386860bda051c171149e451c5a1811f09a64104474829d168613642bb85c711ce19ec1ac861d0fc222e429c80a3199a33244574281a27a0fcc1f18281089b05c453442818b8e01fc233835909b205c4527867b1172203474d8c9f19460a0430e43e382e2293c2268f0f07c63a72226c171149e10ae4c189e088470b4c21581bd0bdd0fce89e8171049a1a4421182cf06562154012839d06c60d441f983f580d20fd2211c69102e20014167832b10aa0be41ae8423023e22a48d388bb235620c2211c6f301fa3c3a202c31107990d0e9a1834287eb040c1a143cd91521cbc8d591950452085c9ea829d08ba2cb21a1c2c1004a0d8c0ae83f485830b041e6834287eb0e1c11c82b11a910fce0b28af90b0a1d1a1cac005025e086c84380051c350d8e42585c9070d04be10d8395025e21fc1b143ed8de21bcc75f43638fb20d8a111c16504450ee60b8830d823a0c321b1c3630772262c1e7c00507190ee61b18417077225240b883a0877304741b1c363131607d21b1c41702e20e84383822d101a11ac15f8273197a046c1b19004874300940e283ce825f21fc1ca821b06160ee4097898b03bf0014516412f877204bc002857c825f00142b28005082e00940978fb7023a406c7dd8fb1038a2d0c32d84d30742077c2f743b9800a105c1dc901b131600940e28979079f196c1d086370bdd0f2601280e0825f001409743b9800a24c2176c2cf10aa0bb42cf4395913e086c1268005072a0ed40b882c4876b00141d8d01b000a3eda1cac00505db0b3c42a8025038a0e74451424b8c2a2874854421b84360bb4125839500a227c21d7c07513fa17541e74395872a05c420e83b1103e0ebc898912f13ce3a521d7c005075e0ec40d1c993083a207c03488e1004a071446985730b1216040b282410b92041c188877703460d0a1d8c3b506460ec21dac0050036107494f83b1800a0ebe493842e872b001425c80051f5a0e544ee8041804a107440f80691326071446985890b0209040838040872b00147d68379883a046c2178a1f064701c44c980a9038a178c51a810b803a0904085804084970c8c14a817104950d9678d86ef1e310c8e185862d0497297c18c8456845f425c377909884370bb420e80050436032411783230616092c40f83788497119400280c906460d94185422f8966086e176821b083a08bc40f824b02e20c8c1bcc1711e1a260c8a4422f849605c41918005045e20344f7842e845f05c41178005041613ac33d872f0e8647da1b2c005041613ac4f14323938211dc4f2424b800a422210dc2ed083a0c8c125881f0eda0014217821b06ca0dde08d8edd1306402a1b2c11b0a090d5e54991650dde458a10dc005085e2654002811b23461dcc47387e11f763ec41b188050436173425282710ef24df49d5424b800a0bb4191842f049605c408d80051f69092e0028323085e0934329831106ca21fc1ab88290496))))) (q (q (q (ReplayFast.packedGroup 6 0x14064841b103e04ac08e8eae825f01bc49d80050192106c40f812b023a1c1a08cc0350836207c08c8833107e04bc0d4c22d0ff504be00280c910b20fb43314119806a106c40f806f023104ae0958e62824b107c2c68eaf0de6284a08cc0050192049449d811902571bcc73540db800a032402480db000a0324166811d0ea603c416782a1122e0ac206dc0050192012400280c90836207c158822d10c220dc10a831105e60be438184a5026500d6095848b025e105400280c90eb2086c43182f9060e036c3e98271006a046c0d486ef01e239aa0d4c0f1035100d6037822b0dde00d473d422b80de06a401ac00f0069086e0788e4b02363932097c07f0836207c028848b083604ba0d4ce79023639a2097c40b023639d2095c1a90ed220fc00280c9025e0014064841b049a207c028865306220854116812a835303fc00280c9035207de4e5905c83531bac803811b20b104ae1768326818b027c07a80a9083604ac06281a905021bbc379935b22fd06a6244812d01fe001406487590352046c80581f18dde40220d4d05d0dde416a07fd2a70fbe01e42f485430a8215cc2a2849c818b031409680ff000a032409c41a3861a0afa09ccf210de63cb207fc0c5025a122c02880fe825b214c419860c81ff106c09640c58256031405dc051091601d437a841b02661634252846108be4a9c21485270fee02ec09682730bfa022c046822b01fe04a430388bd100104b61a18eea818b001406480c4824b049408e8118818b4a9c09984a508521bd42988721018a14a2095c12b000a0324126812d082a194c188813904e619cc09741398eb20daa096c2cd009204743a98255107904ae0938133094a13cc00e80050192093409c883f025610543298311042e0a740b9814305da14fc1b5854504e604b209cc133094a07943088075049a4a9c214854502560f8420a853f0ca6050c2c0810a825709341804127800a107c00d845081eb001425c80a9815203d4093812b101a23540d18139023a3cfc1e68e608347468c8d2852702e204747fe8ed903ee09cc4fb8259023e3cfc1ae829d209e01c40e2934b031e241c47481a9147904ae0b886f31495049e054809f01ea049c09588e502e245bc7fa89831e3a218475388d51efa04e41e6412b91aa0f1420e81710672260c8ba4127815203d404f812b22d2122c20e81710f72049c0d18ffd0dde3fea0d1c11b135504ae0b8812b2736068c78e412b8f7205c48b986ef22e9049e4ef8eaa81d312ac4b440a9813e03d405480e911ce104c09c81271ffe047c4fd853309a63d0c4549195042e0a74406812b00d2102c1e6800910a23952095c8e91d9d049e47291ed11ce104c33d87f70152047408d9051024e3e04790880d025504e647291ed03e104ae7578405072903a604f80f5015205c40748fff0de6402a074c09f01ea047407480a9025605c408d812520a2086c757800f0e423e0418e832b10aa0a8426d835d06ea04e44b58299094a043492f412b823a02a40b88379023641448c0824d0dde45fc0b88358824b08b4231897f084e0494095890e86f302a410dc17123021bbc790917f03470b3c42a82f914f5046642c8662815303a443c8713091604640d180a91e85068e07481190f36122c389887901522e8410d8ec88233122c3898879083a04642058f4282331c4c43c841d02e20de408c86850236068c729804d1d99068e43c86ef12c63e2a08cc0050232068a1bcc22d08c621844bf888b084e4b5c66141a3883e00141bc41198236068c21740e982e204641f180e907e63ffc5328f4701ae3d121f9c11d11ce104c7c040e982320f8c07483f313f63ffa1f9cfff023e14cc26988a9232a0014406840b0d0222ec1ca91c111d103a608c83e311ca47b433d87f7023a03a4790812784e612ac046812703e503a608c83e302360474828839506220f3407443e382e2012408e87648093012427f430185da0b32158ca710de61bb475e411990f21c4c08c83c50f3602a47648ba11e86086e20e8005043502a620e840b1152465433d87df083a001408d842f0152207c0128395038a0c4446982170ae60a746e340a99152465405483950b8a0c442ab91e282331c4c43c841d02e200143dc8505135e0dac40f8327045a118c456935909a6046c41b8909085d042640f8edc81eb027c07a8301000a042415881988213042408c8005013222a48ca8fb720360e541888217053a23a4269853321450e5633d87df14ee215a1acc32b10aa21649a183f482330424002811886970c8c00d4119883a0f148e984ab06950426002824d06b2042408c43598d0a00144b190ad0dde42ba07ac005013e03d4503809f072a03d40cc824d000a0f8c1ac841f0aea219c1f94359800a107c2ba844d06b20262226d31708c6162a1f9cef31dea110c77743e3800a0bb404c439581ea00140cc824a86c712144c890a683d33bbc3768ef281eb001420e8a1503d219ec1e292a723ba03d41a5c0991d02207c77841e9800a07a21a1c11b081507a612681e90563238c8f3842e83d3026417689948333001404c8fb7104a406a084c0051f6e406c687809900e20c74167832b10aa21641a1830706ea042411c41199456446a082ca252135037e1508d9703d247da04fc09f022a037c46a8f6e81bf027c06f81151ede0464002809902e20a8443182f9244e) (ReplayFast.packedGroup 6 0x3f9408e913c81bf3efc08e90ca818b1a547e38695015102ae91990d6815304748714069826613cc0f282bb10461e0c47f40519b861282026c11d1f9900d608e8e58805b0134028804b00d200d406680ff11aa1064002802d0152008c41c811f11e102a607f811d101a392a016c0ff005a04744fd8f3e805b1a4c0b884191d9a3b140168106806b012c06680a900d20134028804b006a239c3f081710fba106400280ab0542037c9138eaf004620e434c87ff230102ae3ee8f80806b1f74055803500461a4c0628d9704e63c82062c7dd1d8e21c47be40ab91ce483400280671bb6037c1c740a9809a02a40254069809a01440258069018a02aa06dc11d1cd5031620c881f01fe19ec95384190d260af422e8887023a203408240ab809601a40268051137602a415e845d0cf64a9c3ee880d1cc638e406d40a982e21f741af878b059901a6025804d00a202a406680690b0e04744fd8ff680d305c403440a9809a014405488e70fc24834306804b090e1f92054c04b135a012c014804d02e21f7422080a9025a1a4c434916f0dde29e2034c5310de61bc4055812d01d24a9c2148069094a13b2034c35f22f50146026804b00a2045c07580690046106441c86dc80d303ac0628069023a3cec6bd8e5c80d303ac06280690fba04740f08e5d038a08b48fb829d01d903ae07a887301fe0474075800504160a7a075c8e7241a04740b891f703de0a8412780cd1e8e3cfc34980ea822f0144026804b022e04644e8812504e6365c7b7412593a2047476a411993a2031208bc04b009a01444e8811704e62414062c1710fba031208bc11713a2106415e84f708e2047c16e8ee4822f274408b822d0bfa27440b88f0f0de610aa08bc00502e2082c74e8e430de613ac416410785fa3b2a082c2fd1ccd03fe1af83b881ef047473240518096014402640f588de1372062c35f0275014606280510d2605c43ee824d227a008c20c8839000a082c0cd8b6b0ca604f448a8709021a204a062c69302e21f7420c820b01ea274474b8f95045a031207ac0510fba21cc89e40c5818a47da028c0510fba44f434987a881b71a4c3ee841905fa3ac2028c0510fba1a4c06d822d04023c2c3e48f6c81b71f7475740518fba0af4028846f2279031617e884480a301443ee822d018a20b479040c5845a05c42fe80ab8fba04e2054c247034501463ee80cd000a398c08d85c10d31013602580cd009a001404c804b08321a4c15e845d00a202a417e841f1c664c5a054c41f000a02643498419015602a440f82fd01320af461385b10fba092c1b18453090102ae34987dd08320bf408240a98d26106417e800501320af422e87dd039607a2028c04b009a014400280990832047c80d869b002e386a028c0050132047c2e0901a809b012c00287dd2145012e026804b003a0144055841b0152047408f8f9d0fce203472f40ab80a20134025801d101a02a40558e9f001e203446a8e9f01ee3dd2054c1711e2a260c8b04051813e0074025804d0152014440688d5023e047437f829d1f3a397c79e806b0177040c6a440518a4e0142054c01d0096013405480ab22ad02a604f801d00960134054805182e202ec0288f1081773c544fd898322b502a605480ab883a203446a8622815305c478a875d00a3260c8aa404d803a0014849404b803a012c028804c8117290c8ad405182e20552026c00521221bcc37886ed2132425c84a832b059e1ed4348870f0e89012e00e809f009605c420e8005009a0144045875915020a8443182f9244e02a407887e70175022e232841d103e05c400287b9015208b404580ab0177031421740ab804a2384034841d103e264c0e288d30b0216241208165020e17246a48311053a08543bd883b05f246940bb82f481533a943778ea280a305c40288759150202ac1b24051815201340b88051062e02ec062c11b1fe61bbc7f840bba0961bbc82640a982e21ee41b28713011745543779152809b05c41ab875902e2093400282ed06ad012e00e800506163ebc08d901b11c61ee411740359c9e05ec723401d806a03d4054809f003a0014064804a803b007404f80f5006a02a40268465101a19ec3fb8005019204cc2528bff011609cc4c1808d0252402a045c41b1e420474205404d88ca02ec33d401d813e03d401a80050152032400e804b809a022c025880d11aa086a045c04d000a03241e288d5043623541bb811713063b0a026c04d0cf603fc46a880d011603c4531408b8836195a026c67b01fe0014064804b91aa3e0408e814513063d1a00ec09f01ea00d405484650096049c00e80752346469433d87f709e604cc2528bff009a09cc045892d04b101369028d6a809711944549195000a0934064867b01fe194c1888217053a01d495383e1009a03dc00e81e509e604cc2ea80e702e6129428e82410096050c176831b026e170a026c075000a0324279804d0ee24c4409f404d80ea13cc34887710a121b5201ac09f01ea001405480c9018a00d408c804d024a036c37987690c91036e06d804d024a1da40954125800a032409286f3128d049603780f112761c1a026c0db000a032420d8167024a20cc3b4812b0de629b402682cf2602394a095c0050192106c7c386ef26b63e12092c06f127603c403780050192049208cc09f015203d40628035023204bc419883f0352)) (q (ReplayFast.packedGroup 6 0x8140d4809b0525023e13b808f00ee000c4018079000a4a3c07640ab86a20d54103408f800a023c11b834f069202ac9498a9d01d907ae874869d21b902ae30f80aa83d342dc34f90d283b342fc34f90ee81bf43a434f90bc8157023c0088237000a0c841a48355019a02ac09f869f21a607647e640ab819a0c844fa800507be0a1c9d48147029a09b42bd809109a60efc1dd8581094a037c008921d0155023e0028139011e0c8413b8011027e1a7c30f90d31f9a03340ecd0db094607a20a0c41b002200c4066809f05fa11ec2b68fc90c961d9c5e2413f9f7a42dc00880cd2172128c9ec408f8272001409f808f01db216c0ec90ba811f00440028139027e07ac07681bb083a1f7496491b30ae605042a2800d0032023c35090d5169a4322047c011006242e485b808f177907de7e186a11f7903b64fc86a101d907ae0bc84010706255a0ddd3bb217905b647482b31a9104fe015831f0d2a089209cc287039104be267904c81a306ec008407d800a04fa00fc3f9003e07aa008c0d100fa00440b6812f003e14f409c41eb863605740a6927d028d07a608e90e8827307a409c815d0636015c1b9863283d309bc075801f02ba0c6c32041e5827203ae136826f051210ca008c0eb0022034429e88f7023607a203ec0eb01a201dc03e857f03ca1a744aa41e581a201dc00881f6839f3c6c3ee8f2681df046c9d2407d81a201dc039800301d60a1c344807d257e03bc0e7936081df03ac00280ef01a201cc03b807d073a1a240018287257e0dcc19a40ef8a3e03ac00881e51d0d03ae075881701a103ae077851f01d60344083c11f023a041a077c51f01de03ac87141d5809a43a2077c0d1082a03ac28f80ef00ca049c73740ef81a207ac09740eb81a20014077812f03aa07fc0758ffe83ff0014068812f01de075408d811d0a7a41420eac81700cb01ec0b487950cda07541cc858301b2019207bc4bb0ab21ff2077c0f71d5e10540778e7483eb0c6c872412f81a204bc28180d1025e032603980c900d107a600893ae83cb1a74747412f825e004409ed00b0d3a3fda097c0d1181204861bf871a81930f8406483af06360b52064c0c903fe0a241e38410819350041a28430808b0014064401181a22064008812101a20a1c34492bf00062732008c0450242034409e8011025e0a1c344936100060814156824880230044143868926c208240e7c305086504f61c080d0808b04840688285008a073c09e8282839f09dc090404581a2048400181cf046e01120e7c0d102420a1409e9361056a034209ec36f13490486068813f024104be8cf81fd07f62262090c0d1027a04ba063c0c7187e1502063c5410a8631040634081810204845f8413d8702273417b82f5068e000c604827b0a3e248413488f3139a0e0413483f100161cac92c87bd12420bdc17a8347061e04f414486430f4a4d3c36586c504021ae461b8546825f034428f872b0afe049e08d8e5881a303440978126825705c400284410132032400e88250e35049e092812b024e072e20a8dae8257049c0959116824f049434f8127038b1a7c805869f0236417420a869f2301026e04d82208353200c196829281a3147c85f80d10335068e50c853e83371a8486f4199a09e03ce08d8fc281a342fc34f80d1033203cc8748415205d066685f80d10d3e0134079c61f2051034608f90bf0d3e034407981991d1e004c86941998dfa267a079c1732195034606b90bf01a21a7c4f440d1883e106c50d8c6f145e236c46e83e5242a179c2d780f30cfa20d44d887ab09c603443d187850f1a1b0c35c8811073e1c74170819881e746bc0798495019a107c8d780f30a32179c5178a1b096a1ccc3dd878f0f0a1aa436b83cb0db60b0c16d819980c23a2a0bdc0cd0d5d05ce04f820082d7407c08f90bc8287276c80f40ff8a8a153401b90c081db04747de40c584c204748c240a382d6495c883409f814604740628005013e032407680ff201503b607680a2813f050c06280a30d261a443408173013d00760028fb11f561a8400e409f800a107c08f809f0132066480d80710c0205de43f83a0813f05c40bb8fdd1ffa1a8404f417781fe3f5a0b9c0eb0145055633e93c882933f040a2c11b2045028e34a90e30146001406481488147001485186930286107c0b881452766028c88b4143818a02a40a181710293460407f9117028b14f40fa41438152031409bc0052145046608e8a26815304640628005026e02a409fc1710fc60262054c0c5023204dc29e89470152031408c81370d3a047c082904e82730d9c1b981fc826f04ac097c00502e2032483f86a1213904964ec86a1024904ae4b3869f024f0474805412593b21a7c8ba4119818a00b408e80ec822f001483c81712219041e29e8f96820b01ec403836706e623840fe40e9a04e035e08d8fc480d30aec6048069039d02a634986910d2a02a407a800501d2041480390091ffe3fb47da852b02e2399480580d701e23fda082c105023a45f2082c6910cfa154c0838171059a04748bf9181020a45a42de869d241a18a45ff876324d9041640b8104820f00140a440f59246438a054c69501ea00147e3869501ea001405440f5818a03d408e90a302e2460408d90510a7a041688b80ff8d3e00b207acfff1f6a1a4410881711dba402c4c180ed9fae03ae29e894881d3) (q (ReplayFast.packedGroup 6 0x25c01581e9000a026400084a10baa138c20d80c30a7e076c2ad8311072203fc17c82f504f23c343538273012343fc17d8fce8117014406c8792811312ec3f582570f2600042c0899b01ed014602280430112127c02884e30cca2e3404580cd0d0e141a045c04300f20782044c079008612ec0f0407980f2022402280430a3e01dc0668133093e134c008808b000a026405c8571023a1f4404840b98086011434f89470389022e06f816b023a1a7c7e640898a3e01e409980890f26160425085d5093e138c2778011008600c4061800101b2025a044c0790a4e011403b80cd0266010c04580b9011223b205cc0790f26160424f84d301720042045c07900861e4c2c0849f09a60044002808b01734b4c93b408b819a022a03cc011083e01dc02280430062130403c83c9004e28e400d80a9800a050c04dc69f13d240ba03cc079019a01dc022804311da1a7c09740898132147c008869f1ef6073c826808921b50246883869f22b501e603c804500ee010c25f84a5002200c449d8463243a20fc21284d31106311c8d584470ae6024404f85f30cba18e431d80a90db21b4414e82df0d5a06fc01580df0172084c11680988123004402284a5243a134c2318077084a220c8d584470ae601e404880c50d2a034404c81d9038a026a068c04500ee00140ec40c58152482a05cc80b26fe309410240a98cfa24da048cc47096a177c021804518d6024433e86a50daa1d6436640918766177c4b19311030a14fa03cc41f0a4e02a403b8043097e12940088045006201e4231921d084a134c08f8883188e422c3f885f30cba18e431d86d90da20b7c35686a5037e0004015880b26fe08140a5809902a200fc116902880f3033408f894f0d3e413203bc07b00ee0c6c0f2407780ee010c048807880ef02e403b80430a3e211c05ec11f01ad02e600880310a0601ec03c800104ae010c04881e080ef0044018850300ee026403d85f1019a010c49d9047008601ec06680110062140c03c8077013217c449d80dd012301ec0b48795011f16040ed407980ee00440188503102e033403d804325ca01e420880eb0c82058400d8687097634e42718a17077d01e604792e5002200c4281881700ee02e427180bd077602440a3814f0b6a135c1d982cf00f102f6008803111f102e612f925b18861ab4257408fa5ca01dc0088031102e01ec135808f003501de00880310a0601ec021868907be0a1c135826d057202e403b92c10af501de0a3814f00ee4b6205cc2870d12004401882ef2672080a03bc35102f901360158ceb04ca08e418f804c808b011402180770fba1bf463789510a8a134c28f8fc713d6004493b808b82f6408a03bc51f008a010c03b80e880f3027c066814f028e16d42cb81c30d5a1afa03bc043008a2432026c69504ca08d411240438116004401880c5009a4e140f180790bda4e1c03b84b114ba16ac022851f003619340c88043032a04d41b880b90281013606289a301a2004428f804d045a0762026c0c5019a004406880790a3e022c13881ef105e20cc8ca81190d3e02f41f390db1276434c25d8567009902f60458271002203440f7882f232a20cc06280cd017a01e428f8f7b1eba24ec10a8f730622044a08cc08b04e2004406881ef1066031406680bd00f2147c08c8f591ec203fc49d831102263d7a08cc08b04e2004406881ef1066031406680790a3e046485c893b216e12ec2b38fbd023a037a08cc08b04e203440f780bd018a03fc1888113024a130408c4125818a02f4045827101a203fc1888113002207bc4179195042620cc3fb87f12356033428f8125094a338478289031df1049606280bd011609c406880ff0622044c0f781198ace03342ed882f232a1fc48d5801112060464883411380f234e425d8c530bfe138c2ee8001077e33743fe8407030102f605e80c481ff250c00840d1818a01dc05e8098818b01dc07f80990116031445f801100620e0c548892f0ea2034207fc0c501fe05c409240d180e205b41718d48818b03fc0688077018a026207fc0770a3e03fc04c906b0d42031483240ff80ee147c0458271033614f407690bb153a0e0c4718a9112520be404f90bd053207cc1008ef7106642dc95380ff17e90316045828b002200c415d81128137004449d8463107e109444191ab0fe2240c7b3408b8392026c20a82a301361054066861f0d3e022c34f809b082a147c30f81d50d3e026c20a801100ee02f404c861f018a251412d40c580ee026c05e80990d3e106c20a809f05fa187c03c825b002208b434f83e7107e20dc49d91ed018a452416b8ee0817b004401884650d79026e0e480770136026441288be813702f40b8809a817b0724092409b839232c40cd90be811f1a1c25d80bd1a7101de03b802b011e0994675823906520da418282f080ef01dc002809b064204e409f8077013604e4008861f019a0014190869f21a6436c251804d809a037a04dc08f01360db413e409b800a026c35090be8137001486f4077800a01dc03c809b03ee03b4035926b036604740dd4187813e1a0a04dc00b0d12026c0c3821d0d05061e04d800300ee01e4003808f0d1206a40a38189030e071c149823504120ea435a8695044e1b143c481248353026c0358079000e000c0478689002200c40b2843d0b6a053c0e386b28137001c001808f0d12) (ReplayFast.packedGroup 6 0x22ec08f806f08361a04008809111750186037841b0d02004445d807900c20246000802d083a210a03cc00b001e0dcc1b38239021a09fc921407586a20d3c22c406f88361a04008806f1175011e1d3804680df107428f80bc80c3106c34080111499013e004800b07a20f4c07140118022013c08e851f1f8d013e20e851f21c6004600080610a7a107420b84190836001c0168011009e3d8c7b08f651ebe3dac21082cf1ed1013e29e806f000214f4016841d222e000429e804f005a21ac891404f800200b420d91108023000401680610a7a106c02780112222136c037c001005a0242027c0010a7a00b40308007083a106420d804f1ec63d847b28f6b0de614ca027c0010a7a00b420d9111000200b429e841d0832022c00080610a7a00b4003804f083a002c340800f00de1b6436a8079094a477c03a8a65222d01d646b80750f9901e6000841d00120ffc611845d11ae1f349bc80758f822722037c00100c214f40168007083a106420d868100de12942888d51184613ec2b987cd0f7e4fe2037c41908360184413806f000e19fc005800f016602dc087810d01aa069c61a819706ea272404986ba80df000417c853d005a375403080070132107420b827100ea01e403780910bb6000426d81f3094e12a4417883323da46ac8ee88e511f6111424887cd0b3a14d4312872310f5024620e8419011724cc883406f8002001c016827100ea01e420e841900de136c88681f30cc2028a037c001005a09c4003806f00e901e60008007083a3d949778f6a80eb000420e841b221e4bbc88a406f800209c407c848c80c3013c00580ba809f14f420e851f0016106c0278061081224a41618383084649fc027851f0a7a102416181bd1252002c0d3817f0216058c22c850f247d0186027853d0a3e003c03082c304720da40d28751008d018600484170832002c00782db021a0b6402e8061016616fc28c404f87a22a32026c3411a2a056c1f48848808b000433d4043800222a2015c09f043d009e013851f1eb5009e008853d1b690046000802d1ecd001e0028171013100060218007005600142bf811b0056013434e8027009e01140028099000200443ee8fe709163fca026c027000e00ac02280050132000400887dd009a3f842458fe8809b00ac002800700861c6a015c51f000e010c0cc851f008a1a7402689e900550116013841d008a00040088031104621bc143828b00350136013851f000200443ee8045009a3efc7e08f3709b6487425589211da1013602280070086046c175857e804f147c021804d009e03a40268045049a001c021811f023a009a028c545006e3f22026c51f009a014408f802a80a3001c02183ce809b147c003804303d60014026857f0d3a0cc2026c04d000e010c107404d800e010c5074045800e010c026904f0236147c028800714de01140fb4051800e013402187c4809b010c350869d009a1f74028806f00ea01dc08d812b203d01de08b90b880eb01bc02886a1000e01147de406f8d4226da028c04d055e24e2026c6a10086139c3508043067900ce3aa835a804f3e5c7cc857f009a0dbc013400180021324261803302e624442c081a2809f001c02180050afe046c022c171000a3ec4350807d1f5500ce0198005008a046c003813c808b001c021857e8067147c00393a5023600ae0038043209e1a748174027856a4d82000c02700021a1c21f8003139a00040138c7f0a3e001c021857f006600ac83586a120c900ce0b880448003009c63f8007008615fc000811b130100060138c7f0a3e001c021857f0d0e10fc00b87fd0a42000404c803301dd0006343843f0002000c3fe8c090576013c411839f0582039c0fe851306363374069403380221a1c013843f000617c43ef80070086009c63f857f0ffa117408d811f0066083c3ee853f238a3fa2019c69d13a2401448c8ff2804f001c02180510066009c20b80070f6e0c4c07640518afe147c0198027000e03ba019c4170066027c90440338ab21c2c48882010d0e009c37081830d6e00cc003804303ce15fc10086950ba60112019c2010d2a001c0218033209e404c3508287203d00ce370868712c6080434a865f00661a84028809920ca13a460482bb00b61b5a028c007050e011608d81f68067001c0794027800a009c0b8802b942a00140b88099000e010c2bf86a102361f8c7d540278402027c3438561075a15642ae87dd002200c4370847f04820e5c2c480010372150a003c011006201140138003000e12ec2d285b7072e033423f84bb0cce197c0c6851309ca0a544a54007819a147c0228077008602a40228043000e026c03b80430285001e0138075013201dc0218007017200441168fd70236253c7a4846311fa1f4443087f3106e0302003c04303c213840158733004e01d404c802b00de001c03b804500860044018847b048a4cd40fa81651096051c188839101fe0be413882f5070e100c40e83a3022200cc35d8251012100ae0138075000e010c32e87ca804f01dc0228011006201e401580250266009c23280e109760a5c0f4402b80a2022c25a80c30766160429f804300a2030c2ef808b098212d41d98581008a022403b80790b76025c01581e9000a02640ed831101fe3c3413990fc81871034028408b802200c4022807700f2010c02880890f26160424f84ef0116)))) (q (q (ReplayFast.packedGroup 6 0x9c403980150c023efc8338071013643aa038d26d23da01c4048409b802a01cc3008fbf008e046c191902080e31bac3f190ee802b107404d8f5b104609c4027807101363d6c411804f21be118c00a828b1dfd01c67458a21008e437c77f8fc720de12ac03883ef0ff243ac8dc8323085d029637790ec8137013c86f80d1009e437c26d80d3083a026c255853d03a6269c4208127085d026e052816f0ced02563dc90d0810b03242814079808e3c02032c0c900c9013e03c851f009e268c074404f820a013a001c003135102062ad871f0b6614fa027c0810a3e01ec1f290ef21d61bac12e84b9009e0be446f81e48103147c875808100f60f9487786eb04e2021425284b5012e151429f85410b0224fa042c3bb24b601ec13586c704d9020628f80031f7e147c20a89ea80f3147c08f811d13463e5a038c4ab115622248e180a2803b110400e40518d120a3a00bc017016100ae025802a80771bb40624015807602fa007c37d0fba41a2005c0190d0e02543568a6b0411001e00382010d2a0212003ca9d251e0d1c17c861f07061d7c0b380b9002a1a14344856d061e147c0ba8403074e0e9400582430b8a01c403f806b001e1ae425280550a16001c86f805121d601e404d81a109d62bba007c06b07061a9405b80b5001e142c23e4071953a4a3c1a380150d121a1418783a5074e02e428f856d0706121c07286a5010201c42854081800e0aa4028808081cb02e400a86890a3e002c54e928f068e1a141878175074a1cac30f86b9054e0a444af881d01c9005605c8a9d251e0d1c395861f0706005400581750f0e0f5407680f3074a098c172830f2782185c01b40f38d761ad428d919281db4a3c1c18a9d068e00540ba878707aa02e402a8a9d251e0d1c14c806b013e24bc19f926719160c3a03cc0790136432c45088d9023a1e847df4015800a02e465880f4801702e454e928f068e0e0c5c4878f0f1a18c41f887a30f4a0c3c3448293001606d4035801502f2065c39382db05ce067c322861f0fca039449784fa80170e0c0ca800b030d02e61c189b905d102160b988e324d602140d9406f823623d202cc68712c6012c8758f5b0d0e01bc38580d5023640b496485eb11c62a741c18059280a064a037c96301aa3f2a025c06f009607b429e80f2809701bc025875f052a06ba037c51f052a03e414a80f300de03b4181830714be1d2c2b0853f0172009c2c0822281f3437c000911080df0a542b087dd01de01bc079c5610a8214fc31a874b00961d7c3ee84570d4617d41e0823a80df36542b0854114be03b41839347118614fc03791b705ed01be2b0853f0d164e5c3c880ed06060be42a085c508da297c3a5804b081e1f741ae82ef03164f842c18437094a03cc037891b23ba01e2079c75f0dde08bc1b280fd221503be86f8001220903b62b0853f0d161c7c17985b3069a1cfc3ad404b8a3e18b402590ee81d7473c03a404b8c5a1d3c3ee804b052a115c29e912281cb027c36a40e38dae0b4436a40e1a3da0242001c6fd000500b62a686ed012d0006000802c81bf000408a40dd800204b2025c0010095036600085d681ab000453e40d3800222b2068c0010f2d03160008442818700044fb40c1800227ea05fc00123c102ee000866a817300042d140b380024c5a057c0010eb902ae000880c8153000430440a58002495a051c00127b90286000861c813700048e6409780022ffa049c00111cd024600088e4811300048d140798002123a03ac001092101be000877880bb000412c400980122102009c0011451000e25d856700260a5434387dd0c1e04cc001808880af3f1c08d902880ab00243f3404f80022232026c0010789011e004881e8023003c0068009801e01fc018867f082e002420e851f0022079c0028047047e02ac95d81ad255e017405080a50ada3f241a98959129a26144b8898f0c1616b4091804c808f19fc0088159000a107428f84170016003c0188075009e07ec13a828d152a02440238209071220741d387570ada3f24057897512f625cc4c78055076e0b1c080894c809f01d4340804f00ae071c0e883d707b601e436c405780ea107420c809300ae01d40278681064a0bdc04b86d880af01d4027933d064a4cda027c103039a013c99b806f0b6a015a03ac009001601d408189f3008f004433f800f051a2a54023820880eb026c008841d0cfe002c20d8681001e028c05481fb051a2a540488209074e01d43948a49016d02a620c841b0d020cbc3e087490db21b4c0eb85148123004433f800f051a495454a40758146026c0088005083a147c33f800b0836003c04881fb051a2a5410483a700e90246340832f0f821d241ee86d9038e0242051c09b0022001420e851f1eb619fc0ac800b08361a0440e8097152a0f641eb832f0e92164c0518197012240944c4896d017e2504286817881471074005841b05a617bc0d3818e8137004433f926b04a5025e33f801102b2147c40e823c80eb065403a409387aa024c99b815f112d024e1ed83d500ad01e620c800b0836003c03c40918832002c20d800f0b2601e627d86670a2e14445cb4075a04a107420b8fc90ada2632037c41d0012106400580e5266e18f42cb4061800236a2017c00111dd0046008802f003e0c6c03a82f2805f002c03082f705ea0c94037802f04d901be20d86810022) (ReplayFast.packedGroup 6 0x344013800721de006c4c1801d0632046c34b404d8096003c0008efe8097000c00780010016012c28f90df01a221fc013404b8082003c000851f2199000e020851f082a003c00080028083010420a800f0002147c02b40418082003c000851f21bd010600780010016001c057851f21de3bfc0268a85012a3a2a007c51f001d00de003801b095a0b12007c00f003642fa007c00700361074007803726b6017a01bc01b001e012c87e8037015e072c88840378036001483f800f0016012c87e848b083a16640138fd701a2046c029400f8036001c891800520fe002c20e911f0dd602ac749800f00b63c22007c01b001e44840039123223e1bac01b8dae801f0cac020807f0016001400d841d001e41fc05480ab127a016e2cc802701a203c4888400f800e006c0074053a06e10548884041800e006c020800f801e017a020c01b1e12003c8908037003636ba01bc01b000a41fc005841522220094057911f21fa0354055802713163a4a007c58f0bf1002e00580010fba006c884400b8a3e0102003c0370d0e002c00385270b9e15fc20f801b0fba147c02d805320f2037c007405382360072020c7dd21b1007600e8fa8801700dc3858687000e006421c80410ab2002c1b0867513d9002e01b8019059249ac34384390ab2002c05684c30dc210ec02985130549002e01b805d00320b249358687087214ec318829300a608e40ce84c30c42002c1e182db0c7e1b5a02eca61006f107402e831300ba00dc02ac41d03f100de02e806500e2107497f8005000e01dc01b90eb00aa01bc25284ab21be179c063815480df43ac2a9806f012d01de02e8005000e01dc87593bd03a501de038805d00ca001400387dd00aa051402e800500ca01c402a86f5000e01bc032805d000a01c402a8007009a046c73740558fba3f0472c80551f9501c61f5805c80cb01740028007083a4bfc34a89a880bb016c02e801b000241fa02ec05b0a3e41ba02dc1710a3e001c81481710a3e4ada01bc475146a244432f8025006e156c3ce841d05fa179c399815480ab1ba4026404183620eac912402d84e60172012c04b0f722384012868d246a4ef4407844b06120c9417a8081005a0e6c11886190746016c12082390dca0a4c02993fb0bee4ce436b402da666162446940258a3e0094016804b219900b6025851f004a015400d802d0f7200040b890f922023f3c88186ef01a20104013405580361f7487b8001218d009628f87dd004a015400090d880ab006c3ee80ef0f723f448859079217201dc37780ab015e3a4402a8f04804b147c01280710036019404c801d0083010438d406580e2019400d87b902e2020c013805f01a1020e038848b00ca006c3dc80410afe020c0478925008e2312047c01b13a61bbc4e7408382e2006c4e3407180ca006c28f87b921be3ef486180710dde083486240718036013406880af1d06009c0238ef680cb147c3dc800121be01942bf851f00024ada032c0010a3e001c8778041004e029406840418096107494f80410695017e89186ef224100b6833800120ed009607c801b805a009c1558025005a009c006801b0906001404d4025804a401a016c05f0106006c01680d080bf0034002801b09061c6c006808300364a5c188807100be4864047405f8ade0be404180650036488c038402d801a01940b8801b0906402c3dc81f0804b006c0328083016e03440138073012247b402291dd001a001424180b50afe02ac02f8171083a1ee4437811b01722ff4269802500e61bd4006817110460aec60482710a46481c073837303de07cc071809d03fa08a417c85090636057401640b99cd618047f3405f80be02de37486eb001a001400d8483016a15fc03281710f72046c808405f801a020c032801b000a120c05a857f0dea034408d8027016e1ee402f40b7803602bc20e8108816b1bd400680051331020e00680050036120c29e80830afd023e1338216805f4a5c17c831103e6099c0174065801a001400d84830a7a479c2bf401b816a05a403d800d000a14f440b81e50f2a01942c180f700364b9418d808e816b3fdc006800500e9029e29e857e813721f438d4095808e009a03ac53d0e35015608d80550afd01c626d8895115623ec519807480db02ac006405f82e214140558e6480b301b4008404f809e401402f8ff2809f1bcc377900306be3faa019cfe70de63f8a018cf470de63d02016c0330299003628f81070019005e070926c801b003405e853d204d0056255802c801b1f74006853d029100360068015219900360388031009e437c02c8095002e15042a1800d09d213e439e400d8a820aec4118c0900e6107404d877f004a00344d0843502aa46ba04dc7850d561b5a00bc0a70576302403985c50f06005c2b980b109a6026a058c0eb0891026e15d882300e60a2c04d40178f0614fc0d18233002e13a404d4095809643ac87786eb0126483402790df00b20254411409b8dae14243b8409584e23f1c936828720dd01c602790df00e2025402cc04b00b243aa04ac095002a3efa04ac04f21be01c47ad8015016243ac02580d1013643bc37780948137005404d40b1809e437c00a80711eb6016421690ef0137029c4f540599eb6016421690ee80e3005420e80711442054c74240718136396400a809b1d0a012c8758e7d104609c4038409b9046)) (q (ReplayFast.packedGroup 6 0x11a200ec0270022006e2418c130015005e0018483004e003403e800701b221ac05d85cb1826453a00acf8910d64532008c011023a000c013800d00fa002400c80110236001c4228005013244cc89f903f150e005a008c019000e3f92004c02700120044015853d001a021400280150e36000c006807d009202aa00ac003076a0032008c009004e00b41558003004e003403e8007108a02ac0018027001a001c002908718120dfc005c11f0025002600580090006009c04280730c02001c00680111fc6014442a4011823a0042009c02700360032008c02700e61804003801d0b2100260138085001600340028c130afe000c08f8706800f009c003800900060034002853d0761002600f80150012003c00980250022047401180591db9009629e8a0e8027003c0118059001a01f400280130a7a15fc001804f019d004e0068005023614f434c4009803e0054006807d000a110400480470016304c16782f9002615fc08d802510464f1c450401398260f3c0064009801a01f400280130a7a15fc00480030661002600680090026001429e857f0062000c37780fa8063000c009853d041e000c04f8009001a001429e857f0062136c2e680b10ae60702018c003001a01f408d8030801300340028029071a01148ee8029001a01f4002857f02360024012401f820a000c01a801f0de61bac29e8a52803f00540068005010a0264014808500f6007c0f24035800614f4006807d128e460200ac015001a01f401a86f301b500d600a800d00fa014c60980030e0d0056001800d000a005473f802900060054383402f823e003400280cd0afd00a604891ed001a00bc2b740158a7a00e2009c003001a001404f89b2800f009c00a800d00fa004c003800f000a00d404c8029145600dc1bf81c9163a0a7415b80932432085c18882f10a02172201bc00d03be004a01ac003002a003403e80130a7a2904036402580063fd480287af1db5004e001800d002605c400a87210155005600380148027000c003800f001a00141bd4007801a00940038003026d001e01a802508c6003411680370fa24c0c009921d1116225430187ef23da486401f806703de08542d383370df20e4c0034037801a00d4012803d08c600ec2128603008620bc03386f9045a055c01f87f30fde20fc445876f042a111c1de83330e5a166c3158036807b000c2698463001a009401a803b084a129492d860309fa08b48d587f1232a111c481803f007a1dbc10a85730b3618ac0a882cb062201040ee807f0956012c7be40418006018c684403b845a118c4418889254e46ac3f89195241a0114223803f042a019c0f786f90b3618ac09883370e5a0e4c2bc889d05fd00d60128463001a00d45a6822d01662e3c4cb88830c561fc48ca803f0ede08542d08337077a1cb401bc579062a21b446640358006003400290a3004b118c01280b3004a118c29a8bbc804b14c4231852d00c100660018172802b0d7c0074011895619e4060400f8006003c01b80010115003e7f6811d0a7a000c426400b8a3e00d4020800f0016262c486400b804a003c86f8011006a011c02080190076002c00a90d08077203c01d40199df6431c00ac80f002a43aa008c035004a0104008898b07190046012800f0a3e437c0068041009a430c8398dbb1b6e002c86884ab00220062026c51f001e00d4023802521be0104378804c807743ac01d8dfc809b147c86680c11dfd00d6020800f0a3e00d2020c003001e00940208003008e0034026851f21ce437c85e8efd219612ac02a837d04e603743fb92a7011a10a40948fc480ab000c865880f21d61ba47e48096809b000c20b804d0d1e061a026c98b0a3e1a5c00180d6801f0004007804d0006445a026c00f004a000c026807d00aa3a5c0018e63000a105c08d81770afd01560018073000a011c3008fe300a209b4144811b269615fa028c005024101360268051000601f415582cc80a7000c331405180fa001403a80031cc6000c023801d010e15fa026c0031d4e011c025c003041e0dfc4be400f804a012c00783cf003b0dfc604400f8002007442e80010de20474007401d800225bc000820b023e00744c584f48097012c08f811d0a7a3e92025c0011239010628f8e88806f000c01b851f21ad00de28f9232804b0094016c00300d2009e00182a2804b0004010c0030a3e03d200cc853106637dc24c80c3005a0cec1c583b710ed004695391dd085214bc051400f8042001400780191f5605c40558fdd0112396c2e3920f01463b4c0358011008e0e1406c8f388043147c7de401da03e006e002857e8033139c007c0031fa9001e17f85550fd22192001c51f0006001c012400b80f23a32003c007001e0004001800b0036105442f8019003a009c0e98021096a00dc25c80dd0fbe010402584030dce0b8c1c3818305ea202429f85730892111c26982188097010414d839f104101061fb8562806f1c0491a402780061a1401084b50dc21ada010c003146a0ecc2a1855f0fa900769908003096e28d41d94003800600dc02a80038006001c00780010a3e2672001c51f0082003c0018001219900661fc8401070e24a2001c51f00961a1c00e8019004210e49d3800f00023f1c18282c90006437c00380510472003c000800b01a2009c08d81ab20510076001804b009a003c00090df0016) (q (ReplayFast.packedGroup 3 0x2c89d89a307f9002e0018027001a01f4003800f0012006c09d40098026003c013800d000a002404c80290015004e01389a3001e001c36e400f8006001c013800f2266268c4f8400f890600540098003000e009c006807d001e046c019400f800600240038f6d0906009c006807d001e00542e580d8802b14f4013401180060024013800d001e01f40038019108a004424180450e2e477400a91430ec23db424980d9002617143ba81b701960a7458e40158006009c006807d000e0064422800f008a22e400880050012026400a80171ee633f467c85c7003a3dc42bb8b43014214e426a84d90a92152c32c889b0156) (ReplayFast.packedGroup 1 0x108001004e001c001853d005d000e0138007001a033400280a70236000c7ff4007802200ac013800d00fa001c00780090de6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35227 : (runProg 6 (evenMask 217) (s35227,get4 s35227 0) p35227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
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
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h74 h75 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s35227 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3393,(R Z7275 u74 74),(R u65 Z19 65)⟩,⟨(R Z930 u81 81),Z4816,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1648 96),Z5540,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2352 48),Z6576,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z261,Z3632,Z7509,Z261⟩,⟨(R u118 Z1125 118),Z4939,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1870 u116 116),Z5871,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2513 113),(R (R Z6800 u52 52) u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z379,Z3842,Z7650,Z379⟩,⟨(R u89 Z1335 89),Z5105,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2038 48),Z6137,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,Z6969,Z2965,Z2965⟩⟩,⟨⟨Z648,Z4584,(R (R Z7822 u52 52) u116 116),Z648⟩,⟨(R u89 Z1510 89),Z5269,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u75 Z2219 75),Z6354,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3141,(R (R Z7152 u52 52) u116 116),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,Z7413,(R u65 Z117 65)⟩,⟨(R Z983 u81 81),Z4866,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1723,Z5610,Z1723,Z1723⟩,⟨(R u112 Z2390 112),Z6628,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z287,Z3661,Z7545,Z287⟩,⟨Z1160,Z4980,Z1160,Z1160⟩,⟨(R Z1922 u117 117),Z5990,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u49 Z2700 49),(R (R Z6850 u52 52) u116 116),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z3874,(R (R Z7676 u52 52) u116 116),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R u75 Z1396 75),Z5149,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2074 112),(R Z6184 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2997 u121 121),(R (R Z7016 u52 52) u116 116),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z695,Z4736,Z695,Z695⟩,⟨(R u96 Z1548 96),Z5305,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2249 48),Z6414,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3191,(R (R (R Z7196 u52 52) u74 74) u116 116),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z172,Z3506,(R (R Z7447 u52 52) u116 116),Z172⟩,⟨Z1036,Z4905,Z1036,Z1036⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨(R u112 Z2434 112),Z6716,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z310,Z3713,Z7575,Z310⟩,⟨(R u119 Z1194 119),Z5043,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u118 Z1960 118),Z6046,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u119 Z2820 119),(R Z6884 u74 74),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u75 Z556 75),Z4032,Z7752,(R u75 Z556 75)⟩,⟨(R u32 Z1430 32),Z5186,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6221 u74 74),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3044,(R Z7046 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z748,Z4761,Z748,Z748⟩,⟨(R u32 Z1579 32),Z5366,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2287 112),Z6454,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u119 Z3255 119),(R Z7218 u74 74),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z190,Z3543,Z7487,Z190⟩,⟨Z1071,Z4922,Z1071,Z1071⟩,⟨Z1820,Z5827,Z1820,Z1820⟩,⟨(R u112 Z2475 112),(R Z6756 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z346,Z3763,Z7611,Z346⟩,⟨(R u96 Z1238 96),Z5071,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2004,Z6092,Z2004,Z2004⟩,⟨(R u119 (R u118 Z2869 118) 119),(R Z6916 u74 74),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R u75 Z601 75),Z4196,(R (R Z7786 u52 52) u116 116),(R u75 Z601 75)⟩,⟨Z1482,Z5225,Z1482,Z1482⟩,⟨Z2170,Z6314,Z2170,Z2170⟩,⟨Z3107,Z7109,Z3107,Z3107⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4784,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),Z5413,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2333,Z6489,Z2333,Z2333⟩,⟨Z3328,(R Z7249 u74 74),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3399,(R (R (R Z7281 u52 52) u74 74) u116 116),(R u65 Z27 65)⟩,⟨(R Z934 u81 81),Z4821,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1652 96),Z5561,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2362 48),Z6596,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3641,(R (R Z7525 u52 52) u116 116),(R (R Z268 u2 2) u5 5)⟩,⟨(R u118 Z1130 118),Z4948,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1879,Z5907,Z1879,Z1879⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6811,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z385,Z3859,(R (R Z7654 u52 52) u116 116),Z385⟩,⟨(R u89 Z1342 89),Z5109,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2045 48),Z6143,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2985,(R (R Z6976 u52 52) u116 116),Z2985,Z2985⟩⟩,⟨⟨Z659,Z4632,(R (R Z7842 u52 52) u116 116),Z659⟩,⟨Z1519,Z5275,Z1519,Z1519⟩,⟨(R u75 Z2228 75),Z6365,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3154 u121 121),(R (R Z7160 u52 52) u116 116),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,(R (R Z7417 u52 52) u116 116),(R u65 Z127 65)⟩,⟨Z989,Z4870,Z989,Z989⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5671,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6648,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z291,Z3668,Z7551,Z291⟩,⟨Z1175,Z5002,Z1175,Z1175⟩,⟨Z1929,Z6002,Z1929,Z1929⟩,⟨(R u118 Z2774 118),(R (R Z6857 u52 52) u116 116),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u9 Z466 9),Z3878,Z7734,(R u9 Z466 9)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5155,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2084,(R Z6193 u74 74),Z2084,Z2084⟩,⟨Z3009,(R (R Z7024 u52 52) u116 116),Z3009,Z3009⟩⟩,⟨⟨Z707,Z4741,Z707,Z707⟩,⟨(R u96 Z1558 96),Z5312,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2259 48),Z6420,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3207,(R Z7202 u74 74),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z177,Z3512,Z7458,Z177⟩,⟨(R Z1040 u116 116),Z4910,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5759,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),(R (R Z6725 u52 52) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3721,Z7589,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),Z5057,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1967 118),Z6061,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u119 Z2830 119),(R (R Z6895 u52 52) u116 116),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4068,(R (R Z7758 u52 52) u116 116),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1444 96),Z5198,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2139,(R Z6232 u74 74),Z2139,Z2139⟩,⟨(R Z3051 u121 121),Z7070,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z764,Z4768,Z764,Z764⟩,⟨(R u96 Z1599 96),Z5377,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2313,Z6462,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7224 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3575,Z7492,(R u65 Z221 65)⟩,⟨(R (R Z1090 u81 81) u117 117),Z4927,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R Z1844 u52 52),Z5841,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2479 112),(R Z6762 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z350,Z3769,Z7617,Z350⟩,⟨(R u96 Z1245 96),Z5075,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2013 119),Z6110,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u49 Z2895 49),Z6939,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u9 Z619 9),Z4220,(R (R Z7797 u52 52) u116 116),(R u9 Z619 9)⟩,⟨(R u89 Z1498 89),Z5230,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R Z2184 u74 74),Z6322,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3113,Z7116,Z3113,Z3113⟩⟩,⟨⟨Z894,Z4791,Z894,Z894⟩,⟨(R u32 Z1633 32),Z5422,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2339,Z6538,Z2339,Z2339⟩,⟨Z3337,(R Z7257 u74 74),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3434,(R Z7292 u74 74),(R u65 Z64 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4839,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z5571,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2376 112),Z6602,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z276,Z3647,Z7532,Z276⟩,⟨(R u118 Z1137 118),Z4958,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5958,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6820,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z400,Z3863,(R (R Z7661 u52 52) u116 116),Z400⟩,⟨Z1360,Z5137,Z1360,Z1360⟩,⟨(R u112 Z2058 112),Z6160,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2989,Z7001,Z2989,Z2989⟩⟩,⟨⟨(R Z666 u73 73),Z4668,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1523 32),Z5289,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2233 75),Z6374,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3158,Z7171,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z141,Z3491,Z7425,Z141⟩,⟨(R Z1014 u52 52),Z4880,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1755,Z5692,Z1755,Z1755⟩,⟨(R u48 Z2410 48),(R (R Z6664 u52 52) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z295,Z3677,Z7564,Z295⟩,⟨(R u119 Z1184 119),Z5014,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1950 u54 54),Z6020,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2780 118),Z6866,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z475,Z3882,Z7740,Z475⟩,⟨(R u75 Z1406 75),Z5168,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u9 Z2093 9),(R Z6201 u74 74),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z3023 u51 51),Z7035,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z720 u74 74),Z4746,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1570,Z5330,Z1570,Z1570⟩,⟨(R u112 Z2273 112),(R (R Z6426 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3235 u55 55),(R Z7207 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z181,Z3521,(R (R Z7468 u52 52) u116 116),Z181⟩,⟨Z1046,Z4914,Z1046,Z1046⟩,⟨Z1801,Z5772,Z1801,Z1801⟩,⟨(R u48 Z2464 48),(R (R Z6742 u52 52) u116 116),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z330,Z3738,Z7595,Z330⟩,⟨(R u32 Z1216 32),Z5062,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1972,Z6066,Z1972,Z1972⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6904 u74 74),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z565,Z4124,(R (R Z7770 u52 52) u116 116),Z565⟩,⟨(R u96 Z1451 96),Z5208,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2146,Z6300,Z2146,Z2146⟩,⟨(R Z3078 u52 52),(R (R Z7076 u52 52) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u75 Z769 75),Z4773,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1603 96),Z5393,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2318,Z6467,Z2318,Z2318⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7229 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3595,Z7498,(R u65 Z231 65)⟩,⟨Z1095,Z4931,Z1095,Z1095⟩,⟨Z1851,Z5848,Z1851,Z1851⟩,⟨(R u112 Z2483 112),Z6783,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z354,Z3823,Z7630,Z354⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5082,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2018,Z6118,Z2018,Z2018⟩,⟨(R u49 Z2907 49),(R (R Z6953 u52 52) u116 116),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u9 Z625 9),Z4288,(R (R Z7805 u52 52) u116 116),(R u9 Z625 9)⟩,⟨Z1502,Z5251,Z1502,Z1502⟩,⟨(R Z2188 u74 74),(R (R Z6328 u52 52) u116 116),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3119,Z7135,Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4797,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1638 32),Z5474,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2343,(R (R Z6546 u52 52) u116 116),Z2343,Z2343⟩,⟨Z3352,(R Z7263 u74 74),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3451,Z7404,(R u65 Z71 65)⟩,⟨Z967,Z4860,Z967,Z967⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5583,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2386 112),Z6617,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z283,Z3654,Z7538,Z283⟩,⟨(R u118 Z1141 118),Z4969,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1912,Z5974,Z1912,Z1912⟩,⟨(R u113 Z2616 113),(R (R Z6842 u52 52) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z405,Z3870,Z7670,Z405⟩,⟨(R u89 Z1388 89),Z5142,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2067 112),(R Z6177 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2993 u121 121),Z7007,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z676,Z4732,Z676,Z676⟩,⟨(R u32 Z1533 32),Z5301,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2242,Z6402,Z2242,Z2242⟩,⟨(R Z3182 u54 54),(R Z7190 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z161,Z3500,Z7433,Z161⟩,⟨Z1018,Z4887,Z1018,Z1018⟩,⟨Z1760,Z5713,Z1760,Z1760⟩,⟨(R u112 Z2430 112),Z6704,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z299,Z3704,Z7569,Z299⟩,⟨(R u119 Z1189 119),Z5019,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1955,Z6030,Z1955,Z1955⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z6873 u52 52) u116 116),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u75 Z545 75),Z3976,Z7746,(R u75 Z545 75)⟩,⟨(R u32 Z1420 32),Z5179,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2104 u33 33),(R Z6208 u74 74),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3032,(R Z7041 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z738,Z4753,Z738,Z738⟩,⟨(R u32 Z1575 32),Z5345,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2280 112),Z6442,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3250,(R Z7213 u74 74),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z186,Z3530,(R (R Z7476 u52 52) u116 116),Z186⟩,⟨(R (R Z1065 u5 5) u17 17),Z4918,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1815,Z5800,Z1815,Z1815⟩,⟨(R u48 Z2471 48),(R Z6751 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z340,Z3759,(R (R Z7599 u52 52) u116 116),Z340⟩,⟨(R u96 Z1229 96),Z5066,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1988,(R (R Z6077 u52 52) u116 116),Z1988,Z1988⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z6909 u74 74),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R Z590 u11 11),Z4164,Z7779,(R Z590 u11 11)⟩,⟨(R u96 Z1458 96),Z5215,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2164,Z6309,Z2164,Z2164⟩,⟨Z3101,Z7095,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4777,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1607 96),Z5402,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2328,(R (R Z6472 u52 52) u116 116),Z2328,Z2328⟩,⟨Z3318,(R Z7235 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3617,Z7503,(R u65 Z238 65)⟩,⟨(R Z1119 u54 54),Z4935,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1866,Z5862,Z1866,Z1866⟩,⟨(R u49 Z2499 49),Z6791,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z360,Z3829,Z7644,Z360⟩,⟨Z1307,Z5092,Z1307,Z1307⟩,⟨(R u119 Z2023 119),Z6129,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2956,Z6961,Z2956,Z2956⟩⟩,⟨⟨Z634,Z4512,Z7816,Z634⟩,⟨Z1506,Z5260,Z1506,Z1506⟩,⟨(R Z2212 u11 11),Z6346,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3130,Z7143,Z3130,Z3130⟩⟩,⟨⟨Z924,Z4805,Z924,Z924⟩,⟨(R u96 Z1644 96),Z5522,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2347,Z6569,Z2347,Z2347⟩,⟨Z3380,(R Z7269 u74 74),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3394,(R Z7276 u74 74),(R u65 Z20 65)⟩,⟨(R Z931 u81 81),Z4817,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1649 96),Z5541,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2359 48),(R (R Z6577 u52 52) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z262,Z3633,Z7510,Z262⟩,⟨Z1126,Z4941,Z1126,Z1126⟩,⟨Z1871,Z5872,Z1871,Z1871⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z6806,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩,⟨⟨Z380,Z3852,Z7651,Z380⟩,⟨(R u89 Z1337 89),Z5106,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2039 48),Z6138,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2970 u50 50),Z6972,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z652,Z4588,Z7830,Z652⟩,⟨(R u89 Z1511 89),Z5270,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u75 Z2224 75),Z6361,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3147,Z7155,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,Z7414,(R u65 Z118 65)⟩,⟨(R Z985 u81 81),Z4867,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5624,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2401,(R (R Z6630 u52 52) u116 116),Z2401,Z2401⟩⟩,⟨⟨Z288,Z3663,(R (R Z7546 u52 52) u116 116),Z288⟩,⟨Z1162,Z4981,Z1162,Z1162⟩,⟨(R Z1923 u117 117),Z5991,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u118 Z2771 118),Z6854,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u9 Z460 9),Z3875,(R (R Z7677 u52 52) u116 116),(R u9 Z460 9)⟩,⟨(R u89 Z1397 89),Z5150,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2076 112),(R Z6185 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,Z7019,Z2999,Z2999⟩⟩,⟨⟨Z697,Z4737,Z697,Z697⟩,⟨(R u96 Z1549 96),Z5306,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2253 48),Z6416,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u118 Z3192 118),(R Z7199 u74 74),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨Z173,Z3508,Z7452,Z173⟩,⟨(R Z1037 u116 116),Z4906,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1770,Z5746,Z1770,Z1770⟩,⟨(R u112 Z2436 112),Z6721,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z320,Z3715,Z7576,Z320⟩,⟨Z1195,Z5052,Z1195,Z1195⟩,⟨(R u118 Z1962 118),Z6048,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 Z2821 119),Z6886,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u75 Z557 75),Z4052,Z7753,(R u75 Z557 75)⟩,⟨(R u32 Z1431 32),Z5189,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6224 u74 74),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3046 u121 121),(R (R (R Z7047 u52 52) u74 74) u116 116),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z749 u11 11),Z4762,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1580 32),Z5374,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2292,Z6456,Z2292,Z2292⟩,⟨(R u119 Z3257 119),(R Z7219 u74 74),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨Z191,Z3564,Z7488,Z191⟩,⟨Z1076,Z4923,Z1076,Z1076⟩,⟨Z1822,Z5834,Z1822,Z1822⟩,⟨(R u112 Z2476 112),(R Z6757 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z347,Z3764,(R (R Z7612 u52 52) u116 116),Z347⟩,⟨(R u96 Z1241 96),Z5072,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2006 119),Z6098,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6933,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z611,Z4200,Z7794,Z611⟩,⟨Z1486,Z5226,Z1486,Z1486⟩,⟨Z2176,Z6316,Z2176,Z2176⟩,⟨Z3108,Z7110,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4785,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),Z5414,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2334,Z6492,Z2334,Z2334⟩,⟨Z3331,(R Z7250 u74 74),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3403,(R (R (R Z7282 u52 52) u74 74) u116 116),(R u65 Z30 65)⟩,⟨Z936,Z4824,Z936,Z936⟩,⟨(R u96 Z1653 96),Z5564,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2363 48),Z6598,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3642,Z7528,(R (R Z270 u2 2) u5 5)⟩,⟨(R u118 Z1131 118),Z4952,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z5930 u52 52) u116 116),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2556 113),(R (R Z6812 u52 52) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z386,Z3860,Z7658,Z386⟩,⟨Z1348,Z5113,Z1348,Z1348⟩,⟨(R u48 Z2047 48),(R (R Z6145 u52 52) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2986,Z6994,Z2986,Z2986⟩⟩,⟨⟨Z660,Z4644,Z7852,Z660⟩,⟨(R u32 Z1520 32),Z5277,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2229,Z6366,Z2229,Z2229⟩,⟨(R Z3155 u117 117),(R (R Z7161 u52 52) u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3467,Z7420,(R u75 (R u65 Z128 65) 75)⟩,⟨Z990,Z4876,Z990,Z990⟩,⟨Z1749,Z5680,Z1749,Z1749⟩,⟨(R u48 Z2406 48),Z6649,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z292,Z3670,(R (R Z7554 u52 52) u116 116),Z292⟩,⟨Z1177,Z5004,Z1177,Z1177⟩,⟨Z1931,(R (R Z6005 u52 52) u116 116),Z1931,Z1931⟩,⟨(R u118 Z2775 118),Z6861,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u9 Z469 9),Z3879,(R (R Z7735 u52 52) u116 116),(R u9 Z469 9)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5158,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2086,(R Z6194 u74 74),Z2086,Z2086⟩,⟨Z3011,(R (R Z7025 u52 52) u116 116),Z3011,Z3011⟩⟩,⟨⟨Z717,Z4743,Z717,Z717⟩,⟨(R u96 Z1559 96),Z5313,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2260 48),Z6422,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3211,(R Z7203 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z178,Z3515,Z7459,Z178⟩,⟨(R Z1041 u116 116),Z4911,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1796,Z5768,Z1796,Z1796⟩,⟨(R u48 Z2460 48),(R Z6731 u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3722,Z7590,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z5058,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1968,Z6062,Z1968,Z1968⟩,⟨(R u119 Z2831 119),Z6898,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4080,Z7766,(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1445 96),Z5201,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2142,Z6293,Z2142,Z2142⟩,⟨(R Z3073 u52 52),Z7072,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z765,Z4769,Z765,Z765⟩,⟨(R u96 Z1600 96),Z5378,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2314,Z6464,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7225 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3578,Z7493,(R u65 Z225 65)⟩,⟨(R (R Z1091 u81 81) u117 117),Z4928,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1845,Z5842,Z1845,Z1845⟩,⟨(R u112 Z2480 112),(R Z6763 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z351,Z3771,(R (R Z7620 u52 52) u116 116),Z351⟩,⟨(R u96 Z1247 96),Z5078,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2015 119),Z6112,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u49 Z2898 49),(R (R Z6940 u52 52) u116 116),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z621,Z4228,Z7800,Z621⟩,⟨(R u89 Z1499 89),Z5237,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2185 u74 74),Z6324,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3114,Z7117,Z3114,Z3114⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4792,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1634 32),Z5424,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2340,Z6541,Z2340,Z2340⟩,⟨Z3339,(R Z7258 u74 74),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3436,Z7398,(R u65 Z65 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4848,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1657 96),Z5574,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2377 112),Z6604,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z277,Z3649,(R (R Z7533 u52 52) u116 116),Z277⟩,⟨Z1138,Z4960,Z1138,Z1138⟩,⟨Z1899,(R Z5962 u74 74),Z1899,Z1899⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z6823 u52 52) u116 116),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z401,Z3866,Z7664,Z401⟩,⟨(R (R Z1381 u11 11) u25 25),Z5138,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u112 Z2061 112),Z6162,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2990,Z7002,Z2990,Z2990⟩⟩,⟨⟨(R Z667 u73 73),Z4672,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1530 32),Z5291,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u75 Z2234 75),(R (R Z6378 u52 52) u116 116),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3179 u54 54),Z7172,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z158,Z3495,Z7426,Z158⟩,⟨(R Z1015 u52 52),Z4882,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1756,Z5704,Z1756,Z1756⟩,⟨(R u48 Z2411 48),(R (R Z6668 u52 52) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z296,Z3683,Z7565,Z296⟩,⟨Z1185,Z5015,Z1185,Z1185⟩,⟨Z1951,Z6022,Z1951,Z1951⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6867,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z478,Z3883,Z7741,Z478⟩,⟨(R u32 Z1414 32),Z5170,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u9 Z2096 9),(R Z6202 u74 74),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z3025 u51 51),Z7036,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z721,Z4749,Z721,Z721⟩,⟨Z1572,Z5333,Z1572,Z1572⟩,⟨(R u112 Z2274 112),(R (R Z6428 u52 52) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3236 u55 55),(R Z7208 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z182,Z3524,Z7471,Z182⟩,⟨Z1057,Z4915,Z1057,Z1057⟩,⟨Z1810,Z5773,Z1810,Z1810⟩,⟨(R u48 Z2465 48),Z6747,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z334,Z3741,Z7596,Z334⟩,⟨(R u32 Z1218 32),Z5063,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1977,Z6070,Z1977,Z1977⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z6905 u74 74),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z579,Z4152,Z7774,Z579⟩,⟨(R u96 Z1452 96),Z5211,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2156,Z6301,Z2156,Z2156⟩,⟨Z3081,Z7081,Z3081,Z3081⟩⟩,⟨⟨Z774,Z4774,Z774,Z774⟩,⟨(R u96 Z1604 96),Z5395,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2319,Z6468,Z2319,Z2319⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7230 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3613,Z7499,(R u65 Z232 65)⟩,⟨Z1101,Z4932,Z1101,Z1101⟩,⟨Z1857,Z5849,Z1857,Z1857⟩,⟨(R u112 Z2484 112),Z6786,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z356,Z3826,Z7631,Z356⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5086,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u119 Z2019 119),Z6120,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u49 Z2910 49),Z6956,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z628,Z4344,(R (R Z7806 u52 52) u116 116),Z628⟩,⟨(R u89 Z1503 89),Z5253,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2189,Z6340,Z2189,Z2189⟩,⟨Z3120,Z7136,Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4799,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1639 32),Z5505,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2344,(R (R Z6548 u52 52) u116 116),Z2344,Z2344⟩,⟨Z3357,(R Z7264 u74 74),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3452,(R (R Z7405 u52 52) u116 116),(R Z87 u74 74)⟩,⟨Z968,Z4861,Z968,Z968⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5585,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2387 112),Z6620,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z284,Z3656,Z7539,Z284⟩,⟨Z1142,Z4970,Z1142,Z1142⟩,⟨(R Z1918 u117 117),Z5978,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u113 Z2617 113),Z6846,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3871,Z7671,(R u9 (R u1 Z411 1) 9)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5143,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2070 112),(R Z6178 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2994 u121 121),Z7008,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z692,Z4733,Z692,Z692⟩,⟨(R u32 Z1535 32),Z5302,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2243 48),Z6404,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3184 u54 54),(R Z7192 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3501,Z7444,(R (R Z163 u2 2) u3 3)⟩,⟨Z1021,Z4900,Z1021,Z1021⟩,⟨Z1761,Z5720,Z1761,Z1761⟩,⟨(R u112 Z2431 112),Z6705,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z300,Z3706,Z7570,Z300⟩,⟨(R u119 Z1190 119),Z5030,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u118 Z1956 118),(R Z6034 u74 74),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6881,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u75 Z547 75),Z3984,Z7747,(R u75 Z547 75)⟩,⟨(R u32 Z1424 32),Z5183,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2110,(R (R (R Z6209 u52 52) u74 74) u116 116),Z2110,Z2110⟩,⟨Z3033,(R Z7043 u74 74),Z3033,Z3033⟩⟩,⟨⟨(R Z745 u11 11),Z4754,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1576 32),Z5361,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2281 112),Z6443,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u119 Z3251 119),(R Z7214 u74 74),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z187,Z3531,(R (R Z7477 u52 52) u116 116),Z187⟩,⟨(R (R Z1067 u5 5) u17 17),Z4919,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1817,Z5815,Z1817,Z1817⟩,⟨(R u112 Z2472 112),(R Z6752 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z342,Z3760,Z7604,Z342⟩,⟨(R u96 Z1232 96),Z5067,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1990,(R (R Z6078 u52 52) u116 116),Z1990,Z1990⟩,⟨(R (R (R Z2861 u52 52) u54 54) u55 55),(R Z6910 u74 74),(R (R (R Z2861 u52 52) u54 54) u55 55),(R (R (R Z2861 u52 52) u54 54) u55 55)⟩⟩,⟨⟨Z591,Z4168,Z7781,Z591⟩,⟨Z1463,Z5216,Z1463,Z1463⟩,⟨Z2165,Z6310,Z2165,Z2165⟩,⟨(R Z3103 u116 116),(R (R Z7101 u52 52) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4778,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1608 96),Z5404,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2329,Z6484,Z2329,Z2329⟩,⟨Z3320,(R Z7236 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3618,Z7504,(R u65 Z239 65)⟩,⟨(R Z1121 u54 54),Z4936,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1867 u116 116),Z5865,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6792,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z374,Z3830,Z7645,Z374⟩,⟨Z1327,Z5093,Z1327,Z1327⟩,⟨Z2025,Z6130,Z2025,Z2025⟩,⟨Z2958,Z6962,Z2958,Z2958⟩⟩,⟨⟨(R u9 Z637 9),Z4528,Z7817,(R u9 Z637 9)⟩,⟨Z1507,Z5261,Z1507,Z1507⟩,⟨(R Z2214 u11 11),Z6348,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3131,Z7144,Z3131,Z3131⟩⟩,⟨⟨Z926,Z4806,Z926,Z926⟩,⟨(R u96 Z1645 96),Z5525,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2348,Z6570,Z2348,Z2348⟩,⟨Z3384,(R Z7270 u74 74),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R Z7277 u74 74),(R u65 Z23 65)⟩,⟨(R Z932 u81 81),Z4818,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1650 96),Z5543,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2360 48),(R (R Z6578 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z263,Z3635,Z7511,Z263⟩,⟨Z1127,Z4942,Z1127,Z1127⟩,⟨Z1873,Z5879,Z1873,Z1873⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6808,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z382,Z3854,Z7652,Z382⟩,⟨(R u89 Z1338 89),Z5107,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2041 48),Z6140,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2971 u50 50),Z6973,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z653,Z4596,Z7831,Z653⟩,⟨Z1512,Z5272,Z1512,Z1512⟩,⟨(R u75 Z2225 75),Z6362,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7156,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3462,Z7415,(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z986 u81 81),Z4868,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5649,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2402 48),(R (R Z6632 u52 52) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z289,Z3665,Z7549,Z289⟩,⟨Z1165,Z4984,Z1165,Z1165⟩,⟨Z1924,Z5994,Z1924,Z1924⟩,⟨(R u118 Z2772 118),Z6855,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u9 Z463 9),Z3876,Z7686,(R u9 Z463 9)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5151,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2079,(R Z6186 u74 74),Z2079,Z2079⟩,⟨Z3005,Z7020,Z3005,Z3005⟩⟩,⟨⟨Z705,Z4738,Z705,Z705⟩,⟨(R u96 Z1556 96),Z5308,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2254 48),Z6417,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u118 Z3193 118),(R Z7200 u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨Z174,Z3509,Z7454,Z174⟩,⟨(R Z1038 u116 116),Z4907,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5749,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6722,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3716,Z7577,(R (R Z321 u3 3) u5 5)⟩,⟨Z1201,Z5053,Z1201,Z1201⟩,⟨Z1963,Z6050,Z1963,Z1963⟩,⟨(R u119 Z2822 119),Z6893,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u75 Z558 75),Z4056,(R (R Z7756 u52 52) u116 116),(R u75 Z558 75)⟩,⟨(R u32 Z1432 32),Z5192,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2136,(R Z6226 u74 74),Z2136,Z2136⟩,⟨(R Z3047 u121 121),(R Z7050 u74 74),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u75 Z761 75),Z4764,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1581 32),Z5375,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2295,Z6458,Z2295,Z2295⟩,⟨Z3260,(R Z7220 u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z192,Z3569,Z7489,Z192⟩,⟨Z1082,Z4924,Z1082,Z1082⟩,⟨Z1840,Z5837,Z1840,Z1840⟩,⟨(R u112 Z2477 112),(R (R (R Z6758 u52 52) u74 74) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z348,Z3765,Z7615,Z348⟩,⟨(R u96 Z1242 96),Z5073,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2007,(R Z6102 u74 74),Z2007,Z2007⟩,⟨(R u119 Z2876 119),Z6936,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z617 u74 74),Z4212,Z7795,(R Z617 u74 74)⟩,⟨(R Z1489 u25 25),Z5228,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2179,Z6318,Z2179,Z2179⟩,⟨Z3109,Z7111,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4789,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1630 32),Z5417,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2335,Z6534,Z2335,Z2335⟩,⟨Z3333,(R (R (R Z7251 u52 52) u74 74) u116 116),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3432,(R Z7290 u74 74),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z941,Z4825,Z941,Z941⟩,⟨(R u96 Z1654 96),Z5565,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2364 48),Z6600,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3644,Z7529,(R (R Z272 u2 2) u5 5)⟩,⟨Z1133,Z4956,Z1133,Z1133⟩,⟨(R (R Z1894 u5 5) u33 33),Z5954,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2557 113),Z6816,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z391,Z3861,Z7659,Z391⟩,⟨Z1351,Z5117,Z1351,Z1351⟩,⟨(R u48 Z2048 48),(R (R Z6146 u52 52) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2987,(R (R Z6995 u52 52) u116 116),Z2987,Z2987⟩⟩,⟨⟨Z664,Z4656,Z664,Z664⟩,⟨(R u32 Z1521 32),Z5280,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2230 75),Z6370,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7162 u52 52) u116 116),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3488,Z7421,(R u75 (R u65 Z129 65) 75)⟩,⟨Z992,Z4877,Z992,Z992⟩,⟨Z1750,Z5685,Z1750,Z1750⟩,⟨(R u48 Z2407 48),Z6652,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z293,Z3672,(R (R Z7555 u52 52) u116 116),Z293⟩,⟨(R u119 Z1178 119),Z5006,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R Z1945 u54 54),(R (R Z6006 u52 52) u116 116),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 Z2776 118),Z6862,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z471,Z3880,Z7738,Z471⟩,⟨(R u75 Z1403 75),Z5160,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u9 Z2087 9),(R Z6197 u74 74),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3015,(R (R Z7026 u52 52) u116 116),Z3015,Z3015⟩⟩,⟨⟨(R Z718 u74 74),Z4744,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1560 96),Z5318,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2261 48),Z6424,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3233 u55 55),(R Z7205 u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z179,Z3517,Z7460,Z179⟩,⟨Z1042,Z4912,Z1042,Z1042⟩,⟨Z1798,Z5769,Z1798,Z1798⟩,⟨(R u48 Z2461 48),Z6733,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z328,Z3724,(R (R Z7591 u52 52) u116 116),Z328⟩,⟨(R u32 Z1210 32),Z5059,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u118 Z1969 118),Z6063,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 Z2832 119),Z6900,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4096,Z7767,(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1446 96),Z5203,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2144,Z6294,Z2144,Z2144⟩,⟨(R Z3074 u52 52),Z7073,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u75 Z767 75),Z4770,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1601 96),Z5380,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2315,Z6465,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7226 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3579,Z7494,(R u65 Z226 65)⟩,⟨(R (R Z1093 u81 81) u117 117),Z4929,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1846,Z5845,Z1846,Z1846⟩,⟨(R u112 Z2481 112),Z6779,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z352,Z3773,(R (R Z7621 u52 52) u116 116),Z352⟩,⟨Z1250,Z5080,Z1250,Z1250⟩,⟨Z2016,Z6113,Z2016,Z2016⟩,⟨(R u49 Z2901 49),Z6944,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z622,Z4236,Z7801,Z622⟩,⟨Z1500,Z5242,Z1500,Z1500⟩,⟨(R Z2186 u74 74),(R (R Z6325 u52 52) u116 116),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3115,Z7130,Z3115,Z3115⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4793,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1636 32),Z5425,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2341,Z6542,Z2341,Z2341⟩,⟨Z3341,(R (R (R Z7259 u52 52) u74 74) u116 116),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3437,Z7402,(R u65 Z67 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4853,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1658 96),Z5575,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2378 112),(R (R Z6606 u52 52) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z281,Z3651,Z7536,Z281⟩,⟨(R u118 Z1139 118),Z4961,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1901,(R Z5964 u74 74),Z1901,Z1901⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6839,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z403,Z3868,Z7666,Z403⟩,⟨(R (R Z1383 u11 11) u25 25),Z5140,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2064 112),Z6168,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,(R (R Z7003 u52 52) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R Z669 u73 73),Z4688,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1531 32),Z5293,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u75 Z2235 75),(R (R Z6380 u52 52) u116 116),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3180 u54 54),(R Z7188 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z159,Z3496,Z7427,Z159⟩,⟨Z1016,Z4883,Z1016,Z1016⟩,⟨Z1758,Z5706,Z1758,Z1758⟩,⟨(R u112 Z2428 112),(R (R Z6670 u52 52) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z297,Z3684,Z7566,Z297⟩,⟨(R u119 Z1187 119),Z5016,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u118 Z1953 118),Z6026,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6868,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u75 Z543 75),Z3885,(R (R Z7742 u52 52) u116 116),(R u75 Z543 75)⟩,⟨(R u32 Z1418 32),Z5176,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u9 Z2099 9),(R Z6205 u74 74),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3030,(R Z7038 u74 74),Z3030,Z3030⟩⟩,⟨⟨(R Z723 u74 74),Z4751,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1573 32),Z5338,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2275 112),Z6440,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u119 Z3248 119),(R (R (R Z7209 u52 52) u74 74) u116 116),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z184,Z3525,Z7472,Z184⟩,⟨(R (R Z1063 u5 5) u17 17),Z4916,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1813,Z5785,Z1813,Z1813⟩,⟨(R u48 Z2467 48),(R Z6749 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z335,Z3756,Z7597,Z335⟩,⟨(R u32 Z1219 32),Z5064,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1978,Z6074,Z1978,Z1978⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z6907 u74 74),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z585,Z4156,Z7775,Z585⟩,⟨(R u96 Z1456 96),Z5212,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2159,Z6302,Z2159,Z2159⟩,⟨(R Z3099 u116 116),Z7088,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z777,Z4775,Z777,Z777⟩,⟨(R u96 Z1605 96),Z5396,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2326,(R (R Z6469 u52 52) u116 116),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7231 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3615,Z7500,(R u65 Z233 65)⟩,⟨Z1103,Z4933,Z1103,Z1103⟩,⟨Z1859,Z5852,Z1859,Z1859⟩,⟨(R u112 Z2485 112),(R (R Z6787 u52 52) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z357,Z3827,Z7632,Z357⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5087,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u119 Z2020 119),Z6122,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2946,Z6957,Z2946,Z2946⟩⟩,⟨⟨(R u9 Z630 9),Z4396,(R (R Z7807 u52 52) u116 116),(R u9 Z630 9)⟩,⟨(R u89 Z1504 89),Z5258,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2201,Z6342,Z2201,Z2201⟩,⟨Z3121,Z7138,Z3121,Z3121⟩⟩,⟨⟨Z920,Z4803,Z920,Z920⟩,⟨(R u32 Z1642 32),Z5508,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2345,Z6557,Z2345,Z2345⟩,⟨Z3375,(R Z7265 u74 74),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3454,Z7410,(R u65 Z115 65)⟩,⟨Z971,Z4863,Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5586,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2388 112),Z6624,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z285,Z3658,(R (R Z7540 u52 52) u116 116),Z285⟩,⟨Z1148,Z4971,Z1148,Z1148⟩,⟨Z1919,Z5982,Z1919,Z1919⟩,⟨(R u49 Z2698 49),Z6847,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3872,Z7672,(R u9 (R u1 Z415 1) 9)⟩,⟨(R u89 Z1390 89),Z5147,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2071 112),(R Z6180 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2995 u121 121),Z7009,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z693,Z4734,Z693,Z693⟩,⟨(R u96 Z1546 96),Z5303,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2247 48),Z6409,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u118 Z3189 118),(R Z7193 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3503,Z7445,(R (R Z164 u2 2) u3 3)⟩,⟨Z1027,Z4903,Z1027,Z1027⟩,⟨Z1762,Z5733,Z1762,Z1762⟩,⟨(R u112 Z2432 112),Z6708,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z308,Z3708,Z7571,Z308⟩,⟨(R u119 Z1192 119),Z5032,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1957,(R Z6036 u74 74),Z1957,Z1957⟩,⟨(R u119 Z2818 119),Z6882,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u75 Z548 75),Z3996,(R (R Z7748 u52 52) u116 116),(R u75 Z548 75)⟩,⟨(R u32 Z1425 32),Z5184,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2130 u121 121),(R (R (R Z6210 u52 52) u74 74) u116 116),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3034,(R Z7044 u74 74),Z3034,Z3034⟩⟩,⟨⟨(R Z746 u11 11),Z4758,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1577 32),Z5362,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2285 112),Z6444,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u119 Z3252 119),(R Z7215 u74 74),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z188,Z3533,(R (R Z7478 u52 52) u116 116),Z188⟩,⟨(R (R Z1068 u5 5) u17 17),Z4920,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨(R u112 Z2473 112),(R Z6754 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z344,Z3761,Z7605,Z344⟩,⟨(R u96 Z1235 96),Z5068,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1992,(R (R Z6080 u52 52) u116 116),Z1992,Z1992⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R (R Z6911 u52 52) u74 74) u116 116),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R u75 Z599 75),Z4184,(R (R Z7784 u52 52) u116 116),(R u75 Z599 75)⟩,⟨Z1466,Z5217,Z1466,Z1466⟩,⟨Z2167,Z6312,Z2167,Z2167⟩,⟨(R Z3104 u116 116),Z7106,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4779,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1624,Z5406,Z1624,Z1624⟩,⟨Z2330,Z6486,Z2330,Z2330⟩,⟨Z3322,(R Z7237 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z244,Z3619,Z7505,Z244⟩,⟨Z1122,Z4937,Z1122,Z1122⟩,⟨(R Z1868 u116 116),Z5868,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2506 113),Z6793,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z377,Z3831,(R (R Z7646 u52 52) u116 116),Z377⟩,⟨(R Z1329 u25 25),Z5095,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2032 48),Z6131,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2959,Z6964,Z2959,Z2959⟩⟩,⟨⟨Z646,Z4560,(R (R Z7820 u52 52) u116 116),Z646⟩,⟨Z1508,Z5263,Z1508,Z1508⟩,⟨Z2217,Z6349,Z2217,Z2217⟩,⟨Z3134,Z7145,Z3134,Z3134⟩⟩,⟨⟨Z927,Z4807,Z927,Z927⟩,⟨(R u96 Z1646 96),Z5526,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2350 48),Z6572,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3385,(R Z7271 u74 74),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R (R (R Z7280 u52 52) u74 74) u116 116),(R u65 Z24 65)⟩,⟨(R Z933 u81 81),Z4820,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1651 96),Z5547,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2361 48),(R (R Z6580 u52 52) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z267,Z3639,Z7524,Z267⟩,⟨(R u118 Z1128 118),Z4945,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1874,(R Z5887 u74 74),Z1874,Z1874⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6810,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z383,Z3855,Z7653,Z383⟩,⟨(R u89 Z1340 89),Z5108,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2044 48),Z6142,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2984,Z6974,Z2984,Z2984⟩⟩,⟨⟨Z658,Z4620,Z7832,Z658⟩,⟨Z1516,Z5274,Z1516,Z1516⟩,⟨Z2227,Z6364,Z2227,Z2227⟩,⟨(R (R Z3153 u117 117) u121 121),Z7157,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,Z7416,(R u65 Z126 65)⟩,⟨(R Z988 u81 81),Z4869,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5652,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6641,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z290,Z3666,Z7550,Z290⟩,⟨(R Z1173 u55 55),Z5001,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1925,Z5998,Z1925,Z1925⟩,⟨(R u118 Z2773 118),Z6856,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u9 Z465 9),Z3877,Z7687,(R u9 Z465 9)⟩,⟨(R u89 Z1399 89),Z5153,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2083,(R Z6188 u74 74),Z2083,Z2083⟩,⟨Z3006,Z7021,Z3006,Z3006⟩⟩,⟨⟨Z706,Z4740,Z706,Z706⟩,⟨(R u96 Z1557 96),Z5309,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2255 48),Z6418,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u118 Z3202 118),(R Z7201 u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨Z176,Z3510,(R (R Z7455 u52 52) u116 116),Z176⟩,⟨(R Z1039 u116 116),Z4908,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5752,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),Z6724,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3719,Z7588,(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1203 32),Z5056,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 Z1966 118),Z6054,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u119 Z2823 119),Z6894,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4064,(R (R Z7757 u52 52) u116 116),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1440 96),Z5193,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2138,(R Z6230 u74 74),Z2138,Z2138⟩,⟨(R Z3049 u121 121),(R Z7052 u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u75 Z762 75),Z4766,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1582 32),Z5376,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2312,Z6460,Z2312,Z2312⟩,⟨Z3264,(R (R (R Z7221 u52 52) u74 74) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z193,Z3572,Z7491,Z193⟩,⟨(R Z1089 u81 81),Z4926,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1843 u52 52),Z5839,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2478 112),(R Z6761 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z349,Z3767,Z7616,Z349⟩,⟨(R u96 Z1244 96),Z5074,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2009 119),(R Z6104 u74 74),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u118 Z2882 118),Z6937,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z618,Z4216,Z7796,Z618⟩,⟨(R u89 Z1497 89),Z5229,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2183,Z6320,Z2183,Z2183⟩,⟨Z3112,(R (R Z7112 u52 52) u116 116),Z3112,Z3112⟩⟩,⟨⟨Z883,Z4790,Z883,Z883⟩,⟨(R u32 Z1632 32),Z5420,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2338,Z6536,Z2338,Z2338⟩,⟨Z3335,(R Z7256 u74 74),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3433,(R Z7291 u74 74),(R u65 Z62 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z4828,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1655 96),Z5570,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2375 112),Z6601,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z275,Z3645,Z7531,Z275⟩,⟨(R u118 Z1134 118),Z4957,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5956,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2558 113),Z6817,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z392,Z3862,Z7660,Z392⟩,⟨(R Z1359 u74 74),Z5136,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2050 48),(R (R Z6148 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,Z7000,Z2988,Z2988⟩⟩,⟨⟨(R Z665 u73 73),Z4664,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1522 32),Z5287,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2231 75),Z6373,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7170,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,Z7422,(R u65 Z130 65)⟩,⟨Z1010,Z4878,Z1010,Z1010⟩,⟨Z1751,Z5686,Z1751,Z1751⟩,⟨(R u48 Z2408 48),(R (R Z6662 u52 52) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z294,Z3675,(R (R Z7556 u52 52) u116 116),Z294⟩,⟨(R u119 Z1181 119),Z5013,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1948 u54 54),(R (R Z6008 u52 52) u116 116),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2779 118),(R (R Z6863 u52 52) u116 116),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z472,Z3881,Z7739,Z472⟩,⟨(R u75 Z1405 75),Z5163,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u9 Z2090 9),(R Z6198 u74 74),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3018,Z7034,Z3018,Z3018⟩⟩,⟨⟨(R Z719 u74 74),Z4745,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1561 96),Z5322,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2269 112),(R (R Z6425 u52 52) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3234,(R Z7206 u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z180,Z3519,(R (R Z7462 u52 52) u116 116),Z180⟩,⟨Z1044,Z4913,Z1044,Z1044⟩,⟨Z1799,Z5770,Z1799,Z1799⟩,⟨(R u48 Z2462 48),Z6741,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z329,Z3733,Z7594,Z329⟩,⟨(R u32 Z1215 32),Z5060,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u118 Z1970 118),Z6064,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 Z2833 119),(R Z6902 u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4116,Z7768,(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1450 96),Z5206,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2145,Z6298,Z2145,Z2145⟩,⟨(R Z3077 u52 52),Z7075,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u75 Z768 75),Z4771,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1602 96),Z5390,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2316,Z6466,Z2316,Z2316⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7228 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3589,(R (R Z7495 u52 52) u116 116),(R u65 Z227 65)⟩,⟨(R (R Z1094 u81 81) u117 117),Z4930,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1848,Z5846,Z1848,Z1848⟩,⟨(R u112 Z2482 112),Z6780,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z353,Z3774,(R (R Z7622 u52 52) u116 116),Z353⟩,⟨(R u89 Z1281 89),Z5081,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u119 Z2017 119),Z6114,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u49 Z2904 49),Z6952,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u9 Z624 9),Z4248,Z7802,(R u9 Z624 9)⟩,⟨Z1501,Z5248,Z1501,Z1501⟩,⟨(R Z2187 u74 74),(R (R Z6326 u52 52) u116 116),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3118,(R (R Z7131 u52 52) u116 116),Z3118,Z3118⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4794,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1637 32),Z5464,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2342,Z6544,Z2342,Z2342⟩,⟨Z3351,(R Z7262 u74 74),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3439,Z7403,(R u65 Z68 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4859,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5576,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2385 112),(R (R Z6608 u52 52) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z282,Z3652,Z7537,Z282⟩,⟨(R u118 Z1140 118),Z4968,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1906,Z5970,Z1906,Z1906⟩,⟨(R u113 Z2615 113),Z6841,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z404,Z3869,(R (R Z7667 u52 52) u116 116),Z404⟩,⟨(R Z1385 u11 11),Z5141,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2065 112),(R Z6174 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2992,Z7006,Z2992,Z2992⟩⟩,⟨⟨(R Z670 u73 73),Z4720,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1532 32),Z5298,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2236,Z6392,Z2236,Z2236⟩,⟨Z3181,(R Z7189 u74 74),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z160,Z3498,(R (R Z7428 u52 52) u116 116),Z160⟩,⟨Z1017,Z4885,Z1017,Z1017⟩,⟨Z1759,Z5707,Z1759,Z1759⟩,⟨(R u112 Z2429 112),(R (R Z6672 u52 52) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z298,Z3703,Z7568,Z298⟩,⟨Z1188,Z5017,Z1188,Z1188⟩,⟨Z1954,Z6029,Z1954,Z1954⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z6871 u52 52) u116 116),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u75 Z544 75),Z3886,Z7745,(R u75 Z544 75)⟩,⟨(R u32 Z1419 32),Z5177,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u9 Z2102 9),(R Z6206 u74 74),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3031,(R Z7040 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z724,Z4752,Z724,Z724⟩,⟨(R u32 Z1574 32),Z5342,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2279 112),Z6441,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3249,(R Z7212 u74 74),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z185,Z3528,Z7473,Z185⟩,⟨(R Z1064 u17 17),Z4917,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1814,Z5788,Z1814,Z1814⟩,⟨(R u48 Z2469 48),(R Z6750 u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z336,Z3758,Z7598,Z336⟩,⟨(R u32 Z1221 32),Z5065,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1984,Z6076,Z1984,Z1984⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z6908 u74 74),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R Z588 u11 11),Z4160,(R (R Z7776 u52 52) u116 116),(R Z588 u11 11)⟩,⟨(R u96 Z1457 96),Z5213,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2162,Z6304,Z2162,Z2162⟩,⟨(R Z3100 u116 116),(R (R Z7089 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4776,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1606 96),Z5401,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2327,(R (R Z6470 u52 52) u116 116),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7232 u52 52) u74 74) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3616,Z7502,(R u65 Z237 65)⟩,⟨(R Z1117 u54 54),Z4934,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R Z1865 u116 116),Z5859,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2487 112),Z6790,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z359,Z3828,Z7643,Z359⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5088,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u119 Z2022 119),Z6124,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2947,Z6959,Z2947,Z2947⟩⟩,⟨⟨(R u9 Z631 9),Z4488,Z7815,(R u9 Z631 9)⟩,⟨(R u89 Z1505 89),Z5259,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2203,Z6344,Z2203,Z2203⟩,⟨Z3125,(R (R Z7139 u52 52) u116 116),Z3125,Z3125⟩⟩,⟨⟨Z923,Z4804,Z923,Z923⟩,⟨(R u96 Z1643 96),Z5511,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2346,Z6568,Z2346,Z2346⟩,⟨Z3378,(R (R (R Z7266 u52 52) u74 74) u116 116),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3455,Z7411,(R u75 (R u65 Z116 65) 75)⟩,⟨Z972,Z4865,Z972,Z972⟩,⟨Z1712,Z5597,Z1712,Z1712⟩,⟨(R u112 Z2389 112),Z6626,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z286,Z3660,Z7543,Z286⟩,⟨Z1159,Z4972,Z1159,Z1159⟩,⟨(R Z1920 u117 117),Z5989,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u49 Z2699 49),Z6849,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3873,(R (R Z7675 u52 52) u116 116),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u75 Z1394 75),Z5148,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2073 112),(R Z6182 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2996 u121 121),(R (R Z7010 u52 52) u116 116),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z694,Z4735,Z694,Z694⟩,⟨(R u96 Z1547 96),Z5304,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),Z6410,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3190,(R Z7195 u74 74),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3505,Z7446,(R (R Z165 u2 2) u3 3)⟩,⟨Z1029,Z4904,Z1029,Z1029⟩,⟨Z1763,Z5744,Z1763,Z1763⟩,⟨(R u112 Z2433 112),Z6712,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z309,Z3710,(R (R Z7572 u52 52) u116 116),Z309⟩,⟨(R u119 Z1193 119),Z5038,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u118 Z1958 118),Z6042,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u119 Z2819 119),Z6883,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R u75 Z555 75),Z4012,Z7751,(R u75 Z555 75)⟩,⟨(R u32 Z1426 32),Z5185,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R (R Z6212 u52 52) u74 74) u116 116),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3035,(R Z7045 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R Z747 u11 11),Z4760,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1578 32),Z5363,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2286 112),Z6448,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3254 119),(R Z7217 u74 74),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z189,Z3536,Z7486,Z189⟩,⟨Z1070,Z4921,Z1070,Z1070⟩,⟨Z1819,Z5826,Z1819,Z1819⟩,⟨(R u112 Z2474 112),(R Z6755 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z345,Z3762,(R (R Z7606 u52 52) u116 116),Z345⟩,⟨(R u96 Z1236 96),Z5069,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2002 u55 55),Z6090,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z6914 u74 74),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R u75 Z600 75),Z4188,(R (R Z7785 u52 52) u116 116),(R u75 Z600 75)⟩,⟨Z1480,Z5220,Z1480,Z1480⟩,⟨Z2168,Z6313,Z2168,Z2168⟩,⟨Z3105,Z7108,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4782,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1627 32),Z5407,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2332,Z6488,Z2332,Z2332⟩,⟨Z3326,(R Z7248 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z247,Z3620,(R (R Z7506 u52 52) u116 116),Z247⟩,⟨Z1124,Z4938,Z1124,Z1124⟩,⟨(R Z1869 u116 116),Z5870,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2509 113),Z6799,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z378,Z3832,Z7649,Z378⟩,⟨(R Z1330 u25 25),Z5104,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2035 48),Z6134,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2962,(R (R Z6965 u52 52) u116 116),Z2962,Z2962⟩⟩,⟨⟨Z647,Z4576,(R (R Z7821 u52 52) u116 116),Z647⟩,⟨(R u89 Z1509 89),Z5267,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2218,Z6350,Z2218,Z2218⟩,⟨Z3135,(R (R Z7146 u52 52) u116 116),Z3135,Z3135⟩⟩,⟨⟨Z929,Z4815,Z929,Z929⟩,⟨(R u96 Z1647 96),Z5529,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2351 48),Z6574,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3388,(R (R (R Z7272 u52 52) u74 74) u116 116),Z3388,Z3388⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35227 ok35227)
