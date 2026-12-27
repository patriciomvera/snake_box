import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s31636 : Store4 := (node (node (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582280) (lf 9150666044325327929434) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502125765) (lf 9076428662987640897544) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 8560054944608236683286) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301739535) (lf 7895909108658213191704) (lf 5301739535) (lf 5301739535)) (node (lf 97318524510351) (lf 88520082227212) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300615) (lf 6051198665889813790732) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080995317645164718) (lf 7748398213060121411620) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1237015) (lf 8855337967672552390696) (lf 1237015) (lf 1237015)) (node (lf 12819292327) (lf 1157532866709061658) (lf 12819292327) (lf 12819292327)) (node (lf 972894631594852500) (lf 8560181039900245147660) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16913219770) (lf 8707809052178392956970) (lf 16913219770) (lf 16913219770))) (node (node (lf 1302559) (lf 1116991672091082804) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 1107978977626996778) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 9076707889463073259534) (lf 6241869909) (lf 6241869909)) (lf 3326247))) (node (node (node (lf 40134926016521) (lf 963877532305375248) (lf 40134926016521) (lf 40134926016521)) (node (lf 6789194545579406164104) (lf 1157507576733286408) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560226109437932765320) (lf 8559982879317617229832) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899561) (lf 7748380193164053757978) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 927828394321764486) (lf 918817895323631640) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8781505959783715651726) (lf 945844441963970574) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781587041621250719886) (lf 6051225687487578062860) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464106941382832) (lf 7231889380094826070054) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 819742003801809030) (lf 8855220876281263800364) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416639129) (lf 1157518573728776228) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 1044912087149379596) (lf 135804653068499) (lf 135804653068499)) (node (lf 2105593) (lf 8781596042767016542276) (lf 2105593) (lf 2105593))) (node (node (lf 7010483411371519295630) (lf 1116992771602710582) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548449) (lf 1157536168196784198) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 693635714260353044) (lf 6376087631) (lf 6376087631)) (lf 3440961))) (node (node (node (lf 900803498022609030) (lf 5829855753602429288464) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 1157552656710696968) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 8781415865796572561416) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925323) (lf 882790197145141274) (lf 1925323) (lf 1925323))) (node (node (lf 82209907429036952849055752) (lf 1080949680932519964) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879686289) (lf 1157552657516003348) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 7453223273088327909388) (lf 14027432137) (lf 14027432137)) (node (lf 8121147447) (lf 7748542329347709157414) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969714099905612644488) (lf 7896026214343152943150) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819325083) (lf 882796797234806822) (lf 12819325083) (lf 12819325083)) (node (lf 8120901717) (lf 9076473702282449567758) (lf 8120901717) (lf 8120901717)) (node (lf 3408145) (lf 8707809069770579001418) (lf 3408145) (lf 3408145))) (node (node (lf 160531650773029) (lf 9150548940839411433544) (lf 160531650773029) (lf 160531650773029)) (node (lf 178125984563269) (lf 1157552661139882058) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827037) (lf 882786898610257940) (lf 1827037) (lf 1827037)) (lf 3424585))) (node (node (node (lf 24740957921293) (lf 7600842263873569800208) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 747686058225090572) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 1062924286635638792) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167084) (lf 9076743924857162055706) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 29139004497941) (lf 1116979577463177246) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622757) (lf 1157536164975558678) (lf 12416622757) (lf 12416622757)) (node (lf 46734814781461) (lf 7305676342096147333132) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393817) (lf 8560172049193664806954) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 119859250970779) (lf 9150548926545760272430) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685058221) (lf 1157532867782803498) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 747675611254013966) (lf 50033349713947) (lf 50033349713947)) (lf 3440925)) (node (node (lf 96218610196615) (lf 9150548944137946316878) (lf 96218610196615) (lf 96218610196615)) (node (lf 118210990497927) (lf 141303082811500) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 8707556839604143472662) (lf 1925349) (lf 1925349)) (lf 3375457)))) (node (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 1117024657439916144) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906183) (lf 639585921662042120) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 7453376400973216923670) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154370575) (lf 7822131139562495524888) (lf 3154370575) (lf 3154370575)) (node (lf 131403519221903) (lf 1157507577135939598) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 8707529812508821061644) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991999184976) (lf 9076563786369625047076) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 47832447049751) (lf 7896134297435675148328) (lf 47832447049751) (lf 47832447049751)) (node (lf 16577388711) (lf 945844442769276954) (lf 16577388711) (lf 16577388711)) (node (lf 48934106587159) (lf 9076689873965052117004) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329235005) (lf 1044928579823796266) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 34636696838159) (lf 900819989488533558) (lf 34636696838159) (lf 34636696838159)) (node (lf 516145) (lf 909834887673495620) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 9076743918260092289038) (lf 8389369885) (lf 8389369885)) (lf 3522857))) (node (node (node (lf 1188989886728962057) (lf 963877534855512118) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8560118009301034123400) (lf 747686057956655112) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1663051) (lf 6272631650169745866760) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 7231889373497756303386) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1187857) (lf 8043744270026546003992) (lf 1187857) (lf 1187857)) (node (lf 3288719377) (lf 1157554856136638478) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 7305604284502109274124) (lf 5436465229) (lf 5436465229)) (node (lf 974931) (lf 8560054953404329705510) (lf 974931) (lf 974931))) (node (node (lf 963870386419851398) (lf 7896107278036934131756) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711622837) (lf 1157533966891794468) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164759) (lf 9076870017950147264524) (lf 135804116164759) (lf 135804116164759)) (node (lf 3350935) (lf 1107993268392460356) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843072142) (lf 1080966173606936634) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105529) (lf 1157552660871446598) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 7748380189865518874644) (lf 14967070935) (lf 14967070935)) (lf 3195205))) (node (node (node (lf 122893) (lf 7822104113566684741648) (lf 122893) (lf 122893)) (node (lf 90673421238059478307602444) (lf 1157555955245629448) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 7748515291257270468616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 8707755000186771390490) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 97316511015049) (lf 7895963155152276619294) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174686353) (lf 141297177231380) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 738667312487628812) (lf 14027399313) (lf 14027399313)) (node (lf 8523800631) (lf 9076707902657212792870) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 8855337970971087274030) (lf 1269787) (lf 1269787)) (node (lf 1532075) (lf 909818394999078950) (lf 1532075) (lf 1532075)) (node (lf 14564384981) (lf 7453178238191565750286) (lf 14564384981) (lf 14564384981)) (node (lf 3178773) (lf 1044946172009840714) (lf 3178773) (lf 3178773))) (node (node (lf 125905692598437) (lf 1080973870188331080) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 1157560357721391178) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826977) (lf 9076707892761608142868) (lf 1826977) (lf 1826977)) (lf 3244363))) (node (node (node (lf 95118293082253) (lf 7600959357463881646096) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 882794047046451212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629901) (lf 5682236762817187397644) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007367613317292) (lf 9076843004048964386842) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1243039680132481045) (lf 8855220874082240544808) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12148056213) (lf 1157554856673509398) (lf 12148056213) (lf 12148056213)) (node (lf 102762974726248130400632852) (lf 8707628891700623392780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950812216) (lf 9076680883258471776298) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280084) (lf 1116988373556199470) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091053) (lf 909820591874850858) (lf 16980091053) (lf 16980091053)) (node (lf 14832853195) (lf 7748398200965493506062) (lf 14832853195) (lf 14832853195)) (lf 3359007)) (node (node (lf 127004935774343) (lf 1080977168723214414) (lf 127004935774343) (lf 127004935774343)) (node (lf 7896134315035445444742) (lf 141303753916532) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925315) (lf 7305658333195195957270) (lf 1925315) (lf 1925315)) (lf 3514795)))) (node (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335497) (lf 17247928353) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 6124994647185017716744) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1107967979625021462) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 7600842268271616311320) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458746027) (lf 1157516373229092878) (lf 131404458746027) (lf 131404458746027)) (node (lf 113813078204559) (lf 6051207673089068548108) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279994892218925104) (lf 909817292467552292) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118208171548823) (lf 927833890671411240) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655861) (lf 1062938033081122842) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 909804098328018956) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980484317) (lf 1107978974741299242) (lf 16980484317) (lf 16980484317))) (node (node (lf 86441664234464075638292494) (lf 9150512902146787754038) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 96718788214909369626001440) (lf 1044942876494856260) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 9076861011850404134926) (lf 14832853149) (lf 14832853149)) (lf 3457325))) (node (node (node (lf 92919001325703) (lf 963882483530252364) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154485291) (lf 882794046778015752) (lf 3154485291) (lf 3154485291)) (node (lf 129207314784459) (lf 7748380183268449107976) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150666052578913616040) (lf 8560054946807259938842) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 26939175854089) (lf 7379454319987958022172) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288670225) (lf 141296774578190) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 8707556834106585333772) (lf 5436448785) (lf 5436448785)) (node (lf 8389566549) (lf 9076563787469136674854) (lf 8389566549) (lf 8389566549))) (node (node (lf 84628054252200188107210760) (lf 8855364991469339918380) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 1044925284308811812) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 8707529813608332689422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 8707809067571555745862) (lf 3514795) (lf 3514795))) (node (node (lf 270353) (lf 9298077857433082495048) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 1157555959406379078) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 7453250299084138692628) (lf 14967038111) (lf 14967038111)) (lf 3342661))) (node (node (node (lf 221199) (lf 7379409277394614468624) (lf 221199) (lf 221199)) (node (lf 130303739125925) (lf 725157614727577612) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 7748542312855034740744) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 8707773014585280905242) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697043081) (lf 819742002056183838) (lf 114908697043081) (lf 114908697043081)) (node (lf 1523892) (lf 747686058896179222) (lf 1523892) (lf 1523892)) (node (lf 5839167571) (lf 7305658327697637818380) (lf 5839167571) (lf 5839167571)) (node (lf 135805189939383) (lf 945847188998209574) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6107144219) (lf 918829989951537198) (lf 6107144219) (lf 6107144219)) (node (lf 4094074925) (lf 1044926383820439590) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 693632415725469710) (lf 14564368585) (lf 14564368585)) (node (lf 3277079) (lf 9076870052035007725642) (lf 3277079) (lf 3277079))) (node (node (lf 125355869667493) (lf 954875279644983372) (lf 125355869667493) (lf 125355869667493)) (node (lf 1026937276964839618) (lf 141301337981010) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1810593) (lf 9076743921558627172372) (lf 1810593) (lf 1810593)) (lf 3162451))) (node (node (node (lf 94568470151309) (lf 918813497277120528) (lf 94568470151309) (lf 94568470151309)) (node (lf 1433647) (lf 909815644810723340) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 7231763265011608305676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856700463) (lf 1071941381495046170) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136316053) (lf 7896026211044618059816) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 141297311449110) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 7305793435686459179020) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775456441) (lf 891806192492920874) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386186381) (lf 900818889976905780) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341791) (lf 1044928582843695146) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 9076563774274997141518) (lf 122610245066907) (lf 122610245066907)) (lf 3260709)) (node (node (lf 1035923583082487942) (lf 981901275455766612) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646665) (lf 6051162634893771505672) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 8707610882799672016918) (lf 15638241445) (lf 15638241445)) (lf 3342697)))) (node (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168319113) (lf 1157503178686709768) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 6272586614173472079880) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 738675009069023258) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96217938911367) (lf 8855337958876459368472) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 891801246435426318) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439662223) (lf 7748308127873434304524) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192074449) (lf 9076743930354720194596) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100615985488007) (lf 9150666016837537234984) (lf 100615985488007) (lf 100615985488007)) (node (lf 8120639529) (lf 1107974029354909722) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748119) (lf 945832895347048460) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056893) (lf 909834884653596740) (lf 1056893) (lf 1056893))) (node (node (lf 87421577519247) (lf 9150548930943806783542) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564833) (lf 141300398456900) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 7748326146669990330388) (lf 16980353229) (lf 16980353229)) (lf 3424565))) (node (node (node (lf 110511187435657) (lf 963886881576763476) (lf 110511187435657) (lf 110511187435657)) (node (lf 128654538801323) (lf 909815644542287880) (lf 128654538801323) (lf 128654538801323)) (node (lf 1053955576194228418) (lf 7305676339897124077576) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906726059) (lf 9076563780872066908186) (lf 15906726059) (lf 15906726059))) (node (node (lf 82208726765350394861289480) (lf 900805695837372444) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879702697) (lf 1157507577538592788) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 6125057699778824273932) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 7453376409769309945894) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 101715094462601) (lf 1080958477025542188) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548475) (lf 141298250973220) (lf 1548475) (lf 1548475)) (node (lf 9076798001593970114710) (lf 6272568603073497448462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 1044943972986585158) (lf 3211529) (lf 3211529))) (node (node (lf 1319057) (lf 927851482857455688) (lf 1319057) (lf 1319057)) (node (lf 1728707) (lf 1157560357452955718) (lf 1728707) (lf 1728707)) (node (lf 761945) (lf 765693308298412052) (lf 761945) (lf 761945)) (lf 3260743))) (node (node (node (lf 614427) (lf 7379454313390888255504) (lf 614427) (lf 614427)) (node (lf 130304007577765) (lf 725162012774154252) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 909801899304763400) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 8560235090792355086362) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7674638256168252850316) (lf 900806795349000222) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363464596172608667668) (lf 882794047717539862) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 119860996235458) (lf 8781397853597086302220) (lf 119860996235458) (lf 119860996235458)) (node (lf 1117028512710705334) (lf 1107976775718043686) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 120409073901723) (lf 927837189206294574) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107381) (lf 91270270582822) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 738668411999256590) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 9076843034835289964626) (lf 3424537) (lf 3424537))) (node (node (lf 161631296618535) (lf 1080976069211586636) (lf 161631296618535) (lf 161631296618535)) (node (lf 179225630408775) (lf 141302814376040) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105553) (lf 6125012669280108625942) (lf 2105553) (lf 2105553)) (lf 3424597))) (node (node (node (lf 112161730035853) (lf 963849493550907408) (lf 112161730035853) (lf 112161730035853)) (node (lf 61026049777679) (lf 1044923633632083980) (lf 61026049777679) (lf 61026049777679)) (node (lf 43435743043599) (lf 8707502790911056789516) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080995317913796814) (lf 7748380198661611896868) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954862087519273109) (lf 7527172394363048755240) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416639143) (lf 747686059164614682) (lf 12416639143) (lf 12416639143)) (node (lf 121510330671253) (lf 8707745985290935238668) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058409375531192) (lf 8707773023381373927466) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 8117288054694580748428) (lf 927840487741177908) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325111) (lf 1157555957527330858) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 7748524301755060109326) (lf 120410684874907) (lf 120410684874907)) (lf 3211559)) (node (node (lf 22542605918217) (lf 9150666042126304673878) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 7748263089678137262088) (lf 57729259970569) (lf 57729259970569)) (node (lf 1062977070777794724) (lf 7231889371298733047830) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3375473))))) (node (node (node (node (node (lf 1589382) (lf 3506545) (lf 1589382) (lf 1589382)) (node (lf 89464347826477860678565896) (lf 1080983765792981082) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595147973) (lf 5682236760618164142088) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 765694407810039830) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603766799) (lf 6198817661073102192664) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221931) (lf 141296640360460) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405666967755) (lf 6124985642184786214924) (lf 131405666967755) (lf 131405666967755)) (node (lf 1076488969238724782) (lf 8560054952304818077732) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 30238650343447) (lf 9298059825442386935848) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292311) (lf 891801247240732698) (lf 12819292311) (lf 12819292311)) (node (lf 990909030104334484) (lf 8707754992490189996044) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 138554170359994) (lf 8781596028473365381162) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 17044242358287) (lf 7896107283534492270646) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 1157560355573907498) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 8560235084195285319694) (lf 8389369947) (lf 8389369947)) (lf 3408169))) (node (node (node (lf 40134926082057) (lf 963877532842246168) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 725164211529007112) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262138234951729288) (lf 8707556831907562078216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 8781397861293667696666) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927837190414786694) (lf 7822347312344609701912) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8781505959783715618958) (lf 1044923633766301710) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297806) (lf 6125012663782550487052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818463007429755056) (lf 7305676356389798494246) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 963857191877664902) (lf 783720901618548780) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16711622839) (lf 882795697723179044) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631447) (lf 9076842996352382992396) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105585) (lf 1044942873474957380) (lf 2105585) (lf 2105585))) (node (node (lf 8191075032088930599054) (lf 1135007170112225334) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105533) (lf 945864784204152902) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 7748371182666264117268) (lf 6376087583) (lf 6376087583)) (lf 3473729))) (node (node (node (lf 900812294115631238) (lf 6420151563962208682000) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 59926403964965) (lf 1062938031873163272) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 765686711228645384) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925291) (lf 9076680874462378754074) (lf 1925291) (lf 1925291))) (node (node (lf 79724190736521) (lf 1116978477951549468) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174686381) (lf 1157554856539291668) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 7748371178268217606156) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 8707773021182350671910) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7969822190145161576596) (lf 9150404811357684154414) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564859) (lf 1157532867514368038) (lf 1564859) (lf 1564859)) (node (lf 5973385241) (lf 6125012664882062114830) (lf 5973385241) (lf 5973385241)) (node (lf 3440913) (lf 8781596046065551425610) (lf 3440913) (lf 3440913))) (node (node (lf 160532187643941) (lf 963880279876485192) (lf 160532187643941) (lf 160532187643941)) (node (lf 178126521434181) (lf 1157554860163170378) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827033) (lf 9076680871163843870740) (lf 1827033) (lf 1827033)) (lf 3457353))) (node (node (node (lf 42333143965709) (lf 7896026197850478526480) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884109) (lf 1157516373094875148) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 9076870015751124008968) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 8707908122574102265882) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46731190542357) (lf 7379472340983537303592) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622741) (lf 945844442500841494) (lf 12416622741) (lf 12416622741)) (node (lf 64327135158293) (lf 7453250294686092181516) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393785) (lf 8707746001783609655338) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1286173) (lf 963865986225324078) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 891806195512819754) (lf 12685058205) (lf 12685058205)) (node (lf 104575551798932480008470554) (lf 9076545759876487626766) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3473693)) (node (node (lf 127005338443943) (lf 963883578411368526) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 1157560360003092588) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876163) (lf 9076491721079005593622) (lf 1876163) (lf 1876163)) (lf 3408225)))) (node (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402149) (lf 1135039055949430896) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125705) (lf 9076437670186895654920) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 7748542320551616135190) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301854223) (lf 6641584554839210524696) (lf 5301854223) (lf 5301854223)) (node (lf 96218744414351) (lf 725164211931660302) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967695) (lf 666609718449569804) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991999184944) (lf 7748515306650433257508) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1252047979033116695) (lf 8855364989270316662824) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16577388695) (lf 1157540563290570778) (lf 16577388695) (lf 16577388695)) (node (lf 52232641470487) (lf 7748542315054057996300) (lf 52232641470487) (lf 52232641470487)) (node (lf 14020102025498824769596) (lf 9076843012845057409066) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52228882882575) (lf 918834387998048310) (lf 52228882882575) (lf 52228882882575)) (node (lf 499769) (lf 1157536168062566468) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 1044913186661007374) (lf 14832853205) (lf 14832853205)) (lf 3244331))) (node (node (node (lf 84122371432583) (lf 107214598553654) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118009301034107016) (lf 1157516372826439688) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 50033081294923) (lf 7748371176069194350600) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855486620552901755048) (lf 7305676349792728727578) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9346855575561) (lf 1080947481909264408) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583703087) (lf 1071945231530573838) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 7453178237092054122508) (lf 7583965263) (lf 7583965263)) (node (lf 8389599349) (lf 8707628905994274553894) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 9150485875051465343020) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 909817295487451172) (lf 12416524441) (lf 12416524441)) (node (lf 122609976533143) (lf 1107962482066882572) (lf 122609976533143) (lf 122609976533143)) (node (lf 3416479) (lf 7748542346939895201862) (lf 3416479) (lf 3416479))) (node (node (lf 270367) (lf 1116994970625966138) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 1062958374515998790) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 747678909788897300) (lf 14967070927) (lf 14967070927)) (lf 3227973))) (node (node (node (lf 221197) (lf 7895891089861657165840) (lf 221197) (lf 221197)) (node (lf 97318390292645) (lf 141296371925000) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 7453376393276635529224) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 891797396399898650) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697059465) (lf 7379481342685233922078) (lf 114908697059465) (lf 114908697059465)) (node (lf 12550856885) (lf 725164212468531222) (lf 12550856885) (lf 12550856885)) (node (lf 16174948497) (lf 9076536751577721241612) (lf 16174948497) (lf 16174948497)) (node (lf 7986667575) (lf 8560235097389424853030) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080612379) (lf 9150485876150976970798) (lf 2080612379) (lf 2080612379)) (node (lf 1532059) (lf 1157536166049300518) (lf 1532059) (lf 1532059)) (node (lf 14564384969) (lf 7748326143371455447054) (lf 14564384969) (lf 14564384969)) (node (lf 3277077) (lf 9076843030437243453514) (lf 3277077) (lf 3277077))) (node (node (lf 125906229502117) (lf 1117002667207360584) (lf 125906229502117) (lf 125906229502117)) (node (lf 954875284611965122) (lf 1157552661676752978) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1810649) (lf 8560235087493820203028) (lf 1810649) (lf 1810649)) (lf 3391821))) (node (node (node (lf 112710479126669) (lf 7896107262643771342864) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 1157532865769537548) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 6051171644292049518604) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 8781713113267584204826) (lf 1957999) (lf 1957999))) (node (node (lf 1243039680132513813) (lf 9150368779262130241576) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 101716973625493) (lf 1071945232067444758) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400518164) (lf 8781415867995595816972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445145505848) (lf 7453376411968333201450) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280076) (lf 1135002772065714222) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 1157536166317735978) (lf 16980091037) (lf 16980091037)) (node (lf 14832853147) (lf 8560054940210190172174) (lf 14832853147) (lf 14832853147)) (lf 3408159)) (node (node (lf 100617059360903) (lf 9298276019115222040654) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486430125394151096454) (lf 5239505895649074839560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128658297356482) (lf 7453232285785140805654) (lf 128658297356482) (lf 128658297356482)) (lf 3178857)))) (node (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 725156514947497992) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 6272568599774962565128) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 6272631660065350516762) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 96216999387271) (lf 819738703521300504) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384971407) (lf 765700456868823054) (lf 131403384971407) (lf 131403384971407)) (node (lf 122609439694991) (lf 6124994649384040972300) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192107241) (lf 8560235096289913225252) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615582834823) (lf 8855401018067335692328) (lf 100615582834823) (lf 100615582834823)) (node (lf 8120639543) (lf 1071945232335880218) (lf 8120639543) (lf 8120639543)) (node (lf 65426780905495) (lf 9076707888363561631756) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980484285) (lf 7453376426261984362564) (lf 16980484285) (lf 16980484285))) (node (node (lf 86441664369572614550798358) (lf 927841587252805686) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564861) (lf 1157552660737228868) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1107963581578510350) (lf 14832804045) (lf 14832804045)) (lf 3506477))) (node (node (node (lf 110511187370119) (lf 1117004870861127756) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342104577880981547) (lf 1157532865501102088) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 129207314800843) (lf 8781397851398063046664) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 8707628899397204787226) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 7896026204447548293148) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583703081) (lf 1107974028549603342) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 8781343810401557757964) (lf 7583965257) (lf 7583965257)) (node (lf 7852433461) (lf 7453367402570055188518) (lf 7852433461) (lf 7852433461))) (node (node (lf 84628054252200188107194376) (lf 9298086849239174463532) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11584834534455803985946) (lf 1157552658589745188) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9076798002144061571222) (lf 666610817961197582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 8781596043866528170054) (lf 3547567) (lf 3547567))) (node (node (lf 1319071) (lf 918844283602698312) (lf 1319071) (lf 1319071)) (node (lf 1614019) (lf 108862456627270) (lf 1614019) (lf 1614019)) (node (lf 14966972575) (lf 7748398204264028389396) (lf 14966972575) (lf 14966972575)) (lf 3162439))) (node (node (node (lf 352271) (lf 7600770206279531741200) (lf 352271) (lf 352271)) (node (lf 103915460059277) (lf 1157503178955145228) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 8560199052099731406856) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091621) (lf 8781559990880253329434) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114910844559497) (lf 7600959365160463040542) (lf 114910844559497) (lf 114910844559497)) (node (lf 1523894) (lf 1157516373765963798) (lf 1523894) (lf 1523894)) (node (lf 1522266157846528083) (lf 7453232280287582666764) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136356019618006) (lf 9076743931454231822374) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 102815008792731) (lf 7822347324439237607470) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107765) (lf 1157552658723962918) (lf 8389107765) (lf 8389107765)) (node (lf 16711885013) (lf 9076491716680959082510) (lf 16711885013) (lf 16711885013)) (node (lf 3293463) (lf 1107996566927343690) (lf 3293463) (lf 3293463))) (node (node (lf 125356406538405) (lf 9150548943038434689100) (lf 125356406538405) (lf 125356406538405)) (node (lf 1630279) (lf 1157560358258262098) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 1044916485195890708) (lf 1777873) (lf 1777873)) (lf 3195219))) (node (node (node (lf 112160656195725) (lf 927820696531877904) (lf 112160656195725) (lf 112160656195725)) (node (lf 25841409253391) (lf 1157536164304470028) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 7453124193896525578252) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 9076870025646728658970) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136348821) (lf 8855256902879259574312) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 1107974029086474262) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330785941) (lf 7453367388276404027404) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315186360) (lf 9076689890457726533674) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506572230797) (lf 7822338320538517733428) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228309039) (lf 1157552658992398378) (lf 4228309039) (lf 4228309039)) (node (lf 14967070923) (lf 7748515294555805351950) (lf 14967070923) (lf 14967070923)) (lf 3309861)) (node (node (lf 1035927981128999046) (lf 9150666041026793046100) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259987013) (lf 6124949611188743929864) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 8781397859094644441110) (lf 15906676933) (lf 15906676933)) (lf 3211631)))) (node (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 725160912994074632) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 7305604282303086018568) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621357445551554600) (lf 6272640667264605274138) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113810124955783) (lf 9150485864056349065240) (lf 113810124955783) (lf 113810124955783)) (node (lf 7010555477762724118670) (lf 1157533965415399438) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532684431) (lf 8707538819708075819020) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192074417) (lf 1044925281288912932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118208171532423) (lf 1080956278002286632) (lf 118208171532423) (lf 118208171532423)) (node (lf 8120639513) (lf 1157560354500165658) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 9076743917160580661260) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056889) (lf 9076707919149887209540) (lf 1056889) (lf 1056889))) (node (node (lf 122606218076311) (lf 963870384271835190) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105535) (lf 1107993271278157892) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 8559982885914686996500) (lf 14832738461) (lf 14832738461)) (lf 3359035))) (node (node (node (lf 110512261177481) (lf 131954482593904) (lf 110512261177481) (lf 110512261177481)) (node (lf 128655344107691) (lf 1157536164036034568) (lf 128655344107691) (lf 128655344107691)) (node (lf 1053962173263995074) (lf 7453250292487068925960) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1958123) (lf 7453367395972985421850) (lf 1958123) (lf 1958123))) (node (node (lf 82209907356971112272592904) (lf 7822338307344378200092) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11879702673) (lf 747686058761961492) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 6272631652368769122316) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 7748524314949199642662) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094446217) (lf 1116987274044571692) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685107371) (lf 1157560355171254308) (lf 12685107371) (lf 12685107371)) (node (lf 5973401685) (lf 7748308128972945932302) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 1062958371496099910) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 954873080621727816) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 945866983227408458) (lf 1613893) (lf 1613893)) (node (lf 761937) (lf 7453367392674450538516) (lf 761937) (lf 761937)) (lf 3293511))) (node (node (node (lf 614443) (lf 7895963147455695224848) (lf 614443) (lf 614443)) (node (lf 130304007577741) (lf 1157507577001721868) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 8707809033486695284744) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127590605) (lf 8707809043382299934746) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7674638256168252850312) (lf 918821193858514974) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11363716799950966136868) (lf 891801246972297238) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119861130453186) (lf 747674511742386188) (lf 119861130453186) (lf 119861130453186)) (node (lf 135805122822326) (lf 7305793452179133595690) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 102265185861787) (lf 7896161322331974303790) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685107373) (lf 141298385190950) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 6272640660667535507470) (lf 16711884953) (lf 16711884953)) (node (lf 3490073) (lf 1062964968565866578) (lf 3490073) (lf 3490073))) (node (node (lf 161631833489447) (lf 1117004866230616140) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167279687) (lf 1157560359734657128) (lf 179226167279687) (lf 179226167279687)) (node (lf 1712289) (lf 6272586621870053474326) (lf 1712289) (lf 1712289)) (lf 3359067))) (node (node (node (lf 918828892453732493) (lf 1080943083862753296) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 61027123585039) (lf 1157552656979132428) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028197556239) (lf 639588120685297676) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080995317913796782) (lf 7231889378995314442276) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 116560313385109) (lf 7600959370658021179432) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416639127) (lf 765700457674129434) (lf 12416639127) (lf 12416639127)) (node (lf 990910679573217476) (lf 882782500563746828) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16980336827) (lf 909820591002435626) (lf 16980336827) (lf 16980336827))) (node (node (lf 8117414157133615939732) (lf 954862085505450036) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325103) (lf 93466273333281) (lf 12819325103) (lf 12819325103)) (node (lf 14698569883) (lf 891790799330131982) (lf 14698569883) (lf 14698569883)) (lf 3227943)) (node (node (lf 57727112241189) (lf 1080981566769725526) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 8559919828922833928200) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 7305676347593705472022) (lf 16040927463) (lf 16040927463)) (lf 3408241))))) (node (node (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824421) (lf 1117012562812010586) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 7453124191697502322696) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 7453367393773962166294) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789811215) (lf 6420178589958019465240) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524477583) (lf 1107974028415385612) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 6272559594774731063308) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 8781415881189735350308) (lf 1974385) (lf 1974385))) (node (node (lf 47830836387863) (lf 900812292907139112) (lf 47830836387863) (lf 47830836387863)) (node (lf 16577454263) (lf 909815645750247450) (lf 16577454263) (lf 16577454263)) (node (lf 990910679573102740) (lf 8781541968785162420236) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 138554170359994) (lf 945849388021465130) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 34636696870927) (lf 8855337975369133785142) (lf 34636696870927) (lf 34636696870927)) (node (lf 516157) (lf 891820489163980868) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 8707809036785230168078) (lf 8389369941) (lf 8389369941)) (lf 3424553))) (node (node (node (lf 1188972293469110281) (lf 963877533244899358) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 8560081976655523119240) (lf 738678858701897736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769480) (lf 693629117190586376) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 747682208323780634) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837191354318991) (lf 927825094578389016) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8781505959233624260750) (lf 1157552657113350158) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125265038) (lf 6272586616372495335436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974965) (lf 7453250308979743342630) (lf 974965) (lf 974965))) (node (node (lf 963870386419859607) (lf 819749698637578284) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416622761) (lf 1157532867380150308) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 1062926485658894348) (lf 135804116164807) (lf 135804116164807)) (node (lf 3187075) (lf 1062957271984472132) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843104918) (lf 918836587021303866) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515697) (lf 1157540566243360838) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 9076536755975767752724) (lf 6376054815) (lf 6376054815)) (lf 3506497))) (node (node (node (lf 900812294652502150) (lf 6862873421732043227152) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926403915789) (lf 1157554855733985288) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 9076563770976462258184) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 7453376403172240179226) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015053) (lf 6715371534432717832222) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879653521) (lf 1071945231933227028) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 8560027917512914272268) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 8781559997477323096102) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7969822190145161576584) (lf 819750798149206062) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325083) (lf 891803996489564198) (lf 12819325083) (lf 12819325083)) (node (lf 8120901705) (lf 6272586617472006963214) (lf 8120901705) (lf 8120901705)) (node (lf 3457297) (lf 945866980207509578) (lf 3457297) (lf 3457297))) (node (node (lf 160532187676709) (lf 9150666034429723279432) (lf 160532187676709) (lf 160532187676709)) (node (lf 178126521466949) (lf 1157555959674814538) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827025) (lf 7748542319452104507412) (lf 1827025) (lf 1827025)) (lf 3539273))) (node (node (node (lf 42334217707533) (lf 9150404794865009737744) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 765700456734605324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 5460875833932270125068) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368015970476) (lf 8781695098869074690074) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46732801155093) (lf 7379481348182792060968) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058213) (lf 1044923634303172630) (lf 12685058213) (lf 12685058213)) (node (lf 64327135043605) (lf 7748398199865981878284) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077785) (lf 8781532978078582079530) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944730714125) (lf 9150666020136072118318) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091061) (lf 1157533967294447658) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439179) (lf 7231889366900686536718) (lf 121510733439179) (lf 121510733439179)) (lf 3490077)) (node (node (lf 100616656707719) (lf 9150666037728258162766) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211393151111) (lf 141303217029230) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925351) (lf 6272640665065582018582) (lf 1925351) (lf 1925351)) (lf 3440993)))) (node (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824393) (lf 141302814277665) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 6272559592575707807752) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 8560199059796312801302) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301985295) (lf 6715371531134182948888) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 738678859104550926) (lf 131403384971431) (lf 131403384971431)) (node (lf 122609439695047) (lf 9076464693983683182604) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279995991998988336) (lf 7748524313849688014884) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 87421443301511) (lf 9150512894450206359592) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968320663) (lf 1044923634571608090) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 8560199054298754662412) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025498287898684) (lf 1062942978333311018) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 52231030431767) (lf 7896134305132256542774) (lf 52231030431767) (lf 52231030431767)) (node (lf 499761) (lf 945863684692525124) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 9076842997451894620174) (lf 14832853197) (lf 14832853197)) (lf 3309867))) (node (node (node (lf 92918464454791) (lf 963880284506996808) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 765700456466169864) (lf 1400875) (lf 1400875)) (node (lf 1486237360290627659) (lf 6272640657369000624136) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9150634525732254580904) (lf 7453250302382673575962) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 26939175854093) (lf 1116976278928293912) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288702993) (lf 1157555955648282638) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 7748326142271943819276) (lf 5436465169) (lf 5436465169)) (node (lf 8121131093) (lf 8781415882289246978086) (lf 8121131093) (lf 8121131093))) (node (node (lf 13745439023113) (lf 900814491930394668) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622825) (lf 1157536165915082788) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 5682263785514463297550) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 8560199086184591867974) (lf 3449251) (lf 3449251))) (node (node (lf 270365) (lf 8855355999663247949896) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 1157554859894734918) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 7231889370199221420052) (lf 14967070879) (lf 14967070879)) (lf 3260741))) (node (node (node (lf 352269) (lf 6198808649475800924176) (lf 352269) (lf 352269)) (node (lf 97318390292621) (lf 1107974028146950152) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 7748524298456525225992) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 7748542322750639390746) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114910844559503) (lf 7896026205547059920926) (lf 114910844559503) (lf 114910844559503)) (node (lf 12483739828) (lf 738678859641421846) (lf 12483739828) (lf 12483739828)) (node (lf 1728595) (lf 6272640659568023879692) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 8707809049979369701414) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 32437673631771) (lf 900815591442022446) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550758555) (lf 945847192018108454) (lf 12550758555) (lf 12550758555)) (node (lf 16711885015) (lf 8559982882616152113166) (lf 16711885015) (lf 16711885015)) (node (lf 3293461) (lf 1062960570519355466) (lf 3293461) (lf 3293461))) (node (node (lf 98967590600869) (lf 8855365009061525962828) (lf 98967590600869) (lf 98967590600869)) (node (lf 1026932878649893058) (lf 1157554860700041298) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1810641) (lf 8707809040083765051412) (lf 1810641) (lf 1810641)) (lf 3457357))) (node (node (node (lf 112711552868493) (lf 9150485859658302554128) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 891801246301208588) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 6124958620587021942796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574799) (lf 1062934182240288794) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516339658901) (lf 7379517376979811090472) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 1157555956185153558) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530437) (lf 765688910251900940) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955257345633878072) (lf 7748524317148222898218) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736230924) (lf 819754096684089396) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9298010295745849426076) (lf 945849391041364010) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122610245066955) (lf 8781415869095107444750) (lf 122610245066955) (lf 122610245066955)) (lf 3178789)) (node (node (lf 819750800968704134) (lf 1117005965742243918) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8486466154191170060422) (lf 5534653800828964536328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 7748380190965030502422) (lf 15906709733) (lf 15906709733)) (lf 3211625)))) (node (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 97318121808009) (lf 1157502079175065608) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502109321) (lf 7453160220494521352200) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 7453223280784909303834) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113809185431687) (lf 7822320290746845429784) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015105872015) (lf 1157518572252381198) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717199) (lf 6272568601973985820684) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107217) (lf 8781596025174830497828) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118207768879239) (lf 9150548923247225389096) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 88521021751322) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 8560235083095773691916) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060608667254972) (lf 7748524331441874059332) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 86441664369572614550798350) (lf 954863185017077814) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564857) (lf 1157554859760517188) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 6272586620770541846548) (lf 16980353237) (lf 16980353237)) (lf 3359023))) (node (node (node (lf 110512261111943) (lf 112163273293900) (lf 110512261111943) (lf 110512261111943)) (node (lf 102816082665643) (lf 891801246032773128) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478226456770) (lf 9076545756577952743432) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1941739) (lf 8781415875692177211418) (lf 1941739) (lf 1941739))) (node (node (lf 44531361882121) (lf 819740902544556060) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583703057) (lf 1157560353694859278) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 693631316213841932) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 7748515307749944885286) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84122774184073) (lf 927836089694666796) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107371) (lf 1157554857613033508) (lf 12685107371) (lf 12685107371)) (node (lf 9076770979996205891734) (lf 5682272792713718054926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 945864781184254022) (lf 3383707) (lf 3383707))) (node (node (lf 1319069) (lf 8855365006862502707272) (lf 1319069) (lf 1319069)) (node (lf 1630403) (lf 141300532674630) (lf 1630403) (lf 1630403)) (node (lf 778329) (lf 8560054943508725055508) (lf 778329) (lf 778329)) (lf 3211591))) (node (node (node (lf 614415) (lf 7895918111459421437968) (lf 614415) (lf 614415)) (node (lf 130303739125901) (lf 725160913262510092) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849541) (lf 8707773004689676255240) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057823949) (lf 909811794909413402) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 6493974569610265067656) (lf 7896107270340352737310) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1482805) (lf 765700457405693974) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 7748380185467472363532) (lf 120410953392339) (lf 120410953392339)) (node (lf 136356019617974) (lf 1044926380800540710) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 120407194837147) (lf 8855364992568851546158) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107757) (lf 1157554857747251238) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 7453223274187839537166) (lf 14564368537) (lf 14564368537)) (node (lf 3326231) (lf 8781695129655400267858) (lf 3326231) (lf 3326231))) (node (node (lf 125356406571173) (lf 9150666036628746534988) (lf 125356406571173) (lf 125356406571173)) (node (lf 47834058006599) (lf 1157554862176436328) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 1062930883705405460) (lf 2105561) (lf 2105561)) (lf 3277139))) (node (node (node (lf 112161729937549) (lf 954842294296150032) (lf 112161729937549) (lf 112161729937549)) (node (lf 61026049810471) (lf 945844441829752844) (lf 61026049810471) (lf 61026049810471)) (node (lf 52232104534087) (lf 7748272099076415275020) (lf 52232104534087) (lf 52232104534087)) (node (lf 1648379043718479918) (lf 1107970178648277018) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 98966516727957) (lf 9150404808059149271080) (lf 98966516727957) (lf 98966516727957)) (node (lf 34638307581975) (lf 1157560354231730198) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 7748515293456293724172) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315055288) (lf 7748542331546732412970) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 121506572181645) (lf 918833288486420532) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 1062942981353209898) (lf 4228309023) (lf 4228309023)) (node (lf 14967070875) (lf 882783600075374606) (lf 14967070875) (lf 14967070875)) (lf 3326245)) (node (node (lf 1035927981531652230) (lf 1080980467258097748) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 40136939708425) (lf 7231754255613330292744) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 747680009300525078) (lf 15906676901) (lf 15906676901)) (lf 3244399)))) (node (node (node (node (lf 22541666230281) (lf 3506557) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447385737) (lf 1157506477221642248) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 7453178234893030866952) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361843598065704) (lf 7231871359099246788634) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113811198697607) (lf 900803496814116888) (lf 113811198697607) (lf 113811198697607)) (node (lf 8781505959783715651750) (lf 909815644944941070) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 675616917704327180) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191877809) (lf 1062939679798427684) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782210711) (lf 1116985075021316136) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 1157516374705487908) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 8707908114877520871436) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056881) (lf 8560235113882099269700) (lf 1056881) (lf 1056881))) (node (node (lf 105014032031887) (lf 9150666024534118629430) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548473) (lf 1157560357318737988) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 8707556838504631844884) (lf 16980353181) (lf 16980353181)) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 136352529105016) (lf 110512261243017) (lf 110512261243017)) (node (lf 128655344124075) (lf 945844441561317384) (lf 128655344124075) (lf 128655344124075)) (node (lf 1053962173398212802) (lf 7748398197666958622728) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943819) (lf 7748515301152875118618) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849072140) (lf 918820094346887196) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686383) (lf 765700457271476244) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 7231862344203410636812) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 8781541983078813581350) (lf 2023543) (lf 2023543))) (node (node (lf 119307280490633) (lf 1135001672554086444) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685107355) (lf 765703206922960934) (lf 12685107355) (lf 12685107355)) (node (lf 8120901719) (lf 8707538820807587446798) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 1107994367904088134) (lf 3326217) (lf 3326217))) (node (node (lf 1315079681447624741) (lf 8043744296414825070664) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 46734412161093) (lf 1157540566511796298) (lf 46734412161093) (lf 46734412161093)) (node (lf 729169) (lf 7748515297854340235284) (lf 729169) (lf 729169)) (lf 3342663))) (node (node (node (lf 1155085) (lf 8043537100045640073232) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 725164211797442572) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 945830696323792904) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 8781596019677272358938) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674638256168252833928) (lf 954849990877544478) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11363716799950966136852) (lf 1157533965952270358) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1744981) (lf 9076545758776975998988) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7453367404769078444074) (lf 2039929) (lf 2039929))) (node (node (lf 119857371906203) (lf 8855392014166615818286) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685107357) (lf 1107976778603741222) (lf 12685107357) (lf 12685107357)) (node (lf 9150562459341049888920) (lf 7453232281387094294542) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3375389) (lf 1062977063193772136) (lf 3375389) (lf 3375389))) (node (node (lf 161631833538599) (lf 1135019264740130892) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167328839) (lf 1071986464491683948) (lf 179226167328839) (lf 179226167328839)) (node (lf 9445732885817342951584) (lf 7453178242589612261398) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539291))) (node (node (node (lf 1171471) (lf 1116971880881782800) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 1157554856002420748) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61029271330887) (lf 9076437672385918910476) (lf 61029271330887) (lf 61029271330887)) (node (lf 8855513644349823500462) (lf 7305676355290286866468) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 116560313417877) (lf 7896107275837910876200) (lf 116560313417877) (lf 116560313417877)) (node (lf 16577405111) (lf 1157518573057687578) (lf 16577405111) (lf 16577405111)) (node (lf 8117540287063797563540) (lf 9076680866765797359628) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16913350874) (lf 9076707904856236048426) (lf 16913350874) (lf 16913350874))) (node (node (lf 8117414157133615939724) (lf 963869284760207412) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 93469293838378) (lf 12819325087) (lf 12819325087)) (node (lf 14698504347) (lf 7748542316153569624078) (lf 14698504347) (lf 14698504347)) (lf 3260711)) (node (node (lf 57727112241161) (lf 9298276023513268551766) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 8707493781512778776584) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 7453250300183650320406) (lf 16577798375) (lf 16577798375)) (lf 3441009))))) (node (node (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335525) (lf 9298276037806919712880) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 7748272096877392019464) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 7748515298953851863062) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863553039) (lf 7600770210677578252312) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403519221927) (lf 1157506477624295438) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967751) (lf 7231790286609372577804) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946281) (lf 765702104391434276) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447000599) (lf 918826691416653864) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282290327) (lf 1157536165243994138) (lf 12282290327) (lf 12282290327)) (node (lf 1761367) (lf 891789699818504204) (lf 1761367) (lf 1761367)) (node (lf 15705260218) (lf 9076743933653255077930) (lf 15705260218) (lf 15705260218))) (node (node (lf 52228882915343) (lf 9150485880549023481910) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 1157533969039278148) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 945833994858676238) (lf 8389369933) (lf 8389369933)) (lf 3457321))) (node (node (node (lf 1188989886728896521) (lf 963877534318641198) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8560118005452542083208) (lf 1157515273314795528) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443753096) (lf 9076491713382424199176) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 9076545766473557393434) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 927837191354310790) (lf 954846692342661144) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288719405) (lf 1062938032275816462) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092016033906830) (lf 7231817308207136849932) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958547) (lf 7748398214159633039398) (lf 958547) (lf 958547))) (node (node (lf 963870386017198214) (lf 7527172396562072010796) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416622745) (lf 891802896977936420) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 9076861010750892507148) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 9076861041537218084932) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627843104910) (lf 7896161328929044070458) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515681) (lf 1044943976006484038) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 7231871355800711905300) (lf 6375989279) (lf 6375989279)) (lf 3178821))) (node (node (node (lf 900812294652559497) (lf 7600743184681767469072) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 90671650296583557193433100) (lf 1071945231127920648) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551661581) (lf 7453367386077380771848) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 7748524308352129875994) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 7379454321087469649950) (lf 114908697059469) (lf 114908697059469)) (node (lf 16174686377) (lf 1157555956050935828) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 8707601870102859120652) (lf 16174948553) (lf 16174948553)) (node (lf 66528440148023) (lf 909818391979180070) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7969822190145161560200) (lf 7600959373956556062766) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550758555) (lf 1157533967026012198) (lf 12550758555) (lf 12550758555)) (node (lf 8120901657) (lf 7305604285601620901902) (lf 8120901657) (lf 8120901657)) (node (lf 3490065) (lf 9076743951245441122378) (lf 3490065) (lf 3490065))) (node (node (lf 99517413531813) (lf 9298239987019668127816) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 141300801110090) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 909808496374530068) (lf 2105567) (lf 2105567)) (lf 3195211))) (node (node (node (lf 42334217805837) (lf 819734305474789392) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 1157518572118163468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 5534662810227242549260) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 1044919783730774042) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1243039678521868309) (lf 7527055300772736909352) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12685058197) (lf 1157552657650221078) (lf 12685058197) (lf 12685058197)) (node (lf 102762089264516544363790356) (lf 8560054939110678544396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528305946681) (lf 882798993238163498) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85835946946058649289785356) (lf 1080959576537169966) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12684992669) (lf 909820594022334506) (lf 12684992669) (lf 12684992669)) (node (lf 14832853203) (lf 7453250295785603809294) (lf 14832853203) (lf 14832853203)) (lf 3522845)) (node (node (lf 127005875314855) (lf 9298239990318203011150) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489772093634) (lf 1157560360137310318) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892547) (lf 7231871356900223533078) (lf 1892547) (lf 1892547)) (lf 3473761)))) (node (node (node (node (lf 11208351879) (lf 3473785) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289447) (lf 141303082745889) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 666607519426314248) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 909809595886157846) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863667727) (lf 6862945483724127797272) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904783) (lf 747686058359308302) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532717255) (lf 5682272791614206427148) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991730552880) (lf 7748542328248197529636) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 100615985504407) (lf 9298086847040151207976) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 1157552657918656538) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 8707773006888699510796) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792886373586534460) (lf 1071950177588068394) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86440483642843358226989070) (lf 8855364996966898057270) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 466993) (lf 1157540566109143108) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 1062927585170522126) (lf 16980353243) (lf 16980353243)) (lf 3391789))) (node (node (node (lf 110510650499207) (lf 109964250038344) (lf 110510650499207) (lf 110510650499207)) (node (lf 32438747504683) (lf 1157518571849728008) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416455883) (lf 7453232278088559411208) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579047833768) (lf 7748398207562563272730) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 44531361898509) (lf 7895918118056491204636) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583703085) (lf 88520216444942) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 8559982881516640485388) (lf 7583965261) (lf 7583965261)) (node (lf 8121131061) (lf 765703203903062054) (lf 8121131061) (lf 8121131061))) (node (node (lf 84628054252200188107210772) (lf 918828890439909420) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622809) (lf 945846092506480676) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 7748299121773691174926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 8560235114981610897478) (lf 3482023) (lf 3482023))) (node (node (lf 270361) (lf 9150503904843137646664) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 1071965573770756166) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 7305676346494193844244) (lf 14967038159) (lf 14967038159)) (lf 3293509))) (node (node (node (lf 614413) (lf 6198817656675055681552) (lf 614413) (lf 614413)) (node (lf 95119232770189) (lf 1157560353292206088) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 891787500795248648) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 8560199061995336056858) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316510998665) (lf 9150404802561591132190) (lf 97316510998665) (lf 97316510998665)) (node (lf 1491124) (lf 1157515274254319638) (lf 1491124) (lf 1491124)) (node (lf 50033618231379) (lf 7231871351402665394188) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775308983) (lf 8781596026274342125606) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50029859676187) (lf 7600977388355065577518) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107771) (lf 1157540564095877158) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 8707556835206096961550) (lf 14564384921) (lf 14564384921)) (node (lf 3326229) (lf 1071967769774112842) (lf 3326229) (lf 3326229))) (node (node (lf 1026919682631073957) (lf 927853681880711244) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1026937276696404162) (lf 1157555960211685458) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2105565) (lf 945837293393559572) (lf 2105565) (lf 2105565)) (lf 3490125))) (node (node (node (lf 112711552966797) (lf 900799098767605776) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 1157533965281181708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 6272532573176966791180) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574767) (lf 9076861018447473901594) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525703317) (lf 7600878305864728363048) (lf 117108525703317) (lf 117108525703317)) (node (lf 846777897163456660) (lf 88520753315862) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307530389) (lf 9076563773175485513740) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775456473) (lf 8560181056392919564330) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86322065875085) (lf 7527172400960118521908) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341815) (lf 1157540564364312618) (lf 4228341815) (lf 4228341815)) (node (lf 14967070931) (lf 765690009763528718) (lf 14967070931) (lf 14967070931)) (lf 3195173)) (node (node (lf 1035927981531660455) (lf 963886876946251860) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8486466157489704943750) (lf 5682227753418909384712) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241477) (lf 8560036930209727168534) (lf 15638241477) (lf 15638241477)) (lf 3309929)))) (node (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289445) (lf 725157614459142152) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595131529) (lf 8559964864919107715080) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 7748371185964799000602) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198713999) (lf 7896107267041817853976) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384938639) (lf 882794047180668942) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 7231799293808627335180) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192107185) (lf 945846089486581796) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118209782161559) (lf 963862687690440744) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639541) (lf 141297579884570) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 8707809035685718540300) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105473) (lf 7748542345840383574084) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550765582) (lf 8855401025763917086774) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564849) (lf 1157555959272161348) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 7453178241490100633620) (lf 14832803997) (lf 14832803997)) (lf 3391797))) (node (node (node (lf 92919001391241) (lf 963883583041880142) (lf 92919001391241) (lf 92919001391241)) (node (lf 102266259734699) (lf 1157533965012746248) (lf 102266259734699) (lf 102266259734699)) (node (lf 981897982156300482) (lf 7231889363602151653384) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906726091) (lf 765696606833295386) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398537) (lf 7896107269240841109532) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879702701) (lf 725162013311025172) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 9076491715581447454732) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 882796794214907942) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119307280507029) (lf 7896161321232462676012) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685107355) (lf 1157555957124677668) (lf 12685107355) (lf 12685107355)) (node (lf 9076798002144061472918) (lf 6124994650483552600078) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 9076743949046417866822) (lf 3178761) (lf 3178761))) (node (node (lf 1319065) (lf 9150512912042392404040) (lf 1319065) (lf 1319065)) (node (lf 1663171) (lf 1107994370789785670) (lf 1663171) (lf 1663171)) (node (lf 778321) (lf 8781415872393642328084) (lf 778321) (lf 778321)) (lf 3227975))) (node (node (node (lf 352283) (lf 8855148803294062952464) (lf 352283) (lf 352283)) (node (lf 97318390243469) (lf 1157506477490077708) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 8781559980984648679432) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 9076707896060143026202) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7674566190327676371080) (lf 9150485867354883948574) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64324987297813) (lf 1157518572789252118) (lf 64324987297813) (lf 64324987297813)) (node (lf 117661972979906) (lf 8707610877302113878028) (lf 117661972979906) (lf 117661972979906)) (node (lf 136356019486902) (lf 1062940779310055462) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 120409073885339) (lf 9150512897748741242926) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107741) (lf 1157555957258895398) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 7748371179367729233934) (lf 16711885001) (lf 16711885001)) (node (lf 3408153) (lf 1044950570056351826) (lf 3408153) (lf 3408153))) (node (node (lf 1368103) (lf 9298239989218691383372) (lf 1368103) (lf 1368103)) (node (lf 1468220762757857351) (lf 1157555961688080488) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777825) (lf 1107966880113393684) (lf 1777825) (lf 1777825)) (lf 3391829))) (node (node (node (lf 918828892453732493) (lf 8043744265628499492880) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 61026049810447) (lf 1157540562351046668) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556295) (lf 8559928838321111941132) (lf 61028197556295) (lf 61028197556295)) (node (lf 131407143362735) (lf 7453232293481722200100) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 116558702772373) (lf 819747499614322728) (lf 116558702772373) (lf 116558702772373)) (node (lf 65424633159703) (lf 738678859909857306) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307415701) (lf 8560172032700990390284) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445854497302006923448) (lf 8560199070791429079082) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 121508719730837) (lf 9298086853637220974644) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228243487) (lf 1157554858015686698) (lf 4228243487) (lf 4228243487)) (node (lf 14698569931) (lf 9076680867865308987406) (lf 14698569931) (lf 14698569931)) (lf 3162407)) (node (node (lf 1384489) (lf 1117009264277127252) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 7305541231908302716936) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 9076545764274534137878) (lf 15369543845) (lf 15369543845)) (lf 3285391)))) (node (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289417) (lf 725162012505718792) (lf 128104984289417) (lf 128104984289417)) (node (lf 7969930299079227113608) (lf 7748326140072920563720) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608430249) (lf 7453232287984164061210) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 783713206245908614) (lf 7822338305145354944536) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781442908838841073806) (lf 1157536164438687758) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8191291231262545068174) (lf 9076473701182937939980) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107209818288) (lf 1107975676206415908) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118209782145159) (lf 7600842279266732589100) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639145) (lf 765702107411333156) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 8781695091172493295628) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105597) (lf 8707809066472044118084) (lf 2105597) (lf 2105597))) (node (node (lf 122606218076303) (lf 1080963974583681078) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548465) (lf 909835987185123398) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 8781343814799604269076) (lf 6376087639) (lf 6376087639)) (lf 3408193))) (node (node (node (lf 756688309946753158) (lf 5756068777307456864272) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1417261) (lf 1044923633363648520) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 8560054936911655288840) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 8560172040397571784730) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907429036952849072136) (lf 954848891365916700) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879686313) (lf 1157518572655034388) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 7305649320498383061004) (lf 14027448465) (lf 14027448465)) (node (lf 8523817079) (lf 9076689888258703278118) (lf 8523817079) (lf 8523817079))) (node (node (lf 6789122479188201341064) (lf 810743598894448686) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819325099) (lf 1157518573862993958) (lf 12819325099) (lf 12819325099)) (node (lf 5973385289) (lf 675618017215954958) (lf 5973385289) (lf 5973385289)) (node (lf 3375377) (lf 8560235117180634153034) (lf 3375377) (lf 3375377))) (node (node (lf 1315079681447624741) (lf 8855401035659521736776) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1459212463857270853) (lf 1044946175029739594) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 8707745989688981749780) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408201))) (node (node (node (lf 1946296333) (lf 7379481334988652527632) (lf 1946296333) (lf 1946296333)) (node (lf 130304812884133) (lf 1157509776025010188) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 1044909888126124040) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 945840591928442906) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 1080950780444147742) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 909815645481811990) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158341) (lf 7231889365801174908940) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 7748515309948968140842) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 119859250954395) (lf 954858786970566702) (lf 119859250954395) (lf 119859250954395)) (node (lf 16980091067) (lf 882798996258062378) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 7748380186566983991310) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 1071984262448529512) (lf 3391773) (lf 3391773))) (node (node (lf 100617059377319) (lf 8855392031758801862734) (lf 100617059377319) (lf 100617059377319)) (node (lf 113812943986823) (lf 1157555961956515948) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892581) (lf 7748326147769501958166) (lf 1892581) (lf 1892581)) (lf 3318163))) (node (node (node (lf 3154255887) (lf 6198808653873847435288) (lf 3154255887) (lf 3154255887)) (node (lf 97318524510375) (lf 1157555955514064908) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197523471) (lf 5682263784414951669772) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080995317913600174) (lf 7453250307880231714852) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 954862087519273109) (lf 8043681228427855724584) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 135802102669463) (lf 882794047985975322) (lf 135802102669463) (lf 135802102669463)) (node (lf 990910679573217428) (lf 7748524300655548481548) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16913350842) (lf 8560235099588448108586) (lf 16913350842) (lf 16913350842))) (node (node (lf 8117414157133615890572) (lf 1080962875072053300) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819292335) (lf 141298653626410) (lf 12819292335) (lf 12819292335)) (node (lf 8191345281055680184474) (lf 909805197839646734) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309863)) (node (node (lf 57727112224777) (lf 1117010363788755030) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 630578722407284744) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 7748398205363540017174) (lf 15638257863) (lf 15638257863)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p31636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c35e8533133541ce83880df20be191c39089a10e46267c38f89a30e2e17641d783ad20e622d40d6858906ae41bc387838f06320c6c40b881d11ee224c39587310ff61d94348816d096612dc02e898910ce00f406e5073a0e2037c391871f0c6a197c330905f0c8e1c844d0899f0e2e41cc376880910162044395872d0e62205c3fe875b20f2224c0d78133003641ac43382b5096e1a4283cc71f13461c5c07780ed132a25b42c2907786a61c3a839c31b062e224c076896ca0e34184391871f0c6a197c33085cf075e0e8c838907320eb22d4037817ea0e7417c323872113421c8c4cf871f13461c5c2ea83af075216241ab870f20de205c1c7831906361cac47b88930ff6051c348803d09662622838c72113421c7c4d185d50b9e1ad427f8994a0df0d5c2c486ed0e1e41b64048819102d41ae2ec83af075a01b406e50018d6a15042c286ed09d240044045069838a0f121dfc3bf038b1ec43ba81c4a0cf3edc0ed50658ee6418e3ef87aea0c318d4821505f8e46267c39089a10c26262430a88f70c2218d441585d90baa0b3c82f85f320ba109a82fc7230e3e0eb41d48661038e08ac82ec0350005416e406881aa0b3109c1158989004623da5bbc58902d91a065bb8a7d04822cd233fc6810bca19fa82bc34705a541562ea83af0752050c0038146a0a720ac001505186960b4a827cb7717be09d45aa504d8e461c7c319865ea097180c33c50498696056a823c60507dd41163bb873790261cda821c71f0dfa3ece2bd8afc8f031e047d983da9f0f3e1c5f15041802a0fba81fc7230e3e18e432f431186e60c441c8503d857e071c110471b8e3614f42cf85be8f4b14f438d831306e61b1c1c886eb0f4a1e821f7c3b507dd408e26090228b0316040b6492b8b8e24aa81dc4bb000640241d9841ea0730e6c2e381a6a06f0c9c16750358bde0f42819c1c705dd40c60b782eea04306d42c89020a05f1e5c16f502d836a0d741bc83b0a0570c9c19082cea05317dc0e950278be2074a442c087010a2212812c2b704d5408e1e3841ea04316ac2ee501f8aa213fa469c3b3097616ac80b88d30bba10bc2a883d08d471c8c26386a2a03b07841104a6b94d229ac1d8501b878e164c23650198e461a8a80bc58b0b1a0f42443c8870106224280ac37f05a5404e3438674a01709740ea48d38976402c2ee48cb91a6021c04288ca91a7234c0418946a0230ecc1e7500f87020df4169500d838e08aa805c401093d40261da83df000524ae24f84a50c7a19ea494c6a719851e96396880a8b0316fc3af88190fc5133e2c084ce82cf1e940b34509925224ac38d8508899f167c2675007864a0c7c16750058c7a17aa801c1b50b3601bc0be44cf8a76133c2df84e70fc6400640c87d69fff170c24f47cf878e14123c9c5870c9e092422687930fd21f3a7fec8190f2d3fee114801708492c965928b2307613fe62f783ce9fef18342f54ff586860c04169480185ca07523c8c8010f213fce31a86629fe30afc1b081c704c93fbe1ad82d09fdb06dc7ea85d507613fae1e384fa9fd305b416f8761101a1e627f3c6430bd53f962f685ea9fc70d8415f83b0827f06dc09f4fe1878e109a7efc6350bd51e963b283910e621e9259ecb3d167e0ec27eec0170005166638f85990e293f6e3538db89fb315547ea4abf85d203d255ecabd157e0ec27ebc6070bd505160db855902893f560db8144834306cc1be81a09fa718ec7e64fd18c0a17aa7e7c63f0bd51c661ab87189f9b180c2f5450b85d20b3a284c50b0a1216fa7e5c6030db53f163218fc49f930ed429284da9f8f207c3cd4fbf87723efa7e2c34904793f0e31d85ea87cf0ed41f3480190021d8a38cc7190b120e440b6879f10321d7a7e0c26103a93efe27a84d89f7b20643fd477d849e01c23a8c77d0fee1d427ddc27504f22a524b5c7230e3e25ac4b3864912a13eb67d683d88f771f7c3dd4fb9800a02827dbc76d0eed1f4e39187210fa51ca639487809f6b1e041ee8fb38e521ef27d8c7230e42189c31483f103ee0f640ec8fad8f761f7c3bf4f8b8e461c8430b861913391f4e30b861913f11ed63da88150fa51f2640287c895fb1c7c7c58afd0df93dde7d68bce8eeb1ca43ba4b0b8d4e2dfa57ecafd1f161c7c37f83491eee2c2c02b8b6e9f4b1c8c38f8fa49f5f0edc22c83d09eef3e2c38f86ff06923dda7d6c6a717c93dde3538f769f5717f42ff8be90a1a2ed27d3c7230e3e3e9a3a4c8130e913ea6003800280cb019453e47d58fee1f527d3c2510cc13e9622b865e9f4709e40ee4afd9f161c7c2bb86ff06922bf27d0c3f307b1273623b868713993e7e0728ac88edb204c3b64f9d818600140514f9b8d9a25a27ccc6c713d93e5e35589e693af275c35589d49f2b004400149198e461c8448e89190cde23aa7c9cb791f23016c5e24f8f90261e9a7c6c7210a4a1b4a7c5c6430c822bf27c4cbc90d4a2f1a7c3c6a517c13dee7bd8b7e9f0b0bdc0ed4f83801a000a7c0c5e91eff00140014f7d88820f1257ecf7d160e016c57e4f7d80ae01645b54f7b8d4a2e0a7bcc8150f691e2e402878a9eef2c5c02b8b7e9eeb2ed45e3847717c93dce18585309ee3149c26d4f6f977a1a9c5e34779902a1de27b6c47707b93dae576827515ad3da6391828d0cf53d9e5b9827517ad3d961848f638c161b527b0c1df0445) (ReplayFast.packedGroup 6 0x17642e783ad074611c413783bb0376071c1fe88f70f8a0acc10187330f111f0e39089a1132a224c18d8723133e1a2c4c486130a8a12cc1fd871f13461c5c2ec85cf17c21bb4324880f13161cbc3e1902f07fa266c1dd8470a05f2654449868b1312006c00f906b10cd26564688723133e1c844d0868b1312184c2a283fb0e3e268c38b83ad0746414c82f907101be03c4077896d116a0d4c18b86ed132a2024137872b037640ba838c82b1325417e468872113421c7c4d1882b0d6e25b40788992a0a72344391899f0e42268434589890c260fec38f89a30baa173c1d783a9074624943258bd517c21adc4b680f10a0a0bbc0a385ef172b08740e8499b80ba1c8c4cf872113421a2c4c486130a8a12cc38b831b0dda202c3968995035e1d0c45a806910ce0ad4060499580ba1c8c4cf872113421a2c4c486130a8a1c7c4d1871720de41c4324886700da262a4c9d05500052346391899f0e42268434589890c261c7c4d1882b132a1ad44688ff917b1234638f89a30e4226844ca86b50e46267c34589890c260fec41585d90baa173c1d488d1131611c402e8be10c962494036806f10ce22d483a831906360c5c47b889312da000c0188fd5002640f2468c649077a2e52345c3fb0e422684391899f0e3e268c82f898b0c921a2c4ca86b517c11a2e391899f20be262c257871f134619242c3868b00360fec39089a10e2e17642ea85cf075e0e8c4cd83bb11a2109430890531326219c15a86910ff61cac3e5844d00ba018c45a817f01e625b435b8be093271c8c4cf871f1346417c4c586490d16006c1fd85d9075e0eb406d8093012a25144c9867f0ce22f7a4cdc68b003617542ec841f11a3414c391899f0e3e268c82f898b0c921a2c00d83fb0b8e0ebc1d683a907460e6c008801507c206a47f68ae9133623440828892a0bf1a2c00d882b0bb217541d783ad07520e8c1cd905f11ee41e481180030022005406d8fed10ce007444950798e46267c39089a120be23dc30a83190d16006c38f89a310561c5c2ec85d5075e0ea44ca86b50a82161437688090e561f5c83c864b124a41ac433801d1126051c7ea80df09d60eec20f9081802a000a83cc71f13461c844d089950d6a0fec5f0505f87f6417c5f0868b00360fec39089a10e3e268c41585d90baa173c1d783ad07521ad435b899512da0f1c811850501e611c40018011002e036c81e8070a0bf1a2c00d83fb0e422684391899f0e3e268c41585d90baa173c1d4864b20f22494835886720be11c4213841f00ba01bc30888b5210241c435b896d1fba40f2840c721134220ac29e899b07c2000a838c71f13460d5c2c48723133e12dc15a81b10e42268438b83af20e141d638f89a306ae1624391899f096e0ad40d8872113421c5c1d786b50a8241c6376880910161cac396875f0e861f940b580bd0b7e05240c3807d2072234282fc723133e1c7c4d1864b124a41e4345801b0e42268438b85d50b9e0ebc1d483a307760f1c4ca86b50a82161482f86110dda202439587d709d6037c0a3889301c641d282fc68b003620ac2ec85d5075a0ea42128fdd04511a2e1fd872113421c8c4cf871f13460eb41d4868b0c22185447b905f148a08ac3258925038e25b435b8a4aa0bf1c8c4cf872113421a2c30a88f7006a414a0c6c1010e3e268c38b85c7075e0e6c2c483570b7e05ac1c8818d02920694468468b87f61c8c4cf871f134617642e7868b0c961924492898b20f241c482f847100ba01b40378867116a06c415a858906ae1b8c3a0872b0ebe416682c816ca0f31c8c4cf871f1346192c4928721134220ac2ea83a906320c6c18b907911ee224c4b6903d1faa41ce0098002a0e31c844d089950e3e268c35a8a4b0e4226844ca85410e3e268c35a87170dda202c39687430e46267c34586491316192c49283fb0bb2173c83986e308e2105c5ec46e380ba01b443381b10dc51a2e1fd872113421c8c4cf871f13461c5c5228bd5081a105c839868b0ffa1cb4405907920e2265435a85410dd941c639089a107f6291483c8bd5081a105c5ca8bad07e21374838853d20ff0f6c83ec3c320f73e3c3d9507986320c6c47b803d112541c61fd8a4517aa103420b8723133e41cc34587fd0e5a202c3ac8a0f0e42268438f89a30e2e17542e786ed0dd61adc838850512da04c407888928d170fec391899f0e2e17642e785c70d221a2c25784ab096e19ac4c5899310ce11c406184a4a0e70acc15a88f70076219a838c1010d7a0fec2ea85c717aa10345d685370a26266a82fc3fb0e46267c38f89a3078e262c3248a45082e2f5282cc5d50b9e3fae06f85048dc712dc06046e18016000a1fdc71f1346191c1fd85f30baa173c39089a10bda417c5ec86b5132a141435b896d01e622d42c483570e2e177c36a8bdb0dc21b8c50680df01e2224c7f581330f7e1d5a7f5c71f13461c844d083fb0bda417c5ec86b5132a1adc4b685f30baa173c28280f1112617d42ec83ad0752006c82c43fb8c6a1c844d087230e3e17542e7865f20c20fec2a08545132a3fac4c443fba0c21c8c38f86350cbe417c32387211342268c38b85d50b9e41c406f90730d6a1adc4ca896d09f603c407983bb078e224c45a89890b120d5c1fd87bf8e56205c38643fb8e46267c259872113420c6c0d787170baa171c3ab87bf101204bc1fd86eb0202)) (q (ReplayFast.packedGroup 6 0x20d439089db0e3e277439189d90bb217541d783ad0752061435b86b512ea27440e3892f0c96291403c80f3028e2b0c450812d00ea000c574800d01b50616101805d03761c844ed871f13ba17541d783a9030a21c43c188bd00f216241ab81c712ea0c5c46880df01c209ea468c1ad1fd11e0e10183bf0e3e277439189d900d21e0a0c2c3bf0e3e277439189d9030a071c3c141858e46276425b82b50362080c02e81bb0e42276c38f89dd0e2e17541d783a912ea0d4c18b868f1142051c06f82df0f2e1e64395872d0e821e7c3b080bd072206145bb88bc830b01f41d7816f2072236c0c28b168d1f1c844ed83170e3e27741a981bb0a8e1a3c3c3c72b0f2e0b6a347c72113b60c5c41a871710121bb43088669901e000a101c1bb077e1c844ed871f13ba1c8c4ec85d90baa173c1d783ad07520e8c10186110c2618544d989070cd221c434781b10f0e09ac0e3897506a623dc0bf88bd124a109411481470c1a228446880e1158e1a1c5614925862e006c01e88a10a8e038409982df1ffa1d5a47bc72113b60c5c38f89dd06a61c8c4ec8615120e184c4d983bf01be0b7c3cb872b0eae23dc00d803d1142151c09948f78c2217642ea83ad07521094114860d17c21a1c5f288d18c7e3da2407c5d90baa0eb41d480351ff51f1600b82288f0f1a3c39189d9077e1c7c4ee8783925e192c5f0468f8e42276c39189d90406184c4d98615120e19a443883bf0e3e27742e783af07461adc35a897513a2071c497807b117a03cc0bf46698bb20ebc1d6803b01b9080e1df872113b61c7c4ee872313b2173c1d783a30f8a25d410181c711a224bc45e864b02fe2f8407986b513a1080e39089db0e3e277435586690e4617c439086290bf6276c48383190c5e22d43e2897503760ba438f89dd0746173c1d7817f117a0d5c2c481ad0baa0ea43c388710406006c00e827b828e2282101c72313b212dc159871f13ba1c5c1d6839b04061e0c3c2872b0e5a205c3a187a10ffa1c3c05f83910d1e01f413d82a312d51e1e39189d905661c844ed87170bb20ebc1d680dd003600e410188a10f0e151c397880f0dd923463e289750cd20efc38f89dd0e4627642ec83af075a071c10e892f01ba01ec43848b58be21c8c3908601041618a23e2c71f13ba1c844ed831706a61adc0dd871705b61e5c3cc872b0e5a202440d86ed0b721c2a334c71f13ba1c844ed86ab17b10efe45a82d50cd21c7c3918631047e1c844ed89dd13b217642ea85cf075a0e8c3e286b513a22344132903f0bbe17b42f984fb11ee1b7c30989b3083a3e345ce83bf167523de59990691725234638f88b50e4618c40e587888f8b22d4334871f0e4618c439089db13b21f140e381cb120e197c30a85e50c522f6245ac6690e3e1c8c31888350e42276c4ee89d90bb20ebc1d689750d6e2a0c3e282510bea41340e9882b041203745258871112702ac5588867801e000a415cbe516fe0eb41cd829d16b609d44a847c58e3e1c8c318823f075a0e8c1328b39207e17b42f98bd91732184c30a87c1878241940e0466980ba1c7c391863104c219a400d87c30f8220d439089db13b22f6430986151366417448347c38e42276c38f89dd07520e8c35b86b512ea274417780df01e603c445e88a1035a16241ab816d0a8e0c6c09986e38ebe20643ab46698e42276c38f89dd0e4627643e186b712ea19a43718615120d1f0e38f87230c62098439089db13b20eb41d487c10456241c30a8bd88f831c7c39185ed0f1318d432f46e38e3e1c8c318826100ba191c41a872113b627744ec87170bb20ebc1d683a907461ad417789d101be03cc07888bd114206b42c4835702da151c18d875f0e561d5c3fd81330cd2241c159801d0d2221c425580db139e1a2e04a80028cd31c7c4ee872113b61ad44e883a90e4618c413083a305de03cc41a85d9075e0eb481e800300e6199600780da8c6319a42f0866480f7058c11f864b00c201ec53e462f8c62177c31743fd946e28cc1f98a4087f700b400142ab875a0ea47bf8228831b1c8c390871f0e2e17542e789a3133e268434589890966151430988d1132a224c0d7831b05562494157864b0d221ff439687590f820634099878907f906360c6805d132a224c34589890bb20ebc1d6801b003e0374433418d8e46267c345898909661c844d086130e3e268c15589250c961c5c15786910ffe1cbc3f387a30ffa1cb43ac87fb0e561e3c3af83fb17c21adc4b68355132a224c18d81af11a215141d483a3049206ec17780df01e604bc0c688b48557265444988d10e46267c39089a10d16262430983fb0e3e268c41585d9075e0eb41d483a30f861adc4b686e3131619245ea868905de09bc07982ab000601cc00d802301b623dc007903c8d131c8c39081cb038e18c2155c3fb0e46267c38f89a30c92291439089a10d1626243098bd50b0e2654449831b11a215142598717075a0e6c02e87c50d221a2415582b3056a19ac4a288f710ce084c06182a28f8b06bc2ea85cf0ff61ff4395872d0f961d6422681330f130eec7f546e38e4226844ca8893063606bc34589890a8a1c8c4cf84b3205e1e2402e806f00da22d443382b50dc61d043a187450e561cb4397875f0eb21e8c3f3818d02611e26817872113421c7c4d187c30d6e25b44ca889306361c8c4cf868b1312184c2a284b307f6) (ReplayFast.packedGroup 6 0x14c24b6c7210e4628242ec85c7095612dc4f6887d012a127a49ec90708ce115c35a8bc7009e2a0a483c4dd120e24be1d98924920f24bc05f85d90baa0eb41d4893d0bc617d42f6841d120e1ad45cc8bd9077a1854482896b844608ac4a8c0090005241e48386b1173124f638f8723017e1c842ec85c70cbe413481f85e50bd218dc24e893d0d6a27b44a88907170e2e5c23b8b8a92a31c8c39085d90baa18a43138945a0ba107a49ec5d90b8e12742ea8bb517322f945bf8bc7077a11dc4dc841d083e062c5ad82751f6124be05f84dd0e461c842ec85d5075a0e6c41d8a090d6a24945cc83bd1392107420f85ed0316413481f8b5b17ca2dfc14e827512cd24962f983d0920f1c842ec85d507760ef420e89ca91ef04d4093468187fa0fe434047c3975a2f342868be2830b1c8c38f81850f86282a46dc0dd10f522f630c891a91432e742208bc890e3185448248358bb2175421387230e4222ac4568709113920ae0108a408f87193449e41858e4606123c3c3ad07520e8c1cd800900263fb2384c61307fa2e4c340c3f51751199639187210baa176420f862f139622b448e802307f9193e39187210c5e2824455891b139218640118a40830b1924327893882cf1c8c39085d90baa0eb41d48221083e180431340bf906a1c844ed8003017e0c643408906817f1c8c4ec871f13ba02fc325892f00f606140348871096e0ad40d8870902de037c02e81670c221c844ed87170b8e0ebc1cd878713a2150435a82dd0dda2c5c4ba880b102203b4396873111421d0c3ad812f017a04040c181a511b506160c2872313b21c7c4ee88350e12000c06f807b00ba059c39089db0e2e17641d783ad117a01cc0d6858906ae05b43af86650e56241c317879f056600bc06d80930122254446d837706320e42384c709030a1c7c4ee88350e42276c2ea85cf07520e8c177899309fe25d445089d10d6e3e7a384c185077e1c8c4ec871f13ba02fc325892f07460eb413381670c2220d439089db0e2e173c1d783a900061c242f783d109ea415417788a112ea0b442a3831b068e0b740bd80e111791c263918835000601ec0b3872113b617642ea85cf075e0eb43e189070c5e0c6438489d10a0a1e1c039802f01b6004420f478781be059c308872113b61c7c4ee87170f0d1f0e0c2871f13ba20d4001807b02ce184439089db0e2e17542e786810e12274428280df0cca01cc3c3c0ef01e622844ba854705b919962ec83af075a0ea4016866504410b7635b835305ba1e0e376879710322022384c1850e3e277441a8003099a059c308872113b61c5c1d483a32002037c82a82ef114203944ba46818e42276c2ea83a906360c4c450818d0062044c7ea4669882e0f3213dd0650385062e39187210c02084c31440bf84f602fc3348013001e062a334c3bf148a061459a83ad07521e0a0c5c1670c221c8c4ec85d9075a0ebc06d8871056a1c5c25b86910ffe1cbc3f387a30ffa1cb440583bf1552283c39089db0e3e27742e383a907460e6c5748fed0352228446d85470636062c0c486ed0b7e1c241c840bf80f601740c283bf00361f0c5f0407b82ce18440c283bf106a1c7c4ee872313b21c5c2e785c7075e0eb41d1839b04de24bc157864b06aa1a04507822d0cd221c403d84b7117a1a440be87f91006052400187350e621e6c3a387870036001c00280bf15d206a41a388db134a06241994787830a0efc39189d90e3e27741d183ad04de24bc325866910e220d40018a7d166a0ea452280ab1552003c3c1c22116aa07e44834669875a20d42ec83af06df0374101cf7f01b1059e0b3872113b61c8c4ec8669120e18545608185166620d4001899311420dbc5738203025a0014520436f800e004c52081f916a5080e38f89dd07460efc1d681850406099c0b3872113b61c8c4ec8669120e185441a800306de2c3c1a389a5069e264c450854715820c64116826f00ba1c5c2e383af07362b9c0d4812d11b61f0c1b886ed06663f1c403436f830a1c844ed872313b219a448386151666171c1d7839b06dd059e0c2872113b61c8c4ec8669120e185459988350b8e0ebc1cd800302ce0dbe0a4878716a607e45208007000a1e0a0b3c185077e080c41a83a3075a09bc00180df0e42276c39189d90cd2241c30a8a0d05660c6402e82670e3e277438b85c7075e0e6c587816f068e22f403989a502b60d5c0b3836f0122063408c81a88f0f1c844ed872313b219a44838615161e171c1d7839b0026003c3c1cae7034a2a940c188da8d1f00745204669830a0eb41d4822b0446002413dc8350005080e1df88350e42276c38f89dd0e462764497864b17aa184c30a89b30cd2241a0c2c3bf0e42276c38f89dd0e4627640c289070c2a080c49781d10c9617c45ea42038e42276c38f89dd0d5609ec0e58203049e1c844ed872313b20614483861517b222d431485fb105509ee39089db0e4627640c289070c2a1c7c4ee897503a61adc2f88bd8830b080c02e81bb0e42276c38f89dd0e46276438b818513661514259861304f624bc0e389750d6e0d4c18b86ed0f0e202213dc2af0c960d5412486911f7a1e3a0c2c20300ba06ec38f89dd0e4627640c2801b007621c40d882b5096e03043a0872b0f1e09ec4ba81c7125e192c1aa824884f7061401e88a10e42276c38f89dd0d6e1a3a0c2c203077e))) (q (q (ReplayFast.packedGroup 6 0x22fc2a386648b731c5c2dc85890dda22fc18d866581da229a2cfc6b7062e0e142dc86ec8b0717cc391871f087e1e222a1c35702d90a9e05d86110be61c8c38f85d5054e12a6811878887fb1c8c25784a913d10a9e28383b301be1c8c38f87170bb2173c2e383af075a27d4492845708ce037443a81b1096e0ad434887fb0ffe1cac397875f0fce0a9c4f884d70afe18d437f814902ae22fc2c4835702d10e1635b9076854f160c38d41938d020ff45c383f7172502ee0c983850d6a02ec15385d50bb2107c5258b99176a0fd42a142a781760e1435a8193120e17642ea82a7083a2f645cc8bb507e6150e4178002854f17b421f8b99176a0a9c2f38002854f062c5ad8a110c221c8c39086270c520fc40fb821d16720f043d387af0e4a1c9c3bb87b30ee6076c0ec83db0386070415383530f4902ee1c286b50326137439187210176001c00485430bda19942fe859f0c4d19965ad8af107520e6c1878be905ee06322cfc0350c51150e2ec85d5083a150c2de8bd88a8700241d683a90062088c29fc2e901f502ee05d83850d6a064c39185d90baa171c1d783ad07520e6c20f80db0a7e133c5258bd915622e641fc85bd10de08a40f481e1002624ac0d488ca8a7f17641d683af0176036c0c985d5083e0e142a086b5120e137406f87170752197429f87871faa0454089818d0626150c114859f01da16f45d48b93148241bc1fa88b88b7b1c8c2de8613117916f639188711391167e1d483ad045217542ec841f03a6292c5ec8b99176a2d6c59c81f907e624122a1c5410d6a1c8c390871707521844313862f20023eac81e82dd12f914fe2ea85d9083e1c8c39080fb0a7e18bc34481668a7f17542ec841f106a14ec327870910de1424482453b875a0ea480645098c2a1a3a05dc3850d6a064c48384dd01be1c8c39085d90baa173c1d783ad07520e8c1cd807d001a0014007841f1fda03dc07d80bb08da037431b8509207a193c317870910de241430a8a41003a20d2284c5d50bb2107c391871f075a0ea42678661045217d43278a4b16b62ce438481f9120902ee1d6839b07460ea47f685d50bb2107c02e806f00d6133c41a82290c9e1c2443784b70175133e39187210e3e17b431385e50cc102ee0d885410d6a1c8c18d84cf017602f400f82b51391133e0d885850e421c5c2ea85c70e821d0c3a2872b0e5a1cbc3eb88170eb21f9c274870f026604bc2668355003e14c428443858326241c2c284dd0e461c842ec85d5141220f41c2853b115a150c29f80f701f61ccc267805d08ba01bc035816f127621f4157859f000a003c3b3841f0cca0aac2f085e50c4d167e39087170bb2171c1d79039093e23844f685a7010a16fc05e86bb0fcd133e3998721107a1c5c2ec85cf075e0eb41d1846d02fa18dc0a487670b3e036421e89ed10fa05540ab88e11356169c04283710b7e065426787e08b3f1c843918a090e2e17642e383af073610bc50285bd10fa0ad4252866b0d1a1ffc39787e70b7e167c2d189ff11c2046c0d447678e4220f4391871f075200140078665055640f42f686608b7b17641d783ad0b791cce3908723141217641d783ad095612dc4b689ed10fa11742dec09501b114fe390883d000514ee1c28721107a064c483858501be16f446183570a7614fc00146bb8e5e1d1229fc72111861c8c50487170bb217541d683a907460e6c08688e10ece107c7f689cb022a14fc25989ff0b4a160402e87330d751d9e390810d11c2230c2ec85c7000a1fe44f6849f085e11740ae86ba821b17542e383af07520e6c0868fd5000a06a2399c5d90b9e11b43908181127a057421789ec8d7717642e7846d08521c8435d88e1127a27b42178a05029e168c580816909be1d9c2b187330fb924f639085d90baa0ebc1d683a907460e6c3fc841f01ba3fb44e5887d022a003404289ff07aa2a6a3fcc7210e4628240158005006600c443e89cb123a18bc042861715491aee2e383af073604340d2453b8e42064c41e853a8b7b1c8441e80ed13021aec29dc003176a2e642ec85d50a7600cc20f453b8e461c844e583f507e6292c5ec80310c5d0e1639081ad035e230c45680ed14221aec4c04193920e137439085d9075e0eb41d985f308ce0f3c49e8193035e06c4456887d007203720c9c721127a0ecc26e85f3079e241c23385d507520e142da85bd0a76150c4ff88ad15fa05240c98fd50066000a3dfc7690329064e390872314121c5c2ec85d5075e0eb40808135022e044406e8425031a238443e861106ea0ad434881930ff2133e40f8768870b24f4483845707760ecc2c280df0e2e0e143df84cf12ea16fa267c0df120e0ecc1dd8457127a0e1426e85f3079e119c2e783af074616dc4c4817d099d262639087230bb217542e38989140a262c47085a713da127424f863300060274002867b0bf610924c5c5d50752055400180f7006604347ea49898e4217642e385a10b4627b4470849f09cf026c00144cf8b0a037c39087170b9e171c2678a050afe1334273870d20b61f62267c4dd01be1c8438b85c7075e0e6c26785a313fe23840d2811101ed25d64b680028f7f161438b87bf0fc50e1639085850e2e17542e383a3070a0d5c1a78355118626ac49d90030292055c0a98003140a23842d1896d0b7e133c3f087e313fe1cd439587690fae064c2738101099a) (ReplayFast.packedGroup 6 0x27a406d89c910f6007c0428a188893037c3908723141200ac455831b0a8e06bc02e871f14162bc409786b50d6e1d5c4fa81ab92fe1cac079875f0a8623020c3c7230b8e0e6c1d781a911be1c7c50587211412175429884d50af227d435a8b171562060c578411f8e46171c1cd83af0352237c38f8a0b0e4228242ec85d50b46169c2d28a0313d227ec1f28531093e13542bc89f50d6a2c5c0c38ab08227037c3908723141200ac455831b0a8e06bc02e871f14161c5c2ec85d50b8e0ebc1d683a90202004c003800d002a04bc06d87570eb221ec395872d0ebe1f2c3d087e50a8623040b7903911be02dc2df85a30b4e169450189e913f6127c252842f023e10a405f818d08920dd41dd8391083e0aa44e4864f12ce064c11086770be2189a05bc7230bb20eb41d780db10f617542e384ad096a12c44f489c9017e127c22c841e8057017438f872314161c8450487170bb20ebc1d6802b07aa4154086800702260454006803101be237c0c686d713f6036c46081ab06260dd429e85a50d8e21ec2c483570e32160405b8a4e87ab1c8c1dfc83b00050c5638f872314161c8450486b50d6e27d4078897e806709dc5ab40318e3e1c8c50587211412415407789f50d6a00c2015c3ad07520e8c1cd802b1fd900c639087231412044c08a818d0dae27ec3638be880570174391871f141620ec3908a090baa0ebc1d4814301be000c0188033021a00ac002891b0c5e16f446f887b063228345738aa5056206240c18719161e05bc4604311976a2bc439185d50b8e2f44298850f13f50b6618d86e9026620443f4875a855f0fcc5ce850d171d0a9e159824907e63d9c5a94249968e2d9413a8bb083c7037c39187210e3e1c5c2ec85d5075a0ea41cd81e3083e092430885ed0c4e18bc26785e50bce17ec30085fd02ce094432f903d03760a7483582a7055e282443e898112d212cc0d882b506a61a443fd87ff0e561cbc3cb87a30622063418782d9062a22b41c5c11300050abe2ea85d9083e17ec30082a707360eb414e83bf0a8a0abc49f82b307ea28ac5248275145d0ace5b08b9704ea2d0a157c6110e2e0c5c16e42a787360eb414e8721139625c44a686b716fe2d6c13a8be4849317542ec81e3083e02ec06f87230e420ebc1d68193105e27244e589bb054e28345ec86b712e203cc07888b9106a0c6c12489050566142443780dd01b6017438c80030122024c46c8377129909260f181930baa176420f872113960a9c5ec86b712e21c8c38f83ad075208ac29d85f504921982153c1e30baa176420f81930e42272c41787230e3e0eb41d485bd045608a42fa82a70492197c330906b0a76098443789710d6e224c5414249817617542ec81e3083e26ec39089cb0b8e18cc31b849d137209244b886b71ee909260dd87231392037c38f85d90b9e03cc0e388b90c6224b40d6858906ae11b4157805d04921e442a142a78e42272c52586b705d225c20f1c7230e4217642ea85c7075e0eb41d483b30be60a9c21283cd08ae119c06e81e31412272c43e838b123a08a423a84a9146e12ac52486330c0e0f5424f867889571c842ec85c70cd6160c24e89ec89531c8400f88ad0f0e000a23ac3a9075a1c843918a090bb2175421289cb075e037443e838b123a08a45208a7b0156219c552438b8c2e20aa0f1c5f3076617642ea82a7084a0f3c27a83cd08ce115c2e383ad0752078c24f849d0c660f5411485bd07520eb41ea82290bb20ebc06e85d5084a1c8c5208bd90d6e0e2c4e4886f120a25c428480f111390f563918607052e19ea1c5c7230716180c33d809d00050e2e5e58ba90baa171c2978bdb0a1a0e2a0f1c5d9075a0ebc1d985f30baa0a9c21283cd08ce03741e784f50e46171c1d481e30c6619e430186070a5e08a42de8ba914822f2c5ed850d13860e2e43c8021122d078e15385d90baa10942f983b3079e0eb41d783cd08ce03741ea84570e461c841d4838b045212a42cf89c910de06c415a84750ce225340f181df095611dc5da86df0daa2ee2255c721178e1b7c36a8bc888eb1c8c4e484ab0e2e2f945d88bc50d1a1adc37284750ffe25c439780f30fce22e42c485be8b3f1c8c309887b0b3e0fdc2c18a488b3f1c8c5da8a370d6e007c4bf80f11155160e1fb8477147512a65d48bc108ee2f5a1eac723137227a4439861314822f6400f86b7114a03c44bc438b8bb2175421285bd175229045e08bd708ee26e4488802110e50a9e2f983b30e461c842ec85d50b8e0eb41d4839b054e0f347fc86270c5e133c22b84f50bca17ec30085fd093a088481e852f1f4e0a741c583bf0952160c2cf867113920f544fd459f93c625e435b8fab17a1160e5f28bcf17ce1adc286897c895325344ac83d512c50efe1cd83ad053a2ed45d88b4716ca1adc13a893e87171c8c3908a09139627b44ff896907aa19c45d842a78be602ec39187210e3e175415384a913ed0a9e30880bb0e461c5c2ec85d5075e0eb41d482a70b060efc233902301ba27d44f78875036212dc15a86910ff61ff43ff872b0e5a1cbc40b875910161e8c2cf897b071619942dc831b0626229c0c68681822e3f522dcc0df0e2e17542e386eb0d7a14dc080812f0b72229a332c7170baa0ea42a386e7114e3f542dcc0ed0222045c45f88dd031a0d5c1ba839087171c5c2cf897b0b721c3c1c583570dda)) (q (ReplayFast.packedGroup 6 0x2dc16e82a683d306ec391802b115606bc02e871f141608b4127893906aa0ab412380c10f1e20643a040b78e461764495867e813b0394391887b005622ac2ec83ad0752080404e89c9003e12d405b8353071a08a40c981e103d224ac16e438d8e461c841d683a90bf6189c2f085f1203a19ea1a9ca19146e1c8c2ec85c7094a292423f89e8816f1c8c41d8721075a0ea4006800f05562884110811f0be217f4313409d81ca01bc391887b00d61c84504802b11560c6c2a381af0e3e282c38b85cf075e0ea41d1880f0c2202dc03e800d001e02744f484ad0856259c04c88df0b4e0d4c1c482ad127240f44bf86b701c21bb4460880702f61cd40a487be86a71c843918a09005622ac18d8547035e017438b83a9073602f43a183530e5a0dd41c6442b8e421c8c504802b11560c6c2a381af00ba1c5c1d4839b055202f43a183530e5a0dcc1c6c80b031a1bac35e830e813b02dc007807d01ca203c3088723005622ac43d820100de1c84504831b0a8e06bc02e871f14161c5c2ea809b013a237c4b3837705520d4c05e80b90b6e12c409680bf032e408c3b489f50e6a1ad440386ec86a71c843918a090636151c0d7871f14161c5c1d487430e8a1cb4397880b0f461bb41c886b706aa25fc81e8938816f1c8c01588ab10f6039410085d50bb2107c407861f0b8e0eb41d4839b016e0b7424f892b08b2078414d8075049e088216ec0e50e4621ec3908a09005622ac2a381af00ba1c7c505871713d20b644b3867f010e0aa45568a9b017a11f423b8745153e1cbc22c87e7017e161c2df42d98e460eb41cd81e105360a8c31f867884031c8c39085c7075e0eb41d4839b002a004400b81a90452088446f85ff0be211d431389fb201204144f4808515110396391887b005622ac0d7805d1236007415880e50c9e08043968743018202e4256807d13d2402405b420185620074390872314120c6c2a381af0e2e17642ea87590f0a202c098810105b2109430882010dd6075c35e811e85b31c8c2e383af0736402400889e9143206a404288de81cb1c8c43d891b056200ac455801d00de01ac3908a090636151c0d7805d0e3e282c38b85d90baa173c2e383af07460e6c00280070016002402381a911be039406087430e5a1d644058131023e041408186bd13f6063437586e90a62184435a86b7083a27d44bf83c709aa0b2c039816102f50396391802b11561c842ec85d50b9e171c1d483a3096212b405f89e9093e129422c841d0bf618a42f880bb85de14144bf80e513e901be391887b00d61c84504802b11560c6c2a381af0e2e17642ea85c700de02ec25884ad096a02fc4f489c920120b7448d801d026628743ad8005000e0024398849f1572204422c811f05b2107216ec723201201ac38f8a0b0e4228242ea8035204627d435a8ac880df01ac3908723141200ac455831b0a8e06bc38b83ad07520e6c15482b1055a259c48d893903c201bc0998a1d0eb60014003800b0e620a6c55c8811049e047c11182d98d7a184437540bb8e4621ec0358721141200ac455831b0a8e017438f8a0b0baa173c16e801f139201bc03a8ac90d6a1f3c4fa406f80360ea41d68723003a246c05d82210376007c4e4880f0c221c84504831b0a8e1c7c505871700de40f44bf86b70f060b7a05dc7230b8e0ebc1cd800f0026078454381a912ce020c46f406f8e3e1c8c50585cf075e0ea41d1835706a60d3c460897f135205ec81e8153001e078446f8a870106259a035c7210e46282401588ab0636151c02e871f141620ec1d483a301be01ac1c6835706a60d54460897f127205bc079900300d202fc43d84b105ba006c00f801d1392246c407903d038e40d4311801702cd01ae06f87210e46282401588ab0636151c02e871f14161c5c1d780bb0b7616242c28587118227d405f816f01e601bc035897f127221ec35b82ad022640e446f82d90dda184416e801f003a2724407891a85bb06bc09980c10eb220343a142d9835e202c408872d0e621d0c3d0875b017a0e440c4812e82271c7c3918a0b0e422824079897f0d6e22ac2ea8011000a408c4e4801f149502ee3908723141200ac455831b0a8e1c5c08980bb0022001400781870c220b6437586bd023e112216cc0df0e421c8c504802b11560c6c2a381af00ba1c7c50587170baa171c1d7839b1012204439587310ebe1d6c2a1812f118205bc0d288df020a27ec29884cd20020b740d5c9f501e625fa0c3c5d90baa0eb41d48229084a193a08fc7230baa171c1d4839b0a6e0c3c4fd8107031902ee08980df0e421c8c504802b1156151c0d7805d0e2e17642ea85cf0b8e0ebc1cd81a911be047c0c38449020a27ec23a849f0a6214dc4f486bd017606ac26a84f5140611ac05f842b07fa2f0c54f8581030a0214460806910f506ae015871f0e46282c3908a0913ea03dc35a816f162e060c55840bb81be1c843918a09005622ac18d8547035e017438f8a0b0e2e191c0f180bb003606ac4fa41878e46171c089839b075e06a446f802b1156061c4fd81050891061e2e385d50e4600ac455839b075e06a446f84750a6e1af429880df0e42282418d8547035e017438f8a0b10761c5c2ec8449020606340c386d109b212a449581eb0032006c0d5c13305b21d5c35b81aa89531c8c41d8641087911d639185d9075e0eb41f2800b07c2) (ReplayFast.packedGroup 6 0xd60dd803d0e561e5c38f872314160d5c3908a09022200d44bf86b7062e0b6a088c0ad0e4620ec3908a090b7a18bc7d48ae6806b02b40dd803d0e561e3c39181c70412087449c80350e4620ec15540358e3e1c8c5058357005617641d783ad01b221ec03082ad14c6091c529822d006902ce39180a900c202cc49c40e58d6e0c5c16f40b3838e010c02380f120a902b601e872b0ebe1c7c3918a0b0b1206b40158721141217641d783ad01ba21ec05789f5022e1adc4bf80e50a86018449c81c7015a272432780f1016502b601587230bb20eb41d780dd10f61c7c5058589035a00f4395875f022e1c8450486b712fe03942a1806300f602bc4fa85d5015a3f82072c723015e27d42ec83ad075e00ac06e887b0f961d7c38f8a0b0b1217542e783a901be03940a3850511560eec1e380bf00c612c4088844c822f1c8c01e872b102e1c7c50583570b121c5c3854111830a28540e3801d1235039639183af0752175406f8147115603844bf85d9075a00ac06e887b1392193c05881c700c224e2059c7230bb20eb41d7802b01ba21ec2ea83a9028e287400f88aa815f1c8c2ec83ad075e00ac06e887b102e1f5c3af871f14160d5c2c481ad0e42282438b85cf0d6a15043878647015e150c2758063077611c403d40af8e4617541d783a901be038c05740b18e4617641d683af0056037443d871f14160d5c2c481ad0baa0ea40b68a1501be007c057c147115502b639185d9075a0ebc01580dd10f600f4395875f0e3e282c1ab8589035a02b41e380bf00c605ac0a48afc815b17c439185d9075a0ebc01580dd10f600f439588170ebe1c7c50583570b121c8450487170baa173c20f85ff0c5202b40308063127201ec0e3847112fe191c1c240ad835a416201ec71f0e46282c1ab81ad00561c8450485d90baa173c1d783ad0eae00f44bf80ad1156151c18d8131025e006c06f80e301ba27d443d801d003e246c4e480af0376071c49c80610a0a0ab41dd83c7017e12c43c940af87520e8c17740ad8baa0ebc1d480ad02860c5457840ad901200ac390872314121c5c2ec83af075a02c44fd853d015a21ec06e8189026a00dc01c891b0c5e0c6453d8ac10dd605940c840ad8e421c8c50480b113f614f43f1876b0e3e282c2c481ad00561c5c056838706260634072810f026a237c2d285bf032e02cc0578a14815b2024391803d12fe1c8450480b113f614f4056879f0e3e282c1ab81ad0e2e0e4407283150dd21b1c0c6810f11be0dc416589a881cb41541ea40ad8e4620ec1c782b1055a246c49c89930e421c8c5048717062a04d405686ec816304541ea40ad8c2214ea01ec79f0ed61d5c38f872314160d5c0d6802b0e42282438b85d9075e0eb435b831701ca22ac0c385b50a7a15144fd89c915e2044408b88df031a0dd41c8819700fa036443d80b10e4617541d48389056202b448d8197007a237c0888fd481631c8c3908a09030e15144e4853d13f616d43ab80e511560c5c3cf876b0e3e282c1ab81ad00561c5c52d8111022e237c0c683750722065c15880b1123600f450a41878e461c84504871f14161adc01581871505062601b80390b79061e1d783a90e461c84504875701ca22ac2ea818701be050c18b871f14161adc38b88090dd21e7c3b58357035a00ac2ec83ad02ca06444fd8111022e237c0c68375031e0e4403e80ad031106463f1876b0e3e1c8c5058589035a00ac3908a090e2e17641d783ad0d8e063408788df0b4a16fc0c8807d015e062606c887a830f1c843918a09062e1c7c50586b70e2e2024376875701ca22ac56481870e3e1c8c505872114121adc57886110e421c8c50482d502c600ac41d85d9075e0eb41d4813501ba21ec031807b031216f48398228831317642ea8427078e03f20c3c6110e421c8c50483170e3e282c35b83570b1200ac1d683a914ae296c46881350376285411581ff1235039618b81ad0a8e038409740c18e423d9205dc7210da900ae391802b077d01be2f7862680d717c42f540358e460eb41cd807d04e60a6c4b3402b8e4600ac455883b006a01bc008800d001e024c04a896713d219fc0358add15a62bb47b5847715c2191411c806d087101ae3918035005622ac037809111be02544f485a70126259c1bb8011000a003c0c38611001a01f4035872114120c6c2a381af00ba1c7c50587170b9e0ebc1d1811f02061af40c686eb100e202439a872b0ed21d7c0ca814902f623042c4814d0a8626a4070809d859625fa037c7210e46282418d85470e2e17642e383af075a0e6c06d800700160024017802d035216f431788df15ce2a945a9811f0312060c35e8b0f0dd6201c39a879b00de0a6c5b9827312cd01be38f8723141608b41a389a9069e0cca01ac06b0e4600ac45587210baa173c1d683a907460e6c43d806f01ca027400d8005000e002c0048035139212d40f48611043a03044b382a30bf6189c2f780ba81831c8c2e3839b075e06a446f8721141200ac455831b0a8e06bc02e87170552020c0608a890e86047c39686bd10161baa0f4c72310f6039404e8035139212d42e3800507360ebc00381a911be0024005801b005622ac1d683a9044607a414d8967010608045488a891f76047c3018aac84031c8c04e8009075a0e6c002887b0036039401a89c9096a0ea411181e90536259c00585d91256)))) (q (q (q (ReplayFast.packedGroup 6 0xc4001403d874600ac2e783af0e4600d4460817f00ca2a0c2ec83ad01ba21ec52580ab156200f438f8a0b00c604bc0304065874600ac2e783af0e4600d4460817f0e3e282c3908a090d6a1adc0d540638e4617641d683af0056037443d883b149602ac7ca8ab080c3173c01583a3075e1c8c01a88c102fe2a0c05f883b075a2f84137844703922e6400183d109ea00440068310807b02fc01587230e3e24e4318818500c900d6015871f0e46282c3908a090bb20ebc1d683a907460e6c01a810100ce03747f6887b115600f405f8063142a007c00e89c912362a0c35b897f00c218c40c28a7c80c30eb41d1853b038e3fc4311903f04dd00f6390872314120eb41cd83a3075200d408080671fda22ac18d85470bb20ebc01580dd10f600f438f8a0b06ae162403d86b50d6e27d44bf809d20362724327801f142a02c403080df206624e203dc5d9005600f42e7846f0c8e1c843918a09075a0e6c1d183a9006a04040338fed11560c6c2a383af01ba21ec0b1871f14161c5c525906f150604b400f801d0c22018456489c9123624e480d853b01fd019e0d6871f0e46282c2c48357003602d44fa809d00ce05ac07188ab0e4228242a3831b016203844bf80df107617542e783a90746141417785f700f602fc09883cc80f71c7c3918a0b0b120d5c00d80b513ea027407188ab0e4228242a3831b0162037c2ea85cf01c225fc1d483a30a0a0bbc0d6806702d600ac41d85d9075e0eb41e380b3040621ea033c7230e3e282c2c48357007a00ac38b85d90b9e1d94398881d01ca01ec033846e81cb1c7c3918a0b0b120d5c00d80b513ea027407188ab0e4228242a3831b0162037c2ea85cf01c225fc1d483a305de14142fb83bb0ec61cbc3e6803d005620ec21f83cd080a0394098843f0bb2171c2268a7d07fa413424e40e58e461c7c505858906ae006c05a89f5013a038c45587211412151c18d80b101be17542e783a309fe00f401583ad0c8e0614072826b0c860d1c2bd870281cb2c1c2228a5e816306b405840e3813a00f401a81010e3e1c8c50583570b1206b4015872114121c5c2ec85d50b9e0ebc1d683a90746050c18a80f101be25fc0b487610eca1cb43988799103a039438781bb0c8e09bc088409d807a00d4080802b0e4617642ea85cf0b8e0ebc1d4839b0292069446f814d029e26a4501857f013a22ac0a1831509ea2a0c5cc8bc708da110c05f40b5807a00d4080871f0e46282c1ab85890e42282438b85d50b9e171c1d783a907361ad42a0810d0292069446f814f140615fc266870b10361cb43ec84e901be038c05a410d8e421c8c50485410e3e282c35a803d006a04041ab8589035a00ac38b85d90baa173c1d783a9021a22ac0a180df02d21d843b2872d0e621f6440e84eb0e1e0eec23680bf088e2a0a086c541035a0c6c07180b182661b8c0b4403d8e4600f4058857d140502c601a81010e4620ec2e383af073602c42d085a313d2237c27381a88163157c01e816302be157c01e8149006a04040b18723107617542e383af07520e6c0ae81a9021a050c05888ab01c225fc165818d020e27ec0b287210baa171c2f286d51f2a14da086c55f007a058c0ae8149085200d438f872314160d5c2c481ad1076037c0b4875d0e6a1f6c2b184cd02ca179400185c702020e6c1d781a90e461c842ea810d0022003c45585310da6047a0b2c5c7006a04041cd83af007a058c0ae81a90e4620ec273843c825f191c0f140b1806a040401587230baa0ebc1d4814314ae02c445540b5828622aa01ec71f007a190437e40b18e421c8c504831b0a8e1c7c50583570b1206b401587170bb20ebc1d681690ebe1cac3ab87e3026616fc00d80b511b500f601a81010e4617541d783a9007a02c44558143062a2c5a058c71f0162190437f40b18e461c84504803d0e3e282c04e89f50d6a2c5a04ec7230736171c01a8101075e069446f871f14161c8450487170baa151c18d8105020627ec0c684d50a661af405886b7013902c61ab85890e1641b437440af8be202b62fe85ea807b1c8c1cd85c7006a04041d781a50296237a01ac71f0e46282c1ab85890e2e00f43958817006a019e323870c806b019c01e872b0ebe00ac391883b0bb2173c238803514b63ea405780b113ea0f1c4e44035825e1c8c01583a3075a00d413789390bb220ec1d78061048a21ec0568ace825f1c8c01583a3075a00d413789390bb220ec1d78ae914fa018443d80ad9f520372033c03500561c8c1d683a3017e02b41378939030a019c53e40ad817e00d401e872b102e1d7c38f8723141616240d6802b10761c8450487170bb20ebc1d683a90746191c1c2897f05de037c2a1806306de21ea01ac03d0e56205c3e5871f0e46282c1ab858910761c8450487170bb217542e785c7015a00d40b286470bea0e14387897f0d6a27d40b680bf0cbe413431b82e90a0a0eec202849d07fa04bc226416d8e461c7c505872114120d5c01e872b102e162438b81650c8e1c3c35a89f5070a25fc01a85d50b9e0f1c174850482cb00d4056803d0e561f5c38f872314161624015883b0e4228242ec85d50b9e0ebc1d4816508e20eec1e389f50d6a150427580df01c622ac7d4814282cb02b401a80bf00561c8c41d81311f52296a098c723107604be031887b005e000a08bc5f7079d04462378185017d) (ReplayFast.packedGroup 6 0x14341ed4747841607c2374c3f90dd11d1619282288e8713947be473d802e00446af473b882e167a39cc4d909ae1454395435f8e0e1bf41af85808e6b0d942c0473386461512398c07306ce099a397c5ef08060f32396c32d0a891cae2b3856f0bb91c9e3b6870e8e4b0314038471d82e2056a38dc34b0d211c66343861a841f083c0f8471782ba06d40b985dc8e2b1014808470f83f20702386c4b907991c2e2a685448e130ecc2f785ea8b330d942cc470387ee0f6a1a2c33905a10cf619e83448df3131406d4345868a0ec237bc55b01f516762ce836b02d51bd630382870de708140f846ed88ca0f42375c38103511ba622083c08dcf090c37146e587ea0f6a371c1ff03811b4613886850cf91b3618390508d4317dc1e8469f86960b42348c16f02bd1a3e1da908082670d8409942a787120a9a259c66b09651a3644288868d130c6c7d8442b871210aa124c38904910b6618d82d883630c947f140b9836202e205ec1b1017919a638e868c8ccb1e743aa464f8f3a1d3a311c79d0e79187e3ef87528c331f7c3a646178fbe1cea2dfc8190f9516f63fb874a8b7720543f645b9902a1ce22dbc8130fd50e463d183908b6b1c8c18d86788b4f0ecc00143778c820dda0b6c1b902d904be1d9812e82d30d6c0b4407b836201ea05bc31b016d16961d990348b470ecc80b45a1864a40f22cfc3b31ff103760dc80dc81af06e406b40d58372035206dc1b901b505ee0da817a879b0ecc1e640d9837203620bcc1b502f105f60da817c88730edc21c41a9836606a20d2c1b30349162639186a08b0b1c8c34f43cb87660f2a1e8c3b307a1135e1dc84d687db0ed41f643e9876a0fa21f5c3b507d513661dc84d889b70ee426d4435876e10d221ec3b70879051e0db8146828306dc0a04143836e050a21bc3b7086d10ee1db843a8b0718dc7d245818e3e1c522b1c7210df1151e39086f68a8b1c8437a45438e421bca0d1c1b30345069e0d981a6830f06e40c34131876604c205dc31b017515061b390028a7f0e245b2453d800e23da29dc1990141129e0618074894306640b042a5894e1714250429f853e0e5c152418b8772000a0b3c8b506361c8c39086290316059a284c333032e0622275c81f0f2913a67bc876e89cf2f242868bbc899f0d1c11e442386361c8436943898c860e22199c4230e420cca25ac63904aa08ea259c37508ee2a7a258d07b07b512b6145800f03e906fe0fd81be89571c8418d86d30daa17542e38f7289530fcc23ed07d07b111d683d83c088df076c226c2f1059d00f61db803c88930c6c2f543778e3e0dda1c7c38f05611116466808510c510ae5b28b7307e62d82211c72108463e640c644238d861b344c8442197920ff602d8b8287ab2ec43438bac879f233c0428864877f235c042886c85b71c8c16d83bf0c3218544da43bf8e461c844f28617136d0e3e1c78200875f07f40ed438f8d9a0b7a1c6c57d15f90cce19989e286231c8418842db8e461c8416d42dd8e461c8416e43778afa1bf21bac38d06ee2ec2188c311062623ac30988e4806700cc139827916f100ce0198b3e84031c841008374871b11ec23f8ba087131c7c0ca438790c6020c4664315869208ea100c721062a1f4c100438591ae252c041886c86ef11e45e24375862a270430a88fc86e30d5c3db436f8e4606421abc8050fe90d563bc87a886231c8c390831086a727b44ab866f13c90d3e390802b13fe184c4e14333931a1b144f043158e460c5218dc5e506331c7c37f831786962bf218ac9130fa626fa158c721005616f4158861713950c4e30a861712950c464b288e90c32252216fc7230e420b7c7c589850c2a261a16fc7230e4223cc47a861311d90b764cb88f10c2a266216dc90b121a184c47d42b18e4216f448e41898e42062415886c50d862502158c72103120634363896284df00340cc80a6848f20543f942039f6a0772100c613122907a62f385df0799078e490866d123d06be1f983c0835b08240e841ab8d0e11dc4f241978ce619c4015419586921bfa0c8c947137219bc4da418f919621a20c4c9431f36258209dc13b01f5061e26582c901b5061621085d3084505fe260858d0bb905b626480d882d706d40bf4169846a40920b2c2c104d504ce1d882e104c904c62f78668825f17cc1e6411f8b82171423741138a9616bc25d85dc8223003404f410d800a032410a804281ff2f5c13a8b5281cb1e040ed40e38006001421240df851608f205fc307059d02d639187210bfe01be201806e816718247c640b18bf618a2055c45900e5027640187e90e8d00be3918721075e17641d680db005e00b4317407b856a12dc05e40678e4217f436940658a4e048a031c3b5080a0f32030c7230e4217fc314403d8c8a17aa01ac3b51ee100c63028678805700c403285cf00560e8c1d78723006a23040be85d90b8e0eb41cd83d5000a0024005800701b22ac418881a910f6237c042808313d2259c14d849f068e15e40b0403180ca00ac54187230bb20eb41d7802b01ba21ec0328a4b01562ac439185d9075a0ebc01580dd10f6019452585cf074600d446080311156007448d803d02fe20ec1d48003001e044c29f822080631c8c01a88c1107617541d48030807b1c8c2ec83ad075e00ac06e887b00ca00d4460883b0baa0ea4525803d1236007445580319faa)) (q (ReplayFast.packedGroup 6 0x3f9c3ebcb0b16dd1f2e18d8fe717051f1618d83ad07520fac00587c486a70c6c3e583528fa7071c13347cf83f607623e6c30702411f2e15983ea8f7f0b5c0e147af97b21a943538bdb01662f2a213c05b178d0ff612a846c80c30e2403083fd2086109a3d2c473040501861fe8061075a0e6c31980c10539109e0608427095516fe39487f087fb1e942df838907f916fe38f86350dfa1bfc12485cf0b8e16fc352871f0c6a1bf42bd8059162d1e961248f888f2f0bc416a82ce8cbf1bfc37e85bf869615fa273c6330bd5109e030831b0e460eb41cd829d053618cc24d8678871b139c5d043778d4a1a9c2558bd286eb117413241c5838a0f02159c3ad0736004400b82a284930ddc57e406180c218dc38f838d0df909060fd81da832709e40ec40ff80160fb2030cfc501fe16fc2ec85d50b9e171c1d683a906ea0acc32f879720c21e941108061084e13ec3d784a303261124120824917251ebe07f87a7876a3e523d2c0ff0f3f0ed4370479781fe0ed47ee465f81fe0ed418d842b8bea3f7a1a9c42b0e461c841a944b388561c842ec85c70946064c4ab437581fe0ed42f9865e84932f2c26f8bd884831c8c4af895d0cda254a0c9c3ad07520e8c1cd8fbb04822cf2019c38906ea00ca07fc5bf01fe064a0cbc05b16f103fe12485ed0e460e2438f83ad074603fc0cb88b504ca18d4330419781fe065c1c484b30f4a09d40278a6689671e5c12485ed032e12cc1c483ad07520e8c1cd86890f3d1e5e2c18196896711dc2c1403380661a22120c27704ea2a4207fc1970e421c8c18d82490bda18a431380ff0bb216fc2e3849d071209043cb821d1f3a1e9c7dd84b30b051e9e120819707121e961d683a907460e6c3cfc05b16791e5e391871f0bb217541d683a9083e088423382610c6109060cb87210e460c6c12485ed0c5216fc07f81670b0617642e3849d07120c6c39085d508ee169c0f280130daa14dc1998420832f1c84391831b049217b431481f70c4e0fc42ec85bf0b8e03fc24e8389075a0e8c5d08b6b0f2e0904132879f032e09dc13a8a9f16963e7400780a3147602a401387a387b21e8631187bc8f3f0e8c1c480ff04921e5c1d6824104ca2dac5d085ed0bb216fc2e3849d09662d2c0b3879d00a62a7a3cec00f0b4d12ce3908723063618a41d683a903ae1a241108f9d0965090607f82490f2e2cb41c48b6b0e421c8c18d85ed0c52189c2ec85bf0b8e127438f85d50c6219842f481e3048229cc233894483c71c8c0f1479787122dac3908723063617b431486270e3e17642ea821d083e1e7431884670f2d1e761308797809a29ca3cac3b30be63f7a3a0c2090895092612485f30766197e18d8fde8b07016c29f442b832e1c8c39089650cda25a2124c5d90b7e171c07f849d0baa1074124836f08562f045d083f3171510ae2ea85d9083a16fc2e380ff093a09241b7805b08550ace2df8f92849316fc0c9c38916f23e4407fc3890b7e0c6c391871f075a0e8c0c982b301fe09242fa84af04ca18c421f865f17ae2cdc2c181fb03fe07dc5ab844b1491197e1d18389075a09942ea85d9083a1c8c1b7842b0e821e5412081e38cbe078c4914795875a0ea41d1839b16662c941f98b288e830eb41d483a3073629ec53783f314d5197e0cb8723126219bc49a458387122de45cb8bb117ae2cdc53f824107e61f02257c63708ba10e2225c00903e11126188819705b50dbe391836f032e2524336894c8567064c31b838906361c8c390871f0bb217541d683a30bda189c330865f0c52107c22e821d04c903fe0c980ff049217d41db84ae854f1abc0e14249876e18dc22441938be6160a07fc44b0b7e11cc1c4831b032607c41248741054e2dcc07f82b311cd0a9e2ea85d9083a1c8c18882b1054e19bc4804741972e2ec45eb847587e611d2345d07b07b109261c486370b8e17642df84a50baa10740c9868b08960c6c0f8847304920aca345c5bf0e461c7c1d683a30c62197c2fa82650e821e5a159cb7308ba013453d42498baa176420e83890b7e0c4415382b3049211d623a83d8832717542ec841d0896171c2df84a50c6e0edc1c4831b001e00140c9868b0f2a1e6e2fa85ea8f3329245eb81fd16ad1a2e2df8723075a0e8c0dd868b11f22394482890108ba19bc1328a7f16f20904471444b8b8e17642df84a50c6e0edc1c487230e3e17541d683a3087e18c432f85f50be6099420e844b095e1d043cb800f000a1a2c3ca4797863607c43ca80430d151e5658e8b33166e2c8413a83108e830c6c061809503e21a2c5138b1d03fa2cca345c68b148207ec515468b83f207fc5a945bf86361c8c319867a88970e24391871f087e18c432383ad07460edc21486370cbe17d413284af0d1601742ea85d9083a01f422581930b0f001402144af875a0ea44b5444b8e461c7c480890310b212bc2c3807b089616fc3a0479385de0b423c8c637087101862f6806082f305e40be836301f51e3e2cb835d02f91e261b3826a8f0f005c0fa47858aa215241f347838af613623c0c2bb01b91dae5738ae507611da617482d08ecf137426b47658be21d8e2fd85ea8ec315ec26d475f834a029a3aec361056e0ec23adc60507d51cd638386ff0b1e1cd23acca7714ea0ec23abc4c320311d5626f8daa8ea70b941a2474f8aaa050a3a6c2c30b091d1e30087468e97) (ReplayFast.packedGroup 6 0x216a0f0c3a90736075c18785d51faa07840f186cb15e9078e17b8109020e293c0fe888283c31c8c390818d131e23bc30a8990831b0634390847b079e1b0c5c18be70c7e16d20d5c3a90736075c211830f0b8e06a439083ad07462a943b58bdb06660bdc0c684450d860f3a0b3c0b302ce0e245b9416783ae059c21183e5075a0044000831906361c8c1cd81ab0bd6078433f863f0535078616d83ad0752002c11480110b8e0e6c00a81a905660d4c1888799155a023c4634167875a0ea40eb800b0452176400880db002a02cc000806706320c6c1cd830f02ce0f943d781ab05b60ac416f85eb03c22e0c55a863f08f62f9a0f0c5c7073606a439082f70d8a0efc5444167875a0ea40eb800b045200442e3839b002a06a4059800106320c6c2ec83e70946059c7e78b7282cf0ea41cd81d7061e0c640d58201071e0b7c57a8a4f021207f446340b380b6019e18c806106361c8c39083ad07462f0c03380b3071200ac5b58bc10c5222d459682670486059c0f0800f016e078c5e241678632019c059802b1782169c0b340c1a0c60f0a033c067075a0e6c1c6829d01820ed418c87e0871b03041c6806705261f7a060c06704e22d2c18c83ad07360e245d0802b053a2f0434484730181019e5a5831b0e46019c1c48b6b04ea2f141eac63b0cf509be32184ce80cf019c1c48b6a80cf2d2c1c6831906361c8c39083d501662e840158bc10c52189c0fb83f103b21dfc3dd83db00ce2b841378057160d019e283851300ce2f221eac3d50bb2171c059849c87ab0e345a583190e4619fc24d8473174200ac3448bc0871b2a7c1c4805316d50dde0bd807686df13fc1e541e38bb2171c1d6839b09460a840f143198bc20c621a9c31b07d60acc22440b3978e1a9c3528bbd01662f221a7c4df07850abe0b78078838f07e4072419788b210e2071c5e3000500ae0cb802b01830c6c391863b0cf100ae0e38197018200ac0d586110e3e17642e38473093e038c21f83d90f6e1f24216855f055718ec37e40e3876617642ea80e30799071e2c1802a832f17642e3849d055e0304015834f071206ac30887230baa071c21283530556065a1a9c0610e461c8438f83d5138e1aac4e241c78712018439183ad07360e340e3853f07aa2ec43e58a9b054211ec3ee41c780360dbc1bb80610e421c7c1d683a306a61934324893313d6099c30a890f038e1abc4bb438d87121c8c1c683d700b627345bc43d780c21c8c390871f07aa275a1c6c38900c20e341ea8bb106a611ec3e58a9a86a71c8c3908352871b1c8c390871f00b62de4343847713ca279c4da86b5078e277a1bbc4790fb50dbe39187210d0e11dc1a9c61313c90abe1a9802a85571a1c23b89b4818306ac1a785d90b9e018423585d50c221074015838906ee0ee41a982ab08820e2418d85d90b8e0eb41cd86a50bd6228431d80c1093a0a741b78b968557018439187210e3e0eb41d189ad136226bc15786b70c2a249c155896e86a70e241a9437787120ddc1a9c05b16fd0d3e0d5806117c20d3c1bb838900c22eb418d872107721a945f186d505e20f6c3de8729018217ac5aa863b209e07721a7c06117c20c6c39085070da61a945f142af8e461c7c4d6864b13610aae3e988f880573e240158473174206ac155831b0e421b4c28383da85570e245b5831b0e461c843de87290daa0bc40608b4b03ba09c413a867f178900ae1c48b6b174201845e181ab0c220c6c39187210bb217542e382ab093a2f14343802b136a279421286bf17921b4c28383d70f661edc2db83570e32404c0fb827104ea112c5a542ab8c76410c18b41ab8e3e1f64155842107e2018439187210e3e17642ea85c7095614bc18b863b093a06ac4fc89fd069e27843368bdf178a192415741ab8bb2171c24e81ab07190c5e38f85cf0b8e197a157c5c705561754255852f0842018418d87230e4217642e7831708d620cc4ea89d30bd60abc31d83d4862f171c15585d5095614bc21083f106361c8c39085d9076617ac31d849d03560d3c4f089f90cda3dda0d5c0610f8606ac5d286a9177106ae391872103563dda155c31705550c4e12781d085570c4c7bb82ab06260ed421083f106361c8c39085d90baa171c34383530056128c00883ed0fc2158421380c10a662f4c18386c91339109e1f8842105560c4c1da84270bb2171c1a984a300221f842b0831b07da1a1c35487230e4217542e785c7018214cc366857f09662c6a2b0c6870e461c841d6839b053a25942b082750fad15865a786a716b512ce2b08a00884f0c4c7b7431786360ed47e1431386360ed47f380b31ef602cc15583b508420fc418d87230e421c7c2ec85c70626109c2f5863b17ce1a1c1a98a0709461ac400889f307da135418b442781662fa2189c6a5084d0b6e30887c505b50aae03082ab062602cc7c3431380c22f3406086a917c50aae1da842107e20c6c7f38061076a184439083ad07361f7c14e8bdf209e1f8c1898919055612ca3efc31b0e4618ec3ef86788fc701843918721075a0e6c14e904f12c91f8618d8fe68fbf0c6c39183ad0736126c31d829b0cf51f7613b89548fb72ab452487cb800a169a309c7230e3e3e5a210c61300561afc1c484210f961c7c25587d99f660c5e18b87008f97184c01586bf0f962f240598f6e8f970ed4309802b0d7e0c6c02d87cb0166))) (q (q (ReplayFast.packedGroup 6 0xa4c0dc81b500e620343e3440d837206d40394107820e0a4e0d98819036a20440d981b500b62052083c1b90366041c050809f0b92176c2848293093a103440685db0ba2169c23583490969204e50f81f91599203602c804f0ac22972206c40d0f8f29c4025842d8ac22c12206c3a7037206d41d581b70efa10b401f8041081a088a032c1b3036e0192216c1b9036a1df45958643169209c451c81f903b21ddc3b68349037206d43be823b047e2032083c43f037206d42af800f000a004400688131032205c321823b047a08fc1388293020e2c145a48a39009629c43be81091655041e1d381b9036a0eac02780591596297457c8a2316062c4c3be847704422bdc21681f9020e1f1a40bc819074e06e40d981b50756205c02780591596297457c8a23160601c43be823504422bdc05281f908e6041c3e3842c902f20640dc81b3036a2c140258a7100e21df411f8235014a11cc40b481990322d9c02b8b049033016402d8afa902f0e9c1d58221169228e45cf8adf1656206440648139026158440b481983f2041c3b74817836606d440ac06716d9204e0d981b500b620460338bba901f2d8c1fa8a2c901b2d2451c870f1655202e0dc81b3036a0294217807284570e9c1d5822b0012088a00ec1b9036e07dc00e8047142520261fc83f31469201e19c86fe812f12fc04b4805864a0c740f9480389ca1ffe1fc86df07861f9430e47fd85d2409a030c58b0b5201823fdc19909421fe60ad859102d51fde42a810310951fd6167826d86b20b4a134c269073e09b23f9c5ed0ec51fb61d2839d063a074c0e685f504d51fae23f8fa08a73000416282b901450c6e15c82bd063514d629c85c30a691fa61da83b70976127a291c31f0572077c1144129800e04a20d3c7eb05a606841be81a70a461fa23f5c381023a069c3f4c5ad09b507a622c81e88fcf15442a483ec84bf097c12c818884bb095c12e81888fcb418c3f747e3892210e23f0c6010c551f7e30585ea8fbb18f424a84388fb712fc2d584a48fb3117413080748faf082400485f10c021d1c0e981ad03e60dfc18e802a8fa716042c787068f9b082c2f8832903a51e46127823904760c443c840978576025c06c47c98aae154c08b47c58c8a0dfc1bc823c8f8719143d7c7af08711ede33c8683057a40623d7c5f70d4210ec1e685510b56162c25d818c8c9716a43254791849e0c4c393879103a91e6613882388f230d6415c81888f0f166c0b5476b8b2e05aa3aec1d5064a074239cc21903a51cae1fc83c08e4f093c189832503a91c8e26d84d90a9214da213c017084d162626385888e430824367471f801e181c14b81f48e2f164c0c646cf83a20d840e946c98a5a049a363c20b03a11b1600b83ee8d8706b410485df03e51afe1b181d48d6f1b5436d86b58a9a158a311c6230f611ac61fa83c08423002410881ec8d5718343c34689825a00a2336c4450c3919961f983c28cc315dc26d465f847a0d6c11c464b8a9605fa324c3230ac50cee19d823a88ab1154200818c8c2708e41bc831f0b9d177611e85cf047104761c0811d0bb316c40d445d58c8a08ea2e7c2bf06b606222e3c4e5078516d610586010c5912ae00784aa8a7f06e40db80090a7d160e0d981b70f9915860d981b5068e056a29fc209007d14260dc81b3095512ce0da81b7157d12ae145809e821307e40ec87270eed041e0d981b71ef21de41ee81db020e04244414449836a06dc07b44458f761fba213c60d07d5108e2f285df0cce19842618588884317cc27a83d12022135c26c84150b5205fa1efc10b07ba19943de43d78a920f3e2d7818c877f180c36943b18aee10ea1d6c7791ef20f6c36381da8753030c253807307470d9c0bd439b8d9e1cca1c7c54d0a8d0e3629484d68713115c3c84387859203721a9c1fd0c3a16fc0ed433d8a96156409343338ab6158a18dc5e70bc618a218cc57709b10c5e23383cc862308e41bd823a85bf16342c984d885bb01e403982c101b505d62e5817509e60b6e07e80f7064e3f5216cc6930cc50ace31a8fe4805700ac3ae42b180561c5a13dc02b0e710926015872a840300ac19e417f805605fa089c02b022504ce015813283c700ac46941e1805640820d8c02b036106ae015902c831b00ac2ee4189876200ae124802a82cf10fc2398438820b09ec1e140bb841207ca05ac491087902ce45781031101019e2bd815c80c313542bf403381860102017c643069a08ea015c02b0006062c2f483168057019c1d683a907460e6c059802b07122cf40078055152900ae05980670632018418d87230e4217642e7802b0c52189c0198015002202d41ef83e1005e0b6423584230cfe02ec55a8be317ce228413c847b129d02ee1d4839b03ae108c18787230cfe171c0d48333031214245768aad05ee06341c3403386321c8c18d87210056189c1f8862903ee02cc1c4853f0066003456b80b71706108c05d850705e2039205bc51305ee0392019c0b30a7e0e24390872306360c64015862903ae17642e3849f05b22a5405b8032805702cc18c8105071200ac5b9410583ae02cc03385d90baa171c1d683a90736005400580111faa06a406d822902ce0f7c1f08423061e06ac0f08a8914322ad40fe82f7118a23c4082888c83c30ea41cd81d708460c3c0f082dd03c607f452782f71441078e4648909010a) (ReplayFast.packedGroup 6 0x411c325875a8f6b0fb425d83ee8f5718d43834793887612e421e478b85ca0b42350c5bb0edd03fe20280fe89570d1c3b44449851e0a040c4443785a20c74169443388b210da1ebc64106bd0a362009010848f12e416f84db07ae1362122c4ed0b3d045e1d9811684570d0c18282d2821316f43b84107871216ac21d401d8ba206d40d985c9020e133400e80b3a09215fa040c5ff080617bc315407f8bb61744235840c803b041c0dc81b50abe0074217807f010201cc0848049048e157c083801d085e01fc04081b5037201cc059810989ba11cc0848a590a1e0a32084c473051a06cc0db85070a1a04941858a848103041c0dc81b5021202ac115801d085e042435081b9036a02ac03f83d30bae176c49783cb07a20fc42f784250102013423983a7037206cc1d58005106a0f640fb82230f6612ac3b68b1f16ea08d612281c0821301fc00e842f020e157c08480b3046910c67db81dc821300742178108846b11cc0dc81b3036a06dc11a85070a1e01cc52c800d02450a361ee87b509a508d60dc81b500e629a41ee87b90faa112426984e114a902ce1db8f8300fe0074026804b07a611cc08384cd0bae17240dc81b30a6215f457d8acb0956143c0598af9040609c442d407f80fe007421784330fc60426206808180be158440d407f803a10bc2068a6d009615f4581405f80be01240288a5c80bf29440258a8a803b01fc0dc81b30142003400780a504e21d644158431087210fc08381b50102017c146801d01561df4149823f021220241e087a91ef20f6c2878ad1102620ea00ec28d0102175c08384cd00fe20ac2e481b903660284006853107561d642188235074e003c11485db084a20cc3c58a2315960fdc287801c8f1702042b0805e851b020402f807f037206cc050800f0eb220ac2188439087e08d45a2828d10661584581428d905628d40dc81b501561df41498b85164e08fc404881c80bf175c08384cd00fe20ac2e481b903660284006853107561d642188235074e003c11485db084a06d4431805f015612bc14690190f16412c42587930a222b6a3c5c3a707420eac1cc87ab00ae28b459e8b5f101e1e2a3d5caff14462be440a878a80bf175c26685c90a62205c02f850f003a0fdc509804d1459017e5b1804d14d900760dc81b5036e21ac44b88b711fa017c00e428d8bae041c266807f105617240dc81b30142003429883ab0eb210c411a83a7001e08a42ed8425051a2e145a08a3115b2143c1fb878b83fa23f2146c07f0eb210c44158439087e041c40483c10f561e2c353828d103f2a040268b7c851b06e40d981b502b60cc40528271052608fc1198b7c810310c411a828d16e2015c040428d80fe06e40d980a1086208d40078b510eb228fc4158ba7087210fc0da8561161a20cc055877d05262e44598823f103d01fe218823500fe2a8c02880818afa2c3203fc1b9036a01fc0558081048f29440258868810301fc0dc81b50156215a03fc865020e0204024810700fe08ae3538a8080ff06e40da84af0efa01fa040c6a7155d01fe028807f0afa2bfa03fc431087210fc11a8107036a06dc03f83c1078a0fc41fc84dd09c208ac07b8a1a80ff01fc0288431046a176c1d590190f521de4123856115ee2c443e7808115f20a345894857809201442be8a5c810306e40d986872026022c0408856851b181c146867c845706e40db822b008121964328a9300ae21a62be8a8a90cb0144029857d15f510c60dc81b50c8a10c431e886300e6206a431c1b903660eac1cc80a50142003c14e481b903629940298a50902f29640268ad4846b041c0dc81b5046a205c05586a91095216e7e28afa9097212c559805100a62c642b08b8090ab141c09148538242049400a852e90972e6c26685d70b920e9c0dc81b30bb60e640db882b0eb20284297841f176e2934007800d0f260fd41878af3130623540818896902f041c0dc81b3109620ac050800f001a1aa4542804b0afa205a425c107109601243548a849097041c3548ab28f2714342878af2846b10e41db8107099a175c1d381b5074217440db85fd0e1217ac40884fb0be217b441e884b10160a4c11a80f70f25212e08386a7155e15840288b14907b0e841d58267052520ee56c87c11599206e0268049152502ce0dc81b3036a06dc059407f837206cc044808d00fe214a3fbc3f103ee18b2059c0b300be1fda408c5db0ba21c242f585ed08e11d660dc81b31f71041e4088107074e0e841d583991036012c2bb87589037206c0834835837206dc01f4833809629845368a790bae0e9c0d981b50bb60eac5098229084a07f41fb88b10296231a40bcaf916062c642eb85c9074e06e40da8399061e14dc56582f7102d20ae0dc81b30022124405048178a26218c02f88b28457002c2eb81b90bb606dc20e822b008d2046415810710222a840288816905715dc0834811820e20442bb882a821328c45918109168120be7db81c0905706e40da8073037206d40558b8d0efa2cbc405828b169a0a4c11f83b7036610fc21780a11efe004451e8ba3103f0fd440ec1f90f812046083881100ae206e2bb88178afa2c2240acb0307ea288a408c1070aee2db2149c1b9036a01c2083c10705261f1e3e3880d80b6015454947c796ce10b60298a9c8527041c1498a9d00a210b2149c05900aa15845454107820e)) (q (ReplayFast.packedGroup 6 0x9724f5c62d058e161201ec5fd007927a610e887293cf1a9c70840e78296039a4f2c4bf13c70b1406d49e1809a31ca4efc7490eed277683381c08f9f0c547e2823f04e21f3a4edc6a71df527661f588a107dd275e35486a71d3d2756320843c835b14fc0d649d380b601546ad48a19056124445087e28e831a9c63d462387f207f443d86230d111c8612781d4835b1c843a08209035a07cc0e982b706fe20140c447918f22093c14949d180b601546b4440b8c82102a464c63d1191273e3218ea4939b3b4c3528ed093973c1c3528f04938f346c3528d18938b37443528dce9387397c3528e6093833d1c4dfc6a51e8926ee239843f102d26e674685f11e5d1f963f28718936b1a9c6fa49b38bbe14b436c49b18d4a3622234c6a51e6d118e2318468935f13946d949ad87f21a224d5cf0d0bda3c224d4c059134b015c77d49a39b1e17b46c544998d421c62244c499091206324d0c05900b638ca4cfc4df09c2371a4cec6a71c95266e3538e3691ef0134655436986d21bfa479c0c300e5102e20585730ad223da205c43d11e610ea1f6c51b08160fb24ccc82b0fc6124421388a10d89265e1fb812d03fa00a24cac1fd03b1264e3538dc09287250c74749918d4e3d224c7c6a71ca926363538e6693171b6c32486d293130df40d249878bea3b8a4aec95d0bde17cc7ae4981930217d42f68e9a89d738642f88e6684fb13ac13e49859dae17b476a498387e6243a4c0ce9d0be23d724bfcdd50bda374a4becf490bda3d324bdc97b0bea17dc67c497b997a17cc66349798bda34824bbc5b3034925d677f85ef1dbd25c673385ed1cd925be7ab85ed1eb520be70c85f71c811f3e0fd882f0f9d25b60c1810a92c713844b1496b89c2137c6ea4969858640624b3c4e109be322a4b2cc970be6326a223c447035d199626f866492c7137c6dc496186fe19ea4afc57d08791a2e1fa868a92bb3c942f68f229237246c1ec40bb861202ea4acc0c300e10bae10c82eb0399255e16a81c28c2717842ef828b095a1f5430980de8d171a2c358444587b2111438c495587f207fc3e04953808200fc1f881f70f81253e27b84150795042608487be929b3ce42f68f3a854f0a9c30e494b87ea171a4a3c3f509c224424a2c6a71c31250e3538e9092830fd41ec493f89ca3d6a3d1c3f70f46248a49ec6a71b4124ee3538c0e92731a9c61249358d4e3162499c6a71d0d21e643c8042926317042e6849c925b240c01f492b87ea11f2493c1ff124b04b41fc887b0c4600a2491c3f703fe1a22490c50f07b9247e6cf80571b6d24766cd80571b69246e1f883ca9233399c02b8f08922f0e0c0d247d38fa61bfa48ac4e112270fcc488c3c320f6243a326c3f30eda3e3c2db81c1035e193430d490f8a1e0f6a486c2f903e9242e6ba86a71ae524266ac86a71aad241e6af86a71ac1240e09f81430ab2010a480c5c10b9614c247ec07100ea166c0bd446988d2063247dc05b00b2351247cc16f01ed23de229818d090210e222dc00b08b508f62f0833f05a60dfc11e48f5866a0d8411d48f3891a114a37cc0710df201e2478c3270a9e3f52082c3f903fe0412477c28703dd116e1b1836108b60e7c1b1836101b601c2476c5490a0923ae28386d891d313a41ec48e78bbe1b52471c30b20a123861bf802a88b701e4262807088a7114c22d46ab86f21aaa3c9c5df0f251aae1bd86aa91bf0d740bd47938a2a1f9c26b43cf887a1e4c1e748dd8b82170c28248db8b9a174c28248d9801207ca329c5e10bbe19e432986fc834716b40d148d788ee35b246ac3210285234e039836700e9233e26b88cf09b523460db81b501e9233e2c5850484c7098c12d8188919b230427d48c9891e10f43dc8438918b0c2416748c384ea1f3a460c58b0b2610ea45fc3f307b522f62418453087122e61a482d08f3308fc3cc48b78aee0ec61d88247087922d62c5818c91671b741df48af868e0b42281c52d002a0fb2280c5030b961402456c355078522ae0fd83f30209229e17886d8914b1bbc369433b87ea07e4082425384a60cea22dc45b03192286325843c913b3f540a288978a9e0f9a419c0571aa1115607a8fd901f90ad61ff8454840712e4101409d856a02723f6c31f0fd9041e22b81068fab003c41942278c6e1f52112c227074a0892449c63b209509162098244876319041d846c380121b0a363c5f10d8d16d62f885b4911b0d1c0b048738bea21ca443c5531025019600a80648d8b183436248858bea3f023ebc53f0fad0cce19783328f930ecc3e4439b8a9a0e6a1c3c4cb070d0c5e2f983169103191411e487d8bee0f3243dc3f9078521e619581428cd312fc06c44b7876a3fda19dc64306750dbe40282ce840717342e984bb06dd02f623f82790405027625b80bd013a19a243ac30b059d21ce13081d090e317942ef844f079a12ec21c486f8c663f32436c5fb0e11212e3d5884a8fe718cc3f942a187560e6414d8607054119a615a866890d718dc22e843a90d3176c2e883b7076611aa432c1b5037202ac2eb85db036e20ac0028033007e087420e485b80a62a2a42bc6a91631212e1d085d10b021c0235dc6410bd50e4635d83908b2316440bd43a38b220e8a41dc33705a120d619a82d0828f0c9c0788555028d20ce14581f0903716440be48178c8a10e2409c3290ac51f5622b843a8f73) (ReplayFast.packedGroup 6 0x12de0038122885b12dc2168b848a7f181c1ba41ef841618040f744fd87ee1b7c1a944b7885a2e441fb8a30896709c43d2442f836606d400e815d10310ff6003804086eb18cc3cd433196ba1a945ac42a187420eac1ba826684cb06441d083ab04ce09942338aae839700740e54191803a064214bc5db0ba20ff4235419183960642119c0511531072e1a4884a839317242ed85ff0bf612920c8c07f0ba2176c1dd846d07420eac135865104ca175c0d981b5039610bc0ae84b30a0a136440f86a70321063e1db8f7e80ff0a5c130818f077601fc4328232831f0a5c0c783bb04c201fc320823f087e175c2e881c905420cc428284d886630eec130857700fd0a86259829683930724119c233003a175c2e481b30bb60ac402b885a8467175c2e481b30bb62a4c00e805105622bea0e4c3bb00fe072424a81cb803a10f20e4c3bb00fe20ac2eb85c9037206cc2ed85d107560e6414e81111016212c1588331096613f40c881cb0466072413a8b45112e28a44a38ad084672ebc5238ac5128e2baa0e5c3a707420eac1cc8b63145a2b544a38abc839308cc3c6906300ae288c3588b0283232db402b8b08831f0eec14b826100fe27e40c7829704c221a41dd807f0542000c0f586bb03960b3a0c7c2970776098403f8641031e183400b81f1039212da0c7c2970a7e0eec130807f0c82063c2ef85f103920eec0f7807f0c8210fc2168309032110b64048a3f07ea2e9a0c8c3bb00fe0f043d4801d087a11cc7bc83d9176e1a945d9418f8bb60a5c1308869031e3f5c515418f8bb60eec2eb853f083e21a42e48fd7094a19742f58601085a06445518a3f174e11fc1fa818e8323176c1dd85d7083e20243438191129219cc4e4465d8bb6172425283bb0bae107c0dc81b3175e291c55583f51196063c42f808f10a1063e0dc81b3031d10b62ed85c9094a0eec2eb841f154e290c5d58bdd07ea11fc0c84297852e10fc1d083ab04ce1174328865d0cb210b214bc3bb0bb61744214846b08da0954328865d0eb212dc0dc81b30fc200043e3880d052e027a3e3c4290b92176c3e347e1896e10a42e485db0bd6181c3e3c49d10c61f1a3acc5d10bb60eec214846d08d609543ac880c8f830ed47e847598ba2176c1dd842908da11ac12a8261047e10fc0dc81b30f821d64050801112a6203a3e0c43f0bb617441dd842908d611b41308255103a08fc24d805b163e1f043f0495380b61f8240ec4290b9206e40d985db07560e6414e880d013e0294008849c901f016c58f47e1874e0e841d58399145a2cf4407881c8f8308fc3f08005101910b611f8b2b16ce1f043f0800508591f860dc81b712a51f065958a91096e28e41dd85d70bb6107c5cf83f50f8207dc0ff87e1177d2a4651c8b2b074e0eac1108b49103a0fc41fc83f5177e2a445cf4aaf96be016c5c444f989ee13e40c646c9802a1b224fdc5f113f52ab610e862c9553164c27f4aa585c20b3a54fc5ef0c591bde2a986f683cf079c1674a638bee08545318046953b0fcc83f4a9b8be2085c5314a958a9e050a548c5ff0c5509b6184826d11891ad62c085670b2a13622a3c537119d07960f281cc871f0e3c46288870d6a135a1c7c547071e2a262a984d6950f07cc15c81f4841b0834142844a8a9f153c2aa84d6852315541484a859ec6289c541c54d10252a06497841c94ff0b1406e4a7d8be22e5253dc5490b2a063253cc007024129de15d867e94eb17d40e84a73898a11b2538c5f703a129be127823694d7092c533c21503a1298e16081d094bf0b0416281cc94b71a9c5bd4a578a0e135a52ac2cb09b203cc0af416b86c605aa529c3630ed51a061908680816f07f41fb80b691eb09d40ec46f3850a1bca470c31d062a23847e248358bc223d441a4a5185fa0b8c1674a4f8c2e418c01483c30256293626e80fa935b0ebc0fe90451359292e07a80fb0b2e05f20b4c25f02d129260fe88028d03153c3404a458bde103c3154a4181a6087c20c8046852303c40a1428385220a0a51dc301060e069251bc60b0c1a14d2476c8ed09b1283e4608a0e946b0b8417e82ce94670e34294830b10ea04a4517c147024928ae32c874c944f0c2430586da9443005446447558eaa3ad475b84e31b4d1d5651087551b51288627284e11da1287e0ad8a1d87020b4a13fc20504fd25de04f89770145286e2cb817a84ff092c13f85e103a12866009830703d928561a3823684ff092c13f8238942701cc25f809505b9284609680e886470efc7e98fcb064617bc2b143b18bca0ec2507c549079d28362c585490b520632325d01107a2192c26c4717a0220f342a48716941711641e649af89be26ba3ccc1f90e1e1e640ec4a0981360582503c5f11e11071e1fa81c6940b0edc35d41ad801206b205dc60b0175116e008845a916f190445b43ed8c120fb247dc05511f50c563218314820f18dc0834033800a00ca45ec63d1179140e30485028b07004c2c145878186161a44bc1b7036a03dc55d44098ab2225a0bfc40902fd280e0b7815a94030edc0014283850606224ffc35510f5184e263874c8a13003c284861291b3180410988d893fb3f542e5817c93f708740e949d9892200444ec49f9876e219a1b8d01306e20f624fbc6a71c0527d6321879092bf19044af49f38d4e3c224f8c3f303f603924f7c5490db127b60e981d5040e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bfa00ec01f14d2054400e80210525007600e8b8d02422bfc02fc1cb00ae2d7a00fc01d171a17442ed815100ba11b4090801e803b17442ed8151003a017423681b3036a017c2be815c80bf007400fc04b15fd00762eb85c90366176c534801f003a0ac457f4021852e10ba00ec01d0379007e2e8801d099a17240d981b501650076534801f003a175c2e481b30bb60ac402f401f803a0edc26680650042175c2e481b90bb606dc4158b850a62143c43b88a91efe28c420f801f137906f602c8b8882a30494320801d0875052e30082b28247182421541178eea255a070c6331fa101fe0a5840c80cb00845778021074e06e40da83a101c2048c52c80650efa01cc14982ef0322045c56c40658042048c52c8021037206d403f806515b1053600e86b0822f19cc13240e182a2008408b85d70bb617440a6805d11a22adc28281bd01c211b41198121054503860da81b712e622ec070889e85470084132c6a715c508ce010814d00962b2a0dec021022e2b640a688d10bae1744282844315be1a9c18c8ae282a3008408b8ad9036a06dc26e84e501f22ada0a6c021022e2b640dc81b514b201cc0a5c191052504960e5842e822f00840dc81b502462964055811700e60a4c0e58264824700843538ae3009e012c56f8acb024315e43584117836a06e4055877d085d01ae1f8811680cb02ac217405f824a2bfa01ec25114e9008e27a84d680430cc403585610692212c16982f100463f1401082710861008e2e485d1076e0ee42bf40218b06008c035834905a20c5411f8fc505aa190c1988021074217441d5839900060034151803d147e06fc51282510b02065201ec06b06920b4432187f30e69008e09083f107f900862c1806b0ac2008c57c802102420eac2c183a7003600f4110806b0ac2008c57c805f003e054202fc1210296160c035856115f206cc0db8883029a0d24447403d8b0601ac2b0802315f206e40da877d00962982011c023007a006c090858300d615842e481b90bb60eac1cc81b700ca2c0c40a83f7037a2bfc5868a8b0ca22c4c25282a308fe09e4448801f10c100f6011801b024201ac2b085d70b9206cc0db805f160620541fb81bd15fe2c3454585ef0246214c01e80551609048e035856116120c2c42b405f80d61584584812107e2140c42b4023803604840d981b70046008402f814b0246007c119414b837206d40db884d003e21fa02fc3b50b0601ac1d383ab00bd048e011802103660ed400d858300d60e9c0dc83ab0296213c02fc221045217fc2f88fe68043048403581b9036606d40db80208047048403581b9036606d40db805f00430084011883f108205341a4884480bf0eac2c183a7003610b4110806b037206d43be8123074e006c2c183ab085a088403581b9036a1df42b081bd00bd10b60a88121036606d40db801f10fe08ce0a5888282a300740dc81b5109a054442e41bd836606dc3d24123809629b2090c12100d615843478b03085a048c1dc81bd0005048e03585611606175c2e481b3036e14bc09181bd801a08ca092c051152d04863228051036606dc25982f10242003453c8a170b062a3c092850707b61ecc3b682cf05aa01ac0dc81b50f1a1df414981bd151912ce25983318b0610b419844b38d7606cc0db84b30a0e048c00687651542007426d44b3896e03940fc84b300d615840dc81b50eca1d6454646518c7e21b225bc76507a610b435d84b70b0606cc0db8651142e28a43d2c00d10aa12ca328c3b90ca11e3603585610966017a328c1b70366001c09185070b063dfc3288a8e896f175c2e481b3036e14bc25b8a3c8ecb0144322c58300d615840d981b715f21914511800714f2048c17885070ca1191635d806b0ac22c241dc81b3036e1914283812502460bc40068a8b0eca1dfc3dd83d908f2198458247658b0601ac2b08af9075e076c7d181f9161a2c4c57b863f0ec9191632283da896706cc0db84b28c8b160c035856115f206cc0db8645151612ce00684b305e20482322c7bd0e521ecc3b6858300d6158457c81b9036a01f402a805f160a1df4322879915ed1aee21683d30b0601ac2b085d70b9206e40d981b5036e1334297885302460bc400680070d762be45118b190a1a03940fc8af70eb31df402f46bb836e06cc2eb83d30b9210b4266852f024600343ac80510d751d660db81b30bae172421684cd10a60bc42c1806b07b61ef43948fc50d5209c40ee8b5c885b01ac18582a186920b4a0dec23f037907260ea81cd0be208a20a7c5fb1f8501ae217801d0b920e9c0dc81b50742176c1d583b70eb2160c5008015000e190421d843d094a01ac11481c9029e02ac11385f704d607420a7c5d70bb610941d383ab045206cc0da815d07320a6c216814f05421e345a081fd14611e362ed85d100fe064453a847085432c340288aa2829f06cc0da88c7116223fc150814f15150a860dc81b311ca231c041885883931d6400e81b3036a0574320843b05420a4c02f406b839201ac3f9883d102101ae0e4806a8eb306e40d983ab0732003408880a1092a160c14e46bb9566143454c41bd83f206f2259c00d037206cc08884b30141199e2f9866680ff06e40da829300fe01ca1fec1b9036e0ff2358c1b3036a0572339c1b5036e13d407b465d88ae04ba2cfc4030b3d19460dc81b7007e01040fb83f101c9) (ReplayFast.packedGroup 6 0xa639b876d1f1e00a4095867280f707f41fb850f121e03943d982f505e61cdc3b685b7004e1b8c0e1861b055a01ec1a883908bb3028448b80a284df0ee4437409987720d34137800302c202641c185d88baf0e040c445d18bae174478248f180260c1c20545318b8a174c29848e9835e41ec45f48e182260f32468c3f30b8d22c64588768900b07ec362468187720efc43786491f95102e35582ce836712040d940f98d0203e426a840a8c9317b41cd8a890c9107d654381f5100a1a3a465c2e7068909ee2f8827a919305bc07a48c788ee12a245dc51f116f13c40c648b58bee22c617488a984f60b3a1d1c073074601d244fc30920a1225e25d84c90141224661e888f8d4e310a441c8c511030c24542487f988a1a94621487787e61d9e3b388be90db121421c481d859e1b6440e881290d31d9c1ed48658a96135a431c5e1087121862b886b0892f00342d34487892e121a42fc1f70d89095e16f871d05d2217416882cf08aa0de413d835d0356177c2fa885304fe07340f882572049217617480be90b70de41c0815a8b9b09740f242df85d22312158c47f06e1046e1f9874a805f093c32189f50472178c0178002812718cc42d40678ec21e0c0c5857b0a92237446d80670a0a0ac416f859700e6024408d402f805e094c47e809305761be406d85cd02f5216e2fa84af08ba09843ec8495030e198a42cc18910af097442ac21703a1214e1878205031121461cb83010451213e6bf86a71af921363538e4090971a9c778484580b6015c47b471d85f22a920f9c5d31ffd04460cc8111031207cc38e41118512031408847b589ae0fbe1f787b50b56162c3f3818c907f182436d483d8a4a233a415c5ab0972063240fcc191c560fdc71845578aae1512297c4030bfe17bc29283e70b3e14bc26d427b86f207540e9831f04f520762a989ee891b14ac24683e890332a542aa88d5206d2056233813087270e4c1cf829a87ab180c1ea46898bc2177c21c87570cf117561a482d10baa0b4a035c5f703aa074416a81f714221a2426e806a8f8b136426b85650a2e063232ec86b095e16ac22e865d0be6080c49785510b4606322eac31d110217543e2802a8c730b2c37f4087810e076201ec63904a200f411d823903aa1d7415c868e8d3b18ec44987b70d3a1d5a408c3f711d21b8a3d0c7a10051203e26584c50c611b1683381c28a3338f42fb8e1682370574362815e80cf1d843c18519023614142cb8066901b349c2f68d228d430fe40ff81c30d421872405c5df0a521b623b3c5070ece0f0a404c11b02c11f8600a83ea8f8f07ec0e141678f76418c1ec816707811ee61f987b881830ebc1a9877f0d7203023e1c1af07821ee61fc8c4c8eb315e43ac84da836f14a40db838c8f5f031c03947658a4e1d920dec1bd09b505e60bc80f68f4b23c407b47598bc215e43ac479387e612c42234087810e009a3c6c16f14251d9626d801503790c8e00083bf0aa60c8a3acc40b09b105660ac81a714651d4616884370055176e82883fd115d0686163831f0311054e32085da82330464375414582a6068201cc03902891c5e1a1870681b30aec06c44a38b56128a386c37904f51896000853a8b130b1c31285888dcf0b2453b46c586fa06a235dc4c103190cbe2ad832f0a891ac629084da8d5707d4543880505a61a3e1ac837b031119ce0e183c305aa2932113c3890be6089c0f1865c8ca313b40c6449983fe1264373464b8c7a092622c82488c8b12fc53f46219bd237dc2868dec890f121c0c645dd8d4e3a022edc5690875175e4d78edf09c636b22e8c9631dcd173e6df896b1b99172627a801c8b0715ec8288a550d3d158630686c50f6a16ac0c6452f8b56162c2768399031a078c3864159946614a40a8815909b513e602d804d19a5139e2d685b109b512de0ee8751021512ce31d8706891312e4236c40f07990ace1dc82b288c71aa46b844538c822762224c3f51221007600e84d688630b4c16786ab06b20622217c1fd0ffd007600e864a85070074141442d803a1c5a210c01d09f1103600e8a7a8817007450743cf803a0f3a1d8c01d07610ff600e88e0878f00745064169803a05a21d5c01d144105fe00e817e874f00744f643a1803a118a1ccc01d09110cc600e840a865b007445b430d803a114a17fc01d1191098e00e8262856b00743dc425d803a097212fc01d04bd0a8e00e8448848f00741234297803a1082149c01d0bb909ee00e85ce84cb00743e14259803a0ad2124c01d0f5d00ae00e802a8467007413d4201803a09220f9c01d0401044e00e81128267007409941e3803a078a0d8c01d0361063600e818c831300740c441cb8e6a0b420dec01d0bbe0fbc2d587b509ae1e4c45a41b98aa60ccc2b182ff024d06de2ef8013061a07cc36c8621065a154c2b141b5803a06cc21c843d078e28341f341b3889e10e20c8c01d00220fa4506843c82a30c2c169414d94e240a42f8887d20221964315862f0bfa154c1948544824b09641638a7082430c2c094401d829a0072059d01f07a1017e30486d2803f17cc273401d803a06d40dc81250156007c02f407f8bfe0aca032c603200900760a6801c804317b431b83b701590076010801d00bf297402681cb15f5007603f801c8043054400e81910526007e02b804b0396299200ec01d0abe06cc0da805f02ba)) (q (ReplayFast.packedGroup 6 0xc6402c8cd28ce31a9466e43ad85e228a415082f1059e07ec30885df05aa070c3b78779075a341c67088c31a0a27bc3528d08875b1de40ec82710b763de42f085df07e622fc1ec861d0c36141c23986dd075a1a1433886d90cfa34a2514c2f1144617cc82882a1194e015c66f4a23a0a20a84658805719d126ce5fe85f317e926663ac8cb50bc226644a0c05118f5202e2f68cdd19260ccc668434f87f21eec831887b069e1374661887709ae149465f48038bc62542013c09d1a2e009c1968d0e804f009c5fe85e300aa1b267bf8c7888fb11f423c8d0f00a21d64658433d8616202a04ec6a71a49021e3528d26804f34940fe83f9004e1dfc3bb87bb20c616dc43d834f0c3a137468b86df09ae21dc69385251a05009e1fc81fd077618442fc8d25132a0ebc178850b1912139440185c7124a349c3d48c9b067a3de42dc85bb1a062504013861b0ce2021c04e43338d920ccc4d94a1f80a633a22cfc1fb0806167c50bc7bd10ed284e0fd82f70d89283669285f319f50d1635a8365068926ee25982ab06721ad24c0c8e3130126ae149833f01bd25f6029805112fa339a2cec5e10b39268e173883a930b136416982d102be2954529459d8b060d2c2bd87050b3a057a4c0c6a91a4525fe35383de8217143c085497d93ea32ba4bcc525037925c668e83df0d4a1a9c691894d12e234742f98cf70bbe25e41c6852909ba11f41fa8bfb000e06e418586d892f3016465787610132016c673497188e611dc68f86538d02224c28b86530d2a08024b7c5e30bc2177c4ae8d1d0f3633124aec5f10bda331a4a6cd150bda345a1efc94d13560f7c4be8059142525361ef805b12f91e663b9877f0f310f7e1ef89ab13021ec43de895d0bc617842ef897912e201444d189d91efe25344b78a1e92f30f7c506496f87ea0f044dd894087bf26043d8895d0bc617842ef804d00ae014c4bc897113461d644ec8f7f12de253450f83f507820f0c21f84e108720f7c4bf4981930217843ba87291446261450b8a1f0e1e07e43cc81d9046226aa50bca17134628962f18f7e9447285c4fc89a288071ca43ba840294431e5c0ed4a1f98be17b46304a1780a626ac0288a1393ea25c24bcc9791a49283e00983070f1528364d589f58bc208f432541f5801e07d24b5c5df10ea0c2c4f7478d88c20f2a3c5c5df081512de192868e889b0c9c0154221863e088206bc4c501ad030616a844d018110c61cb896a85b318cc2f682d887bf1e34001408d8f160b3a044c089096e02341ef408981121ef404583dc81131ca404481dc8593177c164436f802e2a1c1b7843093df3f2c4f6ca830da927ae1a282cf05f20622460c8c10aa2278e249818c9393087c0c449bd83fa23d24dac6a91e7926be02b804d1951261e22c87dc92e71a9c787496b858a25da4b1cd4300b23572232c4650795255e3548f2692a7261c73d490b899a242a4a4c6a70d523ca21bec37d013d22a63538ee68f130b0403487888ffb27ac3134389871203f22b2c5650319126e30482c9802e231418486aa830f061c16484cb093616123f3c1f90d8902c634d80b084430ae40ef822085770adc15d88fc8ac3162c3f385608ceb22a416845038be20ba43b487fd059e19d40ea433d802a177c1858503059e14b436c833d05c2158a40ac1ff0385069e0d382ce813315ec04c4077902a01da34ec6030d39214e18f8852832312440c84851872a21423e0c6410f81158600b856090570d0450f438f8e3a0e3a0b4c37b02d11e965038e868b1317dc2c4478b864a1e9213dc3b704f5123600a848c807b17d401e44898bde1222032c3b700c91bce00786f28e1b0cd43c540bb801202ea33ac31f0e19126e24d86748e63163441543ed80160fb22c4c31708ce098443985891fe509a613482bf0e6100ee264803b13c51e860c4825d042e29c2298c3f703fa1e8438141a7800e003426b81a7145d0f1e29883c6925f015c02d8e4e922f016470d45b18db61b5448085310b6215340c648ff859216122d7c5af0cf1211e25e868290871a94692474f89ca3d5a310c6a71a5503be0778591073a1d3a288c6210a223afc2878ed28a2314442898eba9083080426d483f86f600aa3d2c2bf20191dee2c685a903191a3634688471082023c4214737861614a436b46e9918a0c2430586aa8daf0b3c26b86d70db617f444346e185420ff61fe88b88c970d1c267875104750fee185883e87131e9426b42918c8215dc21a41078be6115c1c4810701e5099600882fe81e70f441e684bb084101de18b8467110a09844398411082a2a0401d807706c603cc50d4227864e0a42033c7371efe34dc03380551bd5019e39b8f7f1a6e019c6f383fb1bd217dc11384591416192c6f8813104ca0fc46f98def1bca09dc15843fb8e6e1b8213dc87307f61f62033cdf504f60eec3538ded00ce0cb46ec80591bd509ee17488851be20b44167837904f637d46f786a70d4a37b46fb832d119628d46f5818904ba07340fb821503420ae460883d50dd20fe43f28df28eb7062412e821503990a0e14182388e6f0ee44da8dec8ceb00443ad4673800a030c4bb459f8f621dd43d487790807076c1c8c79703850d5e1f9871886a3252c83287be85eb005c30681f0829b087420b814c85e705bc03842ad8bfe100c2f786270aa6167a095c47f032609e43bd83570ce9) (ReplayFast.packedGroup 6 0xd3c640877f14a213bc0ed8563114d027604b85e30bc2177c692879b1991025e04b809d01f203041648cdb03f6055c17882d320a204120abc6c505aa0b4434f8105869232d402b8cec818303044f780c1041a17cc04b809d0c2203e40db82c9199e177c7e489790a4a002c26b89b3020a0dbc3f3410585aa0b5c16782d1190e0bf422a81570f1d030604b809d0c22083407c81b705920f4c35380c1037a32644bc85250016135c5f684dd0759030604b809d041a03e435385f3020a03043cf82a681830d4c06086ad10f50a9e2f986a7020a07ec30885df17f2149426b82a70ede1de4120836f85e22072153c1c305aa0b3c324896c820b04041648cd51f9225e4292800b0022135c5f98c6d09ba041415382d514a20144168845502ae328a1a9c7a90f621de43ba81fb03830e4412041bd8d7a324c185880a81f303e40de86a91a5506f635380f8822f0d4c30e82f10fe2045c16740f981f2271a060c3f901821a8207cc09d012e08340de80f907be13640e081f703fe1454100836f0bbe002c20383eb097e010a1b7c6a517fd0cce3528d10838303e426c8567012e08340de80f907be1d9419981c10d4a327417b8cda83830ccc04b81bd0a3e14540c6809d041a03e41ef84d90eca1a945068c9d19b63e1450989dd0efe1ddc16a823f20c61db42db82cf05a20de437d830f101e40ac18f836f078210fc0e0436f941a0fc41fc804717fd0cce04b81bd0a2a083407c83df06de0e643528c7b00a20cca1b7c097002e06f428f8515031a083407c83df0eca109c26486a50b3a0dba1efc4d90a3e14542b3818d0bc2177c26f8d1313b21204228881719de014c63e40f9812e03e400580e286df32d42ec894081f3137404b8765041a17cc04e80f903f60f7c3528a0d193a2ffc4ff8f8481f313740de80970eca08342f9809d0bc2177c2258cfd193e3374600892706de041464682d505a2137c68987590f1e03e226fc0590b3a32da225c0970d4a336c4cc8d1100b20cce2ce8cb4837b025c3b2820d0be602740de84d7002e002c26e833319b6333c66e8bf303fe1ffa199c097001608342f9809d06660f7e67e8d2b18020eb61fc80c102090cce04e81fb012e002c3528a0d193a2ffc4938f8507f2322c0148776854f320c667892717e5083669280970d4a1a9c69382a71a2d06de1858332813b06dc04e894d012e083469382a792f2004463c86e1143d083642181b787be06dc353894c836f17b41ef8097041a31dc0088979036d08362f6897c836f1a9440640d98e26201a04bc09711d6025c1d680d9036e08344bf8a0f12ca143c15383091a4e17cc67e42a78f160b3c00482d5136609b640a84e90e0508360db80d9012e0eb41f9820d1a3234ac5078309193a1e2c48989830012259c3d98bff03fe00a2106c0d9012e0eb43538d1b06121e2c167800905aa2fe408286ad0d4106de06c8097075a340c6848cff0be60c246838cf10f160b3c26f800905aa04145fb40d9812e1a943548d18812f0eb42f085df036e09b410683df1a4a341c69583f3141e327428985b911d241fc3b987ef087e137426b84d90b5214dc2e9854f0a9607040fb81ff17fe112c023809701b210e42848d1100b633b20e0c1c30382186c16a823f0d0a0b4437d8630841b09b40db83ad0d4a342469385ed1a460fcc2dc87730fde0a9c69385ed1a4617842ef81f703fe3004004844b0f160dfc17c86b918fa08340c489eb0e2618e235cc0551a261d640288cb68b731eec831886884db06dc50680870be628aa0dbc26d036e340c2f98cf0836f0eb413686e90012231416a8a0d036e25940dd86b919f22ff42f78d1d102a1dbc7bc85b912461b22136c3ad04da002437446818d5e1872136c26d075a0c2446286e905aa003c46182a10d0217b446c805118ee04145f548d9995e04145f748c789aa289a461c3ad118a1ba400789f50d021ae62f688808d03287c63c426d87760eb40db81bb09ba13643408d250bf21394184826d11b23224169838902ae206a340c3ad0bda220a1d6c971075a335c66885f319b6333c1f986a719aa1a9466e86810a0e41fc26e87831186328a340c5f3199e135c340866109ba33644638cd2875b25c41d686b9048207ec3bb876d03860b541688349069626bc670496d8bbe1b4a35cc971075a09043bf87bb20c61ae443b86b912e20eb412087770eda1dfc30f87bb03f606ec50687bf0d9217cc4b68a2314571a9467e4a2384821ddc3b681fb0f7e17cc64385070bbe135c277861114a2158c369496d8bc61c0c1ee8bf512da3ea44b2496d944a31c423c8cf30eb225b465346c98c22178c2fc8c891f7e13d426b85070e060f741ed86a517fa0fc469383cb0a2e1dec2278d0f08f21b2235cc971075a1ae450689ef8d4e25fe67a85f31a2d1ae612087770b6e1db43bf906303f60fcc4f881c30786187435c84d11a3125c64bf85ed1a0227bc4b88d0c93df0f7c353832d129925fe04e894d12fe136c4f785771a1d27be04e894d0ec20164658497f813a25344bf84d50bc20d1437e497f89b215ec4f743ad85e20eb44bf8a229453100c3de49ef8aee32c402c8d0e89e70bbc0c484f3148206324bfc5ed05e241441508caf00ae339a475c97f12990eb617883ad19ae33442f98cdb199e0fcc16786110bbe414465186a719aa1a9466e88c309ba221c475907e9187))) (q (q (ReplayFast.packedGroup 6 0x2654368835281170d5439540318ada1592013c48f0c7a09944af832d087200c401380d7011612bc22b8cf5009235ca06bc027091e0bfc196801512be09941ef80270062123c17f832d0016099406b8c0718b601242578bf881af0bfc00580f7004e00c4302848f13aa15a42b98015065a18f421c834f031a10244af8265034606d404584af067a035c0bf80e7140a1954449417f875a3662073c12d070a039c17b8d8881cf061c27280491a31022e72d80511b09009e0188605091e0bfc4ea85690ae60054196863d08720d3c0c6840912be09940d181b50016039c0bf802701160fac14186a91b210a0e2708283025a014461142839112060c3548e6e811705fc01384e105fe002c073848f12be0cb400a860513aa15a42b9863d08720d3c0c6840904ca068c0da8017095e0cf406b808b030e04b4028804917dd061e44488a3010a2122045c4e10116353460186231a85022e0258740804f123c018863d087209941db808b095e115c48580490d52009c7e98cfc811700c424782ff13aa15a42b98015065a18f421c834f031a0fac4ab848f0c7a0bfc21c89d50ad215cc00a832d069e06341f5817f01ce1814204855f12be09940d181b500160a341e483e70a0e1aa4045417f891e257c07b803104ca05fc6988d2d095e012c632417f81ee123c4af803100a23674257828281cf123c4af82ff002a00c413280e71a7a34d4257804b18cd039e247895f05fe005401880511bc212bc0248c8e8063181424782ff13aa15a42b98015065a18f421c834f031a257c132800b002e191c01883eb030e141c1f3817f04b2039c35483df080e01446b98d5f180e0bde17b8d82880f388460f8e591c7a0bde17b89ac81cf101c22580e7084e01446b184351b1a188c6bb44279c4e109c73486231c85112e6a080511bc5061e247863d05fe10e44ea85690ae60054196834f031a191c1f580310c0a10242af895f04ca068c0da800b030e101c4f3808b92be022c073cc2700a2302a045c12d0116354c21a80e7111110d62718d9281cf134c3e8874901cd022e0968051084e222404588a2884f138c73a44079cc201446c443eb8c0a1a7428d88a487bf377c0288d3a870b005c39e80511c41061e354832d091e257c13286a51cbe01446c340318c8e123c4ea85730c7a10e407b86050062061c1f3817f04b21a741c24187891e0bfc4ea85690ae60054196863d08720d3c0c680f70a36061a1d5c9931b790e166e186a51b81061e0c389c4850701240288c7e830f1aa414140318c8e123c17f89d50ad215cc00a832d0c7a10e41a7818d01ee257c3028265076e00c40c383e70a360e141d586a9075b014469743ab927a36621c2c2831ba1061e0dd83bb0c0a05fc2fc85ea8063123c17f89d50c7a10e43238015065a15cc1a78605006205fc3db4031891e257c07b82ff0c7a10e400a832d13aa15cc1a78647077615a4238860507ce00c400581870756063428d83850be21f021d5c75712d20e7c47e4031891e18f401843859b4a1aa46d1434f8c0a174c26184c1112614cc1f342838d4e375a0bcc6a90c4105de2e781771e3e138c792417789c224fa07ec04b1c5d03de247863d087203f4171848f12be181407e817707560d3c0bc8a01036a03dc2a0845b0c7a0a0c247895f04ca0cb41c2439d8d4a361a1ccc6a70d523c421c2c385072201444cd8e2e872335a41c6c6a71add0e16029805706d60dbe3538d5086d7014c02b8d4a86a707f430d41798c0a123c07e817707560d3c4af81b513aa15a40bc434f864e227215ac855031105f60fc81c282ef002c17f40fd891e18140be839d036a03ec07e840906ba0dac0bb834f06a63f5400582b50e010d4e3f090410a561aea1a7c48f0c7a10e20dac605091e1e1431e81b482fb123c302863d02fa1e140dac32d036a23320bec48f12be18f407d80fd08120cc40be881b0b3610d219ec5ed076e0382164c205040e0622153c6570b310a062308074841b404455483cc83d70ae47b041bd8bc21cd20dcc5e10686072a0dbc281051e00ac347823a828b016402a8c68820b0b0c33d409d821e027a04bccef0d4a33b2043c05118dd009e04b897b12de041404e802719ae05141648086828b041404b897b12de009c66b8a0f1936331c38e809d077625742ef8d0307e61a9c68b838f10062ff40c28145191204fc2728925025a11f444a889b18f2236c30a86f3203222620a2c09712ba25ec1dd8105198e25bc0138cd71a06283c04e83f30d4e345c4018185071e1c7416f825705d21da4693800f059e115436f8c7903d605140d58a5f0709041604b809d0bc6177c2f0879b125203062f185df0bc21e6c04b80c1020a32e20abc0170ac1041604b8157012e257444140c1812e178c2ef85e10f3625740608c91020a332c0ac838d0a520cf400681b88183025c2f185df0bc21e6c060815799960416352809c8183025c2f185df0bc21e6c060810518d606dc0ab8cc0836f135c29085e10f8a11444364157812e167402c8ca0820b178c2ef85e10f3601440ab40c18bc6177c2f0879b012e030465f897b12de257426e8105059e221c36c85071539055e65089f500a632ea082c649012e178c2ef85e10f36030465f84dd12f625bc54e85070da503e63bf87bb20c621da060c09712de02744bd895d0bbe25e4292800b09ae2fc426e81fd0c46) (ReplayFast.packedGroup 6 0x3fc19d87a905aa1de423740bd89ae21d418581a7017903fe1fa83c2817b051c09340098a6602f418480bd0a0e00d47228e4d059e0b4c16a80ff0e3a0ba472a8d970286393c0ab8e3b0bee007426e8009183a1c0c3d9874914221a940e3400984120024361883f03d9055e01a8e450a0e0fcc25888d0828707bc41f86c681ff385416782d5017a141c01a8e451caa03fc727826d183a0024374832e81ff0b4c16780bd0c0207d428e40cb89ba41fa05ec0ff017a393c01a8e451c3e141c726851b1cae14a428b85211bba055c70a81911c7617dc2e4801d1b2e050c1f28159183a032c0448d48832300d47228e550a36395c51a83f3117e03943d981f71f1e171c6cb82e90ed2142c33a81cd06f217d412e8e510f2632aa0abce4d0a0e387c05e8e4f01fe146c72b8517006a39140fd89f10482039471d877707e20fdc3b68c1d1caa1efc6cb84f51f7e0a5c1e58e510ef608d43c68caa81ff02f472780351c8a387c2838e4d05e20b3c3fa82d301fe38ec0ab85f705d20b8400e8d9709e213b428d8e570a5214846ee814307ca056460e834f0196298c6a4818900a60cfc7164159825a14c20abc0351c8a141c70f80bd1c9e0bc472682cf01fe38ec1dc8e1503f6395428d8e5702ae180c2ef8e530b92365c3df876f1ef21de4381819302b230720abc51b1cae02f417889ed059d03fe16a88bf0f661db47c787c71c2a0ba472a88d11b2d02f670f80bd1c76395407f8e4d0bde055c01a8e450a0e064470a8675003a0b9417085330a5214846ee83e50912103c43e84c3098a29143138217073602240c482d31a92403c1bd80a4832317bc2e48d971caa0b5c3f386c5183a07dc39d8131082e18ac54f84c307360f9416785210321055e2f78e4d05e2172416787f505a614cc29485170a4217f46ee814313121b5437882ef003a0f94244840f10fa130c2628a45043a085c25b80a5067902f670f81570179071e72b85291bb9055e72a80ff038e17c472a8507006a39140ab839b0a06365c10f87a91296171c60e83f11559087e7bc877907b61fdc0ed41c79caa0bc407f81579caa393416782e91b2e139417087f5006a391428381570a52145c0a1907f07e20fd41158c1d0312087454d804682af17c4283819120fe0fc41fa862d043a307205ece55017a03fe2fe832e817b141c70f851b1cae393429485170a4203fc70a83b9017a394c3f9815700c226ea0abce4d0a36395c1dc85071c3e385429485170a4203fc05e8e530fe600d472281c7183a13640ab839b05fa0c1431d83450402201c4e484190d3218ba05ece4d006a39140e38c1d077202f40accf7f1a9103fe7268e15006a391470f82f1059e1fd416a80ff183a055c26c8227045613cc37886d482af00d47228e1f1c2a393416782d501fe30743fa86d50de208ac1508201031238b420c80d3043e05060298043000a352207fc6e509d205f206bc419031900d672681570a76393429580d71c7603fc2fb80351caa135c33a84ed10261a9402f8e5681ff14ac72680d71c76387c01a80ff1c2a089472680d71c7614ac01a8e551c9e03fc60e81fd09ae005426e84f509da37746cb8141025a0b5c0ac888a81af393406b81578a82055a2a5c7530311035e2958e4d1c3e150429d80d6890f27fc1d740d79c9e135c26d801509ba0fbc2c58ddd0016004460e8d4907f207f4492887b06aa09cc6cb87a904f238b427787790b76394c31f848701ad150601a8e4c8a771824299435590f60d544ca40359caa149419740158a4e00543da80348a67146c72b452b9c9a17fc28d8e570a4a3f2426b83ef002214766a486e100a638b20accd9703f20b540ac8ddd142216f43b887bf1ca9056672a8e4d0772000c0068159065f1a9472b4045808a0cbc316451b8d4a39521d6c3f90759105613c82b0869f10541a745159c2a144e02d86e11c25142630183bf0aa6262a27fc47709bf09d411d44d38f7a1ca43d985b703fa0ebc360861c891f076c1f988ac891b21e402044338bba3a1a204c199013d094625e867a84770fdc7d68994817f24bc77b40138612182c00986ab017d05b6128823a81ab03540b6866908110b6613082d8879f18dc333403189e2123427a83cf00620e8c26484bf10c60f321e7c4ed09e2136c1e78433022617841e6448d8af21d6426d88e10865121624289e2884b1544212447d8aa22192238c5c10b8613fa232c0630bbe03fa22dc8bb1081113e3528d7e889717dc18944358b261942213c00d0a7510460c6854d1511102600583e8875b1a1c1d6403189da00c2203c00b0b4d0ffe260841c87cb152445b43e180060f941f081970bc2282a1e3c90108b2065c21d8113078e0f2a065c0050822032c02043eb9c1e31640968dc687bf06341e483df0bde10921f3c2d70d890f7e278846486ef0e7c15f8376879313c437643ad932a0e162df8352867b365c6a4833d183906d61ff901083230ca438540dd8c8206cc00880b5092227643f188a1032216a42be81970bbe06d438a80dc869f10440c640dd8bb203743c083970ebd0cf6096868c85ff1034382414391aa40dc0a142f788ae17cc25780f30cb90a3622f8411025d0a0e3f1858d016906d600a8491091a113c1f4851d0319068e278856709b1061e319866304be0dfc33f41578c1a135c0ab84da82ff35a407bc0511c5d039e3528f0681af)) (q (ReplayFast.packedGroup 6 0x15c13983bf016a114c028838c816b0efc13987a70c12014423140118c8202d42b9828309221f8c00880dd04b20fa21f2c04b00ae09a63538cec810f012c02b808681df1a9c6c540ab88b20f2c055807501de09a402343c388b2065c21d85ef03c60f321dfc2730baa015c425439b8d4e26d20f4c5df03d23ebc0cb8871118109ce19682730baa1e9c1b2c05100ae35a2156cf590d4a3d5a139c32d04e6012c67f4273865a0ab42ef81d70c820edc79a83bf1e5e0d9421c83c3044a1f3c77682731e2a07a47d78871084909ce6268f2f03f60eec3dc818507363ccc24a86771af209cc472439b84ea0e6a1e1cf7f00a235e21b2c3b7087e117422c8f3106ca3c521dfcf350bfa11a21b2c5d51dda090c02989551af23dfc626435f8016280207ec0fd19c90cee18c85770c820cea156c32d06be015c156435f88a6015c02885d51ad10cf650286610a3e15dc18c86410dfa0d14206865b09020a42003c00714010cee1af85950df90ab62ea8eec84db1a94778424183f60fdc136879701c9071e0e38e730c0e389a107c00903220f9412041c78c16180c71141c3983e3dfc6a5419386ca0bba0c8c6e10326064401a8009067a083c301873703860ab402d85e70bbe38a471a8ddb0b9211dc6ca87a3038d070e0048035041e180c305833d07a6064c1df81c30676386a1dfc00903220ab219ec0350012083c304833c87370d5435686b30d41064e0c9800883231b840c842d7809e016c6524191801200d42fe8190854315143998329059d08d623384a6841f00240c8c05b02af055c71c4141801e0a141074035832200d410f800902821ba210fc3090541050600788fa825707fc3b987ef0d02205201ac0350012016c08bc6e11c3500d61e1803481ff1a9c65a4035801214540a08035048101861fb8232806b064401a80ff0f2a045c09581c30dc2002471a89bb0ade159c1a781950a2e018402a820107963514245869c832b142426b412b8f2a0ecc004821f032a07ec343805b0dc238ac7bf812b1a89065616b86430329087e02d86e11c65045e07f81910f2a00d41d9821f0dc2002411a839b1fa6045c02d8c18822f016c0fd8e37103e045c36e86af11ce0bc43f3439b80b638d211ace650c760654156421f801219ac10f823503f6016c3708e2b103e08ca11acc2105ae0a8445c814785e2051a10fc6e1043d08ce23b84448283064401a851502821e9c1cd8d4b00a638ba0a0c233001104c623083cc806b00d407f80090bde0ecc7f383be806b064407f85ef076600247f38fd30f2a0fec11a85ef0b92002439b83fd006a0bc402d8e3702620f9a01ac5ef0b920b3c3fa8034826317bc0fb81f91832105c39d81310c562064261814087fb016c6ca43fb8bde0ecc7f38192865f07ec19743ef85aa21d207fc3c301fd0f9637083be87871b8400483bf80b6266a1cdce5905420d2417881ef05a10cf602d8e2a867707ec7158e35065f0fcc23b8a2907b10b5e1568008856711dc23a42ad80b638c214bc27506a903fe00480ff0483016c3708e2e846b016c71740ff8012144c11a86e1001203fc71481c380b6002207fc3b900b638ac71b81c703f20fd420185b90f621dcc07f86b3038508d6004819104671b842928fc909ae0fbc00888fa832b0d140ca419380b6384a040c1931c4d01be040806f055a1cb200fc3b3003d087e7318e6b1c66308c27f8e48836b06d411941ef85aa20120d3cd471efe306a0c8c1910012069c02d83fd1c71069e004819107fa069a0e3cc191efe23ea0d3c05b02ad064e3528e24832300240c882a100b638e20c8c00900b60a840abc6a51c6d051e16a87e68013263c004410d916a1da2069c50f02b100d62fe80350da902f629683fa806b1bc41774009817a002472681470a6628d436b8305006a17dc33a82e5031208545358a711c5a097447b403582ae365c2998e4d00121b5c18280bd146a034c72781471caa135c26d858b006a391471d88dd11b61414468841108fa1ea43a983bf1ef2062472987eb021a35220abc53301a602f4726800909ae13bc45885df1315051e726800909ae137426d80351c8a307429987370dae231c6ee82f11c3e034c7278487075e38ec3bf84f50c2e265c6cb40d38a66393400486d7060a02f451a84d709b6162c2fe850301a6237446d84110da5034e05e85f10cea0b940c487a1108a085c716824b14e102f62998e15001200d47228e4d09ae136c26e88c71c3e395436b82f1017a393c0fd82410eee1db43df8d9709ea123c71d40bd9c9a002429986d705e2385472a8737017a135c26d88c71c3e034c71d84f509da04c420b8d9710320b5c36281f7008e131442040d38a6617f472680090dae0bc470a8e550e6e02f426b84db118e387c2c583bb01a6365c40c88dd119e236c16b841108361b1415983bf03ee18bc0a0c8ff008d034e2998e4d00121b5c17e8305017a135c277814705aa210420c88cb1392393400484d709de210446588b9031238b40698140828f393400484d709de02f40a384191081051e72680090a661b5c1788e1509ae136c4638e1f0d8a07dc27780bd05fa0c1439b88411196062452080d3044e010c45c80051c5a014c6a440bd9c9a14cc00484d709b6231c70a8c1d017a3774726800909ae137401a8e451c3e07e472a81271c7613d46cb810985ae0424508412783f2) (ReplayFast.packedGroup 6 0x1e7c61d4099869a0ee42bd80990ec10bde3fc816085df09a467242dd80b63bfa141c05501c503fe31d8369038502260448055000e03fc10782590bb60a0c148c05b1ad10a0e00380ff041e176c02a805b071909960568ee68113001c07f820f04b2022204cc0991012000a12cc57b0d3e41441a585830e020c74177871306890226003884f04b2001c07f820f0bb6099400380ff041e4144178834b0bb6022402982828113143c04442838d5237f40a88efc84b3001c12c884e84cb014c77a4259800e03fc10785db00a63bac3cf81471875094e7e98f42849b113c6c042318be617220dac525032901be2ff85ef0a5e06d4276806f08b6130c397422d8a4a3f2441e84d70ba6128c3c241e98c76180c42383d483c7080435841bd837a0b420ecc6a51df5070e31d84b30dfe163c2c041c18666344a0dfc007032f1aa43538f5282fb07ec3b9877f0381059e126818882a7033c47e40ff80a2001c02c86e101e7015c6b340e38d521a9c6c940b58c121e52056c6a51dd101fe1da807e81571a9c68840118aee136c28f84d90c820cf437e83e3081a0a44228833a800f0cb40558011000e02b41f08e16815700440038365080e385a008c0ab07c20cb405580b5000e19040718e3d0022391c2ea8e2f009a32b41868459032e07a41d18987129e11cc3848e5d183e137c72c40e3816a001c055807d0c820edc2ea8e2f009a32b40718e47038619040b340e384ca0efc248835f1cba39642578c1f04ea0eb472d40ab865a02d400380ab080e352a055c053080e02aa06dc04d195902ae2ea8e2e800f101c0be894501fe05f432081d908b2065c21d84730ae6036c003830d0746063c07984f70b4e17bc1e5809507e2156403a83d901f608fc3d982d50eda1c3c0df8c20800f05f407f81d901b60f4c3208459087615cc0cb8153099a075c00383c703c6038c00c834f07960d4c11680ab04061aa4252832300a6354a0f1c1e31415001e32080ff03b2116421d8573000e0f0c0be80db099a0bdc0cb8473046224e40298d4f07f63532118c17d01fe076406d8641032e11cc22c843b0ae6054c00383c3127208c445e82dd1336094c3cc817b0f76108448d423187a611cc25284bf00ea08fc408898c81b7036c008899c81b7036c4ce41d982fa0764118884d076e3dfc32083531272059e1fa8166846307640be87a7133907660be825882cf059c0fc82830efe08c40ec425986a6014c1b740ff84b203fc1f0c57d12be0edc1a58a090005051e34f814720a103fe0be80ff009a0f8220bc1fb091e1e5c455425984b2101e2be864108070d2c3834401a0a20d2c375816084b305f412c83e182fa0d4e35385d51c6d096602981b3809a31a206ec60913b1036e22c8641076e0f840d980dd08ca0e7c06d88d281bb0cc420380dc8293182450240ad82920d9405a8641076e02b40be8e8b04b2261c0cb81e91d2a3dfc23985d50e1230ac74084df1d25096605a835302fb02d402b817c815b02d4056825886a7012c661422587ea059a056c14906ca02d4056805707a60eec1db8f7f030a075c11285d50c823a0c61483f303fa059c3bf87ef132a0d4c138868508023a1424a867e88030fcc3378904815b175405a80570c2202b20a4c365016a0524746864113b218241f7ce990d4a3a5a0a4c0b500ae17543208e7d029227621dfc5ff13b102b632083b70d523a2405686a70f490d9605a8051121109662ea80571d0105f62ea893282b325ac7e941498c121aa474440b5865a17541df836502b202d418685c30c8205240be83ef08b2065c1d1894f09ee11cc07983cb07e215641ec80fb00ae1ecc16a8c3d12ea1db440a417d82fa09621fec41b027a00ca12cc18f04b10c3632083fd087210f42b9830c87fb124c242830d02a50d962ea83648157190422c8197020e10ec0a9894f0ae60d3c0c684bf01550fee121881086cb05641b243ef80ae3b7a1b2c32d06c90f9e459861c82b317540ac43a388b2065c21d85a7012a0e8a0acc3bf016a19040ac83e707de0fec22c819702a621b423984930b4e12142108921031e02542d283cb0f6601d435385590eda08fc07d870f05aa06fc62f43fb816a0f9c02b83b71efe22a40be888e87df0efc0ac83b707ce3e0c05a864107de11640cb815310da11cc24985a7090a10840c780950b4a0f2c03a83f10ab208fc1ec80fb0f660b543b681bf0e1e305a1f7c0b507ce015c1db8f831bf23dfc0be8c1287d30d0c169432980a235920acc3bf0c8205240ac8459032e10ec1d183e7012a169a0acc0b507ce0ca41f483ef07f6015c28783b71dc205647bf8c3687f70edc02b8f831bf10fbe1db84e10d523dfc02b83ef128e245461f43ef876e3dfc1fe817d187e0fbc60943e988020f9c1fd80b486530f9c05a832908060fa41db89471efe015c447440387f6100602b8dac87f70edc7bf805707f50ca61f384010d52015c7748df90bfa0ca2200c0b5076e1aa47bf805707fa17f40be832918250ff60be8c4487f705f460643ef87de22aa1f4c05711510f9e353805100ae35ba194c87502a20c2c19c82ef06521b521dfc5d5077d0f963ee84950d390efe02583e5065a015c672428387ea1c3c0b3877282fb19040fc83f502ce1dcc3bf8a2102f907be17881ee84e7013463a425980ae30f206ec5d30b96116420083cb05ba13dc0bd40b58baa)))) (q (q (q (ReplayFast.packedGroup 6 0x149430484d700be01bc276898a80bf017c0da407b885201ea16bc873110a0b9416442bb857e07c213fc27f0e1a0622137c3470956223438687f8845b013c02a805b18dd06d60da852509ae182411684ef131509b62bd84028483096421581f883df10a40f742238fda0c3a0fcc57b06960d14380405f8a4a17c4458883d0dde017a0f7c05512c507ae0288190830f17d40c341d9858a0dda0bec2b90861051e1cf82ba828b3fd44f5412d80b20b5a08dc457079d044602781448183191c060409384f6024a006c1bb0019032682b864b06fe133a019c3f306e100a6028820e804b23d42df8718804704b4012400d8066001c0ec800d01121b84014811102fa046c0648617069a3b7412089230a0e008c1914029800e07640068259041e00a42cf892f028d0786329826e828f1b840a341d98222046c00380890dc2044406483a2801b044408d800d022106fe0278ce4801b001c370800d01923bd2088c11104b2001c1078057000e096410786e10052051e02c8ef682231b840068029000e0b7479f40338222001c12c820f0066015c0a3419fa0c61d9a0a3c6e100b237f2019c007022209641078057006604440a3859f000e0964044820f0dc201641b48edc828f0964003820f00ae1cdc37080291e161b841994111801a001c37081111c16016c6ff41118066051c02d81bf033e0224370800d000e3c0c0ec8ce502220cea0ecc6e1001a00a40be906303b23b7c1d981590dc200344e541d9888606ba0dfc05b033e0cbc04486e1001a125c76f419f801a00a437082dc828f003401480071e7e1b8408d8ef480f7096419d4033800e051c10782590066016c03d414780b200ca09cc26d1de501ee006807b001a1b846ff80bd139501ee3708eec806700340038033041e0034044800704b21e9c79540338dc200cc02b8ef51dfa1cdc6fe403380ae0762006c6e1006600a40448007001a046c02d807a8237001c02b811a80f702fc3e5814718a5003601983b300520224003800d01923dfc0fc8c3e801b296c019800d0052022403e80071dee2da43e58c3b028e083c025807b074500ce01980c9001a04e4019850f048200a4044800702fa1eec4c1890f12423b7462383f108e6013402b8cf3041e161c7ce9051069610dc0f541398066022400383bf023500ce019802900b627ca070c3b501c100ce014800713210036370800d00660324014808900b6125c7004033801a0224003803300ae083c0a387cb033d00ce044800706d100360df803302720034064c00700b2046a006c029001a016c700400d800e02240148059041e051c006805b187d003600683d30d3e41441a5843703320b54178830309424124362857506c607dc0c489811f06032408885870c4a225c24e4139809e00ca08dc20f0d3e07bc8284033837e001c1cd83c30066046c7024033800e00cc08d8edd188e051c1a9411b82fa1eec45f84d1082d00ce0be87bb00520224003811b1dba33cc7bf803303c23c6a019c1d70a1a1d2c1ee83f108e600cc2c381390a72088a08dc17d20c61eec00388bf082e046c332850709c20f1c471830b041e14f402b8322878f001c7a943c38052001c70686a91e96238c05f439b800e0e6c0268edd1bfa001c1e188e30096083a1e1c17d20c61eec08d86651ea50e6e0148007009a3bda0dfc6e1037d0dbe02d839886671a94784430d89c63c620f0c8e306a506fe0f081bf00b6212c05e89f683f3051c19d41e187361e9c04441bf837e02240038147077e083a0dfc007037e07841078057061907864718c150f3e3822055cc590d4e3142014c0290bb600a412c80aa833f125c60a40919406024417940ab815600a4003833303f207840cf433d9056098c39281888667051c177cc3d00b631420fcc1470051078602d888e833f001c49a410982de23ca06bc575033e0572055c089005202ac08480d7009e016c1774109815600a4044804f0212016c82882f10d3e0b540f08ce4821302ac027810883c3217c00281e081af1a7c38d816f07fa030c2b58575105601c4039818d0362035a084c0890052016c82882f10d3e0b54002833304d102ae014905105e21a7c16a8089000e07e408480ab1a161c6c0b783fd01861b142b5857500e607dc0c680d78982161a055c69f20a20bc416a86c503ee02ac38d83fd0b0e15ac2ba80d683f3001c044802920a20bc434f82d5000a04240fc86c51a1607dc0f0c1e100050cce001885f03c3030c828869f063a0d2c00281e083f34144178869f063a0b541a580050d8a07dc0558003018607862c3892d083610640cc84a10c4a07848244109800e0424026833c8223414434f831d06060442084c04d1de900a63708007041e0ccc044802900b2015c2f785c91b620dbc61d81f906d200744d484dd02110dbe1dd801b06990d460268d0a80531b840148007041e001c02c80571db900a63708007041e0164014412780ae0dba014c3c70786001c10780890772015c7bf8c3b03f20fd44d483511b6200a409384dd0f66135c28386e4878f1b84199c007041e0ccc02c80571de90f0e003820f00b21b84003820f01120efe02b83a38f4e3baa1b7c04b19c50da624b8dfc86cb1a6c1ea435380ae083a199c007041e015c199434d9dba1f2c61d433d800e276a199c333000e0cee02c820e8667001c37089da86471b846d8430d9dd6) (ReplayFast.packedGroup 6 0x9ae2f1844100aa022c1358d871efe3172135c6a900b609ac7884473916217c402d8f0888df0ba434f812688d3114477d82e90d3e017a228c4510d4e111c45885f508d2016c7804469916217c416e844100aa016c45885e31ad2142c7bf82f1011630f2229c05b037d11463538ef505d21a7c00a4447884a0f7435383e79dce016c78c43dd884a0ba434f8edf07b3015c71e426b8bea178c503826b00aa3c3c6b783e71efe07f462143a387e603e426986cb0dc909c67bf8d7e84d73bec13580551efe35ba135cefb1e1a310c23b83dc812b0e8c42040938126280425780950fb1077677a8f411e7e07741f9802483bb3cfc7a183e71e8d03e607c83ae826b12541f2845081cf19ac17482cf05e222c42f8876906860d2446581d71e0a3bfc77683d90efe0ebc0ee81db187a09c40fb81cd026a017423480e6826b22c42fa876906860d24174869f059e232c09a845304d50f662128edf0be23bfc1f985f51e021eec831846307b2111c61e847319ca1d6c1d2868888db0d243b444698ed20d0c4658a510312097416183d519d51196528875a88a30e3434483a5061d04d609a8a4a888b11140298450888b111469c446383fa0fe4527445b84ba0742049c09308b5117612f81d088b712bc3ec87db10d5116630186b687cf0fcc30180e505e23f2c36a85070dba19b445f40e583b603943bb85070b6e0f9a0f4c3d503d225a2229c2c307a903fe31d873501fe075221dc6290c2618b221cc00d078504be0978514836317040d842298bee119c13088730eba3fcc092822885b30b642c44425801a04341e141b18b8606c2124c6410491105e23087ae879f013468842d988ce0b6215ac25f056908b661d8ef71dfa02dc6fe404988260122111c0551ad504be02f83ce825b117c207812e824f049c0968008809308b40248d66826b04d411143df800a105a12ac5f304a9021e00883de802f005c043441980221c8a13fc1b50665064638e827e800f001c0c8403188b200c2209c05308310e760028412871b0edc7c1401780a2005a03dc05900f504461dc81108677023473c4291837600a2046c08d0051087e828833a81ef0d2c0e540f38aee26ea014c0f304b203dc02f80f700521b8447d8d66810f021c6a240f7865a03ca014c0f304b20cb401440f381e603dc10f8d7d0dc20a4210fc0f301ee1b8421240f381e6016c354838d01ee1b8421d8d7081e70e3407b86a91b02227c10f80f3041d0e3602a805301ee10e435480f70dc23bf207bc0f7071a0e746c485d51ad2227c1b5439d871a0e7407bc38d080e175407b438d880e0e34227c053089d114602b8d34889f1a9c419438d8baa0e342ea840700a2266a222c0511bb507fe1fb81ff046510f60718053073110ee6b38059113e083a21cc89f005110ce0288e3688631ec450b442580a6015477a40f780a603da024c04919c5108623f84791e9d106e60f83f51c7900ee01d80748833016c4f043eb865a083a1edcf6d07b631041fa8ee4878f06640ad439b87ea0f1a1aec1bf1de90cd606288fc811b023419a435386a60faa19ac33506ba003c37489ca86bb003c374833506ba0e6c1f5c05b1e8d0e6e00786e9080e015c730435d866a27e41a9c05b137d0d4602d835081b318ec33d80d903410cd600786e907320cd4354800f0dd21a9c02d8f52866b003c374830d880e0aee35486a700ae39d2145c441056508461a98db083cf267c1868dba836315cc1cd401f8c0e007a074c3eb01d105f61ae8454824f016409340df801e000c0b785e71056102c4d182f903120a1415d8724811b0a2c00781b103ce05f42f2860101be08e432f833f12ee0b040c482f9042202340f6417d83ce06c4145800f095a1f54486830102fa062419a82d106c208da0f3c28b060e286425681e70bca0c944d54417818624b2209c0c3007d0506300814081130224315440387ee1262200c4130ff90ff61f983f518a50fee2fa825f0cc50fbe50d84d887c70ee4001834720ae22bc52a8a030ae204620d8c28b0192415c4578a150bca0c040d887d480c307f403042558792119c12a84b511be01e21f0c46108d90f76220868a87871b841b4c36907860964709832d079f016473f43cb8c0223c2065c4db019613621e1c3c303d60da21e3c7610f06032e28380ca87870cb41b4c43300b60f0c1b4805712890f0e2038942877f0d0480a43a38a420632083c1070cb90e6e24289d4870b09d40ee43778bfa28121b8c9d707dd0da602b8e1681f7153c27782e301f509e61c283ae847711fc13c823a86c7193c5084353809e016c6424123876a048a1a6cf491e9e0a5c62c433399a60134752432f91b61362191c05b009e337a185c2010e2d09b62f280c884833bec0278cec83d7015c12c819080231e9c00841b5809e016c666408b81160eba037c645013d017e02d801580ae0022008c0110029005e02480531949005600a806f002e017c126406f8dc206d400b801500be01ba0dac6e1002a1a940298efa822309042f2826c802f004400b406f80a63bf200bc2590322005400b81eb00dd005e00a80170dd204440288d8082230054028844e8113155c314407b80ae01446b3406f9aba02246aa401580aa01bc02d86e11a7201ec29380150eca1d842f288fb0f220442080c5f70b9101be02a810100b2016c3708d450af61d8428f840080bf)) (q (ReplayFast.packedGroup 6 0x17dc33a82e105ca0074276812d06160ad20a9c2e10311053e5f78c7f195e292465b41358312097c5334131809633b205bc023065a049a03dc5f1029d01e60268cb480ef18f43b1402d85121b9c052402383ae008c01685f7003a0f2433a84ed05ca0b8403b82eb201e0d040b08571069e04c40c64077815207e2018c9f5068e1c34393905714de04d41bf8188805b005401181f906961e0c2bd87610c6a236c46e82fe8047005401185f70cea0b9417083a30062093c22585a70efa00b416281890df20cfc1478a6e8063008c2fb867505c20b9400e84ed002200c403b82eb068a08041a187008063008c01883e700f2125c39b807a81530b64114407980f20044011803107ce0c8c43f80a9045a01647188e39016e376a054ceeb00b238aa03cc023002a17dc33a82e105ca007427683c90456062412e8a7103b211840f1843480470cb437083b900463dfc1f3807b004600540a940238046093c18a40238ea600540ab887304c2401c011841103120b1447e40238022075c1f7815710e6401c0fb8261110a00441f380150ea60e8c1dc81d70e4a0cd403c88fd0e8a0d0c21f80a90fe60b4c17881db0efe1eec30b906304ca008c1e283c109ba295c1ed40239b5e30e40118dfa87b70fd41ed8c3a84cb36b461b80231bf1055e20c83e7077209947c1807b80f6055a208c30307d109961f38419002a0e342b3856f070a174c23e841108d6099400a8753074600441f381d700f210742128daf1de230e47778a491de51096116805902ad10761dc85f1029e19d43a685a10c5d0ca61948e288833075c39b8011002a1d4c51a822b066a0fbe00c818a87cf0cb41e943dd86f60baa018c5f700620072138c30504e1054e51a8753045609740a9818887a7044402f43cf83fa00921d7c5f10cea0b8442c43a38b220fba1c6c4d911ba10621c5c07900ea05c40628188870b00442a3435f91da136a0aac15501490cd612e8335031108061e4856f04020d3c09843238bee19d417082e5003a13b43d082d907c20d0c35a831184021c02176c1f900bd0bae0c4825d14cd09ce30183050d6d09c61a082d2834f087453e89fb0d9e069c0b28327120509ae66f804b1c510016002809f033224b2125c74514e106ce02b81b2846f015c0268ca684670c8c76e42259ade015477d40ef87e603ba0dccc95009e37f20d3c1d10d9e059401f413b80b60f3a09ac24b03a20ae411b40fb8e42093c41a85e10be207341888239059e0c7c3ad852281f3069c52540f58b8616a44c540ef87ea30fa073c2e9059e0b441bc85e302de268c464838b20561d6c22a404785da402a00ac015065a00542ea8015116206ec17482cf05e2011c07380f901de1e9c0c780f5137203ec13840f591620ba416782f10be21a9c13580fb1e7103be07c88b10be20ba407a8053008e0b3c17887690686232c07780fb044903e600a82e9059e101c4658a4b0fda06e400a80f500a6101c09a86a706d503d607380471162005417482cf05e2039407d889101ea0d7c1358eec81eb22c400a82e9059e0bc402380e501f622440c780f881cf00543b4834305d20b3c20388cb01ea039c029813b044a063c11986a700ae307a119c057184908961748225180e361c3ad86a514a23622112c2e90d4e038c2328c088277292c3f6813b0373063c1c681a793fa115209dc2730d4e04d60268c7a81cf03d400a87690686232c1748891031e04d43ad8a510732039c6b44135802a03e6203801681cf011c45880e507e60f4c2fa80151e02039c20a8f0281eb011c45885f50be2005417482cf05e21da41a185e103ae03ec072805301de04d4112877f070a3d7c3538f5481df03bc6c140e58be23bfc3538a06808f10944588015080e06ec1ee86a71dce015c417401588da005445885f50bc6011c00880e505d2232c2c181b901ea03e40298057034d03e60088c391de21d6c3528a351de503d645885f1002a03e402382e9059e0bc400880fb1e5a016c77740e581ca011e00a88b10bea109423782e911961da41a1823304d609c43ad82eb2056086409d80f50b2e1e2427d8551008d09c661e8c4d00a61e9c603426b91620ba43b483431196178c353826b1efe1d6c528843c84d7310c62780530f4e3022119c8b10be2005407c82e9059e0bc434f81bb01f608cc77f8f2f00a61e9c6c142338d4e3c2402b84ea81f70ebc231877e81f30054212844700223b6c02d8f12802b11b445885f5084a075c135801504e208cc1d182e91196160c0dc82cf05e203e402d82e907a617c42fa85e30bc2177c1f3887f1efe1d6c1d2900705d640ac07d813b053603d426e8789008e1a8c20e84bb0cfa12a423c88d687cf0ba4528875b00b230621d1c27104d622c42c1805b0be201647184271802a09ac45885e307ce114435283a31df63164029827088a30f9c119801504d622c42fa82e91196160c0dc82cf00120bc407c805705d23bf42328c3a87cf09ac45885f11dee160c02f423384d603962c18126802b10941f3826b116217d40dd84250d4a0054228846905d206e416782f1046603944a9423384d6016c00a40e591960ba42128ee914a21d6c61b83f703fa08cc0728ee488d309ac45885f1084a3b842c180571c7d1146212826b064600562128edd0b060052135c8b10bea111c228846908e60ba4167869f05e209ac78680571cd9) (ReplayFast.packedGroup 6 0x25cc781402b80d600140158407031e113a035c023000a00ac20380b0805700141db8641015e00642038023002a00ac0358079123e24ec1d5827500ae24741d68d9c80f3047c13a8005076e1904057802b003201ac20380db00f1047e002802b003201ac20386a700ae39c206dc057109a13841aa86a7123101e602b893880d700141db8641015e01ac0118005080e06ec03c827500ae146472c8e5b075a307a035c023000a0edc32080af080e0524035807980ae3972035c0571cb2396c60f8e4708360f3a015c02b000a092420386a700ae01e2015c00500460924013c40701b5006600a8005080e009c011806b0056006408c818f073205fa08cc5d101170e6404540b1831e0daa013c019000a101c011802701570c34002408b9e0e3bfc7828c3d085e3b7a03dc005080e008c013c057138500660358005004e19041db815907ca072c3a9822b02a60b3c17e8169000a075c00c8a00805700ac00285f700ca101c12481790d521a9c0258e748057008c00285f700ca092420380db1395001637080b1000a0e640588005004b008c4e54005804a02c42f88023002a00ac4fd800505ca01ec116822b0d4e0bac120407b80c23bd2015c025016200ac4ed807b0d4e02aa03dc5f1030e414411582fd0312215c045402b8162008c00a8db31dea3c147808c3d0056174476f80610e861a7c47187b105aa0d8c6ff402b8046009403580b11dea005403d8060800b27ec17285f1045a29f410e90510696238c11582eb0056069c0b2800505ee04642e085ad02d6057a07fc75320a21a7c1a582f705c20e0418740b1816206fc0bb40b180be00940bb905105fa061c1158189042e17c40e8825d016d01ee82882fd045617c40c38189042e074412e834b0bfa080408f815f0ad602c2035c5f100d619d403d821b01fe29f20bbc1770267008c1a940b18be208340c687c9080101ae10d8753016201ac0c440b18bf617c410b80b10d36155c31540ff8be203fc1a1883f04ba0d940994177804a017c0b0c21b0be2008c0c39051060a062410b81d104ba0d4203dc5fd0be201ec31d80010cea1cd410d875306860b2c0c48fcb0daa085c34d854d0c5640ec33c40258046058401289db1de900960bb8025004605845128055072105de012802302c205dc03086a7135238da0bbc0150bee008c2e8905105e205dc0cbceff187a121c76f416983121d6c10a81cd02d207a20bbc8a9111e121c0724161804a178407b805e82a70b840bb411d8732272a035c3430385009633a82e505c20094035811d05d605840cb82e505c2009408e82eb03ba05840a941dd85c20094172811d05d6058403580f71f020a0c0cb411d824e0774035801505ca0b84012811d0731054e0a9806a83bb049c035802505c20b9400a811d037f016c0cb411d86964144471830503120854533902502ca001449682f7023a046407b85c30bca262a0a9c6a90d4e016473a406b804a0b84172802302a60bac0b089cb00d6017a0b0c343060a1adc2f2873482a7049c035d0510046009417082e500d6054c1758305138101ae828802505c20b94011806b05d60c1402d89ca80d7008c11481be804b009403586a702c226940044161804a1a9c035805f0157016471b406b804a005403586a71b8e016c6dc406b8156058401282e103ba08f482886a90d4e3bec7a78f531e9a3d244de827511c60c143bf83ad1c1e097430b861900d63c6211ec2e105ca05dc0cb41dda0a20bc40ee86a700b63c3c7868f0900aa1a1c6b782790f4e0fdc77841dd85c20b940bb836e8157008c055805b112105de0e182cb08b10586012816113b602dc0124161804a016c045c04f04d1009601280230f4e022c77a80531af9022e01189d0804b008c0458161004a05dc7a28f3f1e561a940fe81dc82ef017c030c0591c5d0096011817700c23bd479f8f411e2e3cac0fe83f707660094129417780be272a030c02300c2017c76f406180460ecc7e9805f1e023bfc77680611e050586011805f1879022e11c8023002a4144178816105de022c7a28f3f1b8a1394243408b877641441788023002a08f4156808b090e11040bb423da0a20bc417082e500460c1412e818903a20b1403a843f01160b720b0c34b00460b9411e81611dbe3c7478a8f1709fe070c79041618472008c170801503ae093c0b089d1138105861a59051092e0c3c415819d10a20dfc0b08a7101ee15d4034863b04060bfa127d05105e2008c00a88e3060a097453881f703b61dfc30b8619049e016c79f8dc51e56265c705424f9b6601ac6ff423d80460bba11cc02308a6054e1a88ef4806327d40188a6b04de1c3418a40fb849e1c3418985e113ea08f411c80fb028e054a189c70d049e1c9c189803111fa0b140c4833f202a29ba18ac34720ae10dc2eb42038406127217fca1d014908362e9840f04190a8604987d910e612bc3d389e4851f015c0268c7e816702cc1e640db80ae036a132ca1113a216f43d387ad12963bb2116c2e10e71086e2f882e10436074a114c02306a1047e238811f07a108063b5878707a104ee0118351016f1a9c09d4023804602dc0f1c34b0af6261209ac5f5026900b6245802c83b30a843858a88830f0b9441d40b78dc202da07ac0f50d6102562fb867505c20b9400e84ed09e208ac0c4825f024a3fcc22f809482af061c1f4412d8c6a))) (q (q (ReplayFast.packedGroup 6 0x22c2030c0651d45005e0308016816f103415540b580a6274c752403b80763f0a059c3270656074a058c71d04ae142c17485cd01f102ae0dd80a9865a0232045c32f09b2136c46e840c80ff140429a87550a2220e203cc20504be0b24389842280ef101c712406b8d4e3b1a032c005001a39f2031c6a91d9100864e686a7004100ee303860300c6001401d406380c6180c006837080c7181c301803b8076180c30386a70d4a3b4a01dced90d523b42013c5770022136c18c85490a6e17041eb40258bce0e541bf86b680470e9415c83de80431aa476c4019800a24ca00ac00d000a0f0a005c00b10e60984233803b062d002e130823501510016002863500160d240b6400b800a0064005827b0541002e00c80050016008c031802b0731002e00c8407004601e401180190016101c00280210575002e011800b004e00642038015051e015c02684e1196632bc14b8bee804700642038023004a03f2005c00b00ca22a40058019080e08da032c019080e002c011806b1dbd009e00c80050bea008c0328027023a018e203818f00c3014c0d9404983121a5c1fd40278016005400c80050bea0edc03b80650046046400c80050bea01941db80770016101c00a80271292015c026814f1969009e00c80258046009a00cc00500320094011802b023901062fa822d08221d4c09a4025800a006401581bf000a00640158132803300142fa8025110a0b9417080410032012415a822b0731012600a8019000a009444282e504c221cc0eb8745058a23f400282610bea21cc0eb88850e8a0b1c7f9843f058a002c00a80230ba241441788015000a21cc0fb888505aa09840ed877f00c6418c1e28dac8033017c0208005004a21cc0fb888505c20b9416a800b0bea005482882f100320ad420881db0efe1864353805b03ce03a46e340198032001401288730082221416a82610016075c3a282c500e2058c82882f103ee00540ed877f00921a9c02d81e70699012630c805b03ce03ac6dd4041804a002c01180150082174477a8f0500c2008c61e8edf002a36cc002888505c20b9416a85f520a209941788dff032e104415a404180be04cc82882f10046002c00a8005004a21cc0fb888505ca09842fa812302c2238c11581db03421dfc7f9861720c610fc02087c3078a1d3c6e5404198923c746de8f15132e381a012c01900160014011802500fe012402083991dea3c0c76f8ce5187a3bb422184770d1501060028025009208a415d8005004a0124020406b80460f62024c5f500f61d4c11582b4804b049c11c813b073208e409d800b002a008c2e880050246238c11981b90422034c07789108033001431a85f50032221417282e10092001400c8873110a009400a800b004617440eb87450d2e0ae41ea808a80c7414403882f102c6076c4ef80ea804b002c00286350bea006444282e505c20094024c5fb0d260122012c00510e607dc44282d504c200540eb87450d2e0b1415c802500be0f54828807105e2058c0ed877f0c32016c0f380eb1b8e1a946e44025800a17d443981d7110a1d1434b82b907aa0e5c17082e501c2008c00a8025066a008c1b54025a0a20bc402d802480930ad41a1896105a5006609380050032010600a81d7016a0122012c06b1e5500662fa86030ea608ac03d82b504be11640e8852301b1002e00286350bea008c00a800b020e115c059807b0b461c4438b825f0235002e00580190732002c00c8024801700640028795076617d4011801503ae02c40a6828d0156162430780630e2a1014005847115521554020842d14c63e5406a40ab800a008c00a80aa816302c402f40b586961d4c3fd80fe8163075c00a8019000a02a42fa875304020d2c20983c701fd02be2fa822d026a097c19c82e50e260db2055c5f5045a038431a8753026a0d0c38b82d105a61bfc2d1837f015615fc23885ab07a20a9c33f40ab8b460a343e58575093e0d3c33f8657079901ee17087ed059d01ae7a38f451e7e13f46284019800a0ecc2fa8023016a21bc2c4801906ba212c002822b0bea19d4170825f0ea6062453882b9058a07dc00a8023076621bc2c4801906ba049c05a83b310de41441a588e305e2076c3d5877f0aea187c0dc82030216060435380a50449006600285f5076600644378589016d00ae2fa822d0ea608ac09a4019800a17d41d9886f0b1208a2002c0050baa00ac0358019073101ae00c802500570064055807b00330014011802b00d6006420383ed066201e407e40198056008c0358005080e02c400c40798d4e04c471b40198056008c03c806b000a0edc32080af00323bfc7808edf1e063bb41f98415031e35a203cc005080e00ac011806b00f202c60c786a708660e4203cc00500460924015840701f901ae00283b70c8202bc00c802b0046005403585d100f23f6c00a8005080e00ac011864100d617440588149017a037419484451122188c07240b1802a00143208019076e02bc015806b0046174403c80b112e5034e61c8eef1db6188c6fd40b18ba201e442585d1076e02c47c1888f0d4e3c2477386231c0501e677f8f01187a3b7c78181fd07f21f9443d406b800a0edc32080af005600642038023002a17dc124814900d636540258c8480d701ac07e884b076e02c47c1807881631a9c448839104763c2203cc88f0d4e3c240698e0280d7) (ReplayFast.packedGroup 6 0x99a03ec8f905ce0b8c214816f00ee01fc19e807c80ff05bc27b841701ae063203ec2e705c605bc27d882b0ba60624235803c80ef01c400a80db0852176c05a4073a0a203c40b782cb0d22280c2c685ad021e11ac37585d300460b6a01ec16f00e60b04157400382de20ac1dc8003007a0f8a038c03f01be00a2036c055013101ae196800880d3032c2bb802e80cf0144753405d83ea00a2028c6a7006100f64d188af068e0b8c0b38090807315ec4dd403180623abc02b80311d5e01dc01bc05b001100c601885db1c4900d602a80da80631754017c05900110096027800980d63b040088eb9006e3acc017802500e23a940178e77006200d4004403780d63b0401e825900d63b040338051006e00e47618255019d00de66984f91d4a09b401b405180d63b0401c87951d8500f60358ec100723b0c01e800b0665011e023805109f23a9401c803d1d85014602e8eb300a23b1a02ecec705b23b0c01c806880a306ec3538ec100223ae40128a7d13f60d843528ec90dc208ac75283af09f100d60258051006900be76386a71d821b8402e8ea4804b39dc0368025005e3a94038c057008a0022036cc2f073611b406740698d4e3b02033c03904623b0a01ac03519a501760dd81ea808f01ac76040459d8e1a9c0888ec0807f05bc17480e703a623240ea832b04ba0d0442d82cc807300e43708ea48073191c17640378096002201ac0db0047008c7bf402599a6012c00484f904fe273c0644023876e17a42f183b901b200d4002879100460864059839d0085008e01a8005077203641da85e9076e179c0748047004614d4288802501b600dc1c18039054a16cc0504039876a17a41db85e7106e1a0c03f4037806a00141dc80d9004a036c1da80e90046144429a804700ce0ecc2f18825030600fc41b808f010a209c41080e506fe20a40818823007200dc41681d303a2089c034806d1072056c41883bd1c3900fe1dc80d9006a00140748067004a036c1da80230a6a1444412818300020edc0f9803f093e1fa406884b9091a01cc0b78055001100fe1da83b7004a0a941dc80e9004614d406c8035000a144441280db008e0e5c03380010bc617a42f385c50b561c1c0728379104e19ec4148083020620844118039006e21cc0229018804b030c02380e1004a0dec16940258186011c070807d076a03a41dc80d9006a001401185110a6a017400d8f9d104e02e4335809d01c5008e02380e9000201c40618023013e067401f402380e2030c02380e1006a0ed41db85e70532009401186db043a24c408985868143094424f40718772036401a80050bc617a43c88070808f178c01a825d10020baa011c0c30bc617a401a879100023e7405080230706011c17540e9806a178c3a9841105d503962f185e9006a1e441dc80d907260f7205cc3b9076a14d4288882110520aa405c837304fa1cfa071c3b5076e0a9406189310002027c2d9849d0ba612e425d83a908121232011c3b901b200040618f9d01420e0c14e8147084e008a04ec0c3077200041da85e9076e3e7404f89310b66127425c8109131215fc383407f80fe3ae423d8ebc80ff11fc23c8ec480c70ee41d983b500fd00fe1dc8001076a179c0618673013e03842d84035878600341db85e7007e00d403183b901b2014406d4063876e179c01f803507720364031805900d5018e03180e3074a0e7c1cb803f077203641d983b71d6a3b0419d80e5073a161c04e83f1059e0b54074823f04c607142208ecc81d3030c4ac80ed11f903961dc80d9076e3b041d283970bd20ae41498074813b0ee406c83b71d820e941cf8397073a02741518074813b030c000809d0ce5038e07182cf01ca0c8418f839c81cb0de40d5818906b62562071c0c300020d64071868f06fa0622071c327064a0e72031c3b70bce00fc01a8063077203641db80591d81038600080e280c70edc2f3803f006a01641db85e7007e00d416882d307720364070815100c503861dc80d9063a000402880db01860384071c37f0702027a070c3b7077203642f48673036e033e02f8ea480e30edc021403f876e0ee406c85e9019200fc00a8043816a036a01fc34b00860e941cf8001007e030c04f819d1f3a0b44818807080eb016c7534071874a0ecc1db815f11e61c942c684b904c611aa021c001007e030c04f819d06960b4421b818902e20d844ac403f807e0d2c21b403f877e17a406483b901b200fc14d8189066e05c43a88958807f17a406483b901b200041d983b50bce0ae415e80cf056e00fc021807505e601c4481855909820ffc2cd831b031a066c070829f0b5e04a4090873281c3109c398834b094103662f185e7035a023205dc0290176035406c40dd8ba615142da40bd900602f206cc0d91361036e04c890681b31a9c05dc0db0176013c63d40bb81b6036405d810d01f6016c6b740bb805202ea06dcd7f01b602646c340db81b20ecc00a86411ac200a42fb87df01c5036600980bb802a3582009c0131af600446c380e30026126c6bd40139aea02646c380d9002a3584014801301760b7c69f8c09128e34ca06cc09901c6361a069c34306720b2204cc32d013200a406a80d30499035638e8309118a0b4c0a1888081a702640148ff50322044447d4099802a0cb46ae81ef0132274a05ec20903a501e62fa871d029601e422e40658bea)) (q (ReplayFast.packedGroup 6 0x7600582cb003e008417c80170039007e0de802105f20764009801700520504038830107961804005801f042607640c480130016007c11080250ffa189c04d84bd0996268c0524025802211f420f84bb0992028a00fc089012618b200bc0130c02002c00885f10fae082c04481d9007e16d453884c7002d006e02e82e10285005e23e841e80270f9c00980110dc2018437080110026008409c401387ce004c370801b06d2007c00286e1002e0cb4088891700f9005e2fb86e10e3a19d417281111fea0b2422d8016803f1b8400d836900261b8477386e1000a3a8437086a500423ba200dc01b0dc2004c00f8021004a02b400d801f03760072012c1bb0dc20074773401f8dc2009400f8062804b0034756401f8dc2007c012800d009e01aa012c00d1999007e011800d00161b847558c2d03fe01aa00dc6e11e12006c1e186e10d4a3c2c00680211d51006e3708f09000a3aa435280211e15004e37080130036007c00a8ea8803f004c00d86e1003e0cb477b401f8dc20ee443382228037004c196805b00161b840fc80be8027001c015801300360cb402d801509f200840e0401b8dc233ac00d8ccd0042025a00dc00501420f0a009c02b00360eec00f800500620ee4433801300aa1b8401283bb003e001401883b910ce004c1968055084200cc7a7401f878600f40148023007a1b84055801f1df60a2c787401f8486016c00f8c58807b167c018401b8056006c1e1803d0172167c035403d87e6110402a81af05661a94831812b0b3e00f40118c330042318a01ec29101b5006e020806d008200f40228049065a0044152801a806709dc019401b8776004400d818507e602641c7847f136e1ab44954049865a1a940108f50808b0104036803d00820eec00586e10022029c022832d1876301413b8090808b0cb462b40418772219c01ec0050dc201ac088832d00b600bc70d402b865a002c37083d31df204444d04007809a00ac02586e102221a9471c8021000e386a015c6e1009a013c012c32d1df5008637480d500e1007e37187750861002e00f800b065a008410783c3001a00ba00fc0250016007603885a6801700940d185f30b9218d4010801d016e13b400f800b015e0a34185401f825a0092005c02b004a007c00586e100f61d4c2f9801d09da1e54008860f007a210422f8695079a012425d8156807b00943ca801f002200ac307800b0dc201ec3a985f3003a18d426a871704be01240c48a71007a091c15c867e80570254012401f804a1e541dc801f00f1009631a83b901821e6c012853f00f100960608025146a1d4c1158065000a00840358073000a0cd40f740258182001401880c1000a004402280c1000a030c01280210d4a020461a83f500d1009631a83b901821e6c01580210ea601941d180af1fea0044002803100820e342bb8009009e19c44f480250c1d030e06080c300421b847fa82d7002d01e67fa80788187030400280211c3a1b8402b8ea08183008437080c1065a04ba060c02107d60cb4006802f017301c40c540858592116a00bc0850f3a005a05bc17b06ce1afa053c3b912a101be03780a6816b0a1414a8188814b0294059c4e7034902860fd83f30c9a0d5c3d9819f0fdd027629086da813717142e983848127131c2c2409198ae312c6028c5318aa311c1fe82b0811f03d40c684ef0a9e145c37b855c807f00fc2f8820b0c02022430980dd0e9900fe2f8803f0f9a184c2da403f840e180401f408b804203da031c32d00c501263198048810b08dc1354083872a09ca003c005000d01fe0f2807080fb00140044075813202ea02fc3b901b1016602f8efd00b238e2012c3b900ea0094018407587720dd4008866b0042024c01880090d4a01640e340258d4a00840128e2700963372012c7f31fa6180c0ca81e1018203d401285770632120c05b407380e6328c026811680e7012c02b86e1199901c6007802880c7005401ac035001101163528ebe807b17cc092865904960752010c02107661e5403986071fea044403c808c80430054010858306961da404680030bb6101c13f403b8d4a3ac2010c635004217d403a85db080e10e404680708043414431a834b0d3e0c7401081930dfd008601087530d3e414418e803b1fea097c16481d08077001431a8075080e002401886a7009e3352010c0050c6a01d4022803b0d9a008201dc8730c6a01d42808753000a176c1a5905110a63fd41df875500c610ac01d803d0bfe1e7c428403d84c2001430785110a6a27a44ad89a7126e08bc01e4045800a18d403a85db080e0d2c0a8802b113e048c022875500b600f203bc1850ab901d61a5857b01161c12039c07304b2002c0f14073802a176c20380718012014403a4043800a014201fc7cd0c5100f67518ea1185a37942248ea68007000c0388407002a0022001c69f02de0b8c173882b031200f41cb807d01e210a40b780430b96174c2e1813d026e15642ad904903521e9c392825b089a0afc161846b0c5e169c808809b0bbe178433e8015007e01c400185db00620f0c3538ea71d9a30c475d8ecf08063b2a021c07d01e205bc021815d00ee008c0cc82da808710a403e85750b1a06341d0846100e5000e03e80f1002a10a4038816f0316000c26b81150712008c021407d8b0623e403e85db05ce0b8c01f816f0b260abc01e882b04c6) (q (ReplayFast.packedGroup 5 0x41e182490006000400683c3000a0144005400d8012000c1d9805310ce02ea000c001001a0024029807480030f0c006871d0002003c3fa82d3016a034c0f640018006006c00c80010e3a003c00b80130a02008418082cb060e0b9409f80b5059206240f882f50bca28dc00887d3011618e43888977070e03341fd818d036229ca00dc0190e3a003c3a382e50169006618380190002003c009801b070200740e781df0592061c0d289770b8a29fa00dc0190002004c00d801d8bbe1bcc0a2401b801e073c0ef806e80331c7400c830104bd00667f7869f0dc21c7405a800f0002059404f80a30b6628ea000c00110cd005e42e82e90e3a0b3c16883010696006a009c05f12a100361e180430012001401b8003000a101c71080570011002e66a840700963882004c6e10016002400c800d00420e64005400d80a2002e00180091d02001475380211395002600181bb011a0034003c0030dc2019c028800300b6002402b84071c4100062f385e30002001c180840a800f1c741d382e50109000e00a800b0026000c00380f3006900462a1807680070054009806b0dc2004c0da8015065a000c00986e1006200ec009803680070cb40118007002e000c2fb801f146a004404380c707c20a04041825c8023005c00185f70cea0b9451a8101000e180c430809d060a0cd2001c003003a001c00b80230026002c51a825d0022062419a8289018a1c941c5817308d612e40aa835e80230e7c17281c8800700741dc8017000e3e0c30180230022000c0ba8a350a060ba40598753030a023c0168188803b005c009807d000a09c402d80130dc2007470d401f8a2e13b426b4017800e002c01c8016803b004c0174017841e004c00a802e8027044400980a9041e008437089a90d4a0162009c0170026051200dc0bd02fa02c2009c0170026001c30382870dea01fc31d8104802f001c00982e500161ad4165863b0dfd004e003871f059e1fd401482e11fea1c7c0148607059223bc0c440078026005c16982cf000e180400d4007865a0054004801705a60d0c3fa8013003a0ebc003401d865a0054004821f002f00741e1800d003a005c1968111005e083a00ec017003a00140888072803b004c2f8801d0cea0b2c122800b068a0f84188401d802617c40028017003a011c018801f0cea0b941d78305000a1b84352805b1d61007e00b801d000a1b8413f400780b61b840038ccc803b15dc013801f004a0bec0ec83b10039009e0098217200e007c01283030a9500960058026803f004c2f88376803b004c2f8800b002218b4314843b08fa131c53e841e802f004c010801d05f2005c01481410289) (ReplayFast.packedGroup 0 0xa80070002000c0464001837600241e18001001a001402d807c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31636 : (runProg 6 (evenMask 217) (s31636,get4 s31636 0) p31636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h66 h73 h89 h122 h125 h127
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s31636 := ⟨⟨⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1014,Z5863,Z1014,Z1014⟩,⟨Z1846,Z6729,Z1846,Z1846⟩,⟨(R u113 Z2605 113),Z7337,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u5 Z304 5),Z4915,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨Z1177,(R Z6090 u122 122),Z1177,Z1177⟩,⟨Z2004,Z6903,Z2004,Z2004⟩,⟨(R Z2838 u127 127),Z7505,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨Z512,Z5378,Z512,Z512⟩,⟨(R u89 Z1397 89),Z6312,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2186 u122 122),Z7003,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u125 (R Z3154 u121 121) 125) u127 127),Z7668,(R (R u125 (R Z3154 u121 121) 125) u127 127),(R (R u125 (R Z3154 u121 121) 125) u127 127)⟩⟩,⟨⟨Z724,(R Z5651 u127 127),Z724,Z724⟩,⟨(R u96 Z1604 96),Z6486,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),Z7150,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3506⟩⟩,⟨⟨⟨Z160,Z4028,Z160,Z160⟩,⟨Z1036,Z5968,Z1036,Z1036⟩,⟨Z1867,Z6787,Z1867,Z1867⟩,⟨Z2669,Z7416,Z2669,Z2669⟩⟩,⟨⟨(R Z348 u69 69),(R Z5028 u127 127),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1198,Z6142,Z1198,Z1198⟩,⟨Z2026,Z6932,Z2026,Z2026⟩,⟨Z2891,Z7568,Z2891,Z2891⟩⟩,⟨⟨(R Z559 u73 73),Z5427,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1445 96),Z6356,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,(R Z7024 u122 122),Z2227,Z2227⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7750,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z771,(R Z5706 u127 127),Z771,Z771⟩,⟨(R u96 Z1650 96),Z6572,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),(R Z7199 u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3616⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4734,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1101,Z6008,Z1101,Z1101⟩,⟨Z1930,Z6825,Z1930,Z1930⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z7450 u122 122),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z379,(R Z5189 u127 127),Z379,Z379⟩,⟨(R u96 Z1241 96),Z6212,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z6951,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3003 57),Z7605,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z613,Z5526,Z613,Z613⟩,⟨(R u89 Z1504 89),Z6410,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2254 48),Z7066,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3393,Z7798,Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5776,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6608,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R Z7254 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3654⟩⟩,⟨⟨⟨Z261,Z4818,Z261,Z261⟩,⟨Z1140,Z6050,Z1140,Z1140⟩,⟨Z1963,(R Z6875 u122 122),Z1963,Z1963⟩,⟨Z2782,Z7472,Z2782,Z2782⟩⟩,⟨⟨Z471,(R Z5311 u127 127),Z471,Z471⟩,⟨(R u89 Z1335 89),Z6264,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2145,Z6973,Z2145,Z2145⟩,⟨Z3055,Z7646,Z3055,Z3055⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5574,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),Z6456,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2313,(R Z7104 u122 122),Z2313,Z2313⟩,Z3454⟩,⟨⟨Z968,Z5825,Z968,Z968⟩,⟨Z1800,(R Z6680 u122 122),Z1800,Z1800⟩,⟨(R u113 Z2507 113),Z7302,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,(R Z5870 u127 127),Z1018,Z1018⟩,⟨Z1852,(R Z6745 u122 122),Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z7362,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u5 Z314 5),Z4930,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1184,Z6108,Z1184,Z1184⟩,⟨Z2010,Z6912,Z2010,Z2010⟩,⟨Z2861,Z7510,Z2861,Z2861⟩⟩,⟨⟨Z531,Z5391,Z531,Z531⟩,⟨(R u89 Z1401 89),Z6322,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2193,Z7007,Z2193,Z2193⟩,⟨Z3177,(R Z7675 u122 122),Z3177,Z3177⟩⟩,⟨⟨Z741,(R Z5671 u127 127),Z741,Z741⟩,⟨(R u32 Z1629 32),Z6538,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),Z7156,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3515⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4492,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1040,Z5978,Z1040,Z1040⟩,⟨Z1871,Z6794,Z1871,Z1871⟩,⟨Z2676,Z7424,Z2676,Z2676⟩⟩,⟨⟨Z353,Z5042,Z353,Z353⟩,⟨(R u32 Z1209 32),Z6152,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),Z6937,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7572,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R Z564 u73 73),Z5467,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1452 96),Z6368,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2231,Z7032,Z2231,Z2231⟩,⟨Z3328,(R Z7766 u122 122),Z3328,Z3328⟩⟩,⟨⟨Z775,(R Z5749 u127 127),Z775,Z775⟩,⟨(R u96 Z1654 96),Z6580,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z7220,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3633⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4744,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1121,Z6016,Z1121,Z1121⟩,⟨Z1946,Z6841,Z1946,Z1946⟩,⟨Z2748,Z7456,Z2748,Z2748⟩⟩,⟨⟨Z385,Z5202,Z385,Z385⟩,⟨(R u96 Z1247 96),(R Z6224 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),(R Z6956 u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3012 57),Z7610,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z618,Z5547,Z618,Z618⟩,⟨(R u125 (R u89 Z1510 89) 125),Z6418,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨(R u112 Z2269 112),Z7074,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3412,(R Z7805 u122 122),Z3412,Z3412⟩⟩,⟨⟨Z922,(R Z5785 u127 127),Z922,Z922⟩,⟨Z1750,Z6624,Z1750,Z1750⟩,⟨(R u112 Z2476 112),Z7270,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3665⟩⟩,⟨⟨⟨Z287,Z4860,Z287,Z287⟩,⟨Z1144,Z6062,Z1144,Z1144⟩,⟨Z1970,Z6886,Z1970,Z1970⟩,⟨Z2786,Z7477,Z2786,Z2786⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5336,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1341 89),Z6276,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2159,Z6977,Z2159,Z2159⟩,⟨Z3075,Z7650,Z3075,Z3075⟩⟩,⟨⟨Z694,(R Z5585 u127 127),Z694,Z694⟩,⟨(R u96 Z1560 96),Z6463,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u125 Z2329 125),Z7111,(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3460⟩,⟨⟨Z972,(R Z5834 u127 127),Z972,Z972⟩,⟨Z1813,(R Z6704 u122 122),Z1813,Z1813⟩,⟨(R u113 Z2516 113),Z7323,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,(R Z5942 u122 122),Z1023,Z1023⟩,⟨Z1857,Z6766,Z1857,Z1857⟩,⟨Z2628,(R Z7395 u122 122),Z2628,Z2628⟩⟩,⟨⟨Z331,Z4971,Z331,Z331⟩,⟨Z1189,Z6120,Z1189,Z1189⟩,⟨Z2016,Z6918,Z2016,Z2016⟩,⟨Z2866,(R Z7543 u122 122),Z2866,Z2866⟩⟩,⟨⟨Z545,(R Z5396 u127 127),Z545,Z545⟩,⟨(R u32 Z1414 32),Z6330,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2205,(R Z7013 u122 122),Z2205,Z2205⟩,⟨(R u125 Z3192 125),(R Z7685 u122 122),(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨Z746,Z5684,Z746,Z746⟩,⟨(R u32 Z1642 32),Z6546,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),Z7165,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3531⟩⟩,⟨⟨⟨Z175,Z4600,Z175,Z175⟩,⟨(R u5 Z1045 5),Z5990,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z1905,Z6811,Z1905,Z1905⟩,⟨Z2680,Z7428,Z2680,Z2680⟩⟩,⟨⟨Z359,Z5078,Z359,Z359⟩,⟨(R u32 Z1218 32),(R Z6160 u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z6941,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2952 57),Z7576,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z590,Z5484,Z590,Z590⟩,⟨Z1466,Z6378,Z1466,Z1466⟩,⟨Z2237,Z7048,Z2237,Z2237⟩,⟨Z3337,Z7777,Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5759,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z6588,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),Z7230,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3641⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4774,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1128,Z6030,Z1128,Z1128⟩,⟨Z1953,Z6856,Z1953,Z1953⟩,⟨Z2770,Z7463,Z2770,Z2770⟩⟩,⟨⟨Z392,(R Z5257 u127 127),Z392,Z392⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6242,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u57 Z2086 57),Z6962,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3045,(R Z7615 u122 122),Z3045,Z3045⟩⟩,⟨⟨(R u5 Z627 5),(R Z5558 u127 127),(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1530 32),Z6426,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2279 112),(R Z7079 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3427,Z7813,Z3427,Z3427⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z5801 u127 127),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R Z1763 u66 66),(R Z6644 u122 122),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2480 112),Z7276,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4875 u127 127),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1148,Z6070,Z1148,Z1148⟩,⟨Z1976,Z6891,Z1976,Z1976⟩,⟨Z2797,(R Z7483 u122 122),Z2797,Z2797⟩⟩,⟨⟨Z501,Z5357,Z501,Z501⟩,⟨Z1360,(R Z6284 u122 122),Z1360,Z1360⟩,⟨Z2167,Z6992,Z2167,Z2167⟩,⟨Z3087,(R Z7657 u122 122),Z3087,Z3087⟩⟩,⟨⟨Z705,(R Z5616 u127 127),Z705,Z705⟩,⟨(R u32 Z1575 32),Z6470,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2334,Z7116,Z2334,Z2334⟩,Z3493⟩,⟨⟨(R Z985 u81 81),(R Z5846 u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1818,Z6717,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z7327,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨Z1029,Z5960,Z1029,Z1029⟩,⟨Z1863,Z6781,Z1863,Z1863⟩,⟨Z2648,(R Z7408 u122 122),Z2648,Z2648⟩⟩,⟨⟨Z343,Z5017,Z343,Z343⟩,⟨Z1194,Z6134,Z1194,Z1194⟩,⟨Z2021,Z6925,Z2021,Z2021⟩,⟨Z2872,Z7550,Z2872,Z2872⟩⟩,⟨⟨Z555,Z5412,Z555,Z555⟩,⟨(R u32 Z1431 32),Z6342,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2219,(R Z7019 u122 122),Z2219,Z2219⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7745 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z761,Z5695,Z761,Z761⟩,⟨(R u96 Z1646 96),(R Z6560 u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),Z7195,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3566⟩⟩,⟨⟨⟨Z185,Z4652,Z185,Z185⟩,⟨(R (R Z1091 u69 69) u81 81),Z5998,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R Z1920 u69 69),Z6820,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 Z2714 113),Z7432,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z374,(R Z5156 u127 127),Z374,Z374⟩,⟨(R u96 Z1232 96),Z6172,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z6946,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,Z7597,Z2962,Z2962⟩⟩,⟨⟨Z599,(R Z5505 u127 127),Z599,Z599⟩,⟨(R u125 (R u89 Z1499 89) 125),(R Z6392 u122 122),(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨Z2241,Z7056,Z2241,Z2241⟩,⟨Z3352,(R Z7784 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5767 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6596,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2461 48),(R Z7235 u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3647⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4789,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1134,Z6038,Z1134,Z1134⟩,⟨Z1957,(R Z6860 u122 122),Z1957,Z1957⟩,⟨Z2776,Z7468,Z2776,Z2776⟩⟩,⟨⟨Z403,(R Z5276 u127 127),Z403,Z403⟩,⟨(R Z1328 u25 25),Z6254,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6967,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z3049 u121 121),(R Z7630 u122 122),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z660,(R Z5565 u127 127),Z660,Z660⟩,⟨(R u96 Z1546 96),(R Z6438 u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),(R Z7092 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3434,Z7821,Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z5813 u127 127),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6664 u122 122),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z7294,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4893 u127 127),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1167,Z6078,Z1167,Z1167⟩,⟨Z1990,Z6896,Z1990,Z1990⟩,⟨(R Z2834 u127 127),Z7494,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z508 u73 73),Z5373,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u89 Z1388 89),Z6298,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2180,Z6996,Z2180,Z2180⟩,⟨(R Z3104 u122 122),Z7662,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z719,(R Z5631 u127 127),Z719,Z719⟩,⟨(R u96 Z1599 96),Z6480,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2339,Z7138,Z2339,Z2339⟩,Z3500⟩,⟨⟨Z992,Z5857,Z992,Z992⟩,⟨Z1834,Z6724,Z1834,Z1834⟩,⟨(R Z2574 u122 122),Z7333,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3831,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨Z1015,(R Z5865 u127 127),Z1015,Z1015⟩,⟨Z1847,Z6733,Z1847,Z1847⟩,⟨(R u113 Z2612 113),(R Z7340 u122 122),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z308,Z4921,Z308,Z308⟩,⟨Z1178,(R Z6092 u122 122),Z1178,Z1178⟩,⟨Z2006,Z6904,Z2006,Z2006⟩,⟨(R Z2839 u127 127),Z7506,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z518,Z5380,Z518,Z518⟩,⟨(R u89 Z1398 89),Z6314,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2187 u122 122),Z7004,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u125 Z3155 125) u127 127),Z7669,(R (R u125 Z3155 125) u127 127),(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨Z735,Z5666,Z735,Z735⟩,⟨(R u96 Z1606 96),Z6488,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z7152,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3509⟩⟩,⟨⟨⟨Z161,Z4100,Z161,Z161⟩,⟨Z1037,Z5970,Z1037,Z1037⟩,⟨Z1868,Z6788,Z1868,Z1868⟩,⟨Z2670,Z7419,Z2670,Z2670⟩⟩,⟨⟨(R Z349 u69 69),Z5029,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1199,Z6146,Z1199,Z1199⟩,⟨Z2027,Z6933,Z2027,Z2027⟩,⟨Z2892,Z7569,Z2892,Z2892⟩⟩,⟨⟨(R Z560 u73 73),(R Z5430 u127 127),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1446 96),Z6362,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2228,Z7025,Z2228,Z2228⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7756 u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z772,(R Z5707 u127 127),Z772,Z772⟩,⟨(R u96 Z1651 96),Z6574,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),Z7208,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3617⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4737,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1102,Z6010,Z1102,Z1102⟩,⟨Z1931,(R Z6826 u122 122),Z1931,Z1931⟩,⟨(R u125 (R u113 Z2725 113) 125),Z7451,(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩⟩,⟨⟨Z380,(R Z5191 u127 127),Z380,Z380⟩,⟨(R u96 Z1242 96),Z6216,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),Z6952,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,Z7607,Z3005,Z3005⟩⟩,⟨⟨Z614,Z5529,Z614,Z614⟩,⟨(R u125 (R u89 Z1505 89) 125),Z6412,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u48 Z2255 48),Z7069,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3394,Z7799,Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z5778 u127 127),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6612,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z7255,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3656⟩⟩,⟨⟨⟨Z262,Z4843,Z262,Z262⟩,⟨Z1141,Z6052,Z1141,Z1141⟩,⟨Z1966,Z6879,Z1966,Z1966⟩,⟨Z2783,Z7474,Z2783,Z2783⟩⟩,⟨⟨Z472,Z5317,Z472,Z472⟩,⟨(R u89 Z1336 89),Z6266,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2146,Z6974,Z2146,Z2146⟩,⟨Z3056,Z7647,Z3056,Z3056⟩⟩,⟨⟨Z671,(R Z5576 u127 127),Z671,Z671⟩,⟨(R u96 Z1557 96),Z6458,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2317,Z7105,Z2317,Z2317⟩,Z3455⟩,⟨⟨Z969,(R Z5827 u127 127),Z969,Z969⟩,⟨Z1808,Z6684,Z1808,Z1808⟩,⟨(R u113 Z2509 113),Z7305,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1019,(R Z5871 u127 127),Z1019,Z1019⟩,⟨Z1853,Z6746,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z7370,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u5 Z315 5),Z4939,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1186,Z6110,Z1186,Z1186⟩,⟨Z2013,(R Z6914 u122 122),Z2013,Z2013⟩,⟨Z2862,Z7524,Z2862,Z2862⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5393,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1402 89),Z6324,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2202,Z7009,Z2202,Z2202⟩,⟨(R Z3181 u61 61),Z7676,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z742,(R Z5679 u127 127),Z742,Z742⟩,⟨(R u32 Z1632 32),Z6540,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),(R Z7160 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3521⟩⟩,⟨⟨⟨Z172,(R Z4512 u127 127),Z172,Z172⟩,⟨Z1041,Z5980,Z1041,Z1041⟩,⟨Z1873,Z6799,Z1873,Z1873⟩,⟨Z2677,Z7425,Z2677,Z2677⟩⟩,⟨⟨Z354,(R Z5053 u127 127),Z354,Z354⟩,⟨(R u32 Z1210 32),Z6154,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z6938,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2947 57),Z7573,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z565,Z5470,Z565,Z565⟩,⟨(R u96 Z1456 96),Z6370,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2233,(R Z7034 u122 122),Z2233,Z2233⟩,⟨Z3331,Z7769,Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5751 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z6582,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),(R Z7224 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3635⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4745,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1122,(R Z6020 u122 122),Z1122,Z1122⟩,⟨Z1948,Z6848,Z1948,Z1948⟩,⟨Z2749,(R Z7458 u122 122),Z2749,Z2749⟩⟩,⟨⟨Z386,Z5225,Z386,Z386⟩,⟨(R u89 Z1281 89),Z6234,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2076 112),Z6957,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3015 57),Z7612,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u5 Z620 5),Z5548,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u125 (R u89 Z1511 89) 125),Z6420,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u112 Z2273 112),Z7075,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3417,Z7806,Z3417,Z3417⟩⟩,⟨⟨Z927,(R Z5787 u127 127),Z927,Z927⟩,⟨(R Z1760 u66 66),Z6632,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2477 112),Z7272,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3672⟩⟩,⟨⟨⟨Z288,Z4862,Z288,Z288⟩,⟨Z1145,Z6064,Z1145,Z1145⟩,⟨Z1971,Z6887,Z1971,Z1971⟩,⟨Z2787,Z7479,Z2787,Z2787⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5337,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1347,Z6278,Z1347,Z1347⟩,⟨Z2162,Z6978,Z2162,Z2162⟩,⟨Z3077,Z7652,Z3077,Z3077⟩⟩,⟨⟨Z695,(R Z5586 u127 127),Z695,Z695⟩,⟨(R u96 Z1561 96),Z6464,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u125 Z2331 125),Z7112,(R u125 Z2331 125),(R u125 Z2331 125)⟩,Z3462⟩,⟨⟨Z979,Z5835,Z979,Z979⟩,⟨Z1814,Z6713,Z1814,Z1814⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7324,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,Z5954,Z1025,Z1025⟩,⟨Z1858,Z6767,Z1858,Z1858⟩,⟨Z2645,Z7399,Z2645,Z2645⟩⟩,⟨⟨Z332,(R Z5001 u127 127),Z332,Z332⟩,⟨Z1190,Z6122,Z1190,Z1190⟩,⟨Z2018,Z6919,Z2018,Z2018⟩,⟨Z2867,Z7546,Z2867,Z2867⟩⟩,⟨⟨Z546,Z5404,Z546,Z546⟩,⟨(R u32 Z1420 32),Z6334,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2209,Z7014,Z2209,Z2209⟩,⟨(R u125 Z3193 125),Z7733,(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z747,(R Z5686 u127 127),Z747,Z747⟩,⟨(R u96 Z1643 96),Z6548,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),(R Z7170 u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3533⟩⟩,⟨⟨⟨Z176,Z4612,Z176,Z176⟩,⟨(R (R Z1064 u17 17) u53 53),Z5992,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1911,Z6814,Z1911,Z1911⟩,⟨(R u113 Z2708 113),Z7429,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z5132,Z360,Z360⟩,⟨(R u32 Z1219 32),Z6162,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),Z6942,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2956 57),Z7589,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z591,Z5486,Z591,Z591⟩,⟨(R Z1487 u25 25),Z6380,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨Z2238,(R Z7050 u122 122),Z2238,Z2238⟩,⟨Z3339,Z7778,Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5760 u127 127),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6590 u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2436 112),Z7231,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3642⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4776,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1129,Z6032,Z1129,Z1129⟩,⟨Z1954,Z6857,Z1954,Z1954⟩,⟨Z2771,Z7464,Z2771,Z2771⟩⟩,⟨⟨Z398,Z5269,Z398,Z398⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6244,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6963,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3046 u121 121) u127 127),Z7616,(R (R Z3046 u121 121) u127 127),(R (R Z3046 u121 121) u127 127)⟩⟩,⟨⟨Z647,Z5559,Z647,Z647⟩,⟨(R u32 Z1532 32),Z6428,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2280 112),Z7080,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3428,(R Z7815 u122 122),Z3428,Z3428⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5804,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1765,Z6648,Z1765,Z1765⟩,⟨(R u112 Z2481 112),(R Z7280 u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3699⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4882 u127 127),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1160,Z6072,Z1160,Z1160⟩,⟨Z1977,Z6893,Z1977,Z1977⟩,⟨Z2807,Z7484,Z2807,Z2807⟩⟩,⟨⟨Z504,Z5359,Z504,Z504⟩,⟨Z1368,Z6286,Z1368,Z1368⟩,⟨Z2169,Z6993,Z2169,Z2169⟩,⟨(R Z3100 u122 122),Z7658,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z706,Z5618,Z706,Z706⟩,⟨(R u32 Z1577 32),Z6472,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u125 Z2335 125),Z7130,(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3495⟩,⟨⟨(R Z986 u81 81),Z5847,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1821,Z6718,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z7328,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨Z1030,Z5962,Z1030,Z1030⟩,⟨Z1864,Z6784,Z1864,Z1864⟩,⟨(R (R Z2651 u50 50) u51 51),Z7411,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z344,Z5018,Z344,Z344⟩,⟨Z1195,Z6136,Z1195,Z1195⟩,⟨Z2022,Z6927,Z2022,Z2022⟩,⟨Z2873,(R Z7554 u122 122),Z2873,Z2873⟩⟩,⟨⟨Z556,(R Z5414 u127 127),Z556,Z556⟩,⟨(R u32 Z1432 32),Z6344,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2223,Z7020,Z2223,Z2223⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7746,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z763,(R Z5697 u127 127),Z763,Z763⟩,⟨(R u96 Z1647 96),Z6562,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),Z7196,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3589⟩⟩,⟨⟨⟨Z186,(R Z4720 u127 127),Z186,Z186⟩,⟨(R (R Z1093 u69 69) u81 81),Z6000,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R Z1922 u69 69),Z6821,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u125 (R u113 Z2718 113) 125),Z7445,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨Z375,Z5158,Z375,Z375⟩,⟨(R u96 Z1235 96),Z6182,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z6947,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,Z7598,Z2965,Z2965⟩⟩,⟨⟨Z605,(R Z5507 u127 127),Z605,Z605⟩,⟨(R u125 Z1501 125),Z6396,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨(R u48 Z2243 48),Z7061,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3357,(R Z7788 u122 122),Z3357,Z3357⟩⟩,⟨⟨Z883,(R Z5773 u127 127),Z883,Z883⟩,⟨Z1712,Z6602,Z1712,Z1712⟩,⟨(R u48 Z2462 48),Z7249,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3649⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4793,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1137,Z6040,Z1137,Z1137⟩,⟨Z1959,Z6864,Z1959,Z1959⟩,⟨Z2777,Z7469,Z2777,Z2777⟩⟩,⟨⟨Z404,(R Z5284 u127 127),Z404,Z404⟩,⟨(R Z1329 u25 25),Z6258,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6968 u122 122),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R (R Z3051 u121 121) u127 127),Z7643,(R (R Z3051 u121 121) u127 127),(R (R Z3051 u121 121) u127 127)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5566,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),(R Z6440 u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2287 112),Z7095,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3437,(R Z7824 u122 122),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5815 u127 127),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6668,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z7295,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3733⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4900 u127 127),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1168,Z6080,Z1168,Z1168⟩,⟨Z1993,(R Z6898 u122 122),Z1993,Z1993⟩,⟨(R Z2835 u127 127),Z7502,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5374,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u89 Z1389 89),Z6302,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2183 u122 122),(R Z6998 u122 122),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u125 Z3141 125),(R Z7664 u122 122),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z720,(R Z5637 u127 127),Z720,Z720⟩,⟨(R u96 Z1600 96),(R Z6481 u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u125 Z2340 125),(R Z7142 u122 122),(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3501⟩,⟨⟨Z993,(R Z5859 u127 127),Z993,Z993⟩,⟨Z1839,Z6725,Z1839,Z1839⟩,⟨(R u113 Z2602 113),Z7334,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1016,(R Z5867 u127 127),Z1016,Z1016⟩,⟨Z1848,Z6740,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z7354,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z309,Z4923,Z309,Z309⟩,⟨Z1180,Z6094,Z1180,Z1180⟩,⟨Z2007,Z6905,Z2007,Z2007⟩,⟨Z2840,Z7508,Z2840,Z2840⟩⟩,⟨⟨Z519,(R Z5381 u127 127),Z519,Z519⟩,⟨(R u89 Z1399 89),Z6318,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2188 u122 122),Z7005,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u125 (R Z3156 u121 121) 125),(R Z7670 u122 122),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z738,Z5668,Z738,Z738⟩,⟨(R u32 Z1627 32),Z6534,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2360 48),Z7153,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3510⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4232,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1038,Z5974,Z1038,Z1038⟩,⟨Z1869,(R Z6790 u122 122),Z1869,Z1869⟩,⟨Z2673,(R Z7420 u122 122),Z2673,Z2673⟩⟩,⟨⟨(R Z350 u69 69),(R Z5035 u127 127),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1200,Z6148,Z1200,Z1200⟩,⟨Z2028,Z6934,Z2028,Z2028⟩,⟨(R u57 (R u49 Z2895 49) 57),Z7570,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R Z561 u73 73),(R Z5453 u127 127),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1450 96),Z6364,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,(R Z7028 u122 122),Z2229,Z2229⟩,⟨Z3318,(R Z7760 u122 122),Z3318,Z3318⟩⟩,⟨⟨Z773,(R Z5724 u127 127),Z773,Z773⟩,⟨(R u96 Z1652 96),Z6576,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),Z7213,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3618⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4740,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1114,Z6012,Z1114,Z1114⟩,⟨Z1934,Z6827,Z1934,Z1934⟩,⟨(R u113 Z2726 113),Z7453,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z382,Z5196,Z382,Z382⟩,⟨(R u96 Z1244 96),Z6218,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z6953,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,Z7608,Z3006,Z3006⟩⟩,⟨⟨Z616,(R Z5531 u127 127),Z616,Z616⟩,⟨(R u125 Z1508 125),Z6414,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u48 Z2259 48),Z7070,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3395,(R Z7800 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5783,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6616,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z7265,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3660⟩⟩,⟨⟨⟨Z263,Z4846,Z263,Z263⟩,⟨Z1142,Z6054,Z1142,Z1142⟩,⟨Z1968,Z6884,Z1968,Z1968⟩,⟨Z2784,Z7475,Z2784,Z2784⟩⟩,⟨⟨Z475,Z5330,Z475,Z475⟩,⟨(R u89 Z1338 89),Z6270,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2156,Z6975,Z2156,Z2156⟩,⟨Z3066,Z7648,Z3066,Z3066⟩⟩,⟨⟨Z676,Z5581,Z676,Z676⟩,⟨(R u96 Z1558 96),Z6460,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2326,Z7108,Z2326,Z2326⟩,Z3456⟩,⟨⟨Z970,Z5832,Z970,Z970⟩,⟨Z1809,(R Z6692 u122 122),Z1809,Z1809⟩,⟨(R u113 Z2511 113),Z7320,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1021,Z5930,Z1021,Z1021⟩,⟨Z1854,Z6752,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z7371,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u5 Z316 5),Z4940,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1187,Z6114,Z1187,Z1187⟩,⟨Z2014,Z6915,Z2014,Z2014⟩,⟨Z2864,Z7532,Z2864,Z2864⟩⟩,⟨⟨Z543,Z5394,Z543,Z543⟩,⟨Z1406,Z6326,Z1406,Z1406⟩,⟨Z2203,Z7010,Z2203,Z2203⟩,⟨(R Z3182 u61 61),(R Z7679 u122 122),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z743,Z5681,Z743,Z743⟩,⟨(R u32 Z1633 32),Z6542,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),Z7161,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3524⟩⟩,⟨⟨⟨Z173,Z4568,Z173,Z173⟩,⟨Z1042,Z5982,Z1042,Z1042⟩,⟨(R (R Z1892 u33 33) u53 53),Z6806,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2678,Z7426,Z2678,Z2678⟩⟩,⟨⟨Z356,(R Z5055 u127 127),Z356,Z356⟩,⟨(R u32 Z1215 32),Z6156,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),Z6939,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2949 57),Z7574,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z567,(R Z5472 u127 127),Z567,Z567⟩,⟨(R u96 Z1457 96),Z6372,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2235,Z7038,Z2235,Z2235⟩,⟨Z3333,Z7770,Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5757,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z6584,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),Z7228,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3637⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4752,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1124,Z6022,Z1124,Z1124⟩,⟨Z1950,Z6849,Z1950,Z1950⟩,⟨Z2750,Z7461,Z2750,Z2750⟩⟩,⟨⟨Z389,Z5252,Z389,Z389⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6238,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2083,Z6959,Z2083,Z2083⟩,⟨Z3018,Z7613,Z3018,Z3018⟩⟩,⟨⟨Z621,(R Z5550 u127 127),Z621,Z621⟩,⟨(R u125 Z1512 125),Z6422,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u112 Z2274 112),Z7076,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3418,(R Z7809 u122 122),Z3418,Z3418⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5792,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1761 u66 66),Z6636,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2478 112),Z7273,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3675⟩⟩,⟨⟨⟨Z289,Z4865,Z289,Z289⟩,⟨Z1146,Z6066,Z1146,Z1146⟩,⟨Z1972,Z6888,Z1972,Z1972⟩,⟨Z2795,(R Z7480 u122 122),Z2795,Z2795⟩⟩,⟨⟨Z497,Z5353,Z497,Z497⟩,⟨Z1350,Z6280,Z1350,Z1350⟩,⟨Z2164,(R Z6979 u122 122),Z2164,Z2164⟩,⟨Z3078,Z7653,Z3078,Z3078⟩⟩,⟨⟨Z697,(R Z5597 u127 127),Z697,Z697⟩,⟨Z1570,Z6466,Z1570,Z1570⟩,⟨Z2332,Z7114,Z2332,Z2332⟩,Z3488⟩,⟨⟨(R Z983 u81 81),(R Z5836 u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1815,Z6715,Z1815,Z1815⟩,⟨(R u113 Z2549 113),Z7325,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1027,Z5956,Z1027,Z1027⟩,⟨Z1859,Z6771,Z1859,Z1859⟩,⟨Z2646,Z7403,Z2646,Z2646⟩⟩,⟨⟨Z333,Z5014,Z333,Z333⟩,⟨Z1191,Z6124,Z1191,Z1191⟩,⟨Z2019,Z6920,Z2019,Z2019⟩,⟨Z2869,Z7548,Z2869,Z2869⟩⟩,⟨⟨Z547,Z5405,Z547,Z547⟩,⟨(R u32 Z1425 32),(R Z6338 u122 122),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,Z7016,Z2217,Z2217⟩,⟨(R Z3210 u122 122),Z7734,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z748,(R Z5692 u127 127),Z748,Z748⟩,⟨(R u96 Z1644 96),Z6552,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),Z7190,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3536⟩⟩,⟨⟨⟨Z177,(R Z4620 u127 127),Z177,Z177⟩,⟨Z1070,Z5994,Z1070,Z1070⟩,⟨Z1918,Z6816,Z1918,Z1918⟩,⟨(R u125 (R u113 Z2712 113) 125),Z7430,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨Z366,(R Z5137 u127 127),Z366,Z366⟩,⟨(R u32 Z1221 32),Z6164,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),(R Z6943 u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,Z7590,Z2958,Z2958⟩⟩,⟨⟨Z593,(R Z5487 u127 127),Z593,Z593⟩,⟨(R u89 Z1497 89),Z6384,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2239,Z7053,Z2239,Z2239⟩,⟨Z3341,(R Z7779 u122 122),Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5764,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6592 u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2457 48),Z7232,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3644⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4778,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1131,Z6034,Z1131,Z1131⟩,⟨Z1955,Z6858,Z1955,Z1955⟩,⟨Z2772,(R Z7465 u122 122),Z2772,Z2772⟩⟩,⟨⟨Z400,Z5271,Z400,Z400⟩,⟨Z1307,Z6246,Z1307,Z1307⟩,⟨Z2110,Z6964,Z2110,Z2110⟩,⟨(R (R Z3047 u121 121) u127 127),(R Z7620 u122 122),(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨Z648,Z5562,Z648,Z648⟩,⟨(R u32 Z1534 32),Z6432,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2281 112),Z7087,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3430,Z7819,Z3430,Z3430⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5811,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1770,Z6656,Z1770,Z1770⟩,⟨(R u112 Z2482 112),(R Z7284 u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4888 u127 127),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1161,Z6074,Z1161,Z1161⟩,⟨Z1988,Z6894,Z1988,Z1988⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7486 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5360,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1377,Z6288,Z1377,Z1377⟩,⟨Z2171,Z6994,Z2171,Z2171⟩,⟨(R Z3101 u122 122),Z7660,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z715,(R Z5624 u127 127),Z715,Z715⟩,⟨(R u32 Z1578 32),Z6474,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u125 Z2337 125),(R Z7134 u122 122),(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3496⟩,⟨⟨(R Z988 u81 81),(R Z5849 u127 127),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1822,Z6721,Z1822,Z1822⟩,⟨(R u113 Z2555 113),(R Z7329 u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨Z158,Z3878,Z158,Z158⟩,⟨Z1031,Z5964,Z1031,Z1031⟩,⟨Z1865,Z6785,Z1865,Z1865⟩,⟨(R (R Z2652 u50 50) u51 51),Z7413,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z345,(R Z5020 u127 127),Z345,Z345⟩,⟨Z1196,Z6138,Z1196,Z1196⟩,⟨Z2024,(R Z6929 u122 122),Z2024,Z2024⟩,⟨Z2876,(R Z7558 u122 122),Z2876,Z2876⟩⟩,⟨⟨Z557,(R Z5416 u127 127),Z557,Z557⟩,⟨(R u96 Z1440 96),Z6352,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2224,Z7022,Z2224,Z2224⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7748,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z764,Z5702,Z764,Z764⟩,⟨(R u96 Z1648 96),Z6564,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),Z7197,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3613⟩⟩,⟨⟨⟨Z187,(R Z4728 u127 127),Z187,Z187⟩,⟨(R (R Z1094 u69 69) u81 81),Z6002,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z1923 u69 69),Z6822,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u113 Z2719 113),Z7446,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z377,(R Z5164 u127 127),Z377,Z377⟩,⟨(R u96 Z1236 96),Z6186,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),Z6949,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2999,Z7601,Z2999,Z2999⟩⟩,⟨⟨Z606,(R Z5508 u127 127),Z606,Z606⟩,⟨(R u125 Z1502 125),Z6402,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u48 Z2248 48),Z7063,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3359,(R Z7794 u122 122),Z3359,Z3359⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5774,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1723,Z6604,Z1723,Z1723⟩,⟨(R u48 Z2465 48),Z7250,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3651⟩⟩,⟨⟨⟨Z247,Z4794,Z247,Z247⟩,⟨Z1138,Z6042,Z1138,Z1138⟩,⟨Z1960,(R Z6866 u122 122),Z1960,Z1960⟩,⟨Z2779,Z7470,Z2779,Z2779⟩⟩,⟨⟨Z405,(R Z5297 u127 127),Z405,Z405⟩,⟨(R Z1330 u25 25),Z6260,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2136,Z6969,Z2136,Z2136⟩,⟨Z3052,Z7644,Z3052,Z3052⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5568,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),Z6442,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2292,Z7099,Z2292,Z2292⟩,⟨Z3451,(R Z7834 u122 122),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5816 u127 127),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6674,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),Z7299,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3741⟩⟩,⟨⟨⟨Z300,(R Z4902 u127 127),Z300,Z300⟩,⟨Z1173,Z6084,Z1173,Z1173⟩,⟨Z1994,Z6899,Z1994,Z1994⟩,⟨Z2836,Z7503,Z2836,Z2836⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5376,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u89 Z1390 89),Z6304,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2184,Z6999,Z2184,Z2184⟩,⟨(R (R u125 (R Z3152 u121 121) 125) u127 127),Z7665,(R (R u125 (R Z3152 u121 121) 125) u127 127),(R (R u125 (R Z3152 u121 121) 125) u127 127)⟩⟩,⟨⟨Z721,(R Z5642 u127 127),Z721,Z721⟩,⟨(R u96 Z1601 96),(R Z6482 u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u125 Z2341 125),Z7145,(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3503⟩,⟨⟨Z999,Z5860,Z999,Z999⟩,⟨Z1844,Z6726,Z1844,Z1844⟩,⟨(R u113 Z2603 113),Z7335,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1017,Z5869,Z1017,Z1017⟩,⟨Z1851,Z6741,Z1851,Z1851⟩,⟨(R u113 Z2614 113),Z7355,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z310,Z4929,Z310,Z310⟩,⟨Z1181,Z6104,Z1181,Z1181⟩,⟨Z2009,Z6907,Z2009,Z2009⟩,⟨Z2841,(R Z7509 u122 122),Z2841,Z2841⟩⟩,⟨⟨Z522,(R Z5389 u127 127),Z522,Z522⟩,⟨(R u89 Z1400 89),Z6320,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2189,(R Z7006 u122 122),Z2189,Z2189⟩,⟨(R (R u125 (R Z3157 u121 121) 125) u127 127),Z7671,(R (R u125 (R Z3157 u121 121) 125) u127 127),(R (R u125 (R Z3157 u121 121) 125) u127 127)⟩⟩,⟨⟨Z739,Z5669,Z739,Z739⟩,⟨(R u32 Z1628 32),Z6536,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),(R Z7155 u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3512⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4400,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1039,Z5976,Z1039,Z1039⟩,⟨Z1870,Z6791,Z1870,Z1870⟩,⟨Z2675,Z7421,Z2675,Z2675⟩⟩,⟨⟨(R Z352 u69 69),(R Z5041 u127 127),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1203 32),Z6150,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2029,Z6936,Z2029,Z2029⟩,⟨(R u57 (R u49 Z2901 49) 57),Z7571,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R Z562 u73 73),Z5464,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1451 96),Z6366,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2230,Z7029,Z2230,Z2230⟩,⟨Z3326,Z7761,Z3326,Z3326⟩⟩,⟨⟨Z774,Z5732,Z774,Z774⟩,⟨(R u96 Z1653 96),Z6578,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z7217,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3632⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4743,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1116,Z6014,Z1116,Z1116⟩,⟨Z1943,Z6840,Z1943,Z1943⟩,⟨Z2734,Z7454,Z2734,Z2734⟩⟩,⟨⟨Z383,Z5198,Z383,Z383⟩,⟨(R u96 Z1245 96),Z6220,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z6954,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3009,(R Z7609 u122 122),Z3009,Z3009⟩⟩,⟨⟨Z617,Z5543,Z617,Z617⟩,⟨(R u89 Z1509 89),Z6416,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2261 48),Z7073,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3397,Z7801,Z3397,Z3397⟩⟩,⟨⟨Z920,Z5784,Z920,Z920⟩,⟨Z1749,(R Z6620 u122 122),Z1749,Z1749⟩,⟨(R u112 Z2475 112),(R Z7269 u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3663⟩⟩,⟨⟨⟨Z267,(R Z4848 u127 127),Z267,Z267⟩,⟨Z1143,Z6056,Z1143,Z1143⟩,⟨Z1969,Z6885,Z1969,Z1969⟩,⟨Z2785,(R Z7476 u122 122),Z2785,Z2785⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5331,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1339 89),Z6272,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2158,Z6976,Z2158,Z2158⟩,⟨Z3068,(R Z7649 u122 122),Z3068,Z3068⟩⟩,⟨⟨Z692,(R Z5583 u127 127),Z692,Z692⟩,⟨(R u96 Z1559 96),Z6462,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u125 Z2327 125),Z7110,(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3458⟩,⟨⟨Z971,Z5833,Z971,Z971⟩,⟨Z1812,Z6696,Z1812,Z1812⟩,⟨(R u113 Z2513 113),Z7322,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3862,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1022,Z5934,Z1022,Z1022⟩,⟨Z1856,(R Z6761 u122 122),Z1856,Z1856⟩,⟨Z2626,(R Z7374 u122 122),Z2626,Z2626⟩⟩,⟨⟨Z320,Z4941,Z320,Z320⟩,⟨Z1188,Z6118,Z1188,Z1188⟩,⟨Z2015,Z6917,Z2015,Z2015⟩,⟨Z2865,Z7539,Z2865,Z2865⟩⟩,⟨⟨Z544,Z5395,Z544,Z544⟩,⟨Z1411,Z6328,Z1411,Z1411⟩,⟨Z2204,Z7011,Z2204,Z2204⟩,⟨Z3184,(R Z7682 u122 122),Z3184,Z3184⟩⟩,⟨⟨Z745,Z5683,Z745,Z745⟩,⟨(R u32 Z1636 32),Z6544,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),(R Z7164 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3528⟩⟩,⟨⟨⟨Z174,(R Z4588 u127 127),Z174,Z174⟩,⟨Z1044,Z5984,Z1044,Z1044⟩,⟨Z1899,Z6810,Z1899,Z1899⟩,⟨Z2679,Z7427,Z2679,Z2679⟩⟩,⟨⟨Z357,Z5067,Z357,Z357⟩,⟨(R u32 Z1216 32),(R Z6158 u122 122),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),Z6940,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2950 57),(R Z7575 u122 122),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z588,(R Z5480 u127 127),Z588,Z588⟩,⟨(R u96 Z1458 96),Z6374,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,Z7046,Z2236,Z2236⟩,⟨Z3335,Z7776,Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5758,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z6586,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),Z7229,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3639⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4768,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1127,Z6024,Z1127,Z1127⟩,⟨Z1951,(R Z6853 u122 122),Z1951,Z1951⟩,⟨Z2754,Z7462,Z2754,Z2754⟩⟩,⟨⟨Z391,Z5255,Z391,Z391⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6240,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2084,Z6961,Z2084,Z2084⟩,⟨Z3035,Z7614,Z3035,Z3035⟩⟩,⟨⟨Z622,Z5551,Z622,Z622⟩,⟨(R u32 Z1523 32),Z6424,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),Z7077,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3420,(R Z7812 u122 122),Z3420,Z3420⟩⟩,⟨⟨(R Z931 u81 81),(R Z5795 u127 127),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1762 u66 66),Z6640,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2479 112),(R Z7275 u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3677⟩⟩,⟨⟨⟨Z293,(R Z4867 u127 127),Z293,Z293⟩,⟨Z1147,Z6068,Z1147,Z1147⟩,⟨Z1974,Z6889,Z1974,Z1974⟩,⟨Z2796,Z7481,Z2796,Z2796⟩⟩,⟨⟨Z498,Z5355,Z498,Z498⟩,⟨(R Z1359 u122 122),(R Z6282 u122 122),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2166,Z6980,Z2166,Z2166⟩,⟨Z3086,Z7654,Z3086,Z3086⟩⟩,⟨⟨Z702,Z5608,Z702,Z702⟩,⟨(R u32 Z1573 32),Z6468,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u125 Z2333 125),(R Z7115 u122 122),(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3489⟩,⟨⟨(R Z984 u81 81),(R Z5842 u127 127),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1817,Z6716,Z1817,Z1817⟩,⟨(R u113 Z2551 113),Z7326,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1028,Z5958,Z1028,Z1028⟩,⟨Z1860,Z6773,Z1860,Z1860⟩,⟨Z2647,Z7404,Z2647,Z2647⟩⟩,⟨⟨Z336,Z5015,Z336,Z336⟩,⟨Z1193,Z6130,Z1193,Z1193⟩,⟨Z2020,Z6922,Z2020,Z2020⟩,⟨Z2870,(R Z7549 u122 122),Z2870,Z2870⟩⟩,⟨⟨Z548,(R Z5407 u127 127),Z548,Z548⟩,⟨(R u32 Z1426 32),(R Z6340 u122 122),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,Z7017,Z2218,Z2218⟩,⟨Z3264,Z7741,Z3264,Z3264⟩⟩,⟨⟨Z749,Z5694,Z749,Z749⟩,⟨(R u96 Z1645 96),Z6556,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),Z7194,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3564⟩⟩,⟨⟨⟨Z184,Z4628,Z184,Z184⟩,⟨(R (R Z1089 u69 69) u81 81),Z5996,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1919 u69 69),Z6819,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2713 113),(R Z7431 u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z372,Z5151,Z372,Z372⟩,⟨(R u96 Z1229 96),Z6170,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z6944,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,(R Z7594 u122 122),Z2959,Z2959⟩⟩,⟨⟨Z595,Z5488,Z595,Z595⟩,⟨(R u89 Z1498 89),Z6388,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2240,Z7055,Z2240,Z2240⟩,⟨Z3351,Z7780,Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5765,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6594,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2458 48),Z7234,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3645⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4780,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1133,Z6036,Z1133,Z1133⟩,⟨Z1956,Z6859,Z1956,Z1956⟩,⟨Z2774,Z7466,Z2774,Z2774⟩⟩,⟨⟨Z401,Z5274,Z401,Z401⟩,⟨Z1327,Z6248,Z1327,Z1327⟩,⟨(R (R Z2133 u73 73) u121 121),Z6966,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R Z3048 u121 121) u127 127),(R Z7624 u122 122),(R (R Z3048 u121 121) u127 127),(R (R Z3048 u121 121) u127 127)⟩⟩,⟨⟨Z654,Z5563,Z654,Z654⟩,⟨(R u32 Z1535 32),Z6436,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2285 112),Z7088,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3433,(R Z7820 u122 122),Z3433,Z3433⟩⟩,⟨⟨Z936,Z5812,Z936,Z936⟩,⟨(R (R Z1786 u33 33) u51 51),Z6660,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z7290 u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3708⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4889,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1164,Z6076,Z1164,Z1164⟩,⟨Z1989,Z6895,Z1989,Z1989⟩,⟨Z2832,Z7493,Z2832,Z2832⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z5362 u127 127),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1380,Z6294,Z1380,Z1380⟩,⟨Z2177,Z6995,Z2177,Z2177⟩,⟨Z3103,Z7661,Z3103,Z3103⟩⟩,⟨⟨Z716,Z5630,Z716,Z716⟩,⟨(R u32 Z1580 32),Z6476,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u125 Z2338 125),Z7135,(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3498⟩,⟨⟨Z989,(R Z5851 u127 127),Z989,Z989⟩,⟨Z1828,Z6722,Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z7330,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨Z159,Z3881,Z159,Z159⟩,⟨Z1034,Z5966,Z1034,Z1034⟩,⟨Z1866,Z6786,Z1866,Z1866⟩,⟨Z2664,Z7415,Z2664,Z2664⟩⟩,⟨⟨(R Z347 u69 69),Z5022,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1197,Z6140,Z1197,Z1197⟩,⟨Z2025,Z6930,Z2025,Z2025⟩,⟨Z2890,(R Z7564 u122 122),Z2890,Z2890⟩⟩,⟨⟨Z558,Z5423,Z558,Z558⟩,⟨(R u96 Z1444 96),Z6354,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,Z7023,Z2226,Z2226⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7749,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z765,(R Z5704 u127 127),Z765,Z765⟩,⟨(R u96 Z1649 96),Z6570,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),Z7198,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3615⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4733,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1095,Z6006,Z1095,Z1095⟩,⟨Z1924,Z6823,Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z7447,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z378,(R Z5177 u127 127),Z378,Z378⟩,⟨(R u96 Z1238 96),Z6188,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z6950,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z3000 57),Z7603,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z612,(R Z5520 u127 127),Z612,Z612⟩,⟨(R u89 Z1503 89),Z6404,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2253 48),(R Z7065 u122 122),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3392,Z7797,Z3392,Z3392⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5775,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6606,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z7252,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3653⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4816,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1139,Z6044,Z1139,Z1139⟩,⟨Z1962,(R Z6871 u122 122),Z1962,Z1962⟩,⟨Z2781,(R Z7471 u122 122),Z2781,Z2781⟩⟩,⟨⟨Z459,(R Z5309 u127 127),Z459,Z459⟩,⟨Z1333,Z6262,Z1333,Z1333⟩,⟨Z2144,Z6972,Z2144,Z2144⟩,⟨Z3054,Z7645,Z3054,Z3054⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z5571 u127 127),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),Z6454,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,Z7100,Z2295,Z2295⟩,⟨Z3452,(R Z7837 u122 122),Z3452,Z3452⟩⟩,⟨⟨Z967,Z5819,Z967,Z967⟩,⟨Z1798,Z6676,Z1798,Z1798⟩,⟨(R u113 Z2506 113),Z7300,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u5 Z303 5),Z4905,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨Z1175,Z6088,Z1175,Z1175⟩,⟨Z1996,Z6902,Z1996,Z1996⟩,⟨(R Z2837 u127 127),Z7504,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R Z511 u66 66),Z5377,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1396,Z6310,Z1396,Z1396⟩,⟨(R Z2185 u122 122),Z7002,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u125 (R Z3153 u121 121) 125) u127 127),Z7667,(R (R u125 (R Z3153 u121 121) 125) u127 127),(R (R u125 (R Z3153 u121 121) 125) u127 127)⟩⟩,⟨⟨Z723,(R Z5649 u127 127),Z723,Z723⟩,⟨(R u96 Z1603 96),(R Z6484 u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2343,(R Z7149 u122 122),Z2343,Z2343⟩,Z3505⟩,⟨⟨Z1005,(R Z5861 u127 127),Z1005,Z1005⟩,⟨Z1845,(R Z6728 u122 122),Z1845,Z1845⟩,⟨(R u113 Z2604 113),Z7336,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31636 ok31636)
