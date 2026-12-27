import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s25729 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3473789) (lf 2113540) (lf 2113540)) (node (lf 26941189349391) (lf 9298140884738121613342) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322848423588720623686) (lf 7453286321284087955464) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 139104664576213)) (node (node (lf 1216014782356914191) (lf 6198808653873847435288) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 31339772796951) (lf 725157614459142152) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748167) (lf 9076743918260092289038) (lf 119311441748167) (lf 119311441748167)) (lf 68727732019293)) (node (node (lf 1270064576834289691) (lf 7822239225953552613400) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 105015911276715) (lf 1318932) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 91269800181786) (lf 6241869901) (lf 6241869901)) (lf 3326229)) (node (node (lf 11544101029) (lf 8043600157037493141532) (lf 11544101029) (lf 11544101029)) (node (lf 96718788214909369626001440) (lf 11408850977) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 892965) (lf 7453286339975785627690) (lf 892965) (lf 892965)) (lf 3260747))) (node (node (node (lf 1630375) (lf 7895891089861657165840) (lf 1630375) (lf 1630375)) (node (lf 3288719377) (lf 9371765739143089799212) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 9395404812) (lf 14027448525) (lf 14027448525)) (lf 1684412239320891446)) (node (node (lf 82209907429036952849072136) (lf 7600770210677578252312) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802505322675) (lf 88519813726216) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973401625) (lf 1098971775351734292) (lf 5973401625) (lf 5973401625)) (lf 14093889002893308837950)) (node (node (lf 85835946946058649289785356) (lf 9298059816646293913624) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 10805755926) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 9076743924857162055706) (lf 14832738461) (lf 14832738461)) (lf 3473693)) (node (node (lf 22542605918217) (lf 9150566931048665137180) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445588753034933305504) (lf 1107983375673507890) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16846250155) (lf 9224480015829785559082) (lf 16846250155) (lf 16846250155)) (lf 3359063))) (node (node (node (lf 13490069641) (lf 7600770206279531741200) (lf 13490069641) (lf 13490069641)) (node (lf 32439284441139) (lf 9371900852629469298742) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 111060070252556) (lf 120410953392339) (lf 120410953392339)) (lf 113643749955258445950812216)) (node (node (lf 10182981059645553156100) (lf 7895963151853741735960) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8120639541) (lf 891801246301208588) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 1126035154961088532) (lf 1794139) (lf 1794139)) (lf 3187075)) (node (node (lf 34636696838159) (lf 9372080980121890029592) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058205) (lf 1157533966220705818) (lf 12685058205) (lf 12685058205)) (node (lf 14967070879) (lf 9224137738959569895460) (lf 14967070879) (lf 14967070879)) (lf 3309867)) (node (node (lf 6789194545579406164104) (lf 8043555122140730982430) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399367) (lf 1157559257941311558) (lf 14027399367) (lf 14027399367)) (node (lf 17114685615) (lf 137452242026566) (lf 17114685615) (lf 17114685615)) (lf 3539301))) (node (node (node (lf 9887797121271134789636) (lf 7527091316375616405520) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64324987412517) (lf 9371927876426256826426) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206611) (lf 93468018163726) (lf 134705007206611) (lf 134705007206611)) (lf 1702429936701104186)) (node (node (lf 84628054252200188107210772) (lf 7527055291976643887128) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67624059232283) (lf 1157533965415399438) (lf 67624059232283) (lf 67624059232283)) (node (lf 122610245066955) (lf 7453286328980669349910) (lf 122610245066955) (lf 122610245066955)) (lf 3383707)) (node (node (lf 1319069) (lf 6862945485923151052828) (lf 1319069) (lf 1319069)) (node (lf 12819325111) (lf 1125990077601628196) (lf 12819325111) (lf 12819325111)) (node (lf 1827025) (lf 9224281854147646013476) (lf 1827025) (lf 1827025)) (lf 3350935)) (node (node (lf 59926403964965) (lf 8043618172535514284062) (lf 59926403964965) (lf 59926403964965)) (node (lf 128657491853515) (lf 1157562559697469558) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846348531) (lf 9224281872839343685702) (lf 16846348531) (lf 16846348531)) (lf 3375481)))) (node (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 34637770711055) (lf 9372080983420424912926) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893198023) (lf 9127690248) (lf 13893198023) (lf 13893198023)) (lf 136905641074869)) (node (node (lf 13892722831) (lf 7526974227183351070744) (lf 13892722831) (lf 13892722831)) (node (lf 34638307680279) (lf 725164211529007112) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804116164807) (lf 1107967979624251412) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672658288700)) (node (node (lf 120409073901723) (lf 9297978751853001097240) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610987) (lf 141300800765972) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369941) (lf 97866870046746) (lf 8389369941) (lf 8389369941)) (lf 3326231)) (node (node (lf 30239724216359) (lf 7600896313666168111132) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564833) (lf 1157533967294447658) (lf 1564833) (lf 1564833)) (node (lf 16712081577) (lf 115460130095146) (lf 16712081577) (lf 16712081577)) (lf 3391821))) (node (node (node (lf 22541129293829) (lf 6198808649475800924176) (lf 22541129293829) (lf 22541129293829)) (node (lf 7583703057) (lf 7896044228741662457902) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 84671790792716) (lf 14027432137) (lf 14027432137)) (lf 140204444672183)) (node (node (lf 7674638256168252850312) (lf 8855148807692109463576) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322647) (lf 725157614727577612) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973286937) (lf 13288128532) (lf 5973286937) (lf 5973286937)) (lf 17114587327)) (node (node (lf 103914386186381) (lf 7896134288639582126104) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107771) (lf 88520753250326) (lf 8389107771) (lf 8389107771)) (node (lf 6376087631) (lf 9224470999834437779482) (lf 6376087631) (lf 6376087631)) (lf 3162407)) (node (node (lf 97318121824421) (lf 6346436652957855711262) (lf 97318121824421) (lf 97318121824421)) (node (lf 179225630408775) (lf 884769) (lf 179225630408775) (lf 179225630408775)) (node (lf 68727060930605) (lf 11946262578) (lf 68727060930605) (lf 68727060930605)) (lf 3473755))) (node (node (node (lf 110512261243017) (lf 7822176171160722800656) (lf 110512261243017) (lf 110512261243017)) (node (lf 168229171806259) (lf 9298276005921082507318) (lf 168229171806259) (lf 168229171806259)) (node (lf 133055538430163) (lf 135249326424076) (lf 133055538430163) (lf 133055538430163)) (lf 136905775554745)) (node (node (lf 47832447000599) (lf 9297915701458217795608) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 1107974028415385612) (lf 12416639157) (lf 12416639157)) (node (lf 67626341195803) (lf 6567779563046216957974) (lf 67626341195803) (lf 67626341195803)) (lf 3252619)) (node (node (lf 122608365592731) (lf 6641539521041959993372) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980091037) (lf 765702107411333156) (lf 16980091037) (lf 16980091037)) (node (lf 17114587343) (lf 108862657576996) (lf 17114587343) (lf 17114587343)) (lf 3457325)) (node (node (lf 1342104577880981547) (lf 8043564129339985739806) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 50033081294923) (lf 945866983227408458) (lf 50033081294923) (lf 50033081294923)) (node (lf 139654084772014) (lf 135253487173706) (lf 139654084772014) (lf 139654084772014)) (lf 3375473))) (node (node (node (lf 112711552966797) (lf 8043618164838932889616) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740197) (lf 9372081008709192351820) (lf 101716973740197) (lf 101716973740197)) (node (lf 134155184308437) (lf 97866064740366) (lf 134155184308437) (lf 134155184308437)) (lf 140204578791611)) (node (node (lf 972865490711134344) (lf 8043564126041450856472) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 67623924949035) (lf 88520216379406) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855819) (lf 10067214358) (lf 138003407855819) (lf 138003407855819)) (lf 3178765)) (node (node (lf 29140078370853) (lf 7527046286976412385308) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 1157522971909570598) (lf 12819292335) (lf 12819292335)) (node (lf 1810641) (lf 7305676356389798494246) (lf 1810641) (lf 1810641)) (lf 3473729)) (node (node (lf 97318390292645) (lf 9371783745845017919518) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710733) (lf 9126969352) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315699) (lf 9224317903835385970762) (lf 16846315699) (lf 16846315699)) (lf 3473785)))) (node (node (node (node (lf 1237129) (lf 3539327) (lf 1237129) (lf 1237129)) (node (lf 11879702695) (lf 8043618178033072422952) (lf 11879702695) (lf 11879702695)) (node (lf 8191291231262545068174) (lf 7453376393276635529224) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1117027414004367540)) (node (node (lf 927837191354318991) (lf 6198817661073102192664) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 34638307581975) (lf 801729253485199368) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 11006148628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153060609606975676)) (node (node (lf 119859250954395) (lf 7896044216647034552344) (lf 119859250954395) (lf 119859250954395)) (node (lf 138001260109979) (lf 141303619682324) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853205) (lf 111061009776666) (lf 14832853205) (lf 14832853205)) (lf 3522841)) (node (node (lf 161631833489447) (lf 8855274910680699322396) (lf 161631833489447) (lf 161631833489447)) (node (lf 1548449) (lf 11945787425) (lf 1548449) (lf 1548449)) (node (lf 16644964520) (lf 137450362978346) (lf 16644964520) (lf 16644964520)) (lf 3162451))) (node (node (node (lf 40133852274697) (lf 7600761199080276983824) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686383) (lf 7600959373956556062766) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 765688909715030028) (lf 14027399313) (lf 14027399313)) (lf 1144050661371822294)) (node (node (lf 46731190542357) (lf 6420223625954293252120) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 725164211797442572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885015) (lf 16375513108) (lf 16711885015) (lf 16711885015)) (lf 1056893)) (node (node (lf 990895282853224588) (lf 9371873814539030609944) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4094009373) (lf 1107974029086474262) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 7453232293481722200100) (lf 8523604055) (lf 8523604055)) (lf 3309863)) (node (node (lf 12416524455) (lf 6862945487022662680606) (lf 12416524455) (lf 12416524455)) (node (lf 13893181639) (lf 16375513121) (lf 13893181639) (lf 13893181639)) (node (lf 68726792233005) (lf 9224263847445717893170) (lf 68726792233005) (lf 68726792233005)) (lf 3408225))) (node (node (node (lf 42332338626565) (lf 7600833256674315042832) (lf 42332338626565) (lf 42332338626565)) (node (lf 102266796671155) (lf 8043708259921224646714) (lf 102266796671155) (lf 102266796671155)) (node (lf 48933972369429) (lf 9529622542) (lf 48933972369429) (lf 48933972369429)) (lf 16712114361)) (node (node (lf 1252047979033067543) (lf 7379472332187444281368) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416622761) (lf 725164211931660302) (lf 12416622761) (lf 12416622761)) (node (lf 67626072629275) (lf 91269531746326) (lf 67626072629275) (lf 67626072629275)) (lf 3318163)) (node (node (lf 8191210140627843104910) (lf 7600770212876601507868) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 11006910500) (lf 4228341791) (lf 4228341791)) (node (lf 778329) (lf 134151425392676) (lf 778329) (lf 778329)) (lf 3277107)) (node (node (lf 102816082665643) (lf 7896026205547059920926) (lf 102816082665643) (lf 102816082665643)) (node (lf 181425459019851) (lf 141301337915474) (lf 181425459019851) (lf 181425459019851)) (node (lf 1974385) (lf 135254024044626) (lf 1974385) (lf 1974385)) (lf 3482023))) (node (node (node (lf 112161730035853) (lf 7896125277042280857616) (lf 112161730035853) (lf 112161730035853)) (node (lf 134702591025317) (lf 9298140915524447191126) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470487) (lf 108861181181966) (lf 52232641470487) (lf 52232641470487)) (lf 9372081034555501134010)) (node (node (lf 1269787) (lf 6715425574329711493144) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1125988427059118094) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 7453376400973216923670) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293455)) (node (node (lf 2751766533) (lf 7527055294175667142684) (lf 2751766533) (lf 2751766533)) (node (lf 17114325167) (lf 1157533967026012198) (lf 17114325167) (lf 17114325167)) (node (lf 2105561) (lf 115459861659686) (lf 2105561) (lf 2105561)) (lf 3211591)) (node (node (lf 103915460059277) (lf 7600977379558972555294) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 84671522357256) (lf 121509793849485) (lf 121509793849485)) (lf 8389599349) (lf 3195259)))) (node (node (node (node (lf 1368207) (lf 6715299469142098378768) (lf 1368207) (lf 1368207)) (node (lf 11745452175) (lf 9298059825442386935848) (lf 11745452175) (lf 11745452175)) (node (lf 5436465169) (lf 738667307118788620) (lf 5436465169) (lf 5436465169)) (lf 69827109511255)) (node (node (lf 44531361898505) (lf 6715326495137909162008) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957927) (lf 909815644542287880) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 801731996492808212) (lf 1777753) (lf 1777753)) (lf 2089087)) (node (node (lf 33537051025429) (lf 7896107267041817853976) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150620029082) (lf 1157516373765963798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 135250265948186) (lf 14832804045) (lf 14832804045)) (lf 3293467)) (node (node (lf 12282306727) (lf 8043681221830785957916) (lf 12282306727) (lf 12282306727)) (node (lf 2105529) (lf 1157533967831318578) (lf 2105529) (lf 2105529)) (node (lf 2056427) (lf 9224263843047671382058) (lf 2056427) (lf 2056427)) (lf 3293523))) (node (node (node (lf 9740205143287027277828) (lf 6346391609265000529936) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879653521) (lf 9372080995515052818484) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846528083) (lf 9002812825677532119052) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1144050111280234678)) (node (node (lf 29139004465157) (lf 7379454317788934766616) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825655861) (lf 765700456734605324) (lf 3825655861) (lf 3825655861)) (node (lf 14564368537) (lf 1126010965704917012) (lf 14564368537) (lf 14564368537)) (lf 2105597)) (node (node (lf 52228882915351) (lf 9371909843336049639448) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107373) (lf 738678859909857306) (lf 12685107373) (lf 12685107373)) (node (lf 8523603999) (lf 9076545771971115532324) (lf 8523603999) (lf 8523603999)) (lf 3506473)) (node (node (lf 101716168319113) (lf 9297915704756752678942) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 17248993398) (lf 1646665) (lf 1646665)) (node (lf 16175161519) (lf 115462009143366) (lf 16175161519) (lf 16175161519)) (lf 3514795))) (node (node (node (lf 42333143932933) (lf 7527055287578597376016) (lf 42333143932933) (lf 42333143932933)) (node (lf 1482805) (lf 9371909862027747311674) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 84671925010446) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69827377979451)) (node (node (lf 14429905047) (lf 6641611576436974796824) (lf 14429905047) (lf 14429905047)) (node (lf 16711622825) (lf 1157516373229092878) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 7305676347593705472022) (lf 121510733439179) (lf 121510733439179)) (lf 3449251)) (node (node (lf 270365) (lf 8855148809891132719132) (lf 270365) (lf 270365)) (node (lf 8523341879) (lf 909817293339967524) (lf 8523341879) (lf 8523341879)) (node (lf 1056857) (lf 7748524313849688014884) (lf 1056857) (lf 1056857)) (lf 3424565)) (node (node (lf 128655344107691) (lf 7527109338470707314718) (lf 128655344107691) (lf 128655344107691)) (node (lf 129207314800843) (lf 141303619682412) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 16778215532) (lf 16577896691) (lf 16577896691)) (lf 3211639))) (node (node (node (lf 43432789811215) (lf 9298122862643030704144) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675520925874) (lf 9372081032898448162936) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 65427317907479) (lf 134149948997646) (lf 65427317907479) (lf 65427317907479)) (lf 9372076526007534436538)) (node (node (lf 50031738740763) (lf 6863008534118911098904) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001394393267) (lf 141298250317844) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224362949183415074970) (lf 7453223280784909303834) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490065)) (node (node (lf 10773132750418941878276) (lf 6862999529118679597084) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 516145) (lf 1107976778603741222) (lf 516145) (lf 516145)) (node (lf 9445732885817342951584) (lf 137450094542886) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342663)) (node (node (lf 846773498580123788) (lf 9298122870339612098590) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 91268592222216) (lf 1695823) (lf 1695823)) (lf 66528305913909) (lf 3342715))))) (node (node (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 34637770743847) (lf 9371927861033094037534) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300615) (lf 108860778528776) (lf 114912858300615) (lf 114912858300615)) (lf 139104664576181)) (node (node (lf 1216014783430656015) (lf 6420169582758764707864) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 31339772698647) (lf 1157503178686709768) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 1107963581578444814) (lf 135804250415303) (lf 135804250415303)) (lf 68727732019261)) (node (node (lf 102815008792731) (lf 7896026202248525037592) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 2105364) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369947) (lf 93468823470106) (lf 8389369947) (lf 8389369947)) (lf 3211543)) (node (node (lf 12080971941) (lf 9371765730346996776988) (lf 12080971941) (lf 12080971941)) (node (lf 1564861) (lf 11409825834) (lf 1564861) (lf 1564861)) (node (lf 958501) (lf 801734199408476202) (lf 958501) (lf 958501)) (lf 3293515))) (node (node (node (lf 891803995751956616) (lf 8043465042451602014224) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 7583703087) (lf 7527109346167288709164) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 1107962482066096140) (lf 14027448521) (lf 14027448521)) (lf 1684415537855774774)) (node (node (lf 82209907429036952849055752) (lf 7822131139562495524888) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135801968418983) (lf 1157559253780561928) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 1107978974740693012) (lf 5973385289) (lf 5973385289)) (lf 17114816759)) (node (node (lf 85837127537679366701088780) (lf 9371846792941266337816) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094124085) (lf 891801246972297238) (lf 4094124085) (lf 4094124085)) (node (lf 16980353181) (lf 1098962979259252762) (lf 16980353181) (lf 16980353181)) (lf 3490077)) (node (node (lf 26940786663433) (lf 9298140883638609985564) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 13288874054) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 108863597101106) (lf 15772246187) (lf 15772246187)) (lf 3424599))) (node (node (node (lf 13490135177) (lf 7895918111459421437968) (lf 13490135177) (lf 13490135177)) (node (lf 1378133375436881971) (lf 9371909859828724056118) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 133605361377491) (lf 115458116829196) (lf 133605361377491) (lf 133605361377491)) (lf 13872528070710259286072)) (node (node (lf 1237015) (lf 8043537104443686584344) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 909815644810723340) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978123) (lf 84672461881366) (lf 67626206978123) (lf 67626206978123)) (lf 3195139)) (node (node (lf 52228882882575) (lf 6198817663272125448220) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091061) (lf 1107974029354909722) (lf 16980091061) (lf 16980091061)) (node (lf 14967038159) (lf 97867541135396) (lf 14967038159) (lf 14967038159)) (lf 3326251)) (node (node (lf 1400875) (lf 6862972508620426952734) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 1107994370789785670) (lf 14564270279) (lf 14564270279)) (node (lf 15772278959) (lf 115462277578826) (lf 15772278959) (lf 15772278959)) (lf 3178861))) (node (node (node (lf 95118293082253) (lf 7896026197850478526480) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412501) (lf 8043744296414825070664) (lf 64324987412501) (lf 64324987412501)) (node (lf 120960776315090) (lf 7305676343195658960910) (lf 120960776315090) (lf 120960776315090)) (lf 1702428837122097210)) (node (node (lf 84628054252200188107210760) (lf 7600842268271616311320) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67624193450027) (lf 909815644944941070) (lf 67624193450027) (lf 67624193450027)) (node (lf 122610245066907) (lf 108861718052886) (lf 122610245066907) (lf 122610245066907)) (lf 3178761)) (node (node (lf 1319065) (lf 7379454319987958022172) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 765703206922960934) (lf 12819325103) (lf 12819325103)) (node (lf 2105567) (lf 9224317882944665042980) (lf 2105567) (lf 2105567)) (lf 3375425)) (node (node (lf 59926403964941) (lf 8855274911780210950174) (lf 59926403964941) (lf 59926403964941)) (node (lf 128657491869899) (lf 76974940848136) (lf 128657491869899) (lf 128657491869899)) (node (lf 16577880275) (lf 9224317901636362715206) (lf 16577880275) (lf 16577880275)) (lf 3408249)))) (node (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 97318524510375) (lf 7379508369780556333096) (lf 97318524510375) (lf 97318524510375)) (node (lf 113813078204559) (lf 134149546344456) (lf 113813078204559) (lf 113813078204559)) (lf 139104664330421)) (node (node (lf 113811198713999) (lf 7600761203478323494936) (lf 113811198713999) (lf 113811198713999)) (node (lf 30239992635415) (lf 738678858701897736) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 10334978068) (lf 135804116164759) (lf 135804116164759)) (lf 114852675792889672121417788)) (node (node (lf 102265185861787) (lf 9371765728147973521432) (lf 102265185861787) (lf 102265185861787)) (node (lf 138001528610971) (lf 115459526115348) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241820701) (lf 7305712378589747757082) (lf 6241820701) (lf 6241820701)) (lf 3424537)) (node (node (lf 1324087980348211239) (lf 7822257242551085383708) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105535) (lf 945849388893880362) (lf 2105535) (lf 2105535)) (node (lf 16174882985) (lf 11409391658) (lf 16174882985) (lf 16174882985)) (lf 3457357))) (node (node (node (lf 40133315338245) (lf 6420169578360718196752) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879702701) (lf 8043618181331607306286) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 90169349013516) (lf 16174948557) (lf 16174948557)) (lf 136905775308983)) (node (node (lf 7674638256168252833928) (lf 9150296712871999160344) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7010591510958326464662) (lf 88520081440780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901657) (lf 13556596756) (lf 8120901657) (lf 8120901657)) (lf 9445881521099733975230)) (node (node (lf 121506572230797) (lf 8043708241229526974488) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094074925) (lf 141297311383574) (lf 4094074925) (lf 4094074925)) (node (lf 8523604059) (lf 6272640672762163413028) (lf 8523604059) (lf 8523604059)) (lf 3211559)) (node (node (lf 101716168335525) (lf 6420223629252828135454) (lf 101716168335525) (lf 101716168335525)) (node (lf 179226167279687) (lf 1319020) (lf 179226167279687) (lf 179226167279687)) (node (lf 62129722466349) (lf 134152364916786) (lf 62129722466349) (lf 62129722466349)) (lf 3539291))) (node (node (node (lf 900812294652559497) (lf 8043537100045640073232) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 102816619602099) (lf 9372062982216054931510) (lf 102816619602099) (lf 102816619602099)) (node (lf 133055538446547) (lf 137448349712396) (lf 133055538446547) (lf 133055538446547)) (lf 16712130777)) (node (node (lf 47832447049751) (lf 9371702677753190219800) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 1125988426924900364) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 90170020102166) (lf 67626072694859) (lf 67626072694859)) (lf 3260675)) (node (node (lf 7010483411371519295630) (lf 6862900449926877265948) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564735) (lf 1157518573728776228) (lf 1564735) (lf 1564735)) (node (lf 14966972575) (lf 111061680865316) (lf 14966972575) (lf 14966972575)) (lf 3506477)) (node (node (lf 163830319906859) (lf 6862999530218191224862) (lf 163830319906859) (lf 163830319906859)) (node (lf 1486237360290627659) (lf 1107996569813041226) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 131957100495022) (lf 137452510462026) (lf 131957100495022) (lf 131957100495022)) (lf 3408241))) (node (node (node (lf 94568470151309) (lf 7600959357463881646096) (lf 94568470151309) (lf 94568470151309)) (node (lf 134702591025331) (lf 9372026966613175435342) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 7305712371992677990414) (lf 1761367) (lf 1761367)) (lf 140204578660539)) (node (node (lf 972878685320454294) (lf 9150368770466037219352) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 67623924949019) (lf 1098966829294845966) (lf 67623924949019) (lf 67623924949019)) (node (lf 120410684874907) (lf 134150485868566) (lf 120410684874907) (lf 120410684874907)) (lf 3244301)) (node (node (lf 3020234789) (lf 8043555121041219354652) (lf 3020234789) (lf 3020234789)) (node (lf 12819292319) (lf 11141390374) (lf 12819292319) (lf 12819292319)) (node (lf 2105565) (lf 97867675353126) (lf 2105565) (lf 2105565)) (lf 3506497)) (node (node (lf 97318390292621) (lf 7600959365160463040542) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249052440094493458444) (lf 6567716504954852261896) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16309182643) (lf 9224480033421971603530) (lf 16309182643) (lf 16309182643)) (lf 3506553)))) (node (node (node (node (lf 1368201) (lf 5756068777307456864272) (lf 1368201) (lf 1368201)) (node (lf 11745452199) (lf 7822320299542938452008) (lf 11745452199) (lf 11745452199)) (node (lf 5436465229) (lf 9076743914961557405704) (lf 5436465229) (lf 5436465229)) (lf 1135041812513849524)) (node (node (lf 1187857) (lf 6346391613663047041048) (lf 1187857) (lf 1187857)) (node (lf 65425170161687) (lf 10805641224) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076770979996205891734) (lf 1107975676205760532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445872513900345000124)) (node (node (lf 119859250970779) (lf 8043618169236979400728) (lf 119859250970779) (lf 119859250970779)) (node (lf 138001260044443) (lf 141303753916436) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832853197) (lf 115459056353306) (lf 14832853197) (lf 14832853197)) (lf 3195163)) (node (node (lf 161631833538599) (lf 9150422815860589019164) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105533) (lf 11946696754) (lf 2105533) (lf 2105533)) (node (lf 16107765928) (lf 7453376411968333201450) (lf 16107765928) (lf 16107765928)) (lf 3195219))) (node (node (node (lf 40134926016521) (lf 7895909104260166680592) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686313) (lf 9372080992216517935150) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 97865930522636) (lf 16174948497) (lf 16174948497)) (lf 1144050661371822262)) (node (node (lf 29138736029701) (lf 6641584554839210524696) (lf 29138736029701) (lf 29138736029701)) (node (lf 9076653869361651826838) (lf 738678858970333196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384921) (lf 16509747220) (lf 14564384921) (lf 14564384921)) (lf 1056889)) (node (node (lf 1302559) (lf 7896161310237346398232) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 1157560354231730198) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 7748380198661611896868) (lf 6376054815) (lf 6376054815)) (lf 3326247)) (node (node (lf 11342766217) (lf 7379454321087469649950) (lf 11342766217) (lf 11342766217)) (node (lf 14430052551) (lf 16375881844) (lf 14430052551) (lf 14430052551)) (node (lf 13429788193594314162220) (lf 9224281861844227407922) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 7895981161854204739600) (lf 24740957921293) (lf 24740957921293)) (node (lf 133053122248883) (lf 8043735281518988918842) (lf 133053122248883) (lf 133053122248883)) (node (lf 51132995624981) (lf 1098956382188765198) (lf 51132995624981) (lf 51132995624981)) (lf 9445854497302812229816)) (node (node (lf 1252047979033116695) (lf 7527046284777389129752) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622745) (lf 1157509776159227918) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961290) (lf 747680008763654166) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326211)) (node (node (lf 8191210140627843072142) (lf 7822131141761518780444) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 17248321572) (lf 8523341883) (lf 8523341883)) (node (lf 778321) (lf 135250937036836) (lf 778321) (lf 778321)) (lf 3309875)) (node (node (lf 129205167038635) (lf 8043600158137004769310) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416455883) (lf 1108000967859552338) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200477232) (lf 137453047332946) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3506545))) (node (node (node (lf 918828892453732493) (lf 7896134284241535614992) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702859460773) (lf 9371927891819419615318) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003847) (lf 111060204470286) (lf 65426781003847) (lf 65426781003847)) (lf 9372081034555501002938)) (node (node (lf 32437673631771) (lf 7379508360984463310872) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550600218) (lf 1157562552718147598) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 9076743922658138800150) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3408145)) (node (node (lf 3557138469) (lf 7600842270470639566876) (lf 3557138469) (lf 3557138469)) (node (lf 17114325151) (lf 1157540564095877158) (lf 17114325151) (lf 17114325151)) (node (lf 1777825) (lf 11140956198) (lf 1777825) (lf 1777825)) (lf 3227975)) (node (node (lf 97318390243469) (lf 8043708244528061857822) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960239378634) (lf 6272631650169745866760) (lf 120960239378634) (lf 120960239378634)) (lf 68727597867093) (lf 3219847)))) (node (node (node (node (lf 1630351) (lf 6862873421732043227152) (lf 1630351) (lf 1630351)) (node (lf 12819226791) (lf 9372080988917983051816) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 747674506507747340) (lf 5436448841) (lf 5436448841)) (lf 69827109511223)) (node (node (lf 44533509398537) (lf 6862900447727854010392) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669491) (lf 945830694041690120) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401685) (lf 11140382740) (lf 5973401685) (lf 5973401685)) (lf 14093889002893577470014)) (node (node (lf 51129237069845) (lf 8043681219631762702360) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150619963546) (lf 765700457405693974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353237) (lf 137449289236506) (lf 16980353237) (lf 16980353237)) (lf 3375389)) (node (node (lf 12282355879) (lf 8043708243428550230044) (lf 12282355879) (lf 12282355879)) (node (lf 1450145) (lf 1157540564901183538) (lf 1450145) (lf 1450145)) (node (lf 1925323) (lf 9076707904856236048426) (lf 1925323) (lf 1925323)) (lf 3342675))) (node (node (node (lf 9740205152083120300036) (lf 6862900443329807499280) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16174686377) (lf 8043618185729653817398) (lf 16174686377) (lf 16174686377)) (node (lf 185823237144659) (lf 9076599801972504543244) (lf 185823237144659) (lf 185823237144659)) (lf 2039929)) (node (node (lf 46732801122309) (lf 7527028270378879615000) (lf 46732801122309) (lf 46732801122309)) (node (lf 3825655833) (lf 9395511308) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 1126015363751493652) (lf 16711885001) (lf 16711885001)) (lf 2105593)) (node (node (lf 34636696870927) (lf 9298140881439586730008) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107357) (lf 747686059164614682) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 93469494558756) (lf 14967070935) (lf 14967070935)) (lf 3195179)) (node (node (lf 12416524453) (lf 9371702681051725103134) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453641) (lf 16778535034) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114734799) (lf 13288439878) (lf 17114734799) (lf 17114734799)) (lf 3539297))) (node (node (node (lf 42334217805837) (lf 7895990169053459496976) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661834773) (lf 8855419042361449857082) (lf 33538661834773) (lf 33538661834773)) (node (lf 12544308438262509879316) (lf 9002704740385986658318) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 68727731871803)) (node (node (lf 963870386419859607) (lf 6715398552731947221016) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622809) (lf 765700456868823054) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439131) (lf 7453250300183650320406) (lf 121510733439131) (lf 121510733439131)) (lf 3482023)) (node (node (lf 270361) (lf 9150296715071022415900) (lf 270361) (lf 270361)) (node (lf 4228243487) (lf 945846092506480676) (lf 4228243487) (lf 4228243487)) (node (lf 106390194915959185433296928) (lf 891802893421166628) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359031)) (node (node (lf 128655344124075) (lf 7600896314765679738910) (lf 128655344124075) (lf 128655344124075)) (node (lf 1053962173398221003) (lf 141303753916524) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846332147) (lf 135256305746036) (lf 16846332147) (lf 16846332147)) (lf 3252619))) (node (node (node (lf 43433863553039) (lf 9372026932528314974224) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 88520216551438) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426780905495) (lf 135249460641806) (lf 65426780905495) (lf 65426780905495)) (lf 2072701)) (node (node (lf 1270046982769180699) (lf 7379517368183718068248) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 103916399583387) (lf 91270269943828) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 7748371185964799000602) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522833)) (node (node (lf 99517413531813) (lf 8043591149838238384156) (lf 99517413531813) (lf 99517413531813)) (node (lf 499769) (lf 1157560355305472038) (lf 499769) (lf 499769)) (node (lf 1990891) (lf 9224317884044176670758) (lf 1990891) (lf 1990891)) (lf 3539273)) (node (node (lf 846773498580074636) (lf 9371909846634584522782) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139655) (lf 93467615510536) (lf 44535523139655) (lf 44535523139655)) (lf 68727329169461) (lf 3391869))))) (node (node (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 9372026940224896368670) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448519) (lf 111059801817096) (lf 14027448519) (lf 14027448519)) (lf 139104933028053)) (node (node (lf 1216014783430770703) (lf 6862891440528599253016) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 65424767508503) (lf 88519813005320) (lf 65424767508503) (lf 65424767508503)) (node (lf 122609976631495) (lf 801723200399654932) (lf 122609976631495) (lf 122609976631495)) (lf 68727329366109)) (node (node (lf 120407194837147) (lf 8043600154838469885976) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001528610995) (lf 108862456250388) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241869853) (lf 7305676349792728727578) (lf 6241869853) (lf 6241869853)) (lf 3227927)) (node (node (lf 12081004709) (lf 7379535384781250838556) (lf 12081004709) (lf 12081004709)) (node (lf 1564857) (lf 11409563690) (lf 1564857) (lf 1564857)) (node (lf 195720855257124) (lf 108863060230186) (lf 195720855257124) (lf 195720855257124)) (lf 3342667))) (node (node (node (lf 1122313) (lf 9371630615761105649680) (lf 1122313) (lf 1122313)) (node (lf 3288670225) (lf 8043618180232095678508) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 6124994649384040972300) (lf 16174948559) (lf 16174948559)) (lf 140204444672243)) (node (node (lf 97316510998665) (lf 7895918115857467949080) (lf 97316510998665) (lf 97316510998665)) (node (lf 135801968418967) (lf 1107974028146950152) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901717) (lf 11945787412) (lf 8120901717) (lf 8120901717)) (lf 17114816703)) (node (node (lf 85837127663781805736280076) (lf 7600977376260437671960) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124077) (lf 1157533965952270358) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 1107970178648211482) (lf 1826911) (lf 1826911)) (lf 3522847)) (node (node (lf 31338833174537) (lf 9371927859933582409756) (lf 31338833174537) (lf 31338833174537)) (node (lf 47834058006599) (lf 13557309514) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389533805) (lf 111062620389426) (lf 8389533805) (lf 8389533805)) (lf 3539287))) (node (node (node (lf 13490266249) (lf 8043492064049366286352) (lf 13490266249) (lf 13490266249)) (node (lf 168228903354419) (lf 9298140897932261146678) (lf 168228903354419) (lf 168228903354419)) (node (lf 119861130461395) (lf 9396125708) (lf 119861130461395) (lf 119861130461395)) (lf 13872528070710125068344)) (node (node (lf 30238650343447) (lf 8855193843688383250456) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639529) (lf 945844441829752844) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978075) (lf 6125057705276382412822) (lf 67626206978075) (lf 67626206978075)) (lf 3219847)) (node (node (lf 86441664369572614550798350) (lf 6346391615862070296604) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12684992669) (lf 1157560354500165658) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 9076599815166644076580) (lf 17114587351) (lf 17114587351)) (lf 3391789)) (node (node (lf 32438747504683) (lf 7379481342685233922078) (lf 32438747504683) (lf 32438747504683)) (node (lf 972891882211819656) (lf 1157560357452955718) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114456239) (lf 13556875338) (lf 17114456239) (lf 17114456239)) (lf 3342701))) (node (node (node (lf 112710479126669) (lf 9371765723749927010320) (lf 112710479126669) (lf 112710479126669)) (node (lf 93089501971846011145191444) (lf 9372026963314640552008) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134154915848402) (lf 7453250295785603809294) (lf 134154915848402) (lf 134154915848402)) (lf 1702429936633724986)) (node (node (lf 84628054252200188107194376) (lf 7822203197156533583896) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67624193450011) (lf 945844441963970574) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356811) (lf 111060741341206) (lf 138003676356811) (lf 138003676356811)) (lf 3211529)) (node (node (lf 1319057) (lf 8043537106642709839900) (lf 1319057) (lf 1319057)) (node (lf 12819325087) (lf 1157518573862993958) (lf 12819325087) (lf 12819325087)) (node (lf 1826977) (lf 9224480012531250675748) (lf 1826977) (lf 1826977)) (lf 3408193)) (node (node (lf 90671650296583557193433100) (lf 9150422816960100646942) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 78074452492296) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 1107994367904022598) (lf 16577880243) (lf 16577880243)) (lf 3424633)))) (node (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 97318524510351) (lf 7379517376979811090472) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893197967) (lf 135249057988616) (lf 13893197967) (lf 13893197967)) (lf 1135043461982863572)) (node (node (lf 11745353871) (lf 7822122132363240767512) (lf 11745353871) (lf 11745353871)) (node (lf 65424633258023) (lf 747686057956655112) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571270) (lf 765702099425329172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852675792886373586534460)) (node (node (lf 119857371906203) (lf 7379535382582227583000) (lf 119857371906203) (lf 119857371906203)) (node (lf 102816351084699) (lf 141301337702420) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369933) (lf 7748434236359582302234) (lf 8389369933) (lf 8389369933)) (lf 3473689)) (node (node (lf 1324087980348211239) (lf 7896044218846057807900) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1548473) (lf 93469293772842) (lf 1548473) (lf 1548473)) (node (lf 16711753897) (lf 134151828045866) (lf 16711753897) (lf 16711753897)) (lf 3490125))) (node (node (node (lf 22541666164741) (lf 6715317483540607893520) (lf 22541666164741) (lf 22541666164741)) (node (lf 11879702697) (lf 9297996778346138517550) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 91268860657676) (lf 14027432081) (lf 14027432081)) (lf 140204310421719)) (node (node (lf 15944596496389) (lf 9297870665461944008728) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 76974471151628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384981) (lf 14093533204) (lf 14564384981) (lf 14564384981)) (lf 2105473)) (node (node (lf 990895282853224602) (lf 9150512885654113337368) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4094074909) (lf 1098966829831716886) (lf 4094074909) (lf 4094074909)) (node (lf 6376087583) (lf 6567788577942053109796) (lf 6376087583) (lf 6376087583)) (lf 3227943)) (node (node (lf 11342766245) (lf 6641584558137745408030) (lf 11342766245) (lf 11342766245)) (node (lf 179226167328839) (lf 1056876) (lf 179226167328839) (lf 179226167328839)) (node (lf 8389501005) (lf 135251876560946) (lf 8389501005) (lf 8389501005)) (lf 3318163))) (node (node (node (lf 1155085) (lf 6420241635954756255760) (lf 1155085) (lf 1155085)) (node (lf 133602945179827) (lf 9372080996614564446262) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 1107962482066817036) (lf 1744981) (lf 1744981)) (lf 16712130745)) (node (node (lf 1252030385236410391) (lf 6420241640352802766872) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639129) (lf 88520215658510) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 9076536757075279380502) (lf 50033349713947) (lf 50033349713947)) (lf 3285391)) (node (node (lf 8191075032088930599054) (lf 7379409283991684235292) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341815) (lf 11006148641) (lf 4228341815) (lf 4228341815)) (node (lf 17114587295) (lf 115459727441956) (lf 17114587295) (lf 17114587295)) (lf 3195187)) (node (node (lf 163831125213227) (lf 8043591150937750011934) (lf 163831125213227) (lf 163831125213227)) (node (lf 181424653697099) (lf 1157560357721391178) (lf 181424653697099) (lf 181424653697099)) (node (lf 139654084542638) (lf 14093746258) (lf 139654084542638) (lf 139654084542638)) (lf 3441009))) (node (node (node (lf 112160656195725) (lf 7896107262643771342864) (lf 112160656195725) (lf 112160656195725)) (node (lf 103915996995749) (lf 9372081009808703979598) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106587159) (lf 7748434229762512535566) (lf 48934106587159) (lf 48934106587159)) (lf 138004481663163)) (node (node (lf 7969822190145161576584) (lf 9297942723055982067736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 67623924883483) (lf 1107974028549603342) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003407855771) (lf 135249997512726) (lf 138003407855771) (lf 138003407855771)) (lf 3211535)) (node (node (lf 29139809902597) (lf 6715398554930970476572) (lf 29139809902597) (lf 29139809902597)) (node (lf 17114325175) (lf 11141128230) (lf 17114325175) (lf 17114325175)) (node (lf 1810593) (lf 108862791794726) (lf 1810593) (lf 1810593)) (lf 3522881)) (node (node (lf 103915460059301) (lf 7896107270340352737310) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285802504204) (lf 82472499068936) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9224480056519836713138) (lf 9224471030620763357266) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539321)))) (node (node (node (node (lf 1630345) (lf 5829855753602429288464) (lf 1630345) (lf 1630345)) (node (lf 105015105904783) (lf 7896107275837910876200) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465225) (lf 78074720927756) (lf 5436465225) (lf 5436465225)) (lf 1135043461982617780)) (node (node (lf 9346855575561) (lf 6420178589958019465240) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 17248092168) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 1125990074983677972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1153060609606779068)) (node (node (lf 1286173) (lf 7600959361861928157208) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 1157509776696098838) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353243) (lf 10335649818) (lf 16980353243) (lf 16980353243)) (lf 3244315)) (node (node (lf 100617059377319) (lf 9297996768450533867548) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515697) (lf 11946434610) (lf 1515697) (lf 1515697)) (node (lf 16644636840) (lf 891806191956049962) (lf 16644636840) (lf 16644636840)) (lf 3227987))) (node (node (node (lf 40134926082057) (lf 8043483056850111528976) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686289) (lf 8043618184630142189620) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 7305712370893166362636) (lf 1728595) (lf 1728595)) (lf 1117028513516011702)) (node (node (lf 46730922074117) (lf 6715371531134182948888) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 1157515273583230988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 16778215444) (lf 14564368585) (lf 14564368585)) (lf 1056881)) (node (node (lf 17044242358287) (lf 8043744270026546003992) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107741) (lf 1125988427595989014) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 747687705345048612) (lf 8523604047) (lf 8523604047)) (lf 3424553)) (node (node (lf 97318121808009) (lf 7600815249972386922526) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430101703) (lf 16375619700) (lf 14430101703) (lf 14430101703)) (node (lf 17114734827) (lf 9224317890641246437426) (lf 17114734827) (lf 17114734827)) (lf 3473761))) (node (node (node (lf 42333143965709) (lf 8043555114444149587984) (lf 42333143965709) (lf 42333143965709)) (node (lf 133053390684339) (lf 8043744288718243676218) (lf 133053390684339) (lf 133053390684339)) (node (lf 64327135158293) (lf 6567716508253387145230) (lf 64327135158293) (lf 64327135158293)) (lf 2056315)) (node (node (lf 12282224791) (lf 7600833261072361553944) (lf 12282224791) (lf 12282224791)) (node (lf 16711622837) (lf 738678859104550926) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961242) (lf 6567806584643981230102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3350935)) (node (node (lf 1318945) (lf 7895918118056491204636) (lf 1318945) (lf 1318945)) (node (lf 4228309039) (lf 891802896977936420) (lf 4228309039) (lf 4228309039)) (node (lf 761945) (lf 137449960325156) (lf 761945) (lf 761945)) (lf 3326259)) (node (node (lf 102266259734699) (lf 9371765731446508404766) (lf 102266259734699) (lf 102266259734699)) (node (lf 129206509478091) (lf 1157560358258262098) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974481) (lf 16375513196) (lf 1974481) (lf 1974481)) (lf 3539313))) (node (node (node (lf 1171471) (lf 8043708236831480463376) (lf 1171471) (lf 1171471)) (node (lf 846777897163571364) (lf 9372026971011221946454) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 47834326425623) (lf 115458251046926) (lf 47834326425623) (lf 47834326425623)) (lf 9372081034554964132026)) (node (node (lf 50029859676187) (lf 7600869289869380583448) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399648939) (lf 90170758299668) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 9224480004834669281302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440913)) (node (node (lf 3020201989) (lf 7895990175650529263644) (lf 3020201989) (lf 3020201989)) (node (lf 9371806279240076607646) (lf 141298385125414) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2105553) (lf 134151559610406) (lf 2105553) (lf 2105553)) (lf 3260743)) (node (node (lf 103915460010125) (lf 8043735266125826129950) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769868) (lf 90169080578056) (lf 990906280989769868) (lf 990906280989769868)) (lf 68727597867061) (lf 3244411)))) (node (node (node (node (lf 1368215) (lf 7526956208386795044880) (lf 1368215) (lf 1368215)) (node (lf 12819226767) (lf 7527055302971760164908) (lf 12819226767) (lf 12819226767)) (node (lf 5436416017) (lf 765688905285664780) (lf 5436416017) (lf 5436416017)) (lf 66528440148023)) (node (node (lf 82209907356971112272592904) (lf 7379409281792660979736) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802102669479) (lf 945844441561317384) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 11408850964) (lf 5973401673) (lf 5973401673)) (lf 115457138711704186634616894)) (node (node (lf 33537051025421) (lf 8855337958876459368472) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224218816401005428890) (lf 1157518572789252118) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832803997) (lf 9224263834251578359834) (lf 14832803997) (lf 14832803997)) (lf 3391773)) (node (node (lf 100067236446375) (lf 8043744272225569259548) (lf 100067236446375) (lf 100067236446375)) (node (lf 2105521) (lf 141299190431794) (lf 2105521) (lf 2105521)) (node (lf 1925291) (lf 9224281857446180896810) (lf 1925291) (lf 1925291)) (lf 3391829))) (node (node (node (lf 9740205152083657170948) (lf 7379409277394614468624) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16174686353) (lf 9297996782744185028662) (lf 16174686353) (lf 16174686353)) (node (lf 185823505580115) (lf 9224173754562449391628) (lf 185823505580115) (lf 185823505580115)) (lf 66528440393817)) (node (node (lf 10182836931263069331460) (lf 7600815246673852039192) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8120639543) (lf 10805673996) (lf 8120639543) (lf 8120639543)) (node (lf 14564270233) (lf 135247849947156) (lf 14564270233) (lf 14564270233)) (lf 2105585)) (node (node (lf 52228882915343) (lf 9372026936926361485336) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091067) (lf 1157516374034399258) (lf 16980091067) (lf 16980091067)) (node (lf 14967070927) (lf 7305676355290286866468) (lf 14967070927) (lf 14967070927)) (lf 3244331)) (node (node (lf 11342749833) (lf 6862963501421172195358) (lf 11342749833) (lf 11342749833)) (node (lf 48933166964745) (lf 1157540566243360838) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114734767) (lf 134153707094086) (lf 17114734767) (lf 17114734767)) (lf 3424613))) (node (node (node (lf 9887652997286160605188) (lf 9297942718657935556624) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 64325524299827) (lf 9150566947541339553850) (lf 64325524299827) (lf 64325524299827)) (node (lf 12544308438262711230484) (lf 90169483231246) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 69827243499579)) (node (node (lf 1253401) (lf 6862972505321892069400) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 10805690382) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 9076563778673043652630) (lf 138003542139083) (lf 138003542139083)) (lf 3514795)) (node (node (lf 270353) (lf 9297870667660967264284) (lf 270353) (lf 270353)) (node (lf 8523341871) (lf 1107975679092113444) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 9002902910864219226148) (lf 1827037) (lf 1827037)) (lf 3359035)) (node (node (lf 1417261) (lf 7822257243650597011486) (lf 1417261) (lf 1417261)) (node (lf 119860593524939) (lf 137449758998636) (lf 119860593524939) (lf 119860593524939)) (node (lf 16443662547) (lf 137455329034356) (lf 16443662547) (lf 16443662547)) (lf 3277175))) (node (node (node (lf 43433863667727) (lf 9372080975723843518480) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 137449759055994) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 137448483930126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727732084845)) (node (node (lf 1270064574955225115) (lf 7527091320773662916632) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 138001394393259) (lf 93469293232148) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 9224110711864247484442) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 98967590600869) (lf 6863008536317934354460) (lf 98967590600869) (lf 98967590600869)) (node (lf 1056829) (lf 1125991177113255974) (lf 1056829) (lf 1056829)) (node (lf 1982698) (lf 97867943788586) (lf 1982698) (lf 1982698)) (lf 3195211)) (node (node (lf 1433647) (lf 8855419026968287068190) (lf 1433647) (lf 1433647)) (node (lf 52232104534087) (lf 7453250292487068925960) (lf 52232104534087) (lf 52232104534087)) (lf 13724936103172250435636) (lf 3416479))))) (node (node (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 34637770743823) (lf 9372062969021915398174) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609439695047) (lf 115457848393736) (lf 122609439695047) (lf 122609439695047)) (lf 139104933028021)) (node (node (lf 11745239183) (lf 7379400274593406222360) (lf 11745239183) (lf 11745239183)) (node (lf 34638307680295) (lf 725162012505718792) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653068499) (lf 10066509844) (lf 135804653068499) (lf 135804653068499)) (lf 68727329366077)) (node (node (lf 120409073885339) (lf 9150404799263056248856) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911211163) (lf 111061479538708) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 9002776804577094483994) (lf 6241820749) (lf 6241820749)) (lf 3277079)) (node (node (lf 1368103) (lf 7527109337371195686940) (lf 1368103) (lf 1368103)) (node (lf 1564849) (lf 891806195512819754) (lf 1564849) (lf 1564849)) (node (lf 16712081609) (lf 111062083518506) (lf 16712081609) (lf 16712081609)) (lf 3375437))) (node (node (node (lf 13745036271621) (lf 5829873768000938803216) (lf 13745036271621) (lf 13745036271621)) (node (lf 7583703081) (lf 9372080991117006307372) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 82472767504396) (lf 14027448465) (lf 14027448465)) (lf 140204444672215)) (node (node (lf 7674638256168252850316) (lf 8043492068447412797464) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505322663) (lf 1125988426656464904) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 909824986230177812) (lf 5973385241) (lf 5973385241)) (lf 17114783935)) (node (node (lf 85837127663781805736230924) (lf 7822347312344609701912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 1157540563022135318) (lf 4094124061) (lf 4094124061)) (node (lf 6376087639) (lf 1125984577426128922) (lf 6376087639) (lf 6376087639)) (lf 3309861)) (node (node (lf 10920724719606218129416) (lf 9372080982320913285148) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1468220762757857351) (lf 14094180434) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68727060930637) (lf 115460666966066) (lf 68727060930637) (lf 68727060930637)) (lf 3359067))) (node (node (node (lf 110512261177481) (lf 6862945479326081286160) (lf 110512261177481) (lf 110512261177481)) (node (lf 168229171789875) (lf 9372026953419035902006) (lf 168229171789875) (lf 168229171789875)) (node (lf 133055269994707) (lf 134149814779916) (lf 133055269994707) (lf 133055269994707)) (lf 16712130805)) (node (node (lf 47830836387863) (lf 9150341748868272947224) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639513) (lf 1157540562351046668) (lf 8120639513) (lf 8120639513)) (node (lf 67626341195859) (lf 6272631657866327261206) (lf 67626341195859) (lf 67626341195859)) (lf 3227907)) (node (node (lf 105014032031887) (lf 6420178592157042720796) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091053) (lf 1125988427864424474) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 9224173767756588924964) (lf 14967038111) (lf 14967038111)) (lf 3440941)) (node (node (lf 1342104577880981547) (lf 7895990176750040891422) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1663051) (lf 1157562556476244038) (lf 1663051) (lf 1663051)) (node (lf 139654084772046) (lf 134153975529546) (lf 139654084772046) (lf 139654084772046)) (lf 3285391))) (node (node (node (lf 112711552868493) (lf 7896044212248988041232) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 9372081006510169096264) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134155184283858) (lf 7748398200965493506062) (lf 134155184283858) (lf 134155184283858)) (lf 140204713140459)) (node (node (lf 828750302635278472) (lf 7895990173451506008088) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 32439015923739) (lf 1157540562485264398) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 115458787917846) (lf 122610245001371) (lf 122610245001371)) (lf 3293449)) (node (node (lf 1351717) (lf 6862963500321660567580) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 801732003941990438) (lf 17114325179) (lf 17114325179)) (node (lf 1810649) (lf 93469628776486) (lf 1810649) (lf 1810649)) (lf 3440961)) (node (node (lf 90673421238059478307602444) (lf 9297996769550045495326) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921869) (lf 765686706262409224) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846315731) (lf 9076897071433748742214) (lf 16846315731) (lf 16846315731)) (lf 3449251)))) (node (node (node (node (lf 1171593) (lf 3506559) (lf 1171593) (lf 1171593)) (node (lf 11879702699) (lf 9371765736944066543656) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 137448081276936) (lf 14966972615) (lf 14966972615)) (lf 1135043461982863540)) (node (node (lf 13892837519) (lf 8043483061248158040088) (lf 13892837519) (lf 13892837519)) (node (lf 65424633258007) (lf 765700456466169864) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191327264458147414166) (lf 801730896981164052) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139105067245757)) (node (node (lf 981886983952629915) (lf 7600896311467144855576) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001260109995) (lf 17247862804) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369885) (lf 108861986488346) (lf 8389369885) (lf 8389369885)) (lf 3490073)) (node (node (lf 161631296618535) (lf 8043618171436002656284) (lf 161631296618535) (lf 161631296618535)) (node (lf 1548465) (lf 1157560355573907498) (lf 1548465) (lf 1548465)) (node (lf 16644964552) (lf 135251339690026) (lf 16644964552) (lf 16644964552)) (lf 3359055))) (node (node (node (lf 22541666230281) (lf 6862891436130552741904) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702673) (lf 9371783754641110941742) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 93467883945996) (lf 16174948553) (lf 16174948553)) (lf 140204310192311)) (node (node (lf 29139004497941) (lf 9371657641756916432920) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 141296639574028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384969) (lf 884756) (lf 14564384969) (lf 14564384969)) (lf 1056895)) (node (node (lf 8117414157133615939724) (lf 9298086838244058185752) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107765) (lf 1157559254720086038) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 91270471270436) (lf 6376054863) (lf 6376054863)) (lf 3260711)) (node (node (lf 11879653543) (lf 6715371534432717832222) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 2105452) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389500973) (lf 137450899849266) (lf 8389500973) (lf 8389500973)) (lf 3375457))) (node (node (node (lf 15944059559941) (lf 6862963493724590800912) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213631667) (lf 8043681238323460374586) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610195) (lf 9224470992137856385036) (lf 64327403610195) (lf 64327403610195)) (lf 16712114393)) (node (node (lf 1252047977422454807) (lf 6862963498122637312024) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622839) (lf 1157507577135939598) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 9224110709665224228886) (lf 67626072694811) (lf 67626072694811)) (lf 3293443)) (node (node (lf 8191210140627843104918) (lf 7526983236581629083676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341807) (lf 11007172644) (lf 4228341807) (lf 4228341807)) (node (lf 778333) (lf 11006738468) (lf 778333) (lf 778333)) (lf 3227955)) (node (node (lf 163831125229611) (lf 6863008537417445982238) (lf 163831125229611) (lf 163831125229611)) (node (lf 181425459003467) (lf 1126010968322555978) (lf 181425459003467) (lf 181425459003467)) (node (lf 139653681889454) (lf 134154512400466) (lf 139653681889454) (lf 139653681889454)) (lf 3457393))) (node (node (node (lf 112161729937549) (lf 7600977371862391160848) (lf 112161729937549) (lf 112161729937549)) (node (lf 134702322573477) (lf 9372081013107238862932) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 801718806245687310) (lf 48934106488855) (lf 48934106488855)) (lf 9372081034555501134042)) (node (node (lf 972878685320454280) (lf 9371729699350954491928) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 94905178124558541550665770) (lf 1157560353694859278) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407790235) (lf 137449020801046) (lf 138003407790235) (lf 138003407790235)) (lf 3244303)) (node (node (lf 3557105701) (lf 6862972507520915324956) (lf 3557105701) (lf 3557105701)) (node (lf 12819226783) (lf 891803996489564198) (lf 12819226783) (lf 12819226783)) (node (lf 1777873) (lf 111061815083046) (lf 1777873) (lf 1777873)) (lf 3547567)) (node (node (lf 95119232770189) (lf 8043681222930297585694) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 9076473698983914684424) (lf 114912724082829) (lf 114912724082829)) (lf 2007157) (lf 3187075)))) (node (node (node (node (lf 1237135) (lf 6198790635077291409424) (lf 1237135) (lf 1237135)) (node (lf 12819226795) (lf 9150485872852442087464) (lf 12819226795) (lf 12819226795)) (node (lf 7583965263) (lf 639588120148426764) (lf 7583965263) (lf 7583965263)) (lf 2023543)) (node (node (lf 26939175854089) (lf 6641539518842936737816) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 891801246032773128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 765703198936973332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609204125884)) (node (node (lf 15944730714125) (lf 7822320290746845429784) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 747686058896179222) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 134150754304026) (lf 14832853149) (lf 14832853149)) (lf 3277083)) (node (node (lf 11745435815) (lf 9371783744745506291740) (lf 11745435815) (lf 11745435815)) (node (lf 1515681) (lf 891810593559330866) (lf 1515681) (lf 1515681)) (node (lf 136355549610152) (lf 9002902914162754109482) (lf 136355549610152) (lf 136355549610152)) (lf 3277139))) (node (node (node (lf 9740061028098951421956) (lf 6198817656675055681552) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16174686381) (lf 9298122882434240004148) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 801717706734059532) (lf 50033618231379) (lf 50033618231379)) (lf 1144050661371592886)) (node (node (lf 46732801155093) (lf 6862945483724127797272) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 747686058225090572) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 909835981346619412) (lf 16711885013) (lf 16711885013)) (lf 2105599)) (node (node (lf 34636696870935) (lf 9150548914451132366872) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107381) (lf 1157562553255018518) (lf 12685107381) (lf 12685107381)) (node (lf 6375989279) (lf 9002758795676143108132) (lf 6375989279) (lf 6375989279)) (lf 3457321)) (node (node (lf 11879653541) (lf 8043537107742221467678) (lf 11879653541) (lf 11879653541)) (node (lf 117661570236615) (lf 16510099574) (lf 117661570236615) (lf 117661570236615)) (node (lf 16175161551) (lf 111063962566726) (lf 16175161551) (lf 16175161551)) (lf 3490145))) (node (node (node (lf 42334217707533) (lf 7379481334988652527632) (lf 42334217707533) (lf 42334217707533)) (node (lf 133053390700723) (lf 9298122885732774887482) (lf 133053390700723) (lf 133053390700723)) (node (lf 12544200349672429731860) (lf 82472901722126) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 69827377979483)) (node (node (lf 14429708439) (lf 7895981166252251250712) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 747686058359308302) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357895706) (lf 93468555034646) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3416479)) (node (node (lf 270367) (lf 8043492070646436053020) (lf 270367) (lf 270367)) (node (lf 4228309023) (lf 1157533966891794468) (lf 4228309023) (lf 4228309023)) (node (lf 1056861) (lf 7453376408669798318116) (lf 1056861) (lf 1056861)) (lf 3391797)) (node (node (lf 128654538801323) (lf 7379535385880762466334) (lf 128654538801323) (lf 128654538801323)) (node (lf 129207314784459) (lf 134151224066156) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974449) (lf 16509747308) (lf 1974449) (lf 1974449)) (lf 3342709))) (node (node (node (lf 25840603766799) (lf 8043744265628499492880) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 9372081014206750490710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003799) (lf 9530343438) (lf 65426781003799) (lf 65426781003799)) (lf 9298289549712696230074)) (node (node (lf 50031738724379) (lf 7896017195049270280216) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399648923) (lf 90168610816020) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 90170288537626) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457297)) (node (node (lf 3557072901) (lf 8043564128240474112028) (lf 3557072901) (lf 3557072901)) (node (lf 516153) (lf 1157559255793827878) (lf 516153) (lf 516153)) (node (lf 1712289) (lf 135251071254566) (lf 1712289) (lf 1712289)) (lf 3293511)) (node (node (lf 846773498580123812) (lf 8043744273325080887326) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120960239378572) (lf 9224110701968642834440) (lf 120960239378572) (lf 120960239378572)) (lf 8121131093) (lf 3277179)))) (node (node (node (node (lf 1630359) (lf 7600743184681767469072) (lf 1630359) (lf 1630359)) (node (lf 7010555477762724118670) (lf 7895990184446622285868) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965201) (lf 801717702841499660) (lf 7583965201) (lf 7583965201)) (lf 69826975031351)) (node (node (lf 82209907429036952849072140) (lf 7526983234382605828120) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105015642841255) (lf 945830697196208136) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901719) (lf 909820588183601172) (lf 8120901719) (lf 8120901719)) (lf 14093889002893577273406)) (node (node (lf 51129237069837) (lf 9150485864056349065240) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227823600260169882) (lf 801729254424723478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353229) (lf 945840591391571994) (lf 16980353229) (lf 16980353229)) (lf 3440925)) (node (node (lf 1384489) (lf 8855419025868775440412) (lf 1384489) (lf 1384489)) (node (lf 2105505) (lf 1157559256599134258) (lf 2105505) (lf 2105505)) (node (lf 16846250187) (lf 9224471008630530801706) (lf 16846250187) (lf 16846250187)) (lf 3424597))) (node (node (node (lf 11342585993) (lf 7526983229984559317008) (lf 11342585993) (lf 11342585993)) (node (lf 1466419) (lf 9371864823832450269238) (lf 1466419) (lf 1466419)) (node (lf 185823505596499) (lf 108861046964236) (lf 185823505596499) (lf 185823505596499)) (lf 66528440393785)) (node (node (lf 10182981059645284720644) (lf 7822176175558769311768) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825639449) (lf 17248124940) (lf 3825639449) (lf 3825639449)) (node (lf 16711884953) (lf 1126034055449444372) (lf 16711884953) (lf 16711884953)) (lf 3162371)) (node (node (lf 52231030431771) (lf 9372062965723380514840) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058221) (lf 10805788698) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 9076563786369625047076) (lf 17114587355) (lf 17114587355)) (lf 3260715)) (node (node (lf 11879653513) (lf 7527046288075924013086) (lf 11879653513) (lf 11879653513)) (node (lf 1477229061658451976) (lf 141300532609094) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16174932143) (lf 135253218738246) (lf 16174932143) (lf 16174932143)) (lf 3506533))) (node (node (node (lf 9887797121270329483268) (lf 9371729694952907980816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 29140480991253) (lf 9298140900131284402234) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771155) (lf 91268994875406) (lf 134704738771155) (lf 134704738771155)) (lf 1702429936701104218)) (node (node (lf 13745439023113) (lf 7379481339386699038744) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487979) (lf 891801246435426318) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 97866601611286) (lf 121510733373595) (lf 121510733373595)) (lf 3547567)) (node (node (lf 1319071) (lf 9371657643955939688476) (lf 1319071) (lf 1319071)) (node (lf 8523341855) (lf 1157560355171254308) (lf 8523341855) (lf 8523341855)) (node (lf 1827033) (lf 7748542328248197529636) (lf 1827033) (lf 1827033)) (lf 3522875)) (node (node (lf 24741897609229) (lf 7896044219945569435678) (lf 24741897609229) (lf 24741897609229)) (node (lf 128656686547147) (lf 1157560360539963508) (lf 128656686547147) (lf 128656686547147)) (node (lf 16443662515) (lf 137455463252086) (lf 16443662515) (lf 16443662515)) (lf 3342711))) (node (node (node (lf 1215997190170869775) (lf 5829873772398985314328) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 31339772796967) (lf 725156514947497992) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 7453376396575170412558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727732084829)) (node (node (lf 1270064576834273307) (lf 7600878297068635340824) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 138001394393243) (lf 141298653020180) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869909) (lf 6567788572444494970906) (lf 6241869909) (lf 6241869909)) (lf 3277077)) (node (node (lf 98967590600869) (lf 7527091322972686172188) (lf 98967590600869) (lf 98967590600869)) (node (lf 466993) (lf 1157562554328760358) (lf 466993) (lf 466993)) (node (lf 958573) (lf 7305712387385840779306) (lf 958573) (lf 958573)) (lf 3244363)) (node (node (lf 26941189349415) (lf 9150566932148176764958) (lf 26941189349415) (lf 26941189349415)) (node (lf 43435743043599) (lf 97865662087176) (lf 43435743043599) (lf 43435743043599)) (lf 136905641320629) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p25729 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f6001800508fa00a401381350e0e074c60e8e570f85397e2d1857c9cb30f44732877d05ba1b1412b870304fa033272bc5e51845380619a8e6c8f8716742be47458fb61bba350c1fd0ba108262d183e283a700a401381350e0e11f408a809702ba024c03a8e6303a607f4104807b0f8638043a28005000639941e883270efa1e0436286cd0e061fdc06780cd0506396473686e10cbe201c35785310d411d1611f802702ba1d141e84e0b88e211b42ad4745800a000c3be87810d8a1b3438187170e89380626084cd09a200a40138707030e030c0498007004a01ac6ff81ef0ba2358c6b285e30fe2008a2e8c5a10ba137fe0028c9c8fe3122422547c3822a0014003806b193a07bc6a98d4b0f1f17943c3c59b0af91d1608080cd064e0bbc72c872990121d72383c2951c151b062cd83e28ba30c3c0ed43c98bca0a462cc857c83a700a409a8e7708fa045404980071cbe00a40e987c30d821ca20e9c3f91c020cd41be8dff01ee001c001800502ba025c23e8029004e04d472b8745052a09f4731811501260a441e484d10b6617440e944018d4618e20e9c06b080230f40e881d30b9510066c88e751b1d0a462828007000600140ae80970052009c72b874505220a540c78027012e02640ae80030e561cbc36286cd0fe21c1c0678e610a5210043c786e10f0e1f2473c85d30b6538066ff8505000e000c002815d012e11f40148027026a395c3a282910506045473681270e3a1c8436b86db0eca1e2c7008029026a39dc35a80290132024c00180071cf21ca436087c30b66397a394c729031d39e61e483ea9bff00a409a8dff1cef021437786c90e5a063a72fc06b1b1607bc6a74dff805204d46ff83271cbd39d63518e738b32171a6ffc47d005204d47318e5f000600140ae80970052009c72b8e590dc2201c3ae8283052239b411f82ef1cae0a4414a8e710cbe37fc3f84e718d5e14d43504e5f9cbe0402737c6af0d41396638d87631cb139b6358850f0702049c3b28e6b8ffa1c72734c6b50ba60e043e787d10ed11d1619881e50e8a1d2436b86db0eca1c8472cce591c01398e23e8135004e00a47318e678516382a731c115000e024c7314e6582021c5c366878107a11fd63ca84d38fb61fd2237c47508de134c2ad87a710121eba731c06b1afa07bc6a14e618a5e11d41ff846f0ab61ebc37087a7100e134c35086609cbf37fc3894e5d83de01aa705c0cd0e0e1b3439781909c030a0c14883809bdb17942be47a190121e8261ec2570bca17a46604c3b9c160f3a23ec47d005230e61028e01039511f60148027026a081472b82910506045404b815d000a000c0ee833108fa049c38e86d70eca0e045568557812601aa23ec135004e00a41028e5704fa0a2c14a828305223974067846b0662001c001815d012e077408a80930aae14141c087650dae1d140f3818f0e561b14389879302020b74176847d08ea15fc0358c3904ae177c2f485eb1bd930e661d8c3d1872191c2a7c5e10c6911f6282855707021d8c37087a10a1615542a7843d08f9397610280290e0e1b34397818e9cb71d5c3ac86d70db21d9438f83811cb3155c0934e578316033472ac72f1ca71f1c3834e51899e391a713c5e31c4d09862cc8b9f04c11dde3d687768dab1ccc21f86d50f35393e10281ce9c47002470fce3b0002384438a4e1d8daa1d0a368c7410d9f000436886ce97bf0f4470581ce979b1b543994b9b8e660eb4337c6d50ef109862cc81870d7a1aec35c86b70ad6158c13085e10cde19c471385c70c6218cc26082dd09e60fe4235827d08122e6c1248e2d0e9a2ef4362877107592e6e5cd8e4517312ee609a8101010a2e763898b5f8fe61bb23bfce1f032509862cc86bd0d6e171c5ce838b0b321af435c86b707260fe45dc86750cde0b7418a85db0bce17240fe81d11bee38745ea8b45178a2f7c2048bcd099a0f443bf86c90e9e091c1308259030a2d7a70ec28d1c3a38f26fbc6bd0d76163c2c883b9033e0ea40c787770f5a1cc25dcc3f9173a061c1c58399055a130472784e90812388c5dc85990d7a1aec35b828d0b9207f40c987310da21ddc6fb83a89c47166435e86bb177a2f145a0828d1c4638f43a686c50b221cac7174e238d721adc16e82e70ce22e242ed81db178207f471181930d9a1cba727c5990ad6158c72484f2973b16645ce8e4d8bb615f2725ce43075939262f3857c9c8f11cc722c3ad087e390e3b88e418fe61e4a71fc7db0efd38f61468248973f17a42be4b9d973e15fc5ce46fd8fde1bf271dc11701fd38e614684731c5938de2fa85f31c6b091c715843c9c671eb43cc4e318f8e1e5a717c19f0321388e35d86b90ea21e5c1228e23087938b621f82491c571e643d687529c531fcc3a64e278d761adc1cc838b0c6218cc24582aa9c4b045c00480c09c4717e42fd8a489c43064470fc72b0d8a1d341244e1d832637c43a64e1b848a1d34362872b0321098613082469c33098c12346e98fde1ba270bc7c70ea138561e78e1380021dfc708c7db0d8d383e02080a89c1b1e0c1e84e0b8e821e0e3d687829c130f441d68e079bfa1df2702c1dd0395380e0cf818e9c031cec6ffc6c50e56063a6fdcdfb178137f63f987708e7b1f6c39e4dfb8afe2efa6fcc631054a123a6fbc3b90b1d37d60c98df38e7637c63f9872a9bdf1af435b82130b91) (q (ReplayFast.packedGroup 6 0x3582237c323057209041c0846f04c926ae477807b126126a646d807b11fd222e46c807b11e91d1e441807b111511e6133838108df1d5c3fe876483a71acc22e879d0dae1ec43f1855b08f219020d4c13501e2030c0138029012e057403a80050006001c237865503520adc1c2838d1bc6074c44882d10596225c44c832d197234c418c831b047e070c13287591cb61b641aa8747112a07940e8889283a70e341c282b705a60b5c1668deb136226bc4d6831906360cb411f81c304ca1d6472d86d906aa1d1c4d581e503a226a20d4c1d3026a030c0138029000a000c00380251af6330444881a91ccd1c56080879506f71f6c38a41a9804a009c0618d7b026a00ac0038003000a0574014846f1982227444881d3012e06a41a58383070e2bf464781c115ee09ec13a858d0bde0a7c4558899057a0dec70088a30c1622b2647c135018635ec6608c8f11212bf60038003000a057404b802700522244015889d07160e0c1a58655112e0cb42c688ab0582380472d8267115a17bc2fc86930a36228a1bdc4a50a1611743ce879f0dae1b643f1871f0c8a0dec09341a9804a009c6bd8029022a024c03a8005000e2bf40d48c9096a72d4c5a783a08353224408a817b1cba06a41368c98992f0bac6be4afd804e00a44488093000a001c6488e5d030a08cc0fa8afc83531954078831b15fa226c0d482ed192d2bf632a80f115fa0c6c60dc2ed113511be0e9813501e2030c0158027005201d40028003000e00942378e6d070a378c73b8891183206ac60d4e77872e030c65d4e6d88de074c09a80c3004e00a40028003000e00946bd8e3f1122399e60c81ad1835398e2c588a89cc30c1414f85e904ad039e06180e69caf16344554ab5830a3062559c233067e05ec55a8ab3074133060618e3e99730cb46604c8f835a326a2abc1630dda15c41d0446f88de045409a80f1018600ac0138029012e024c03a80050006001c012855700d607bc65c83851bc6395c44882cb1132323c64a828f0b42324c72cc5e10af9395e1cb8cbb85ae355a65cc115012601ac0f781f103d601b4078815d00ea35ec65c834b07120e2c0738891113a07042c681991156226415e8e01197622b265cccb9038238fc44e858d0332065c455889916920af41aa8e01115a1ae465dc51f19761a54720c5db1bd316842be4d7b81e201d40af814b01e235ec07b8de884ef05ec19f82769bd70c9c15b82d305ae0b344d689af198309041a686cd9cb609922abc5570d99307e19f82330741155e60f81150aad326671f80f11bc633046f58c989c7f058c0734cc19bc633041c880e711360cdc0c24deb835a22426f4c38900ea05341b7855f0a82152c37688e900f624aa6f1c15f029535ee1c48075029a0d941b7855f0a961bb46acc90f00f6237260fc46f03a604d407880c30056009c0148075000a00940fa8c1f070a0e5c18a814b1a6232640d588911aaf26cc25ec4bd01d134c64d882d71135307e0f981f5026a03c40618027005201d40128d3102f6307c65c80e7112205341b28541116e03dc4614d318306074c6984d3387fe0ea264ccc9905ce325a391c72307021b743b54d31835a34ae0028c9a99830c54660814b01ce226a660c15f02c6226a65dc51f0d2d28664648b59143132e660f814b074222442b886ec983f057c0b1889096cb2d8c5b283a0969700146554b49938a2d6444a446f822a024c002800708de2c3603581ef19211b360028007192111be2378135004e001436685e50bd217ac6608cbb08ee033c21f8aff9c821c0a4dac7170f031f1c39f46cd88de074c08a8135004e01d44da8aff1a6203c406180270052024c00386cd04fa033438186c50e261cec3be810105ba095460f82c903ba0cfc0e58d2b16922d2c14f814b161a0e82366c09304ae0b7408087170d9a1cfc3c08c1f05ba001400381dd197134c603d8e58983f01cc1f283ce961b08ac11989aa936b2bfc23781d3022a04d407880c3004e00a40498075000e01ac03681dd1a76352c5a78d2f0042352458681cb00f634cc14f8199029626dc1e989b4961b001439d873f0d8a1b343818717019e0334080847b04fa0b7461e4aff88de074c08a813500ea03c4061802b004e00a40498005004a01ac0fa81f3161a09f406687030d8a1c4c08082dd04aa0b245818c9b1602307a57ecafd15fe0e82237c00508de17a465a446f88de03dc0e98115026a009c049800700d607746988d3304fa033438186c50e76073469d4d3383fa095c19c8d2f03ee08cc0ce4d31822a024c03581dd01ee04d407880c30056009c0148075000a0094586827d019a1c0c362873b039a327260fc29f07412c3612b8253183e05ec13489b311222c045864cb9838e32325acc163161b12f407646ed82c603b2237c50501ee074c08a8135004e02640ae8093000a001c03581dd1bfe071c39d86c50dda1c0c04280cf019a09f42374b0987fe36e2237c46b0a520fe42608b0908de13341ff8b0d0bd217ac6bd80211bc52c36225825704a62c3469980211ab12c3619c81f304d232ec5858b0d1c7d2c261f1859f196911be2378b090bca17a42f58deb08ee37a2584c2571612094a237cd3116b200842378d5696130ce40f9826919722c245838e3f860a0e8260fc15f06ca052a383c3cf08fb38fc3ca41d3826a074c23e8029004e00140018e67183d) (ReplayFast.packedGroup 6 0x201c37087c90ba50fae21183b10822166c1f5475d85e2115c1c1815f0eba15740a4812c8ebb009c21b845706de001c002815d012e0d946ac836b13520dcc4d586af06fa222c0158af705e20e2c0af80c300ea000c0a6875d095e12ec4d78c938c6e32ca3aec9ab1352024c2c6875d1c52308c214861b183d308e31b86330bc60ecc2474c1f9926308c0bd806e8ebb15e41eac12b18410bc622b837306de0dac1b2838b069610dc0af814b0056009c014809702ba001400183d51172220446588b7116a22c4357832700f6048445e871b0e3a152c21186e10dae1d743b28381057a0a0446382f10976197432c85791186145446443d588ae0dcc1b7836b06ca0e2c1c1834b086e052c0158027012e057403a80050006307c7368e670a960f52733c37306de0dac1b2834b1ccd39b64438923121a23ec357832702421c6c38e86e10dae1d743b28381057a0a0448f82f10caa197432c891b1242181c28a869287ab024c002800307620f546104e6782ba26a457b89ab1ab21d1c357832702421c7436b876507020af4732c58d1c5324b403d88ea983f115c1b9836f06d60d9421b802b004e025c0ae8075000a000c0038c1f0f6e152c71447b78f6e248a714c0c302be38a40a643d587aa01b2714c423012600140018111187a0ec42084c3d87a630f265cc4110b36172261ec06d1841307e0ae89a91ab21d1c44582b91971115e21b815f018600ac0138029012e01d40028003000e378c0a9855d0ac615042a3854b0a9a115c0818c1f06820e8461e88cb118622f445b865d00f622c41188e73196930f61a083a1018608b457b8c3d0b1a39941268631035e0aca61ec22d1ab226ac1a089a90b1a26bc49d81b704e924ee12b8c3d0bbe17a432e86590d2624ea60fc15d183e22cc46588bd116e1abc03d837d116222d40cd82ab0566179412a4c1f9c52307a731ce630e95307e0ae8c1f045a222c6ac837d1352398c732c1990555398e12a85e503320aca60fc3a10252308222bc0c300ea057c0a9854d0a8e15042b1855d0a4a10dc0a58027005202640ae80050006115c60f88811196230c46086af0a0a0a4c09188bf0e361c7437086d70f4e1ec42ad8e0b093e135446386550cba195c30488b711920cdc3494e298d5e24fc2c68922983f000c00280c308ae01d40af81530ac6307c0498ab580d63082391c15d13561d1c4d4812106b20a0439147038bc218c222bc0c300ea057c0a9854d0a8e150429284370296009c014809902ba00140018007156a24fc38188b31102231c46188c1065a115a49fc6af0d6624fa700c2e90491115e2828121093e115a660c6df0f751c0e0038003000a024c03a80c31bc6057c0a985630e0615040884ab5818601d40af81530a9a151c2a085630aba14940ae8ab51166220446588c311820cb409086af0a0a1c6c38e82930dc21b5c45f87a70f62382c26a86550cba195c45b88c9067a32ee3028692956b01d40af81530a82158c6f180930e0604423dbc6af0e251d2e0ca82aa8e2723ec479837d12191c0e0af86c504660ce41d046c580d62ad221bc15f018601d40128437070a054c2af80e88bf738a438144fd8c8611be36c87e488b7048c22bc55b0e3a1ff43d8443782be039a149c4ff086d06a639181208297030c01580270052025c04c815d00ea001400380f1026a06a40a58385071a0e5c6f1829310fe224416882cb05b2225c44c88ab0d660df407d87130d8a1c0c067812d09fa145c28e88a7114610de293843686fb0d34237433383a2065c10f4293872e030c0128cba83cf1acc13387570dae1d943f18381052619020a5c1a9026a03c401580270052025c04c80050006001c0128cc1029621fc448889d02c21d2c1c1837d025a147429085231146227c4568c9102f6224c19981e71cc50f56214841107aa0fae2c585c8825f05842908069025d0df63a58383026a009c0128003000a057404c809701e206a4660814b10fe058444b812d09fa145c28e85210a46229c451889f115a0df435885fb0f6e196c34487ff10021b6436d879f0f16116c26683ea886f126c21b855b08ae1ec43cec7fd0f391ede1a5889b01f60d841b38713113222bc36282b90d5e1c0c1c080cf0ed6126c29886dd8dba1edc2ad478986c6380444d437d8a0e1d2c1a5814b004a000c0ae8099004e00ac09a81a91982030c1be8323113603ec1b0836706c61c4c44c88af16921b1403d8703019e126c298861f0ab61ebc3d886e10dae201c3c4869d07d6396e2688e649c030d2c1b48371113222bc5a9c6af08dd1d2e09a8027004a001c0018099012e00a407881a91982052c43f816111221d2c1a0812d0a42148c5a9889f115a224c286c3330a19079e28385ab03cd37ae0d78c998762008a5a9c341046605ec5a9474b804a001c001800502ba026404b8029004e03c409a81a91982052c448887f112e32643a58d7b868a1e360c28c908e97058409683a10a42148c119889f115a224c197850d8a1a16c40f3c1e707da1d2c3dc878c9ac71d8c6b0c809100d326600280070d5a1adc35c86bb115e22b4455832f0bea0b0413387570dae1d941c0835306b203ec0668713191f1fcc3814afd865e0b0423cc5f508f1052e012802701e206a466080c300ea057c0a5814d06de0e0c2ae854b025a1d1a57bc8df00f624524d7c61b0c3e24da4d6cd63099a))) (q (ReplayFast.packedGroup 6 0x32c48382670eae1adc48586370c322c4a3abc16107420dc41b1890b11f218641f589050e97145c3ae426785821acc1908349070224243b285f50dae1d5c1334479845a058436288ff05721d2c2c6892d0d660df4487833b07421ae423c892e8e970dc41b1893116a6243a382c0c311ea127c364c8f7019623c4362c3690e95127e2a183af091e12542f185c30af90d5603b80c302ba01d432088d906aa126425784bb096a239c47588e50d660b042fc829303a623a4283826511c10d562118077028605040ae858d11d61acc16082db11ce032c192849f06aa1ae44768479865e11e21aac16106aa15e224fc5170a3a23a414988e486ab127c16086b30a7a152447488ef0c320fac46e835504662334195838109fa1d9a1f5c2c10d660faa25fc025000e001404c8097004e00ac081812101ce030c0ae8075112e12fc0fe822d0f121d2c44c8e57024205840818027012e057400280070d660b041be86c51136021419d86ef07421b2435c8705115a033c19785f5093e079a3a5c22d032a1d2c10f82b30eb316746f646c585821acc0b0837d11360cec1d086b70d7222bc45683590c360cbc1ea8e70897f225c061815d00ea190422d8499095e12ec25a88a51156228c35982c10bf20a4c0e988a70a0e099444f445b88460ec41e2412f825e227a1f5c3230cba0faa1aac16106760d841d042db88460ebc1e240e782c2039a0d4c3691cc50486081814b0056009c014809702ba00140018121056e06a41aa88b91366258c16982db0282282c22d8a1686ab0adc16882d705b223cc44e8887097e247a0d4c121056e040c0a580c3004e00a404b815d000a000c01283550d8a22444408077028201e445888bd0dc206a419688b305920b5445a80cb0b8a23042578543075e308c24a46e18d661ad4463858711891b161cb84bd818612f21aac121056e040c0a58027012e0014001800705a20b2c16b82d906aa3084049807500d62c341ca838d070a087c0d581f686ab057419286c500ee0d5443f889708b622aa362c8951106236447584bf8282116e19686b303510bc603d807911290486081814b018600ac0138029013205740028003004a048417888b91366258c3768143093212e425f8a13142e142c359845a85e30484081814b0186009c0148093000a000c0128b59112201dc03c88b105e2308222bc36307410bc6002802501862d6444888bd1916108c03682f107120e2c1b18369021e22d429e8513019615e425788c085e301ac11586c50215079611581f88243040c0a5802b004e025c0ae809300ea0014001800705e2115c090889d110e01dc0a0814300f2237c48a8759155e2ab460c8aab03ca0e0c37041e5845a07943db83a111a207b419c821f032a1c4a3dbc1e5156623423acc22d00d6042c199c3630665048622b81030126001400181210eb21edc61048078ee20eaa3dbc38300d605ec13a830302151d7629e85788c831904390428584660a123acc1210126001400180070eb208cc55a4759956a0a160bd833f05091d2629d85788e8f2af455f83a08e3f144c1e9842307e51b16002871e8c8301ec03c8b4882430bc422b81030296009c04b8005000604843208363021519060498075021a042c1b3864108460ec429e8c3d0821190632086af1355048617884570206052c0138093000a000c0038121045a042c362871f86722c0c58083a08243024c086810b0d8a0ce4119828502422abc55583a0850b2be457a83a0824301d4049806d04ca0ce472e812084cb10a41d8853d07a61042090c513085205743a3888b065a048438f86d90eb2099411f831709de0fca132c28504c91c8e1b8836306d21eda390c8a100ee238a38dc76507011b861b8836306d239b43db46cd819623fa320c34b02ba1d1c445832d02421c7436b876507020a161608e6483cb08b419881210e361c7439086e10dae1b6c40387650e9207940e1821f032a171447d89230d5e39bc142838088af052c21bc00519150dce102818e864b226403b88da85e3030c0128e3e8247048c03d80791389048e4f580771461040e0a580c30056009c01480970132057403a80050006001c0af843705e20adc1c28de302a614942a085470a9615340918103064a232c46188c1116e1abc1a9865d06e60b3c16488c71166186419183eb8d3a0f566b1838086e7232c35788c1116a187c1be88b305aa324a192c395070a057403a82d105960b643db893f064a065c10f859d0b16171a192c15d111626a41be8d588247030c03a815f070a054c2a685470a8215742928399071a057419288811196230c46086af0a0a0a4c09188bf0e361c7437086d70f4e1ec42ad8e0b093e135446386550cae32ec4644325818601d40af838502a615342a585411bc60adc04982d105960b6449f832505a20e541c281110d8a07440d8821e864b05744d58747111626a419683590e461b32178c437018600ac013802900ea009422b836b06de0bc445c88b100f622f41d8819d00450bc6178845706e60dbc1b5836507160e0c1a5843702be030c0158027012e02640ae8075000a000c003875d0a96053408283eb1246243447d87b712361abc32e852b07aa2bdc2bc8499122e247c30d82bd12761a7440386e10ec61f841c08641064a17bc13b88d0922f12dc25889170526246257bc52b0d5e109448e869f0f93) (q (ReplayFast.packedGroup 6 0xfdc033886504520cae20f80a2864b0cd428786450d1a1f8c190c7fd0ff50bc6077890a85b715d41cf839d00ce02aa16bc6df0e210b360bd8590858315c41cf839901d6004407742b98ad60e7c1c9813085270e4c1c5826106310a162f4831104ad099621f81e780021e5c3e386ca83a70c4408541a98fde1b8a0a8c7330cde0eaa0a5c39d0716008400d821e82870a2c3bf4141873a0e2c00e8017043d04be265843c824308cc0bd81c08207158c35b8cb881cf0e2c2b18150805700ac0138029012e02640ae8075000a001c01281030242039c15b8399029604bc44888b900ee01e445888bd0dc2050445f8285093212bc25d88c1118e032c14988b511860b2445985f903a6141c13288ba8283108c1cc81610186147425a85790a860d52097c14b0186057403a82cb025e0b040a0814300f206a447d8321122906a616c82cb05a20adc06181a905720b3416b8359120623dc49b84a50bf2079c19588d705b60c8c0e8891085b70b6449b82cb12060e541c2821f0356171431b89390c36354a16bc4af093d0b3616c82cb05a20e5415b88f511fe24b449386b3094a17e41be81e7121e0cac19988d4857311ac065835911fe23c448384a50bf2074c359850708ae099447e41a985b20b2c1688395018612d415c82cd093e240c47b89370d660df40d48910859b0b6416582d1072a23d447f892d0d660df40d4890e857312d428e82d905960b441cc839502c2032c47f88f1120e108c15c8579120a1524485861907d606a447c42c185b20b2c168815d112e226445586b306fa34c403a82d1072a06a6199878c825f0b2c0a582f1064a1c8409780770196237c47384af05b504be0a582f10e420b2c19282d905a20e641c682b702ba227444b88ab0d660df469881a9114612942fc81e70656224c16084af114a0a4c0e988a70a0e041c09742c188460b6c15c88a50526229a0d4c2f10e4212d422d414b82c2030c16b82cd0352052c50680cb142a12cc07441a985ae05840618d568297058425e40e78242040c01580270052025c04c815d00ea001400380250296039c44888b900ee050403c88b1117a06a458180c30dc20b0414284af06ab230406588b503363262160c3410846058428e84b50af2150c46080cb116a0da41d0822b030232420d4c0c3116606a435686b90d76286457e88c6835322cc45c816101861b840d488bf050a126425784bb1182231c06582c10bf222d40e983690a1223241a483a10b8608442be82b3069717941554285917e108c15c82db11860a4c46041a9917212d445c842302c214742bc85431182032c45a83691af60e84115878c829704840b08103018600ac013809702ba01d40028007004a039c0a5889d00ee050403c88df122a08b40d48341050a0e841b488fb0643032c48c83b5032e008a15ec16102590a1635e891d0d7224841c5828511a216a458742678bca095a0d4c22d02c223cc39181a907421ab435c86bb12422bf448f41a986760d2449086b103521c4a0a5c025000e000c0028099012e009c01581030242039c0b0814b01860574049807504ce0d041908141028601e415e84990ae212bc25d84b5069608b436483a106e20d8c1b4863706b20d544818939122226bc3a589350e3e307a1aac37106d218dc49f80cb08ae242c483871f0c32307a1a5c077018601d41a58640857b01e40a1814102ba01d41aa8b0305790d6648080cb12650af6116834102c2030c1d0837106c60da42c6893f06b2127c498890f11fe24b430d82bd0e0a249c252874b1256145c29d85790852249428384bf8ab613f43d943598682058411683a106e20d8c1b4858d127e1b2421182b906b2115c4818937127224444998935094a26bc3a5445781962404149890486b30d040b0851d022604b21aac077018601d432082db0697239c065845706490c861a0816102ba01d4190822d0d8a22641a58571095e12ec1d088a511560dc430e8c9286971b1444c834b1142127c452858d115618741aa8899114a22ac30e822d068205841d0837119250d2e362889906961ab435b86bb0d7a22bc45588a90a6a0d6430d87c91cdd0d2e3628899045a0d040b083a106960dc41b188af113614d4366858d1156186c38288a3094a12fc3a588a70a2e1d223a5c6af09fe19741bac55b06ea1a72382c34102c21474659812d184614ec08946cd8682058411683a106e222bc3628899114a187c2c68c92897f14d43578429113e141c23cc55b1cde0dd66b087ae8643057404980750c820c842b884af097612d445288ab11461acc14988a7097e115c45588a51132187423c8374897f0d040b08deb07410dd631b8375020e346223cc2650d4e307a190c32108af0ec40cc802286430b6c45288990b1a22ac30e832106ab1adc31b8b128643226416d88a50b1a22ac30e86b30846058415c88a70526228c28e85790a92324a15cc1610e95099e0128007000a026404b80270056040c09080e70186057403a84bf0282050c03c835504ce12642b884af097612d423c86c90d8a08b40b086cd120624dc49982b90d6617e41be81e712220c8422b46cd8196241c48086b3058217e414981d3120a141c38f88fc8d93030c49486c50d9911e606186c884cf08b4061870508f2108c2c6849f0d8a05841338903126e1acc1be891106760d8c1d086b70c6e24e430d8b1284cf) (ReplayFast.packedGroup 6 0x1b8e13e82568dbf11ac36dc3ad0d5b00043b887f30d851a4e3f988068c172e6c0c9460194e2196453945d388d60eb22e1c6b9008e28ec32b8a3c807f197432d803e8b57259c02a884e894b0fa40f184999876073222dc85910de01f441f443380f201ec4e44417824621aa1dfc08500023844377434982b202c416180e4864b18042be42cd9be60722162c433047a02a2160c3490d290ae621485130af104c635a85d2824b182c28d869281db1ae416a86070ca5029e0b08130810f0cd4345404989321c92022c2c70956156c25280e0807f0114007803f0d721adc35d8a79073e15d42b8856b073a0e4c02480ab10fa057405380c3064a250416384ab010e1f9c38580e108d204c416040a78d6e1ae42ba839d073e0124055887d0ae20e640768941014e299c0188a94814f15d42b883c500360112043c6b70d7215d41ce839f009202ac43e82cd02ba011403a86f505721b82024c045001e1ae435b803f0ae215ac2348a6f073e0e6407789410092269c0588b02809300fc35b86b90ae215ac2348a6f0d7629e416285f914720124022804d0aea006c1e28a67024a029c513887d00ca021a162c6b70d720e7c1cc857101de250401f804515462c4406f8017165d05460a88190858329bc05889a6809300fc35c86b7073e15c42b58399072609ec077804908d228e44a08b11016e29ba15cc04d0d721adc2ba856b05720fdc4d3805514d1050616281a6814f1adc35c839f073215c407789410d7629e416684ab083e08a40ae803101460efc37d876f0ef5021e35b86b914d200fc16685ab08b5012601f86b90d6e1aec53c85710ad60e641c9827b08d228e42fc8a6e808b012405383b10c36029c1d882cd0d6e1ae4043887d083e08a40ae86bb14f21ab41cf85710ac60e2c0128011008a010c0a98a1b1282282416284ab0ba61f3c3e887e90e1a190c07186170db5029e35b86bd014e088c2e1814084471adc35e85cc814f1ae435b8a6d014e021c43e86bd073e15c42b18399071603b40a98941141201e4541802f0b9a17dc50d40a7859a105c35b86b9010e21f4114815d0d5a0e7c2b1838b004a00440a98a0900f2174c05087d301131ee437c4087873e15d41ce8e0e807f1ae435b86bb14f20b3435685ef0582250416384ab0c8a1f943f387cd010e00fc43e82290dbd021e053804d0d721adc35d8a790bde0b044a082c70d5a12ac32287e50fce1f3437a815b059a01d4370887d010e02245198a6d0446105c2e946e18452107c04f40a7859a1adc35c80a710fa08a435686bb14f217bc1608941058e12ac32287e50fce1f3436fc41f0ba51b6e063849514ed1b662d186cc8daf1af435d85750ac610441d8858e8d9b17642be46c98d9226944cb80f912bd1b2636489e901ea2982364c0f701e6280a362c2ed0399049e0ad850f015e049a337c5e50c6519063e887368c3b1f9c38543b58ece0e02166c6b70d7a0b3401f80870112173201fc6bb0d7a15d41cf839d0152010401f8596859b1af435d82cd076a01142c741038d7a1adc2ba81030b990ed602486b70d7a0b0449e887b076a186e2b88575078917de35e86b7073a0e2c0cb821f0b8716742e343b58d7a1adc35d8563073e0e2c00f801b02a628141da858f14ea0ec40638a6b00f22b3a2abc15b01ca028c284c70b0fce1bd21dac6bd0d6e15d41cf839d076a00541d98a6b0152299443d803100f22a0a27ec8090eb512f63dc870e824f0cd409344a58e161f9c3d9449f8db61bda24cc6df0f55116e35c86b717b21aec53c85f714dd115e3f987d887d710ec715824486fb1cbc70b824486b32efc5e8847317b50d562bd860c86671af435d85750ae20cae1e2858e814f0e742ba839f0156003c05342f18dbe1bea16dc59d1bdd0b3635e86bb0b21089e36d87ce825b059c13d41258d7a1aec0bd8596808f011c024c6bd0d76163a023c047004a15c42ba83c50d6e1af452386b9149a012451f85a7008e00942b1839f073a0e641c9838b0036007c1d981530aae2cac52189d5018e242a024cbaf008e009435b86bd148e1ae452685750ae215ac2d4804914420b6c43283f7009a01a44c1812d14820b341138124859b011c01286b70d76292c2b8839f073212ac17841258d721adc52683350a1e1af4523841f0452057435d8a4b0d5a0e7c092412d8d721adc52683350a1e1af4523841f0452057435d8a4b0d5a0e7c2f984a5024b19143f187e50dae1b6438e86f50f66049404f855b01e204f403a80e713a9011e35b86bb14961af452386b9149a15d42b8856b073e0e645d785a90b4e288451f8049008e0fdc026806700d221944c1815d0452143c19a832b0de61b5c38e8125024e04b4255890b064a004407540498d6e1aec5258571073e0e64163804905e1011e35b86bb1496290425286b9149a17cc35e8a47175e169c51f85a914421ab41ce83930c8a1f9436c86f5008e0b6c55188650452185419582cd03f5011e35b86bb1496290425286b9149a17cc35686450fca1b6437a86bd148e2ebc2d38a3f0b5228842ba856b008e0fdc195c04d00ce21940ae832a80930b141638a0f0092242a113c5ef08d1011e1138229141e011c43243258ae20e7c1cc80ee825b03c435b86bb14961af452386b9149a1ab42ba85710ad60e7c1c98469025a17bc4c18645064a045c3f285a90b4e1b645108a3f0dea)))) (q (q (ReplayFast.packedGroup 6 0xd0c34b47f7859e194a3fac1cd0fe715ac12342b58b323922158c2b5070a0ac23f7c2e71c791f9e0068c9a8fcb35c41028c748fc7179c22547dd800a09423edc0211a9111f61e8847d0879188e34c86228fb304340b0812b0af11dce26687728de31bc43a047d183ce10ea33ac01f199519ce33a857b0ce51f3e2cc85810afe15f42ed8d508f9b006c00f8c568f930a540c947c78f26323c06947c1851a170a3bfc77f07591efe10281928f7b37d40e542d98b26163c16c84b10ca51eee2c08d2e8f73001c5fc46e385ba1b8a3dbc0090d9d0a462f482908f6b08140e547b3833e060217fc2ff0d1d1ec636781fd0e82072a3d7c3ab1c8610ea3d6c0df000a1eae0688e5304a11e9e367875304891e8e361878507991e7e00286c28d4b0be412a42ff85fe1e7a347c5db0b3219e433b86a50d1e0e823cfc30b07411e663f183210d111e5e1b581528f1700143674781812a017a3bfc3f90c461a642e7477387a211f43ae4707899a1c1c3ae4771868e1a5a3b7c1fd03951db604a80030d8e1bac02f476b85ce1da612381cd0ecb09640ee81848ec7166472646938dba203a2fdc6930d7102d605d80b5048a17ec068476187d20f323afc74b0f091d76266843e8eab0ffc1d6415b8c4610fc34c84c10cf101160ad8044808f389c0234349894e0d22043c6b1010d191635986448c871acc321469d8d5e1a7234fc6af0d3d1a6e357869a813b057404e40a382ba028a04fc15d013d03960ad80e481c3056c07040e382b6038a344c6b10d111a36358868c8d171ac434547518ede1d7a361c7610d851d2e3b087548e131d8438447018ec21c0238cc7ad0e311b9e3d686e68e871f443c547258fce1c9239bc7e70f451cd63f3879e8e6720243d347178f8e1c5a37fc7c70dfd1bae3ed86ea8dcb1fcc37245858f821612395c7bf0b091c963de85848ab71eec2ad47238f6a156a37cc7b30ab51bbe3d8855a8da71ebc2ad43818ed60e0235fc7690701000635f80008d871b4c00046b98d8600020a2c157028902860ae80a0824b1ae409242c18d720b02370c15d0dc10486168812084ef0b4413b40ab82ca02aa054c1650151054e0af8152829f057c0a740ef82c603ba074c16301d103ae0b180ea8d2f1ae434b46538d76194a0a6c15f02991aae35b86aa8d2b1ae434a46918d721a42162c16505891b2e01f8b888c371f9c39a4619849215ac0e646158702156c660876c8c031d8c1c045f987021dbc3b645c38492073c2b5c7810ea110e61e8847d087d0d6623984cb1c890cce0fe81da85b717742be42938d7a1aec0d9c59103660cca130c5a11c910946365800081070254041403f85b6167401f82610d9a0942130c59d0d6e1af42e383f90b9207f401f8df70d9a37ea073cdfd0e99011e35d86b70ae2158c1cc838b0556123c31b403f8b3a0b6c023826105b6011c5b886b70d7a167407385c707f21ae45b9874b075a1dc43f9874d0f260a4c21f843b0982113401f83130ce900fe5b486bb0d722dfc01f824704b218542f6857c8527167416d80470afa177c12842618afa1774128cb750afe2dda023c0e70aea1adc35e859d0b8e158c2e48219082207f41fc82db07320e2c12882ad04c237dc5e28bc717320a340c987310e561eb43f987990e9a011c27585c305ba1dfa023c28d008e1aec35c8bbd1c7a00fc32c843f0c322922130c6b90d6e0c4c3b2867484a31adc35e859d0b92039c2e3856303fa0fe435d85710e460c340ec85910afa37dc0cf85df0bd62f145e38bc1177a12340c787310e661eb43b087990fbe0984128827d052615fc1ac42938d72180431084c1087217e42f98a3684c305ec2c18b5681cf1adc35e859d0b8e158c2e481fd07f20b6c35d86b90ad60e4c1c580e70c36389c366826116d22cf45b98b770afa178418c8b7f09ea1bba130c6bb0d7215ac2b18261052613d46fb8bc717322d045e08bbd0ddf0bac2678a5d1c6e297a30dc6b70d7a16742e482190b8e07f41fc82db0d761be456c8b71167a163c1dc83a90ee61f6c3778085026a2c64008861a8df3039c35b86bd0b3a17240fe85c707f237dc13086f88e3b133c21e470b84fa11ac30546f9978a2f1c5cc870b1681039e2ce80e70bd615f2378c7ad0de10e7e23d83ac81cf1aec35b85710ac6039c2f28df90c65039e2ba86b70d7a16742e385c904321c8c1cf80e703fa0fe416d86bb0ae21c9437c801106551be62b88563091a15ac27a86f90e3a2f545f08b33168a04d43ae472595c22b4c5738af31ca22bba391c6b90d6e17a43a1471d8df20e641c582b30ae2158c24787250e461c745bf472596822c94392813513a11c8e30587370e451e36267843e8d8f1b1c000478989d60f8a3bdc7c70fb91d9e3e387f68ecb13bc130475d899e27da3adc07b00fa210a3a5c74b16f51d5e1028e048e972dc42398b728e9337f439d4743861e19c239bc295164e394458a472596e20a54592472396fe0a5459b45c38b8600fc35c80470b86196452246018d721adc300803f14b2195c52b472189961c7e70983d08e3b2dcc7288b3c8e2713441e846018d721adc3008a548e23064c387c6cf0e611c2e14682eb0efd1be637c870f17891be638586f88e1f2ef423b8b248e1711cc23d8b268e0b00040e7873d0d8d1bee23a86da8df32f5423a8b328def19943fa843e8de71d0c33287610ff1) (q (ReplayFast.packedGroup 6 0x5542fc87d502ca125c434466f82be278429c81631226059443486af02aa0b0c1638a1114ba162452d841f0b1a04c452787d309521b72050c0a1093e1afa32ec15f02c2197432c866e8caf057c0b086570bef17dc4f34a1585920aca115c22b03f5284e28b82bc85a70bdc12a40ef85a612e40774a0f973a01fa506c7630d55282e2d183de941301a449040ab846a02aa502c59d0432076a042c085039d1c563c684cf0e29280e1f0842107c50fd628983f493d70c3448549e9842a083418e49d584aa0b2412b423386c20614119818293a30c141508256939f15dc2b683f3138b05940b0806c93830b7412349b388ee38b24d7c0db003e12324d5c475051638b24d4c3b9134f067c2ca49a582ca057c10c840d0121265e5a785811755260e5508581151525a61cb839107360e2445484eb1561259e323860e92c7178c2be495f82ca057c0b0809107a601b24a0c61d076924fe19a8688927b191c2ca493b80ee2b522ffc10b0a2e029a16ac5910b2612ec16a85ff0ca6179413c450987fe1b6a24bc229083e04c2249c2c70956038c28480a083eb125c2af849283e707cc0fa831c824b0d0c09249398b3610341ef493788ea10ea498c4310151145628a8694924707a40f681ad03a206741b0818305920c7235ec1ef03ae076435e89228ff7147c3fd492f8a7e19ac355492d8b460dc41b381da9257168c1b4836103b524a633986790bb61a5a3fdc7fb0d2a0cf40ec492383de238c48d8923030911f6265847c91ab2354344492583b2075c0c0818505a20cdc4924923866e248a493c59d03ad24961b18923845a0c72490c521014d247e28e80a685a306141688180837306e40c0491d8372060a48dc1ef11c60b440c24919895a125248bc181067e060a48ac1ad03012446265843e807b037c01e4439899610e2487c1db0672075a486c20b046e075a17ec59d0b9d0b2e17e81d8820f0cec08382bc84670b2c11948fd83b608cc0eb454d8a8e054a2a5c59d0426152c2a68365003a054a2a6c59d11f9152e2a5854d0b9d242e2d181d8846708cc19c831c921306b42ca4701887a1c043cd43af875e1042483c15f02c20c34085490188ea3912452c317021520860b2815f02c624a44108079114923fe2f5844691fb084c0ed48fb8a8e053247cc0d3075a1c243bc48f78a860c7a47ac5e904a9053e1b285410212053a479c5e904a523c614588c691df18ac3fb48db8916178c22348d98a8a0db431786aa8ff70d1c34a47d98b7215f236bc6950b321b2e72686968c07180c1a1857d0b321a5235ec1d706c6076235bc5690ace157400c8021092a123c2f1868f0af2145c28e84488d1f144c28c84488af301c40368235015115c62cd83f107bd00fe01f87fa85ff00fc17f43a1807e1a3a1c1c03f0fb10ae601f82b8863f00fc2bc431d807e0e82149c31d07060c7a023c59f173d00fe01f80470ae215ec35e86b70b92236c46c8292876313041fc83e2807f0ec401f46bb89820822337c8ed140117de07a899483931ecc0e445b1900e09222baca2d145e195c51545718afa166c023437f86fe04c22b1c3d70af9102e1fc83a88763011c2cd88d8873b102c1f1439983c6072a1bac53906be0dd2066c7dd1ca603321c9c53906be18521c5c5e11bd10d2e276810c8657288c4b480f3137d088e4a289c101ee26f20d9c5a1062607620a5c4d30e7a07342d8866282070bb40e740478d7a1aec1ce839907260e2c0a58047020600fc0d98b6482071af435d859100361af435b86d70bee1732023c6bd0d7616442c7804700360ec42fb8222808f1af435d858f077216440cf8187029600fc3658103002e2c741958b8f008e0d2c337846b04fa0542195c47b052a0542081c6bb0d7a16442ba8563082217dc081414b8d7a1aec2ba85710296006c007832a8297070c35e86b711de052c36b85cc91df070c35e86bb073a0e2c081821f032e1642466c5a111990d2e35d86b707320e2c31b834b0c6123b652f80f31345170e17485c28de313ac1f040858de20212475c9df139e032444d48e98d0e1852472c46b075519be35d86b70cdd238e0f7818091c30a3430548df80061b4246ec19f1131236e35e86b7073a0e2c10f840d0b8d236635e86b70812171a379c6f3039d235619086ee91a338343a048cd8626076a464c30d03b5231e3878190918b000c367480d849606121bfc227101905760ae87230df2127c30e80a106fe0392460c51109ed22fe25a84ad076d179e2f384ed08911ab635683a8917b0ee42c947c185ce1f0245dc4770f5922e6190871a916b071412348b38982045408848b18da20732451c1e30012228a457c4ed0fc522b6054806e91570a3c12447b383ba1eca07ec2510e2e03f23fdc33f04560e82338c6790ce214543fd48a9958e2b141d0456b800a1ae20c6c56b033e0632397c28d048906360c6872d0e5e1cf470b81cb0eca0912451c6d1039522862bf8c46913f0fa4619489d87d230b2352c5e904da1a922b5c183030209640ee82450ad6072a435c47b10d5226612c8182912f09bc0c1489384fa0642445c1dd0301221e23b829501a5220e23983aa90fb15fc6e7487b8afe35d21eac3d50d3d21be23b886b852a1eb2432c26f04a521660dd82710305213e23b884e80bf078c02f484f851e1eb2404c27d04a5201e70b82508ffb2fd40028c908ff7) (ReplayFast.packedGroup 6 0xbbe0b1891302c2263c0b2886902aa0e0413b858d149d09de25e8089095214ca057c5ef0c0a23b42878688814305944348225045228442c48a5a813b026c0b2815f02aa058425f809d01e60c9c42280a10aa215642aa84a7094212a425589f513ee27bc4ff80af01da1b2413b82ef0bf2089411489b70b1627f2177c15f058616344db42778ae60e5c0af8811100a1a7430b86530bde181417740ed8ae615941cb83890c4e03965068652815f057c0b0834d06a6274c2d286c88143057c04e80f302ca211419384bf01360e5c0aa8161072203b44db802f044a0b0c13b86c9014227f435a841f06ee0d344e985a513fe03942ab80a3015e1bd44e6846f0c3619140a085ef025903961618225005e057c0b08391073601340298117044603940fd870d02ce19040a0437785860894017838108fe022426240a182ca057c42281550b7616f44f9809113921064219834f14f6028213bc4bf058605940af80f3108a0894017832702aa1abc1a9847f0bf20e0408b88110112028c2a9869e81db057c04e80f302ca211425f809b02aa05841c8856d093e09dc1bb82bb058e0afc4e989ff139a16244fe841f0b4a1b2407686170c5627dc298869d101e1b742ba82278c0e1a5a076c15f01e6059442283270ae603b43fb8575140217bc3448801044e125a2d2c5730aca0e243148a0d0fed09de04e80f302be026c0b08277069e0d341a989c913a61b240ca85bd13fa16e450085c10b4a18062b2839707121aac15685e90ced169635185a517b916e61c8856d0d2a14d60ae869684ef0274079849f02ca057c422809b02aa05841c8856d04ee088411489c913fa16e42c585bf0b7a27bc4f986c91252107429a86950d3e15d43494277813a03cc24f816502be211419384bf02aa0ed41c0861d011214cc4f782770b1a27fa177c689140109de04e80f302be12fc0b2884502aa127c19383b50c3a0e04044853313de162c4fe86010e5217e440287ed072215b413b86970bde191213bc09d064e03cc04d815f02c20e441cd85751402021c34485f50b5217bc4e6822304ee05ec11f81f703860bba299c031083a132607284c5822e028a24fc15f0d6a1acc4fe858913fd11fe01782251282039204ec161013a268c1a8c56d07221b5a0aec5650712199c3668a0c813b057c0b0895706a2059441a84bf0cf60ca404e89a1058e12ac0ae867308fe088411489770b7a267a23fc67b09560b1c3588161072e05541c885f90fda19142f785f512f6166433b85e904f105760b0815f013615941c48bdd02ba1aac364815f02c2255c29c86b102ca20d40aa847f133e08a420f85f90c2a1fb4342864488ff057c0b089570a721ac40b2883502aa1a7c405880f102211bc2fc864504421a144bb86dd0b7e10644cd415d8d6205840b288350136057c0aa86170c861f843f68d610bf208841148977133e16f434d86c8813b19ec25f809d0ce6026c0b08165106a057c4ab80cb154e00c401789990b1a2592065c00f00222bc409a8b348193012c0178aa6813b19ec2b98565072e0e2404e86ab0ca616642ed8676813b057c0b08957097e026c0b186290c4e260406d80c50d462cd204dc56502be05841c481630caa0274355815d0c4a18a431380db013611fc17684bf019203cc4ce89810196127a064c15f02c6036c4e989f70192127e3e18b1a88ff057c0b180db0ada0e4432a869513c2297c52a8a3b01962ca433e86471659026e32a856507121aac30b856d07221a540af815502c6131426784c9093e13f42fb86b1013603d429988eb13be1284071c6f90e6e11fa04dc6b102be058c06d816502aa05844a5882f12fa263406282bb06ae128423f8b290f4a1e8434182d70c021b4c04d80e2893f057c0b0865c82bb02742b683910caa1a540af816102ba127c32ec0f901ee196c4ae449f8caa15941c486ab0c2e05940b0862f093e14cc07a882f083e10644c885bb1311127e24f84fc8caf05940af883b0452278a317c15f02c2279407a89928bef057c0b085f68a6705940af883b083e10644f185bb13b513f60af816102c6221407a889a893f13242628155093d0a5e370811701c1057632a85650712027435586170ada0e4434a815f02c2057417582e105ca195c14b89a101e627fa14bc4bf0c2e05940aa81610d660b1c25586430fc21fa43f684fd044e17e432e849f0cde03cc29b8533027220d44cd899d052e08842e2862f12d919be0b2815f108a125c11089fd0b7a272232ec16502be19740798845092e10644fe85bb13e519760b28161106a125c20c899f0b76266a32bc2ed0ada0e4432a869502be05842ba89a30cfe1a045eb8b8d0be31674366457581e6143c50044bf82be05840b188a701e6223a24fc6b3058e12ac25f415d82ca057c0aa816102c627844348a5f131e244c52e86b10a1e0b1c25586430fd21fac113849714b616ec528853708321b7204ec56d0722195434a816502be05540b081630d921abc32e865713c221a452f898f122614e428785f1045208941108a5b142215d42c4858b0b7e29745278a51095600c420e80790e46057424f8117013917c60b0898f0ada0e4432a869514be143c19a815f13c214e41af81631226059443486af02aa19bc2fc87ed0d7e296c2f88a5d0b0e293c20e84a90c2917c62b683910caa1a5452f8163122612ac2f886448d7f))) (q (q (ReplayFast.packedGroup 6 0x57c0b0835112ba0ca428186b102ca209c0b1887f013615cc1cb81550dba200c39c86890bde02744a68031013e256c2c4865300962a9c3518672813f17bc0af81610ae615b42f9846912a502762f7815f02c20d444ae8165104e058c43f83970722161c2c5895b128617d40178225028204b44a4408982be058c0b0887f095212ac4a6858712b5021e013815f008a03e407b816106a2257419486b102ca209c0b1887f013605542a98419083a25444a685bb0b7e161c364894712b60d4c11082c707a9009e022809b02ca057c0aa8161072215b427e8027129620ec051809d0c5e0b1c0438553083e10644f189db0b7616fc36b86c9138617dc1ae8221066a0f52043c04509fa027431784ab058e028c0af8161004e252c28281651076026c0aa80890d9214ac36e855b101e0bc416b80870d3e0de429980e113ae00bc2c589b08113028c02284fd013a18bc255815f02c2009c4a5850502aa02842ad82f102ca20ec04489db023a16f44e1822100f6047c04f411d82be009c051804509fa027431784ab02c2252c282815501421b743e989e30cae04c2070c2d705e21322057c62d0af90286013815f008a14a44ed80898b76021e013865702be278c02284fd013a18bc25582c702c2252c28281651076026c1a884970bee1f4c3e5833501120c8407080870bde17d42d385a9139627640578222813b028c0af8027008a058408e809d0142149c29589df01da1b22051c15f004e026c0b083910ada1abc3588a7d0d9214d44f3409d82be009c02284fd0952275c08f85870cae057c4f1811d02ca20ec2c689b1005e028c044809c823f057c0b2883b02c2252c2bb856d009a01541fb89d8823b057c0b2883b083e10744f1858713ad0286022815f02c2009c4a5850502ca20ec27e81550dba1bbc2ad88031cd61e7417882d70142278c2c485871362275c11282c30a650286022815f02c2009c4a5850502ca20ec27e809b072215dc2b68229014217bc34b85f7010e169c2d489d9044602bc4e58127019701341fb40af82be059441d8397072202bc02680a3005e09ec0bd89b0815f15dc2b683f68143057c0b0894b072215b449f89e70d2e18144ee80b108b9009e02284fd02ca057c0aa8161072215b407a852d105e028436486af015e264420f80270d2a1a5c49485ef0b3e032c31786050c0e262c4bc84ff094e02dc3778b070f3a133422c40cb82c2011407a80af0a5a057c05086c90d5e15b41c880270d2e17bc34a89290b3e13f416384ab02ca05844178991083e05542bb856d0c8a1fac36e850107e6261a013c16502c2011407a882f015e264420f822902be028436486af004e14b427e809b02aa17dc339850317ba032c31782c70956185436e86870fd61912065c16502c220bc0658aa7006200bc4c2858d12c103261bf869e815f057c0b080a10d921abc0138165008a03d4417852d09fa026c0b183510d3e17dc339880b101e20442818bdd08de02bc31785890b0e03244b040af82ca05844178155058e12ac32286dd0d0e10642fc8989044216fc4b740a1804e05940b0804501ea20bc296809b0ae60e5c0af8155014226442de85bb0b6a0d444b78989012202bc2fb822100ee10645748af10d621a8c3b18aed0ca62bac317863d0c7e23a2050c161008a03d427e809b0ae615941cb815f0712058c050862f0b4a03b44be80db018a2cd435180e4814305940b080f5105e107c11486b50a5a13f40aa84ab014205842818351132902be0b083910ada140c27f899513160c9434b40a18dba02763e98130804f05940b0804501ea20bc27e809b02be0de41af813b026e0d6c1ab86c912de25f42de85a5132218bc20f8493005e009c36789610e6216e40ca818b16fa17043518600808b057c0b0809d13c2011452d80a106be0d6c36485bd145502860b0809d131e057c4f0804514b60d4447683350a1e058c48980a114ba12ac16380af02ca21a404d8155023a1b2429c869f101e204436e85f90832088452885bf145504760b2886902be27840aa85bd0b7628ac52882210a6e106430a40e18f321912022c163013a244c0508a5d09560b1c0578161131e0594434815f13c205541c8856d073608a420f804511da1a5434b85db023e038419683310232047451a8a250aae00bc508817b1bd207da08fc15f13c205841af815d0d91038609c841f045218541c0811b023e022425e86e1026a038209cc2290271011611484ab058e0cd40228139827e04f409c8381011212f414b4045866a143c20f822909560b1c30a855b027604dc17886e1022e0112050c0af013a058c4898161131e0594434815f13c2026c2b9839702aa0e442b6822701420b0c15d82bf142228ec51a85890b4a296c364841f0a72069c34b86530b1a23b430b8a4f0a1e12a41ba41a782c6244c0b0898f02be27840aa85ef0c12181c52988ed0a16129c46a40af813a057c4f0809b02c20e442b686af0d6229f436488ed0cce1b2a050c09d064e089c0508163122605844c7816510d2057c4f0809b02aa0e442b6839b07021c6c1da8089097a09dc190861b149e0bbc508802f0692294c057869711da161c2878087034e296c0b3841f0b52028c512804d03f50bbe04e8327044e0284177432782be27840b0835f06ae1b242d28a3a844f058404e898f02be27841c8856d065a0cd451a822711d9) (ReplayFast.packedGroup 6 0xccc1bc47818b46075a3b5c2690536197a0bfc26f02fd03be46d848b054a047c00880ef01b504b63b5812c8edf065450a815c8ed713d42898a0a8ea3042c39cc36b04ad1cde0f6826d0309197e2f58252857b147415e45bd86020c3c35544ad8bbe09bc129823304a9066e2ee8448832f191c2ec819b032e18cc2de8086817f037c00280be86f312b41bc460f8996197a167c2c9059e183a041c7450105062e0c581dd033e05fa39ac8f111ba14da301c7310ea6180c0c943dd88460f7201ec00500790d462ce8350868b178c1a243d585ba044a177c2ef09ce0f5215cc3c305711ca616e813302251c6e26081128e1b08142a942ef87aa137c177467b830a19ec0c046f5840a050a107c20f06391bbe21784af07891b8617e88aa8daf06f40c146cb851a1efa364c4cd08e6141235fc5a10ae91af6138891c8d77037406d467f979a090639782411c79199e6fe8df1075219fc0c743e18b3e0f82249c59f0925188614a87be859b18841dc863b0b29090612c82410ccd07261668259048e1d343a78df10e7a07240c742cd830606140cf81dd059a063a35bc4ad0c691ad635786b10cc11806145860085e30bc421f469f8b361b3234ec5d912cd1a6e0de888a8aab113470b8767048e15543314697851e26ca349c5e51cbd1a2623b82648d0f2bfc21d46858bbe15f2341c1fd02051a0640387ee8cff067c45e467b84b2067c70d467785ba38f2337c4770fa1199e71781828cbb167c726465781be034230dc6cf0e621d4c30d464589e6009a2dfc2e90b7d190e0d68182820304d408045b1851616c2320c2e90b6118fe26582e917bd18f617485508c5f1e7c3cd42d7871215b41c8831905ad18b61768e4e8c5704d4309c61304a1189613e80da8c3b133c175852b826a14ac128461b8322237439746139ca6034a2b4c59f07c50f762b48561085213d41ee46119a72176469b46058bb21812303c59f1cb1181632386108c0709240fe82dd034d15663ca85590f3518060c888dd048917de0f781848beb191c31845f38b42076a2e1c2050b85170626883ce8b7f1e2c2dcc7410ea61da22d4c647030a04ee308813b0c1d169e2f48de88b2f0a540c8458d8b3a1af22bac6bd03de0ed22adc2730309156639e874b0ed5155633d85548aaf167c724455584b2184a2a9c28b0e2115463688e4e8a7b0b74124453785161e9a29ac263048914ce0f081ca894f129c124453183ba1dba1f0c4ef07c111be367846e8a571c5c08043d587c60f541f0452986d2087a191c7310ea60c8a291c2eb1b31146e22a843c8a1f0ffc38f450587fe382227ec30903b50bce17481ce8143028417944c5898a30aa27dc1e3039913e61fc85d289931a8c33c44c580160024648447f8d9e0b9c23f44bf8012327225ecc45001232ba255cc4b001232d2254c455126d02065af8080894f040438c8752894311ec14788f8893f00346524497996200346a84085826a0212249c4ef07c511fe3a081cc88df1d043da44699b22346c1738dae88cf130471a446585ce073222ec7790f360cb222cc263017d10ce117831c883f001c0068be8883b11d41d6441988ea392c49b44078aba159c247440380d601bc29082bc85df0bbc18f840307bd100620483de87df0f8c1ef853b0a2613d21eac40705dd0ed60b0816500d50dfe1a0833f06fe0e3c1a0833f015201aa1d8c4ad08d10e860d8819c858f0cfc19b890a82af055c1634393885a0fca1c0c67d0cc50dfe038842d00d50bbe1f782ee86f30f8c50188f686ef15742af846886eb15a42b78468829b15040a64357888e0d5c22542bb80260aea1aec22f01510d5e288846886a71754214859686a3084c487434f882214f42a1827a86932bfc06843458546094a19ac2dd02b90cce288851907c10cb61d683b1087d0c9e2668e14864b119c2b3846486470924190c19305fb0b7419942f187f21aea09bc1f1026d0bbe1f8831e85af13d401342cb88ea1f420f5c1eb041e075a163c6af07250b0e01383a08583000c3c042bf8b32396215dc01d0d6d0a5e287893e84f717ac22542778bc62742114c5e10801089e10982fc844b0c3408942238b460f82110c345141107ee25888ee83ef0d9c49741a78b46076a0cac5eb04ad05762f582548283148c160413f898211ac225413d8bbe219209dc3470273146c34a41378b420b2a098c387072a0aaa096c4fb0aba13e2093c47b0755047e2f282a504a504762ef861081f31cd422e40f788e6133413240ed9c4a1bf400040e18b8a19ca064ce030301028e0b2816110aa01544b540a18ea2201204fc5e30fe1027620686c0813706f40c0402782be05840878027167d0226323858e810f191c2c8404588e62382013c16502be058404d8045004e03e407b8827010e2564114841f011202743648353019102760448161008a009c07c816502be03dc413808712b2107c35a8155072215b404e84970fa61b7428184ff12ba254c34a86970cce0c9204ec16102be058c43f84a109562554076895a81130584022802701ee03e40af83910ada0224194832312ba252430186968113009c02280f901ee057c0b0852b0d9214a44a885c5128e0d3c0b1887f0a4e2554076895b058e0594413808712b2107c11481551cd1021e022802701ee03e40af8161010e14ac29486c90b762542043c045004e03e407b8089010e)) (q (ReplayFast.packedGroup 6 0x13a418d8257038a004406c8124838b07141308079003a0d3c27485eb09d60e241c8831b04ae0e6c10f8ad716c62cec5be82ed01b20fd222dc6d102050fd60b2815f1452277c03b8866838b098400e834f00f2057c077846b00222dac092c4eb07120e44274831b02ba23fc09285650d560e6c10f8b830bd613ac1c4839109d20c6c12b827d15ba13ac27482050f7e1cc4396873d038a393c1fa845b118a2a9a22dc16505da2a2404a885d0cb2217a1fac4e9086a25a40818aca80f3058c0af826100f211ac00f80db054a0fd45d3444395da11cc56f43f5976e11cc5d141c59c0a0ed203cc261003a0d3c0b185730aca057c03c827d135e00441cd8389043e071456e43d980061b0a03cc261069e1e3c03c41c587ea17940e283d90af907161c8839b0e8e158c0fc81c487eb05842bb857907ae37b203cc39b0712007410f834f0ae615940b2815f02c215dc0b189af00f201b400883d3003e03645c18b6b15ba2a4c1e28821040a048c018885a80f3215403c43cb8cda2af203cc1630ae615940af89af07360e2400e821f069e05940b0807915ae2adc1e583d30022036454680951066214c02d8870879700740b2815f0022036454683cb012a1d6c439407982c615cc2b2815f00f226ba0e2c16502be0584426845b038a28740298970838b01dc03d89f080f30e6c1c48261003a087c1a7816502be058400f801101b201e456d8ab9151e0f2c04a875b1066214c439805b07a621c203cc16500f22b7c5548a8107960fd442981c503be219c4068ad487eb058c1fa88d7006200bc0a843f582c207140ef805315aa20344c643cb82ca05844ba885b00a6287a03cc16502be05841028975138e216c50f807900a6182c560434f84c215940af81610ada0d3c27981d309e10d3e00b82611076007c1e58577069e0e6c1c4801d043e2b8c2bb8011076a2a6456183f510a10f2e00f883b04c20074260839702ca057c1c8857707360e240b18443170e2d9400b834f043e2b6c1ff86250796119c3be846b1bfa37c406d83a904fa00440c88a8f006600d440f462582ca05841f2884d00e62ae2221c017003e098441d801d098215dc1cd8389069e087c56e844316de00441da8a8d156e000c2874443803e13040b28161040a110c31283cf07ca21340398ac08c4b1df43c28df11c3a1efc727827d05ba0652221c4c107fe0f44312877c85af21a4727426184c22e4a156c391071213a401388450629098636c826105ae057c0b182ad01b6110c42b47c1840a1f0242bc23f0afa166c2ce8856855b007416b801f0aee15cc00883c5047e0e5c1c480d9055a178c1ab86cd0c8e02242da86308db30ad416b426185ae08fc1c88389004e191418a8261063119b60018a928c8b057c0b0810c88cf0ffc3aa8e0707950b5e5d3866d0db20b5c580826308cd0b5e11f82d70716181c322453d84ca1b3c26087530a7a009a452c00504c919b63368bb28db322f41d1823f003a2352336c23f0ae615940af816311a2236c0af81610216043436c866d0d991b660af816111b6043411f85650ada229436c84f091c306840c748db847e15cc2b2815f02c6236c468c8d1135d236e11f82d70c0e390432248d58ae615941cb815f0712058c24682ad01b523461cb8389003a0ab245ec01f1745119e0af816108aa042c08682dd08cd229e4038246914b0b5c0af816107220e2445242d78aca0b5a447caa509162a72445c5b50b1d2216244835690cb16242e6485182ca057c426809508b521360b2815f10a22194415805b107201f4426482b82ca057c0b0882b00fa209a432c15f02c2015c03c805512892146428805510c921460b2816110a2016c4184747872e0e441cd83890e8d206623a847b17a520260d6819c805b0a2c14a8ba0805305940b1802d005220620bdc19f02f620240c847b58f6a21a66f987be90af20f442288568c4b057c0b18dfd1be20eb40c9846b0c4921960af816112e601dc4a8483d8aca0e442b683891079215e2b283910ada0e2418b84f1004d19162b283910ada0e24322485587220e6c0fc484582be05841c883890696229241ec31b09ee009a41dc3910736273c0fc483591a2072a417c56502be05842b6810d02160c4c2784645862a1912407c47504c919ae2d183910712069c2e7866b03ee1d6418c480b8aee15b41f9412382ca057c0914383804e15cc2b2815f072215dc1c48382900b1b4436244178ae615940af83910aee0e241eb859f004e0e0e1c1831a8247048c20b885700fa20f220bc16502be105a401c4c105ba009a400c5e504a51ce61b3831a8d2b06ac1348182823b09bc08e45158bd60d9439c41fb83f61642075c4b301d512e624a835682fb06640be435b8d2214541ad8694896712cc25c844685f30be447a47f7845e1732219c36908651fce0f781d488c307a40dac1b50301019603283f686830d0448f435b88c2066a0a2c35b02891fc600486b888cb0b9c3f984648e0311543808e248fdb0b9c3a0875308ca1fae0b982468fd3000c23747e18bbe09523eac5eb0f5a1f7413e86ff04a6096405f47d38a2214fc18f41af842206bc0ce47cb8b4219e2107c217041d1e963d287cb099a133c6e547cb9ba613446e147a59a36344c2658d108f43167448685c88f3b1e7467e8cfb099633e23cec9ad09a2133c6af479987620de62f584488667) (ReplayFast.packedGroup 6 0x46c0168b67051e2de208dc019072e0e2401982b3023503ce08c8019072e0e2401982b3023e174407981fd1032064c3d68afa823f006408f82dd1409047e1cb838900660acc08f82491741047e0b2816308f622ac431890316ce00bc0c84119803216840198b31162e04640c981fd0ba2076c33b8b1e823300cc00c839707120acc08d811880f301e403b411b8bd20c3c12b411980662cc458b828d163d03ce187819480f3056c367402980ee00a403c8730805300cc591801916de03cc5cb828b072e0e2415585a107162f0c08c81910ea600a436741198dc21f22079c033164600645b785d103fa01e439887c907162f0a03cc78b160901de03b82190ba101de019815f00ee059400c839707120aac03c84c109d22a6400d8a97043202441fc8e0900662a1c235847b04522a9203cc033150e00645468a91051601dc01382dd04921d346fe8df100f2006c54b407982ca057c0c981fd01220fe42e987e280ef00cc5438019151a16841cb838902c62a7403b802705ba0c3c18982ab15222a2414582490e9601e454c801b152e036623a845c80f309243a98e33099a1d7425380c7120901de2608a9d00322a340198a870b42006c54b807705ba0c3c4d58a9080ef00cc543801b152e11d400c8a8d0982076c0fe80770daa064a03bc033150e09f414a828b154a099c5484033806600445494033803a0fd45b58443003e036403c8261120e15940b2815f02c215b40b1811f00ee00cc0d280350346204c40a80f501e6208c40d830f09ea03bc2de88250a720d7c08c8b551cba071208cc6af01b205541de83bb160202c608d81190c2901de012801d00f20e5c0b28161073602c40e08e5d024a01dc00b8151022e2af203bc0d9024a00c400b807682a32aac04a8acc80ef058c0b0815f10fe0d3c03b8adc824b2e8c1cd8261003a0e5c01280b1038201e448385650ada119c1cb8025003a0e6c05881c1024a09842f58079069e1b3c0fe873102f6249a092c26100f2009c187816502c20e6c00e8397004a070472e8907002e03642b28577049e10440a88125074a1b0c3cd878d15e20ffc5e7424f804e098403c85730aca057c0b185a30d2626bc127857c88cf119c2d384f488cf1c3c13085eb00f2241c2b2856d02f606440c7827d03fa065418781d70b4613da058c11f08ce1b3c39885650ada01e4130890702ca057c41b8161105203cc423830f01ea212c27a8163102e064413e80db088221240588b0088cf036403c816502be05840b18031110222442338e5d069e005c03b8aa9022e2b32233c34f002e24ea08fc0d903420e6c130801d072e00940b381c100f2241c2b2816502be05842b68467006220a441b86cf01e603d4423811f1095119e03c8261120e15940af81610ada058c44088910d9e03cc07a88b71186047e18784f70b46047a0a8c5650ada2b942798bc9158a0ffc04a8124823f098403c85730aca057c0b187270e6206440c7827d03fa075c0ee817904b2047c32f89ae81b322f403c816502c2004406c8151091a2a2c72e8466891b003454240d982be058c06c827d01b611ac1d587790d860fd603c815b8006001c002816502c22aac72e8af482a3057c0b180d904fa0fd406d40d9803a03645b5412387f21b7a06cc48d02b6098403c89070aca057c2b6816301b211ac06d801702462b9413d8acd000a1ae46f88193032207f40cf81a10ba22b5427b81830496069a091c48d02b6036423581510ef20ea41fc8025074615cc2bb83c5024607f40c98df10ad62c02278c44d11fd05461308573179a1e7c0c8819f03422c2c2f58af5112e0d5a06cc48d004a0e8c2b9857707561de45e6819301b205441e2816502be21b403b89ec82a3005c3cf8acc81b30eac3bc815101b2123401486c2891b12340088017150112360088a85003a2a34221848d14fe1edc00481170e621ab40c9807b03fa20aa246c07902ca058472e898288cf29fc0048a848887098403c8907167d056e23383a304c2007403c89070ae615940b2815f02c610d424689af04fa005c008815b16762a245688563168611cc4418779179a064c3ad86ac82b7058c0af82610ae60e8c2b28467086a005c4d7827d003a01e4483862502b611cc2218b7909e21ae43568df107f20ffc0c98bcb03fa19ac10444f182ca05840018007159239745ae415b8c4a058c0af82610ae615942338435135e09f400e807907561dd43bc8e310ef62f3427885e90b420c3c2e8815b03fa064c5bc462582c6057c13085730aca119c21a8011135e09f400e8079151a2a9423988830eea1de47188bcd0f1a064c3508aa688cf098403c890702be058c30b82a50bca036c008825708d60c3c23387751c621894544888f0f1a2a9a312c15f04c203bc03c84670ef20e5c0b2816107220e6c1c486250d86000c00388a91cba2d6a312c15f04c2058c15280db08d601e42f28257061e119c3ba8e311bfa1de427886b90ac701e4130890702ca058400180071562397459c44f182ca05843c686c30006001c5658e5d16c1119e130815f054a058c47280da87eb11ac2fd434f8e1e063a092c16502be0584418884101ea21d203cc12500f2009c0af816107220e240868315052220f20e2cb05022e2b02092c079004e057c0b08391071209840868047063501e600b834f04c200740af8391071201e407785eb09d6))))) (q (q (q (ReplayFast.packedGroup 6 0xce4036830903f108f611e87f6856737041748d84855b0d940a9404380862d62155c519085201da02bc42d00ad039631384b10a8a039207cc0f90ffd099e2f184870895098619b836300d9038624988cd09de0c4c070424f852a11ec06842338b3a0762107c2eb114d07ce12f8e1a83a7097c65141d1880a01da0e2cd8908aa32720d1cdcd1baa115465741939a460784683417b871e0e5413c410981de122c02d810904f505962a0854704f5058e0c98e5501a50586186825682bf0bb4379415b8bc2166426441558b0233da0a8c3ff0871009e01384ac8287009c2194123804e083a08fc0270665046e01387d28233009c15c40cb804e0bba063c0270b19031601381f28177009c4f440b9804e08ca056c027124502ae01388fc810b009c492403f804e00fa03cc02705fd01de013831e80db009c18e4067850a17a4188827d0c4619e202dc2a504cd015e03380aa80ab0ffc356405389823852027c6c30ef20e9a019c4cb04c900c61ff83cc805b132c1e7402981be1f7437f80bc804f013c405802d02ca0584013805b005200b2013c02d004e00a608f8abc804f2e0c01680290982009c16e804f00f2057c0b08383082e0f8c1fc80311726074c59f8b01000a2a4c009800f16d62b741028084806300a4260802705ba2e0c01683b503ba073439f8e170ae605841c8856d0712058c11f8315108a2c042318247017202cc05d888c805b15b42bb804f07ee1b1c39e83b5175600a4260802705ba05940b081dd039a2e0c72e80528053013c405802d15ba01540188ba700362e8c02b80330b3e00a415683e3024609ea019c057005a2b740198abd134a0e0a02bc02d15ba00c45d38077167e00cc55e805502ca0584274895f0d721b3c0078bbb03fa37c43a080191526040c5b58b83031e39740d08b4e805b01540188ba700ea015c03b802d006605ec55e405780aa013c1f28e15174901560188ba7009e01b456e8055167e01dc405405580662af403c8135160201d40b2815f02c20e6c1c48163000a00345498b4f1cba004c5c1821f16d608144a380ad112900b601682dd023213a40134031806200ce2b685770196013a018c5770ada013c1f98abd02be058402a802705ba00c456e810d00ae00b2018c055086a01e401985730aca05942bb816300362e8c247847510ee24d40078a93078a00c4531405580aa015c56e806d801e2a4c0028b0080af05940b0805700b739745a7800d1601015e03a83b503ba10d403c80330ae615940af839b0712058c5c18b01000a2a4c009801516d6087c5d1848f040a11d43da89c7018a239a02ac04f07a60f5c2b9816502c215dc4cb8e5d17060ed40ee805515ba11bc3678b6b0e82004c0e581fd0b9e202401085a5078a242202ac7b112bd014e2c08b4e809f05940b0804f00da2af2027c05715ba013c02983e100aa2cfa02bc93900a7015c260816502c2013c0298add005220ec0398abd023e05445d2405782ca0584027805315ba00a441d8073157a047c5c1802705ba056a029c053167e271455e8055823e031c02a4053809e014c0af816103a5014e02780531076015c0278053107600a456e89c5157a01e40af8161167e04d402d894f018f045c580405b974a27140a18abc80ab01e4128871700b5014e4e28abd172605940af816107220e2402a811b170605540298b3f062a0b9c2d5832a80a72e944e28abd00aa046c5c98079023e2eac1f48053018a031c29e8845174d055602a811b02aa2e0a08dc04f00f200a40d98add026a2cfa017c02f00fd015e0af8161069620ba02ac05700a9014e0b0816300a6222207dc2dd0e09014e0b2816311a6014c40e405b826a03ec401805880af05940af816100ae253c029883e80af05940af816100b6015c41340ff89963852051c4d11c290146268852a809f046c028804f1706241c0d18abd023e028c11184c1120e2cfc08f8e1f1601028e59f8bbb0aca05940af856d174a13dc2688027005a1b0c363878506f60f441e780ff07f2016c04881d10145068e08d8b8302f705940b08e5d132d046e0bd811a80ab05940af8161137e251402a883882f7014408f815b8d8e1cf40e6815583c62eaa0a8ce13079e050e1f48baa82332cfc5dd82ed170501462b2856d05ba009c0af8161009e014408584f7167e2eec1768b830bd6397a07ec59b0801016609a80fc80a3009c2b2815f02c215b408584f4809f050c03c8033072e05940b08389172604641558b6b0516054416e85b100da2af40288861009e25fa028c16502c20164028882c8233008408c412587f21c7a08cc16500322b7408c8ba5028605845d183ff0c8a13041e887850d8601b400983ca8233046411184c11416050c27584090249020e04186c6824b01e45d383f90249050e08c80790aca0e442b683890632009c26084f71416069c1fc81fd17262cfc5dd82eb17722b7400c814316d505460af8161021504964808ba282330e441c4831702be05840858118823f002458041198232046e4e28abc82330e441c4831717262e0c59f8119004e13045dd811b03ba1b143a08b010e3238ea08dc07902be058c5d581e30c3226f406288ce82330b9c1748b4681e7084c493407980662c8203bc15f02c213ac086402d80662cfc56e852b164100a6007801b071601dc0148019006615cc2b2849500f21cc43a9811901e6) (q (ReplayFast.packedGroup 6 0x33bc1c08cc286a700541a983dd01a611ac260838904c90d4e0e180d3086a10242cd801b09ce137c01083df02320fdc1db856f085612442e585c70d4e189c10f822d06a50e06267838087bb034c21a83b50812166c1db83dd0d820f7c28983f687b70fdc1ef438185da1e3437b87950d321cf434185ce8613095c19b8252855710242cd83df0a2600841da801b07de13d41db853f0b9e171c2eb85870a5218da110c4090b36139c06581190a7103d61da84090b36172c2e385d30611034e069838101ea102445f86c109c2110415540f5876a10242cd80f50ac20f6c207822107bd0f6e204859b08520f7a07ac41101ea0f0c23140f58812007c2cd878919860ed4677801b088a08241ed83790336121424088fb0526085c675807719d219f4290851f13ce265407a8a5e88c7138426c44118812166c1db84810d8210441ef438181a60cce00f8ce681a7034c204859b07be102419983b70d82138408c4333876a10242cd8489090a12043608411044310ac199421788d2085c17682e91a11085e64b8d0281a7102436080211b9a0ed42cd801b18ea374c6b880d31b1203f46d382171ba20a543da81e11a9a009c43e421798ea35c46c480fd1bda369a07ec2e90de9034e20480fd004235c41da8dd3090613046e6859b01a604cc1c08da7042e0b74110890a870327ac1868220842f0a2c124874d0e9e37c4269866507021a646e785cf0d9a07f43e48dd081a710240108d7109ce030c00d821705ba0c346d3828b04921d34647846301a5085e48581a7042e054c110c2210215120e20480fd002a144c01084c101860ed42cd801b07de053427a83b70ac2157c29f85cf0b8e175c2c58d1318ea0fdc6e98d71180e04d424187fb11c6353400381a1137226ec32c852a890731d409a80c3043e14a46c4838506c60bb437688ea876b10242b484e50b360f7c1da846388d617d21dac4090b360f7c2b484dd09ca007c2ab861300ee118c31284c10926006c00a83b5090618ac4528bee8c57124c6068c7b0aca3462241cc131a4232042b28cf288c71a8c2418462876b0ed400f855719ce0ed431284090ad2130421f879b002a007c3cf8bec876b166c7268625081215a42ab84c10926006c00a80210c8a0a541da8d1318ea0e0c31543b5852a10fc3c98c8f0cae302c5f88be508aa0ed2322cbf9114a35c2312c4090ad213942cd83df0bea10242b484dd09ca007c2ab859b07be184c03b84c10042124c00d846b0906326c6438cad18a2322c659843f026a0a543e34623852a18aa309c56f085610a473a8491076d18162bf85811aa117d608c83b68bc335f463482051ad5174e204853f0d811746139806c8b930c0403645c38302060c0ee8259072516f614686028b5711cc3aa420d9af2132c6b8403f841a085401f826103b1169611b85c889e311ac278458d9c9e1b8c3df434186f205741a081108aef11cc22a87d086b30ffc1ac4347851a170a0b1c13502c508ae239845c83e307c411941ab868e08aa0a7c1b10c9a16442bd87d90355015e04e8939081a281410c814f124e015c0484573840a0d3a03ec6130d861de41d6807d0e210be617c88f3053201b22b6c2950cad0ed609a83b48ad735442bf8d4e8acf0bac1768d430d2634ea2b2c13501be1f7472980ce8ac70024128454d99c622ec6df454b87d200241934547800e2fb22a2c4cd0a3512b614584ac8a871f7437f80be8a7b04ac1f944d989b201da29cc483076d13de2eb8590823712d408d43af8a860eba050c65b01421a2a043c647010e10be2ca842f07890236276808c85571024155408180060202279c3030ea113a62ec85f48417082c3d041eb8b3a07aa264c0190a950d0e32385d90c1a0d0c3024197832e0672121c2e7048512ee3dd8d72896f36a42c08d42895b0a3c6bb40d19bfa03441d5448d98ba121e2c08c7688f3160465740d19be2323c0688035032103fe1f480fe88cf150c2a285ce884b10942e744638c961c0a221c40d092510ce36787ec8863160465e4427801a32ca20bc363007d1046289853b00ed103e24483b6880b14ec24a856709ed0c5618688c9062a0762200c2a7053a01b21fac5e308950f5e2d1857487a71f9c6974029800a00a2157c2af00da0f3611b808687970a340c8436b83b219cc28f8770811b0c4c4668113011a0dbc2a6423b8d5e11e20e2c36b00d907060e28d8c8113191c044859504760702155c59b076e0aac1ef43bd801a2f9a0e8c40f03a10ed623b8687110d022e213808a874f245c0fc42318b3239d42e782310a510e6e09a8e5a872f09f4404439385d21fd20d5c1ab053a06720b1c29502c50e4603680c5036e06021c4c38917d2000c6104389801200145f14383980e0014656437b84d200fa040c09501021ae212ac5e904a90dc613e87a686cb178c442435f8976194a1aec22d072a0e1c2d080aa861f12dc35b40ed801203b2164c3b90079095618782550592095a073c39f01ce22aa19dc113021a0cec490408b81160d72164c2c9034e242c495803e86970a7415380c486730b440918926855b043415681108667172c18485c68657035c089431f8626281218ec68f07250c5e5848c74823f09ec08f8378862b09544ea803e845f08bc49840a98d4616642e4404188620104054430986e21aaa0f9c1a1051a07ca17fc28d0f4d0bbe25780768573) (ReplayFast.packedGroup 6 0x11c24980e100560fe400586db08e606ac00585390b3e396431141ab80160fe436d84730c89011e023802b086206ac0d9859f065a396426c41ab801614e43b1858318b5035627784930b3e0efa023c04701c200ac21881ab09260fe4277800b0b3e077c36d847501aa0f540e38c5481ab077c005849307f213bc06a81c70be906ae00581aa877f03541ea41ab89260fe4277859f0db611d40d583d519a9011e21880471a1106ce2188d02805706cc29d83bf09de00ac11f8c3f18e2338c00586cf0b621c3416e8d8502b614aa29dc1b30b3e0efc24984ef07aa00ac6d143d58bd20c4429d85490cf1071e367820504aa1d0409983d5038d14ee14283110f2e044a1dfc1b3086200ac68741b3886206cc07083bf003e30fa1dfc3bf0b3e14ec2c18e4d18f10efe0218d8484ab08141df41b3803e343a0d5c25501aa35f4070c8cd036606ac07040d589de0a1418880d50225095668482551a0510c634586830862167c35586730d251aae218859f0d5610c435046ab9a760cb619685bc8d43167c349ce591aa51a2e218868780863522196ce330eee11cc19646838862011c6a146778d9e163639887410b1910c62ab84310c4b16046e6461b8b0233a2218c4310a7e167c33b861b001a189c1158625051a05b63a5816c8c37167c28f861a8cef10c412a86658b0236a2218c53f086219942cf867308660034313467384561d2c3f7466d801a3272332c53f086219942cf800f0ae208ac312828d0e960684122825f17cd05b60b682448ccb10c4332853e8cd70afc65946658b3e1994219800d18a21f0431346658b3e327433285708cd3003c20f44318a7e167c218861b001a167c32dc6c3045510c632d853f0b3e003c20f8be90d721b0c0d0822b031e10c232dc53f0b3e39642cf865b052236b232dc22b179a199432d829518a21efc64e466584560034361465b8d86107c0088c8681b704cc06d46598b02375a32bce591bb5194e2c08c308c8b181c6c7462b81ba0174049804a8c4f3964659462584562f341e546238b02320a30fc5571b4d186e2c08e591bad184e2c18dda8beb160463745d38b0231322e3c581186d162e72c8dac8ae339646c7456f8b02362a2b4c581182d159e2c18d8c8ac311ec311455f8b02302229fc0430a4514ee005853983be11ba295cda30b7a36fa0b5c46f02d615ca292c28b19c5148e2c08dba8a3f1b3c2de45198432249a27cc00717e108a61478640831f37c46fe86a30b3206440c7827d03fa08a427c85ce8907120c3aa44e78996203a272c46b0549138634c860e83cf079c09742a5854a18d2077c48b01dd137e239891089bb160469344d98b023492257c5811a3d12460b787a689071304241433584b20cd2241c46b04f511a63c886fd017d10ae23a828b07d5105e23b82950cae39542cb4165851a186a077c27b11fe0a94077822902c9104600981ad010d0fbe0d685910dde24221efc69507bb202420b8914861317ac184857c876b37f46f883ab13520642127c0df049d0c261848195070318cc334859d0e710dce1bb88c08173197c05c815c86a70a5403e433f84be229a177c53b05dd0cf62ff8112841b08346b742e585160b865cd8190856f132c2688d0c81d312cc074416582ca2302155c5e30c62046c1fa4139867a04e2071c41b01c508861758246843f12d425788fe8413144c28c84448207040c6bf85231a09040e104810305da36c2104cd0b05d234720bdc17b02c70cfc0fc410385d60b9c6cc410185da040c4da8100825b03f46c340f58e9622aa069c4750a09032e5e68e1d0b1902be26f83e28087007c015c0cb0086102400a8bfb015e340c00d8c6119ae04d406983b51b22133c21a859b0d820fbc155814d01ea363c16284770d1200ac42140cb815e034c21a83b50812166c00d80211416082409683ef002a13040a685250a7e0edc1ee85cf0b8e08bc3fd8587018e12340658119823233a2065c0c70196058c1328007005633dc09a884282c7031c0fe846d08ee058c16e81f102460adc10f8dd90b02355210fc155026a087a0aac1551a29087e17082e5043e001c36186b900b21e6c5af81590e3a01fc2858097013208ec30a86b3140d087e2b38d5282c7087c09a8162843f340468c8cf70d26001c2d88d0882c714ac080802b141d032e5f88c0f026a032c23b8c0d0d2618dc5ff827d05d6129a065c71513f219644fd40af8812166c36083df09be032c1fb842b0852171c07a80af076d032e02180cb19d2335c06381198b02332a065c04301a610242cd80cb0d820f7c27384c1002a008408c8221076e11ac258843f0f261e6c6f8816317f62fe460680c70b2e2fd40b886c282c7269c71881630fba326a0b1c7931be21e6c2cb879f1965010e1a9804301a610242cd80cb0d82139c260801507be008400d8119076e11ac25882650b2a067c21f87931be2057c0b1800506e6326a0b1c37317f1057e628800517c9010e204859b06a61b042608015004215c40e180d3086a0ed400d814d07de13d41db853f0b9e171c15585d703fa08bc294821f070a0d8c02181630702315c6618ced08223344176815f0c3e0b5a1c0c38118b234646808bf108ee1a2414a802b10c50e06176838111d611dc09a8c7a82c7377c68d8c7d19de35e423b816286a710241a986c088c7345c2bf8d1488830b7412b82168823))) (q (ReplayFast.packedGroup 6 0xdce13d837311fd188e00a838881170ad404546199892002465945f5993600246164427884e354a2a3c66d1a75122610281c8886f0a342fa87b482eb151c665408b802a046c0af861902ea046c2b4808b0b1d103e21b8bf08117046c00f822f0116008404f80fd0c4108be5f68005190d027e6ff8bfa8117027c08d838909120f1c0f7820900e201bc08381d5045e022c20746219a562fe230cc11b0c17107c3fe46059aaa001c60745ff8c3217d60ee867a877f0efc62e45e9840a0ba40e445d397f2000c6164175803e05d22e3cd43000e2ffa2dcc7b91a5d05d600a817502be046a2d4cc1500062f921bec7830b8105d608d837d02ea00545f58005190905d600a837d02ea16a42dc8ced051a154c33d81dd0f6a335a2dcc37d004233422d4c37d0236309c0018bec86fb00541be811b0b1f2ffc0028ca48b0f2ffc0018c3286fb005408d837d0ad3303c0028cb48abf303c0018c4a86fb0df40ba811b01fa157c2b4828b0aa62fea2b4c0050516154c64e455f8712046a28ecc09079715fc605437d802a0df40108bf886fb046c0028021193505d608d817506fa33240068c8486fb1474665800d191205de146817102ee0df41e5451d8a3a0084662451d801a321a253c4d1020105d608d84a702ea350c003816c82eb14740ba8d5501fa34ea0bac66d01fa05d46ef451d8b3a0b6c03e4131826a0bac09844a780420f4c08d413189a2129a092c28d0cf5046e00f811b18ae04c409280270a39154e0f7867a8a3b046c0e8cc770afe31e2092c12502621cd4634811b823604c4013811b024a17ac367858d0bd61f0c29d411b83a2046c28e853f803e337a28ec11b024a14742ee801f0f861b3c3988ced0d96335a294ccaf0afe32c228ec11b003e144228bcddb0afe375a288cceb0afe33a2214c46f03171ecc2b9411b82360494098818b085236b46be870f0c4110a6098812503160f0e2ce82db055736ac2bf8da883170aac3678731051614dc12c818b078305946c7411b824a030c0c3811a831708140c5846e8557167417e4131856a04c462e8487026304941558130873319646a942ab8bd61f0c15586771a750aae2c086771b15074e70e8e4e826304c40e8c125030e007c08d4131896e123403e8131024a007c16d859d03a2074c6678347198d074e0928553040a34ea0e8cccd1aca03f469f413180fa1774092857d0b3a0fc400f813119ea1c346d04131803e18f466e81d30a6d046e2f1857d0912005404f84470a22046c64c81d10b6e192c2c7411b813e178c24484470f86103c1e0811b055618e42c381310a52173217ec5b105fa154a104c20907e610a421083b680fb181403e8d4e844b0c3411287370bfd01ee2f588ff117e0d5a02fc76107d20e6403d805e824b00846b981250a3a009c43d4125824a35aa1b2c5e30afa122401383650c960f0c4458630824b008415a81250a07007c66841258a3a0494160c2510d8e385c39e8d7905d21da2092c503018604946b9851d1ace317c00a86c70dd62fe425687a704b206140ee81ef113a0b0461645039af2317c29f8d0088230ba41f7c6cf0b710e062bd838087d7004c1f740a18a060282118c6a304610ebe2ec85a885f3008420841099cc20be2032c52100c903be08480ee82b3108c1d741078a2e041a058c15901610dae2d0836a824b12241fa84c109c60fac092840e87d70f041e183ea85b3175416c45498b02376229fc2eb00a114ee6c6857f1b150c560b0831506d2232228ec0211a5e136e01084458b0235ca1f5c07709b6111428e82ac86930bb402840b58aba04ac26d82ac816711dc05a83eb087602cc1a44243900e090a29cc0df006d14ce1ea84328a5b0c4c0aa452b802e33a20bcc25f116a05e227ec01719ad136614586b90a6e37c40b7819089af22cc03044a1827e0f421e6c47308ea33b20dfc1bf079912460c481ca877b001c1de4465801a11e20bac205051a05d2218c70f0d9510961dc893c883b04cc38d408d862613b404688ae88330ffc20e417582ea1ef2195c7cf18ed0236195808c815316643518425015110265e6874b026d0fc635c8df1051a12441e543d582ea05dc23243bf801a314219dc13509410c8632384e90e1618ca172c17502e230e20d5ce0d0b1905b600a8bfe828b048c27e806c81ab160406a4137851a0c8471e40d58ec601f62c18dd480af0fa419340478b023712005c5570016011c6a64049801e015a023c5570c4a002e023844300fa0124005804709260fe406a81371a7631746a18205008a0afc6a9407d8d0e01260058047086214fc221849307f2167c1e38655030e035409b833b00fa05b430d84750516240420c81ab11f214b427f8205028a012426b416d99be17846d4841d0e9214ca03ecc6119ae35f423a828b05ca11740b6807c867704dc008856f038f157c0d080070ae6121a09bc3e107e213bc249859f026e0c4c46685c51251011e02381c68367005c665400b8016131419d81b309260fe436d847300161a8219dc1b30926002c2048d4884ab0814382872904a9071e2188cf6836710c40058cf6811f16046ca4057802e015a005c00b008e124c27783e1011e0cea070c47511f1011e21885830ec6345a015ce591a31002e015800b008e124c07080d507f2194c2e3859f1cb215a410280450ba506ae14584750c15011e2188c290017) (q (ReplayFast.packedGroup 6 0x1e3c0a88d4a80ef06bc03b40f1835e01b2070c00d18ba00346a9800d009e03c40e780e102aa1b246a540e183d60c4400e828504fa332c0708d4a83d735541ac8d4a839f00343ed40f1802603c4239859b0dc21172078c00d0d0d01de16e82f70606073c03681fd07410036243804f001a03c403b85eb0f0e17ac08d804683271e6413d41758eb204b2094c37f05a503d62f5878681e31bd4006c62501e21c0c0068c73077e0cac63e84cb101e007462b400d81e21c0c027800d003a0f2407a801d008e0ffc27540f5808e03d4009817481eb0ffc23a843900261812006c70301e203d40948047001a109c1ac805c801b0ffc0068475087232d2094c0f50e0603c40278599003a0f3402383ff084e16ac7238775098213343bd806702a903861ff80d3083a038207ac70301e200741e680f50a12372207ac6b91bfa16ac02340f1809e039e2cd848480ef004c20f40698a82054a02ec01d19dd013e02e8d4300ba31742418013003a01740f5806901ce013c38583a31aaa352c69d8ccb07fe0d2411486cf0d861b1c38f864102aa354c3a087850dd6130413e85e30892112c133805f061e0aec03b812906e9039e241804f01ce178c3c340e780d207ac02e8d551a76354c11481de80d3013c385805d042616740348d4b07fe076c0ef82dd01ce258c6a940698e1601742ce8213009e07ac0d3801d06a20b740348319125a089c1fc89631aa6039c665404f80ba3534385805d03d6120c5a88b4d1aaa05cc6a5859b003a004c6658bf508ea187467b80f11a760ba411487050d9e0b2c4078d53040e08043a984ff0982131c3668e01048e1b046a8828104ba0fe422786150776013a078c4750b363554109835101e6069c16e830701ea354c366819301e23544615820b035e08d404a86911a9e236433e887881eb03d411541eb8ec601f20efc01d199506c609a8ce4833b0ffc3b0405d8026107c02e866483271674109835103d6076c18380f188020e84036405d890e01f4385805d01e204fe2ee811b87fe04fa078c07d00ba17743c380468157191c2ee860d06860d6a02ec11b0e1602ac0c9819d0b020ffc07880010f461c7c13a80550a121ba4260850105ba0ba424e841b0a4e13543d487330e861b4c1f681df012a020402e8133055906761ff871f0996152436187790b560ffc38f84c104ea0b740ad8658832702ac13a82e90a921bcc02340ab825a1894385811b01560ffc38f84cb0a92084c46640ab823601f43858047003a167436683cd0426076c18382dd08ba1d2c124827d033a06c4055417387fe1c82034c06907ed046e332817309f2046a0b9c11b04be0f541de411b823611e462c411b84be1c2c0b98155032610cc36187850ec6046c2648d908237367408d8c9e8327055412f86cf0fda159a0b9c6a10de2064c367817305d2197426e41938de21a84257825f056a160c69482e9032622c2378c6a104be340a350c433095e097c350865d193a046c6c846a18b0632842ab811b1b3d12be23c84af08f21c2c00e86c3198614862cd80d888f3097c36787ed0259097e20f84790d9e1d4c12f859d042627040ed44eb8df6186a264c3ff0e250fd61ff86a0855b045408741738e821d4c1238173039909d636788b10ea61faa094c19b08be0fd41338087055a06c40a0812904ea1a72086c2e903c222c2034c5a30de213ac26480f300d204321fbc5a309d6280c37883f709921484086470b80423524381c0210a45017e615805f1a9d1bd603d85228da72a6c54f86d28de7197403e46ef8a46352219fc00d067d1bb6265814b079d033606f80cc87b7037c48142cd85da13ea093c47b059a049a107c20f0b2502be05783da8dc70af41bc46e18c161b0a36fc45508b11b6603d8d488dab32340028bf289e3037c3d584f10a8504fe284813f0e3d1b462ef831486d70dac2ed87ca8d97000c38f46c58d9a01f2196c5a30659120e009860a8197032c0d5877909051ade1bc891904f51ace6aa86af8f9e353a356c4cd01a51aae102808287eb122c1fa46a18bc61c7c09f86da8c5f18bc25440838006020a349cbf7000a325227dc8df09f51a2e17484fa85370bac14d45558aaa1c722bbc0090aed0a6e2678e2284a70a6c12944db8cb20fc426d46838f3624421f8c17707e119fe040841d0e3d19ee17d81d48cf3132c6d7467785d219b22f9c25f0e5d0636145818c817702ec2f94673918e23743d3466d851617fa329c6251a99188e3a5867e82630a2c098457985d2386203dc01b00f512960048ca484d7134417684a484a709ac12944858d0a01f222dc8a118890b260cf82c8825b15bc69d407b808601ea045c5eb01d101ee03d8c730af2022c03d848502590bf62bf8dc4825b116c15a808b002a01ec0968c051b4a16740638c4100060bf22bcc07b003e3392242c027090337142bf8dc688b7008403d8d6e825b36940968dca87671b3c3988753026d047e275811e86cb081422d408b8086022a1afc5dd00f90b6600f8cee841f0d7c2c84209803e335a08dc25f041d022e03d8d4b008e01ee08d8623002a022c08d860b06ca046c00a860b00f6031c04f407b82360054045815f078e182c013801f045e008414885690c420814253840f016a0b6413d88ff041201ec26083750af20fe408388350ede07741c388ac85b3120424283b305b201da322c57f1ae5) (ReplayFast.packedGroup 6 0x228c2bf81e309f607fc1018bb11b7a0b7c0304297871232746c682630a6e13f20d2c1a504ff038415541a5834a038429d42278996146a0c5c6cf031506961c486cf01c2062e3a987410a52062c12f868b08b5062e6ea85791bb103863b185ef031606942c381671b5e329461982270d861e143cd8b91172a01ec6d380e103ce1c84488802d08a2114c297827e834b069403d8d89185e36446c580e10086361a13fc3e70dba1caa0d2c38908521cd43e64061834a018212dc005000630720c5c7630315069613f81a5032101861f4876100c20fec73485b30d6222e414b418b8712062c6d48da3186635f46d781e3059a13ec68482dd0d8600043c286e904b6369c1438da507d2135c1e7425b81c236942cd869f045636b20c5c18b04b617741c486cf02ca04046c78cd7075e191c245825906e218d2143c59b05b5096e1c485ef050e096c214873518fa0a9600b8cee850f0e2462582e90c7a16c460a8017184d096e36787410d861fe40b3868b175232bc12d858483170e240c58c2f1b1636446c28d8901c2361c361859b0d3e0a1a0c5c389054a062c6228c4b18422aec62182e90d861b3c38288b10ff21d4c10185af04b638f433186611022131c737418b871223143618741055a1cd40c582b3118a1d04156801704cd0ace2cd822b0d3e377c3458dd6855b37343458dd2854b36ec61f82b309f50a1e1158d8e825f1b0c3cd812f0e42114422983fd07f61be212dc6cf0ea60ba470087050d6a229c143827f03fe096c2fc428583de026a133cce919ca33bc5f680e1184d097e6ee857f1bb1097609180e2845b0a2c71041d583d2060411681d4846707b417d823284a70a2c191424783be31ea11eccef0bd2315a0c5c18b0b52104463e418b89120ba4625855f0316303a07cc4cb05d207343fa84990e821cfc7198767087a24443318507093616b419780f90d1908ee26582e9048e1fd43a9874f0f061cf4269802d07a20bcc331841303fe143211ac003181508c62bf8c4484530afc6ed422780863692110c0c5030102ee15c80ba841733b41968ce4840f0a2c2a94201879a10fa0f5c1d1086e145a0efc6230455075e43e8dcc839f07442888205031906be6de81ab8afe36ea0c5c18b0fd105466f3857f1bc904a60948d9481030a2c040414585ce17fa064cbcd1c3a1d5c06441438b821d7c110403f807e075a040c60308ea02020a0c2dd03fa1fca094c57f1b2d040639887530c0103f6091859d01c70ce40ed81e9060e01b2070c00301fd028619480a081bb01ec35b40db8c26354a059c0050a7101de14780b280cb1764129405f885a0192022c0190019010662e80771a9a003469780450082352202ac3b901110106020807d002a182c02a859d0d9e1cc43a986cd1a8604dc6a940558bbe1f0a020c07d0ec601040218d4a808301dc02180410f3a055402a80150d261b5410281010ce9015636787411aaa18b469d40418082005402a85c70d261b5400f80fd1995015636787411aaa350c02a8d3a8083010426286cf0d861b1c3a087850dd6017a020c0150c163554265804104ca007c6a984771995010603e8d55099600542ef86cf0d861d043cd87850e4204bc48883cf07f2113423583e5076e04a469d85df04a611bc72781dd05ba01bc0388257058a01040a181410b9608f4314835480bf017c69d40d38f3e1e6c28d40678476183a022c077008a353202ac20505e50116022800d1a5d011603e807701b6034c02a80450b320ffc6a984730b56391c3b98775098205543bd80671a85011606e83ff1aa60114102812c81bb0ffc06e8e471aa503762668155119a07f40228d5280ab015403b807d01b6034c03e800d025a081406e405580ee01f406d80d300aa1a8c282846b09d1034e07080d302a205142ef80e282a316741ff83c71aa60d647238d470da21e72069c0e10bb2034c071cd5507fe132c6a181ab1a75034e070859d0bb20ffc1e3864701c6351c18a879d01a639142728cce81c70ffc265843901a611ac6a182a5199503861ff80e11aa60d6402280e3040a3502071c59d0b560a343bb832281c30ffc2f88d551a76081431f40db80fa1d8c06d40dd8bb61a8c32383210c660fe411840db80fa054406d80e11a96166c06e40e181c204b206dc0db0b3a03763428d4281b7352c1968398812b09f419140819c661ddc17883ac80ab1304266852d02b500ee1ff8082806f11ac13e800103521b1c3a28095006e0e9401d80390312037406d807e806f09f40018001035202540418081031204cc35d803680630ffc02a85090d861c7c293849d0f0a130c0718030828b351c1ac8d44819716840a2407786be01dc3e1812c80ef01ec6a4800d01960afc00680cb00ee054603e869f1a9501de06585e307fe01dc69782051a86355403e857d05e60c8439d85b50ccd032e03d8d49056a032c6978d4301c30e641a38d54819717ac03b87871a9501de697804f87fe17ac065400d801a317400680e11a9a013c00686d8809f01dc070800d009e35346a9801d199611ec2f587871a9614142608449089a324400987d517e901de0068c5d01c2003403b86d91a9901de00e800d1996013c00683c9054603846a68d55032a03d416e8d4b07fe01dc1cd8cf680ef004c15181950c161d6469d82a30d9e1d0403b40e1801a013c0708c5d07921f6c0ef84751aaa)))) (q (q (ReplayFast.packedGroup 6 0x2ed45d88ddd188e04bc07f8724817b11542bf84bd016b079c12f40a584d22472045c0291b9e00a42bf8dcc80e709a40dd818280a70014214404f88aa079a01ac45508d212a2014c5eb005200d403f8053009e0c3411289d50a2a07540364053862213b41a0404f804e01ec02781ab00f636f2027c035009e166c08f404f8116013c0138d8c809f009c014808b00e606946238dc71baa013c1f48c79002e014c06e407380e609bc01a85eb00fe0d6c34e408b8bd61e1c045409380f6165410f804a811717bc29d80b904b2022c2f780290afe14a417e8dd7097a013c0e8800f002e1474288829509e1022e2f78073806a00a4039407f84da0b4a039c0b904d209b42f5807b00fe01b40db85d7030213dc2c981e50c960d5c07285cd02b2108c00783c480d707a40db817e806b00d4030c5eb0f8500d60308d0300c2009c03d8129005201840bd8035185e01ac64e406180c2009c231406180c200d403d8029031601cc1488dc080e70bb4007855118e1018601a8073052200a401381a500c232fc007836518a50186014802700c201ae36b81bd013609640354061989e0bb40304073852201cc01a406b83ba01aa039c07300521b5c0de809b04b20774045806b100a32d2035c1170ac601ac36386ff07721bac31580bc811720146254073805201c62bf84bc80d7158c2fd86ff08d601aa01ac291006901ae08b88ff04f6113426080c1066a388a01ac02900f602e412c806b1b0a340c1c485eb185e32745fd85630f6e045c37f8731017a0304226837911fe13042358e230bf6110401a889280d701ac0148389004e005c2f586cf0b1a0742035c0f5004e01ec0c3853b004601ec0358029187e343c6db8dbb04d63702035c027020a1dac1b9846b017209b40358029071217ac15086a7043a095c18482dd019d01ae18d806d032a06dc2eb81fa805317ac035802900df0c3439b891b02c21fcc0ea836900d901ae03580290bee07bc3c082c704d2048a035c5eb005217dc0f7826d0806048418e8070805300a4031c0270a75012e2178590805303d401385eb0052003c0378011016a064c271806b00e6087c25986d7037a026c134804b018a018c279406b804e004400780b503261dac03f80c500d6057413681b480d70bdc083806d014a01aa03fc5eb05420382037c2910052009c0378011020901be0e185eb0ed603bc0758029001e009c03d81bd01360774062827705420dcc220846b039a1cec6fe8b5f03a208140378dc11b6e338c2538d0e80df08141d583b90096024c027807f03623442014c0290d4a01bc05c8269072101be0148027060a06542f5815d06da16643384029817209b41348391004e01ec0d780270bd601bc150825706060dcc235857d017209b41c0836303861ce416e80ef01160964288851d0a52001401484f0819f22c436d83f903ba17342c481808053001414180df0fba00a42a18e530e0a22c42fd86db0a160cc425180cf03fe062420a83f902ae2194465412194261b8a037c07b004e01bc09081ae82570014601412183a2013c240406f804e005c037810581ba01ec202837281bb0de41bb80dc80df005c28a80b9004e17ac0c384f3060607040ca807304fa0da410f857d00de048403185930b6e0242037c017004e144405c826d030201bc0cf809303221cc4373851d016614a2039c07b097101be095806f00e60fcc1bc8421020a0242039c37500e601ac29e806e80e717ac1b982bd07621a3c03941c18a2a0c0c2718112836b01b406281b481c30c0c12b402f805e0384015402f82b600bc0dfc4a5186500be015815b037e07040ad8da70d86056c0178dad0b3608aa0e0c429001e31aa0dfc15b005e368c361879b1b4e36bc6d284df1b5900be017802a834b311c0048cb0831730fc0048ca882c706f41d3809a82b7056c0b1817b897e30ba0b1c15b005614ec04d86d702c606fc1e0415b8056056c070c76301c1056e01581bd0b8612ac39a801119dd04ce0de85c2805f00bc070c09b02f61b5a030c69b116100be0de809b0c8e245c27b81f8805700ac5ff802b17f600bc015838917c61cd45f68061003e300a030cbe90fe21b3c6f887410ea60904606818f033e060c0c0825903ba12443d3402f80560e245f18bfb181e0ba445881e3181100ae13f802b01c200bc12d8c9d1b1a098c29b8208805f00bc03082bf03d501861c487350077005c288402f8712062a015c02b034a03846d18c331b5600bc6d28ca50b3e162c2bb861e805f368c0c3802f0bc200ec634402f9b5600bc15a8da6805f3294317801719bd00ae07081a5071201842cf81c10d9e1d4c0158c9d1b1a14d414685708057167c017815b0056098c62884310c4d00be2ab849309de04cc1fc802f18421aac628402f84c6229c16e802f04aa31d20e0c3890406361464e8d8d04c6155c0e08d89085613f2101c2030886322c340866a8407167c221815b04c600ae45382ff05ce00aa0adcd170d0208a2099c5570b3e311c6de8dcf07b208ac32b4061871201843678753022a361c64e8d8d1b0a30bc63082630a6a142429b803719ad045621481d0821f00dc284402f84c60bfc35c8b5f00021bf40698455098211640608115021e04cc0ad8205005e15ca0adc15b18f501861c48655052e1204294845b00c2375413185370a550186367873100021ba436187c50f0a) (q (ReplayFast.packedGroup 6 0xba4265823b1c7209641d78c0c80f3019c03c8017012a001405f816518c20fd46c7407980f20014060873519ad030601d841102ca1ae46778ddf051623c43238963076a067c2c8846b0b6a13a205fc411085231f204acbe5181e17a45fd4079981e2fb433b8bfa80cf01e400480c70052061c6d78d7d00ce026c0ee80951b4e132c00785e1019e31a2033c0291b5e2e545c8803b0bde059c2c780bf1b4e1b0c363872103ce04bc26587850ff20ff41fd845108a61c941e78265029616b423982e300cd02fe01d802917fe163c214825118d21bfc00b8cdf10d636b41d78259017e11340554095807617740148d7d030e003c2f08c69019202361ff87790f0a12843aa4009801236dc04a808d001201c41c585a1031602be1d98dbe812b00a40048da2811b002403c818b187e37046dd80af01fe36e203cc0291b4500ce2ce85d90466097406983388013002404680330052056c01d86cf0e621d4c12085f11b9100ce01480091b4900be276807880130024017802902b600cc25e8094806700a40ad803b018200cc07f86cf0e621d4c12085f10ec6377a069c2710c9204ea019c02902b600ec2f887c31892176c239803318950306014815b007617c401f86190bb611cc31186830955025636787530e6200ec2f882411bad0026014802f02b602540608009007616741d985f11ba1030601780af805203040ad4095805200bc0ad803b0176310a01fc0290f86056a017c029007e00bc6d48029037e227c1938c3301fe1b0c6848daf0f0a0c4c0ce8a0518d100be01f8029086a00bc6be406f8b3a2164119825c807f00a46d480af012a01bc01481bf0d861e1444f83cf033a00ec06082b718da36d442c803e80df00a40df86c30f0a067401d80c118da216403740c1807602ee2ee87c2815f00a401581bf015e360c214800f18dd02be01481bf012a1b0c3c2819d0056003c6344095805230ca038c02902b501be28c81ed01f900fe01f81e906ba060202bc4610d7a00fe2d0803f03da02ea01fc03f030900ee01d852880a711843c0890b037209840c2403b8076014c2d1857500a6010c0d7802900a600ec2d1805700de0aac19686570052015c037845b0556030402b806f005200ec02981a5086a168c3c382330bda09740dd864d0b22165436185d507721de420580ae80df015c22a845b00de098c076846300ae11540378053005200ec2d1843500e21e1c11985ed04ba06ec32685910b2a17541dc80af0f5e0fe42dd846b075218dc3bb80948183377414d8d1680af03040eb803b00a6168c4b18057188e00242d183b31bb503060eb803b00a6168c4b1806f046215fc6eb80a18f6e16f2038c3e1092613bc18988cd0b8a0daa029c053007600a42fb891b04f20cdc0f84057805236aa029c48100e2028402b80290556075c01d8dbd002a069435c8df104a2385c02985a11cb204dc6ed4057834a00ec22d81d70d861e146ea805701fe0674231825f063e31e2050c071007615fc25e81c3005236a413186c3114e0bfc3d3879b0fae0d346eb81d7034609f4113843b087a151412f846b0142153c31d85fc817b05b46d140b5871200540c540a38b0e002400a8c3480e301c4240408d80123102038c03b018e01c404681a508b60ad46ea83e908c6028c12f408d80e201bc01d82630afe12f417f808d0716375a046c8a708c60bac6ec407180e200ec01485f7123608cc13c407180f601c46de807b035601c60378071034a116c39a8511002e00440e8851d021e19ca038c06f04c600ec046843500e2097c2bf8ba9175a14dc17f803119d2005c63b40a5802a00aa01dc03b0a75022e60185bf1b8100ee037803b011600440e7408b801e00ee03785290a3a001439a803b022901ce15f8dd680df00a4155406b96963012014c291005100b60db8181046e083a014c029005a013e035826f0bbe04f43f0830105ea01b4167865102720472014c06f005a029401480b50e6e048a014c06f005a0a14037802d0052013c3d286d704b2075c240852908b6118c380854b1ba9013e230830d044a1cdc027857b119207641b7837b123a01b2037c02d00de022c39b8073024602d639b8781034e07a42e4406f8e6e07bc2ba891b11c615ec0378403047201b418087f306d2095a045c08b00a70e24240852908b6097c28e84cb01a602d2027c30d02c227540e2402d804e14ec0138529005a006c00a851d00a60742016c02d009e02f4007859b002214440e8878f013608140ee87b503960a5470e80d902a102f6016804f0a521e3c0398029064a0304214851d03a2005c04e8e3f03ea144426080bd0f26323c0d780df08ea093c49984551bb50306002851c817b146c1008dbc80c7166c04e8939081a087428985cf0d5213d2027c027011500b60318027009e00b402dccab002a30140028429003631ca027c02d011614a4027805b009e001400a8c0a809f02f4027825e817b001400a851c816b03fc6ea405b803610a463c402d811602f42408529009a02d46de8bb51762377426580c108a6114407087210d861b1c407826507fa0fec3c28ceb08e61c8c0168ddb0e86016c1f682dd0295038626580051816026c0ee800f03a20814067c3ff1069030623e81e707fe001463c800f181502d60d58455016a001412f845508fa0ffc28e800f03a102f604584810a52059c05e8dbd034a) (ReplayFast.packedGroup 6 0x1422a866e8003078423f800080df01bc006408783a2009c2464081804e0032038c2b518d231f462c82eb0012317c009815f035a060c12c88a680df1a54151834507ba0652033c00901aa0102032c07b056a378202ac0551ad1018e02280f3042602b40ed405f88f60d4a005c0090015016e11f803680ab002469e80d51b31014e22281670089011e004812c807f00dc0048174807b002417283be806f000401b80150036071a01bc0010012006c0204001800200240208029800e0024246400785ca05aa000c0010cca00dc000c0010052148c003800901cd001e0238625002e003c2c0800719d2139c01e4007800e302201ec0d50a9100a60008009007a00fc0048d4d1a92354c35980091a9611cc0078028807f166c342856a807b00043c780091a92352c00b80091a9a332c00784750bca00245fa803d1aaa182c35c80d1031e09f40c480fb04ad00f600484750053132c305826480030004014800f0a46005c32c85810c3632bc4358c08805300246a480090052354a01dc7631aa900a60048c91001e2fd443581b28003003c00f8009096e005c01480090c1601940c3803b0b0230246748caf000206a402a803c80770024305818719962fd464880010352191c04482c9012500de0048d428053067c49e821f010d007e03e80098012010c01f802900a6002400f83d7006e36246c28d8f0b36077a014c009003e0f5c01b80291af900de01d876300a600dc01f805f00b636fc6e0834718e1016e004818700b608143f2859b048d017e01d80090cba00fc01d8009003e01e42cd840d1272087403185cf028e0d9c048805f0215016e0e482e91bbe10dc63e4037807e014c01b8009003e0f5c01481870bc231a46d684290b1e026c0ee87bd052a004466f403780a600a46d180290012166c0078ca51b4e2ffc6d68017045611cc66f87090ad900ae35e80c50ab606d200fc01f002a00aa00fc037001200ec0148053003e168c6528ca919660cb416d8cac805700dc0298009005200ac65283890a3e32ca029c0090d3e00ea026c2eb099e38c42aa4037806e010c004403780b6013401b806f031600242d180ae806f002402d8067056a013401b86170b7a1edc04540378012016c033803b056a168c02683c700de022c6e886190102082c3db86c30646117400b8c7b006e303402986bd08c207b4065406f80b60e2c033c06f009a019c6df8c3f0012028402d406f80e20234033805b009a002403780a11ba2346414d8dde80df016c037803a811b0024026805b00ce01c4045cc43065a3122038c03b0012016c2d182da80cf002402d85a30d9a00ea02dc071009b013402d801500f600a46d38dad17fe21bc29f405b807600242ec804d1cbe019a026c0291b46002400f85a300761b3401481bf007e00240148da70cb636b201fc03b050e002200fc00900521e1c015809b037a1b5c0b18237122e0b52004c009195600fc00f800900b6023403d804c80b70024654803f003e0024045808d009b013401d8cad00b61d8c65a408b807e007c004808b011b031c64e408b80761d8c01d85dd196a0ba43368c87002e31440e9808c80b700ec2f7816704761d9407c403f801232bc01f800918420fa4004801f184200a40ad803b195a016c36b825900de022c1938c8a8117390403784ab0286322a02dc03b071203fc7208cb4807f00ec2ee803f003f00240148ca48013022c014801f00120054035805b1b4a16741d9408b803e372402d85f10075016e00f8d870012007c02d40678052029200fc009002a019c04580a311c6067c2fb8259003e001404a401f840e007c5f640a380761d8c0338009002a028c002873505b2104410440a397f6303c2f4801b17c9022e0048067007600a400a802b1c820e8c05a87350116007c133408b80f60cca033c067018e00a400480150b1e00a46be8429003631a2033c009005200541d1803b0056028c720807b005230cc6d38da901fe36ba004c0671b6e0024033808b015207bc05f81251b9102a601d885900ce022c0148187017e02a406080c9051a04940ee87b518e6005c0fa82b1001e38fc6e183cd19ca0f6c60240c98116019c6e440c180ce361a054c0671b0e00ec05f800900f2019c0458dc9051a04940a281dd1a221ed4060830b0bce13b4457845f0226035c05440c180ce022c6e4828d00ce372c6398e01002e003c3a68ce5180a323c12740bf8052019c6d240a982921252045c0671b6e00ec00485d910b201e432383870d4e18cc318827d06c20aa41b4846b076a022c2cc82b5058602a42e7840705de0fe449e819f05c1022e3a6803b04fa019c01483af04b209146d2407990b203141108185036e1742033c0670ec600ea033c009018e01e4033808b01361b5c0ee82591b820e4c6c2408b80f2019c0458d8480f300240638078812b229c0a0834e80f3025403c8067017e06f463080c10022335a060c3ff007604043bb8d33073e0ee449e8d8e817f06f42e18c7d040a0634008823c812b003c03cc067001201e404a80c1017e2e046c88005019205cc63040c99716319c0b28735006102fe00280be818301e40048067012a03046c880790012019c04a80c1170236242658b85000a00ec2f781670f3e059409782650f0a1fe46c7872508d60f3c27485ad09c1030600284110e6a0a9204acbfb009a00ec0b38c0f180e))) (q (q (ReplayFast.packedGroup 6 0x3401f819b088e138c1f5864f092900fe0d6801300f6117c02586090c8500360d682f9015612d449e4001800200340048031007e00646b3403f801a006400680010ec600246bc800f004e18842088d6a801b000400485dd006201ec024800d009a35bc6888c7f19e2364c03282b5026a0bb4009808105263044074803f196d013600685dd00920004018807b009a0ad40098081020601c402a804f1b32341404f8050809f004c03d80550062040c149804f1a16103c1f7404f8bba03a403d804f1951015603d8ce2809f01ec09a889b01be300a026c00d000201ec056400d80020024018800d009a359c01885dd0026020404f811b00e101362ee8049000200240188d6f18ca344466d82b5026a004c04082931b3a2ff40748d81193e0bac01fc0df113500360008009001a08fc038803f1ade3444173801300d60fba01fc5dd007e0ad4009804d081e046a026c3ff0bba0b9c08d8569073608ba01fc3ff001234041738cd106760e6c6bc82bf1aed00360008009001a00fc0138cfe807f0204684400d8bba01240008009006200346b782b5002602041498c0101d201c46708db3194e037c09a8c1a801b000400682b5002602042c780710a1e13446d7400d800200240138d6a80030554000800d00aa00fc026803718be35bc1e9813e809b14cc020403f80020034020803f047e017a01fc05500020034020815500be003402085dd0062021c0268d67006200fc027811b19b5013e36187850062158402784c91b3501560008041006201ec047807b000200340aa8055006e35b202ac00d006201ec02c8c631ad2364c02a813119b10166006807b00b214946b6405985ce003403d8d6d05ae31c2000c01900ae0554018807b000235246a18d2f1a9634ec66582e7051601846a98059045a1d340cf8dfd08ae049a030c0311a760b9c6a782bf1aaa092426887530e9e052c1be400180ae055402f8001014635ac23f81e11ae5000603d8669000233a4057803680bf00c46b38d7d19ae035410b822d02e2136202bc031008a014c096823f006e1112029cd2f00b634ea026c547006e0f4a018c06101760f0c026805f010a01cc011805700a6035421a80971bba2ed45d883f10061025e03980230012125a042c08501760742042c0170109018e0318022810b015c30d805280e7160c029405780ae178c3e1406380120e6202fc6f500a5015e030802300ae017c29b83c280bf096402b802300a61ae40b78df111e2231c2cb827d0cbe36b202bc46500a702ec02b8023001201040298a0505ba16744b1805f051608b41298249033e1ddc3a68457024e036a02fc05f00460024665405f8046002400b804080af008c00480611a85014e03d80230012356c2bf80bb1ab9013602982870099014e6e28581004600246a5404f81aa017c0b58da107ea3672026c01f0047018c011404991f6053422540238046015c02980408047015c02680a10132024c2f7804f074601240118d6f00a634b42ce831f140a08646bc801705ba132c66284750d2e1bdc7168d390c221a6413e86390c66119c258848e80af024c02680c700ae317c11980fd0d7a174c616804f004635bc1ff804d00922fe433f86cb0626083202bc093018e16740268099009e008c6b7831f043235e404b84cb0d7a005c2e9880f010a3092026cd010132013c0118d6f00ae01346bc84bb0d7e0c9c07b889d00e5015e0118d6f0132024c25d804d1af21afc02785d300ae0292051c00f0b71013602680930162008c6b780990142013c05185f11aed028e6b580a31a0102c60aa85b90132013c0118d6f001e02960088c5f0d5a3342026c0990142008c6b7804f0996024c128826508e635ac680804d1aed02860498027097502660248d70810b008c6b7804f063e35e4265880f01fe334a027c1c30131012605d809280670a1c03e40238142008c32282871ae9008e01180a11ae1008e05080230b4e013a011cd6b0092168c0e180331ada19146ba8575010a07b40f486cd10b235dc036822b0e96029466884ad1156091416e8259034e1b5c10a8022814b00442e986c2809311140248040813300cc6b64097814a038a037c01900dd018e2ce8062810705f402240598fde00da01cc0091add00ce6b380330b4600e426083e304460e741fc83e518be014c697801517f201643c081fd010615d4616405983ba07bc3b68c2c807300e41eb84ba807300542e9807b1ae2016401c8d7680b3168c366809280731a2428140338a06359c03d8033002a169c106862100f635c434487591aed00ce6b78d671ad6005400d8c5f0066340409a807b1ae213345fc8b6d193618842b28039019a0164238846d012e02641408289016100ce3108bf91ad601ec6b882510dfe326c42780df1aee1b7c6ba84bb1c8200ca01cc07b1ae21ae437282510dfe213c06f80b31aee1b7c01c819f084a35d2057c28b08fe090c0b488f0815b00246b640a980121bba053c395071a07e4168404d8bb20132052c1ed0cf5013e6b985810c8a34bc0278d74814711cc3ae87070ab2359c063889d1ae502862d1806280d3007400c833d00d2054c2ae80a6813708d46234095980632a42a68db8812719146ba407780ee0a3c23a82cb0f4e02dc3d54069822201a4085409182e6377a01fc23f007d0236006802703a1022e34a82a30bca20041ee82568113) (ReplayFast.packedGroup 6 0x106400c8c688007005c002800b0012001c001801f004200ac00a8024803f00140058009109e008400386c30ef200ac20c801918f5000e002801b001a1b3c3a08003122a0d2c0264017801600240068021002600ac5ff8c0917da01dc6068017079500561e68508801b005400e8013001a001c0108019004e00ac04683cd0eaa1de428e879f0a510056000801d002600340038dd119ce0e0c35c8dfd004200640158317073d001e0038015000e007c011865d003a3392012c01918ad007e00f8007003a337a011c01b0076017200fc007004e005600e8510800f000400a802703ae004c0068007180a32ac6e480891b8d001e0038786802b004c00a8da5004200ac2c780011b4e1b0c29040158036008401580530026005401d8c05181a181c60740158036030c00181ad0306096448b802d007600541c282791956197465a401580f214a2001c01f003606b40c18259122e245400980a703f207941c38809055e09f43d380030462026a008c0210055002600580230072006c0048d730afe35d400880270091004600480930036004400486210095004600080091ae635c4008801519a200ac64d857f1aea009c6b580770d3e35da011c01b001600240118049004e024a011c00b004600940158009005e317c0078620805f00040048d71078e0ffc310801119a2240410687630125009600480150c41008e005800901261d8c00d80090581002e00580451a5d002e0008d4d003600dc0118d4b001635541748043005600fc2cd84c11c721b146a94023804600cc5fa402380361abc01b80250c161b0c3c286c7003635546a782e90dd9007e0e1801b8062008c00f80310b3a1b3401a801b000200c40178022806b00d401880230012182c213800f008205dc24f401b806a00c40118009007a011c25b80310b3a00c4011828d0812006c10c87790fbe00ac239877e807b00f402380310046019c0048041006a01440158043002a013c26d867880a300c401180090082014402a803107e2008a02ac0310046019c01a8c691b5e05cc6d240518062008c0048041006a014201ec031004600240208035007a010c015804700a30cb4332404780c600c201ec0310046019c01e802b008e37240488c7a808f00c40118009008200d42398e47087e1e6c3a580471b4a17cc65540478062008c004804107fe121a01ec0310046002402080470079013e01a80310046369465581f31809011e1d1803100460024020803509b602f465281a1082e14fa01ec03509b636b201ac0310046002403e85df0f8600c2019c00f008100c60008d890ade00c46b380091a7500c601880331afa01140d68c9d003a335c0098bfb0306009c01082591b1a00d40154033803a335c0098bfb109e3272018c0451b1e022c00b853a80571bbc6dd803d187e00c4004802b1ad900c601983e90062078c3b680091ada00646384033806636da01ec0091ada00040188013003a245401e86cf0e82013413e834b012900c60188d84806700c46c28033035e009c6d14033801235b40d7865d00763702018c0a9004500be0048652805b011400287a70d8e09f439e804c800f01140d68183122e1a541268006802f01140d6801d032e0a74153864304e60abc48a400d81160112001c045000623143d3874104fa0132003c0451012086c07840018002005c2438017006215bc0068007002f00b400080410012005c016800100820024322400180620004023800c800300340008036801b0034016802f088a34d2017c00d005a1eea006c02d001a024a016c02d008a003415a8031055614ec01d825e805b17ac017829f053200b402b807f033200cc125822100d100ce05c8056805b01140168019010d00b603a8081005a00742f5815d00de03740fb803302121e1c0824033805a0574017829f00620e3c108831b010616642d2402d805e0a7c14c826d00da01bc137802c805f065432f83df0089005e6ba800d8bba1e1c0064001802e0004022804f005e06b448a8963029e0d2c110821b101100be0008033005e014c15a8001008a00c40284053851e01140d6818304b209143a68dfd08ae014a027c04f0002004c1c44053851e049a028cd8f0076377a027c001008a06b401889150306245c12c81e5072e1e9a026c8090a622452019c03100f6361403d804d006600f420882b51b810136009800080670114000402b8026300a000c02b00020024019403f813a0102015c03f001e00042ab8d79009a010401582e9067e326a026c0311ace000401f8557009d00fe00084bb0c42155c6bc80310822359a000c03f0002007a01fc001012500be08c800919a200bc08c803b056a33ba01dc1ad0b8500be0188cd6805700c46b3400d800200743b18009001a00c46bc8d6b1ace04cc3108410801b009c02b40018002009c000803f00b600c4022844500a50006000803b001a00ec0048d6b000200ec01f8009009a18842fa86bd00560e1c017804f826635e2026c00900971d8c160403d825632a201dc03f008a00ec02583d30c16003c01e404b8076011402480d504a2385c025858119d237641458e00809735e40868d72809300dc6b5403b808a012469780411996003c145860b0c8200ea024c0371a5900fe01f8031025900fe000803f0092003615a800c809300243b18d78807f002400080310caa359c006c5dd00f6)) (q (ReplayFast.packedGroup 2 0x303c65a81a102f22382004c0d50001001e002803700350016002844500010016022800382ce0006005800900060004656800d1b4e000400d8013035a301c44c802c8007006c0058009001a000c652801d190e0084015803b196a014c3354003801200740058009001a001c00b80050006337c36187790022) (ReplayFast.packedGroup 1 0xc0078001003600a400240038006002400280070002006c30582750d9e0ba439387310ea6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25729 : (runProg 6 (evenMask 217) (s25729,get4 s25729 0) p25729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h98 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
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
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s25729 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3877,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1151,Z5305,Z1151,Z1151⟩,⟨(R Z1998 u55 55),Z6831,(R Z1998 u55 55),(R Z1998 u55 55)⟩,Z2978⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4905,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1363,Z5958,Z1363,Z1363⟩,⟨Z2217,Z7156,Z2217,Z2217⟩,Z3166⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4995,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1503,(R (R (R Z6194 u34 34) u74 74) u98 98),Z1503,Z1503⟩,⟨(R u48 Z2350 48),(R (R Z7413 u34 34) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3420⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5133,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1642 32),(R (R Z6453 u34 34) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7635,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3666⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4745,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1209 32),Z5453,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z378,Z4929,Z378,Z378⟩,⟨Z1399,(R Z6010 u118 118),Z1399,Z1399⟩,⟨(R u48 Z2249 48),(R Z7235 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3236 u55 55)⟩,⟨⟨Z692,Z5019,Z692,Z692⟩,⟨Z1519,(R (R Z6254 u34 34) u98 98),Z1519,Z1519⟩,⟨(R u112 Z2389 112),Z7472,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3455⟩,⟨⟨Z992,Z5184,Z992,Z992⟩,⟨(R u96 Z1658 96),Z6526,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2725 113),Z7687,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4776,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1255,Z5692,Z1255,Z1255⟩,⟨Z2110,(R (R Z6993 u34 34) u98 98),Z2110,Z2110⟩,Z3075⟩,⟨⟨(R Z484 u9 9),Z4946,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1426 32),Z6066,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,(R Z7292 u74 74),Z2295,Z2295⟩,Z3318⟩,⟨⟨Z741,Z5056,Z741,Z741⟩,⟨(R u96 Z1557 96),Z6316,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2431 112),Z7511,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3524⟩,⟨⟨Z1036,Z5217,Z1036,Z1036⟩,⟨(R u116 Z1850 116),Z6592,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u119 Z2828 119),(R (R Z7740 u34 34) u98 98),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3783⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4840,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1316,Z5746,Z1316,Z1316⟩,⟨Z2168,(R (R Z7108 u34 34) u98 98),Z2168,Z2168⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z588,Z4970,Z588,Z588⟩,⟨Z1476,Z6136,Z1476,Z1476⟩,⟨Z2332,Z7345,Z2332,Z2332⟩,Z3341⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5077,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),Z6398,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2474 112),Z7545,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3613⟩,⟨⟨Z1102,Z5263,Z1102,Z1102⟩,⟨(R (R Z1922 u69 69) u97 97),Z6712,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2930 113),Z7775,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1165,Z5312,Z1165,Z1165⟩,⟨(R u119 Z2015 119),(R (R (R Z6843 u34 34) u98 98) u118 118),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z2988⟩,⟨⟨(R u67 Z333 67),Z4912,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1372,Z5970,Z1372,Z1372⟩,⟨Z2229,(R Z7186 u74 74),Z2229,Z2229⟩,Z3181⟩,⟨⟨Z660,Z5000,Z660,Z660⟩,⟨Z1507,(R Z6204 u74 74),Z1507,Z1507⟩,⟨(R u48 Z2360 48),(R (R Z7434 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3430⟩,⟨⟨Z941,Z5140,Z941,Z941⟩,⟨(R u96 Z1646 96),Z6460,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 Z2672 116),(R (R Z7645 u34 34) u98 98),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3672⟩⟩,⟨⟨⟨Z153,Z4752,Z153,Z153⟩,⟨(R u32 Z1221 32),Z5536,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R (R Z6936 u34 34) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3032⟩,⟨⟨Z404,Z4933,Z404,Z404⟩,⟨Z1405,Z6030,Z1405,Z1405⟩,⟨(R u48 Z2260 48),(R (R (R Z7248 u34 34) u74 74) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u119 Z3257 119)⟩,⟨⟨Z705,Z5030,Z705,Z705⟩,⟨(R u32 Z1523 32),(R Z6274 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2403 48),Z7487,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3498⟩,⟨⟨Z1016,Z5193,Z1016,Z1016⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z6549 u34 34) u98 98) u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2749,(R (R (R Z7692 u34 34) u98 98) u118 118),Z2749,Z2749⟩,Z3738⟩⟩,⟨⟨⟨Z187,Z4792,Z187,Z187⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5705,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6999 u34 34) u98 98),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3082⟩,⟨⟨Z522,Z4950,Z522,Z522⟩,⟨(R u96 Z1440 96),Z6094,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2311,Z7309,Z2311,Z2311⟩,Z3322⟩,⟨⟨Z766,Z5060,Z766,Z766⟩,⟨(R u96 Z1561 96),Z6354,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2435 112),(R (R Z7522 u34 34) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3531⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5230,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1873,Z6602,Z1873,Z1873⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7746 u34 34) u98 98),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3826⟩⟩,⟨⟨⟨Z293,Z4854,Z293,Z293⟩,⟨Z1335,Z5816,Z1335,Z1335⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z7118 u34 34) u98 98),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3146⟩,⟨⟨(R Z613 u74 74),Z4974,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1484,(R Z6150 u118 118),Z1484,Z1484⟩,⟨Z2338,(R (R (R Z7357 u34 34) u98 98) u118 118),Z2338,Z2338⟩,Z3372⟩,⟨⟨Z894,Z5093,Z894,Z894⟩,⟨(R u96 Z1603 96),Z6408,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2478 112),Z7569,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3617⟩,⟨⟨Z1122,Z5267,Z1122,Z1122⟩,⟨Z1934,(R (R (R Z6754 u34 34) u74 74) u98 98),Z1934,Z1934⟩,⟨(R u113 Z2937 113),Z7802,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3886,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u119 Z1181 119),Z5368,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2025,Z6848,Z2025,Z2025⟩,(R Z2996 u114 114)⟩,⟨⟨(R Z350 u69 69),Z4921,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1377,Z5986,Z1377,Z1377⟩,⟨Z2238,(R (R (R Z7205 u34 34) u74 74) u98 98),Z2238,Z2238⟩,(R Z3206 u118 118)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5006,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1511,(R Z6224 u74 74),Z1511,Z1511⟩,⟨(R u112 Z2375 112),(R (R Z7445 u34 34) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3439⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5144,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1650 96),(R (R Z6493 u34 34) u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7651 u34 34) u98 98),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3697⟩⟩,⟨⟨⟨Z159,Z4760,Z159,Z159⟩,⟨(R u96 Z1236 96),Z5543,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R Z6977 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3046 u115 115)⟩,⟨⟨Z472,Z4938,Z472,Z472⟩,⟨Z1410,Z6042,Z1410,Z1410⟩,⟨(R u112 Z2274 112),(R (R (R Z7254 u34 34) u74 74) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z723 u74 74),Z5035,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1533 32),Z6286,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2407 48),Z7493,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3505⟩,⟨⟨(R u116 Z1024 116),Z5197,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u67 Z1798 67),(R (R Z6557 u34 34) u98 98),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨Z2754,Z7704,Z2754,Z2754⟩,Z3759⟩⟩,⟨⟨⟨Z260,Z4805,Z260,Z260⟩,⟨(R (R Z1301 u73 73) u81 81),Z5727,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2140,(R (R (R Z7043 u34 34) u74 74) u98 98),Z2140,Z2140⟩,(R u116 Z3093 116)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4956,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z6110,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2315,(R (R Z7322 u34 34) u98 98),Z2315,Z2315⟩,Z3326⟩,⟨⟨Z774,Z5065,Z774,Z774⟩,⟨(R u32 Z1575 32),(R (R Z6363 u34 34) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2457 48),(R (R Z7528 u34 34) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3559⟩,⟨⟨Z1070,Z5252,Z1070,Z1070⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6636 u118 118),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2840,(R (R Z7752 u34 34) u98 98),Z2840,Z2840⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4870,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1348,Z5855,Z1348,Z1348⟩,⟨Z2202,(R (R Z7128 u34 34) u98 98),Z2202,Z2202⟩,Z3153⟩,⟨⟨Z618,Z4979,Z618,Z618⟩,⟨Z1489,Z6166,Z1489,Z1489⟩,⟨Z2342,Z7362,Z2342,Z2342⟩,Z3388⟩,⟨⟨(R u50 Z899 50),Z5106,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1607 96),Z6416,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2482 112),(R (R Z7590 u34 34) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3644⟩,⟨⟨Z1129,Z5277,Z1129,Z1129⟩,⟨Z1959,(R (R Z6783 u34 34) u98 98),Z1959,Z1959⟩,(R u50 Z2957 50),Z3867⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4739,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u119 Z1190 119),Z5380,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2039 48),(R Z6903 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3005⟩,⟨⟨Z360,Z4925,Z360,Z360⟩,⟨Z1388,Z5998,Z1388,Z1388⟩,⟨Z2242,(R Z7216 u74 74),Z2242,Z2242⟩,Z3211⟩,⟨⟨Z677,Z5015,Z677,Z677⟩,⟨Z1515,Z6244,Z1515,Z1515⟩,⟨(R u112 Z2385 112),(R (R Z7451 u34 34) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3447⟩,⟨⟨(R u67 Z970 67),Z5152,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u96 Z1654 96),Z6500,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7659,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3704⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4769,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1244 96),Z5652,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6989,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,(R Z3051 u115 115)⟩,⟨⟨Z476,Z4942,Z476,Z476⟩,⟨(R u32 Z1414 32),Z6054,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2281 112),(R Z7271 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z737,Z5046,Z737,Z737⟩,⟨(R u96 Z1547 96),Z6294,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2411 48),Z7499,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3514⟩,⟨⟨Z1029,Z5206,Z1029,Z1029⟩,⟨Z1818,(R (R Z6564 u34 34) u98 98),Z1818,Z1818⟩,⟨(R u119 Z2817 119),(R (R Z7734 u34 34) u98 98),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3763⟩⟩,⟨⟨⟨Z265,Z4817,Z265,Z265⟩,⟨Z1307,Z5742,Z1307,Z1307⟩,⟨Z2159,(R (R Z7072 u34 34) u98 98),Z2159,Z2159⟩,Z3109⟩,⟨⟨(R u67 Z558 67),Z4966,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1457 96),Z6120,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2326,Z7334,Z2326,Z2326⟩,Z3333⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5069,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1579 32),Z6371,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2466 48),Z7532,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3566⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5259,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1911,(R Z6680 u118 118),Z1911,Z1911⟩,⟨(R u113 Z2921 113),(R (R (R Z7762 u34 34) u98 98) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3852⟩⟩,⟨⟨⟨Z309,Z4892,Z309,Z309⟩,⟨(R Z1356 u74 74),Z5872,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2208,(R (R Z7134 u34 34) u98 98),Z2208,Z2208⟩,Z3157⟩,⟨⟨Z634,Z4991,Z634,Z634⟩,⟨Z1499,(R Z6180 u74 74),Z1499,Z1499⟩,⟨Z2346,Z7403,Z2346,Z2346⟩,Z3397⟩,⟨⟨(R Z904 u17 17),Z5116,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u32 Z1629 32),Z6442,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2487 112),(R (R Z7596 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3651⟩,⟨⟨(R Z1145 u118 118),Z5301,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1977,(R (R Z6808 u34 34) u98 98),Z1977,Z1977⟩,Z2962,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1159,Z5306,Z1159,Z1159⟩,⟨Z2004,(R (R Z6839 u34 34) u98 98),Z2004,Z2004⟩,Z2979⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4907,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1368,Z5960,Z1368,Z1368⟩,⟨Z2223,(R Z7165 u118 118),Z2223,Z2223⟩,Z3167⟩,⟨⟨Z647,Z4996,Z647,Z647⟩,⟨Z1504,(R (R (R Z6196 u34 34) u74 74) u98 98),Z1504,Z1504⟩,⟨(R u48 Z2351 48),(R (R Z7424 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3424⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5137,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1643 96),(R (R Z6454 u34 34) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7638 u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3668⟩⟩,⟨⟨⟨(R u67 Z139 67),Z4746,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R u32 Z1210 32),Z5455,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),(R Z6915 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z379,Z4930,Z379,Z379⟩,⟨Z1401,Z6020,Z1401,Z1401⟩,⟨(R u48 Z2253 48),(R Z7236 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u119 Z3248 119)⟩,⟨⟨Z693,Z5020,Z693,Z693⟩,⟨(R u32 Z1520 32),Z6258,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2390 112),(R Z7480 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3456⟩,⟨⟨Z995,Z5185,Z995,Z995⟩,⟨Z1765,(R (R Z6534 u34 34) u98 98),Z1765,Z1765⟩,⟨(R u113 Z2726 113),(R (R Z7688 u34 34) u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4778,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5697,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2121,(R (R Z6994 u34 34) u98 98),Z2121,Z2121⟩,(R Z3077 u52 52)⟩,⟨⟨Z512,Z4947,Z512,Z512⟩,⟨(R u32 Z1430 32),Z6070,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2303,(R (R Z7297 u34 34) u98 98),Z2303,Z2303⟩,Z3319⟩,⟨⟨Z742,Z5057,Z742,Z742⟩,⟨(R u96 Z1558 96),Z6342,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2432 112),(R (R Z7512 u34 34) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3525⟩,⟨⟨Z1042,Z5224,Z1042,Z1042⟩,⟨(R u116 Z1852 116),Z6594,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u119 Z2829 119),(R (R Z7741 u34 34) u98 98),(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3810⟩⟩,⟨⟨⟨Z287,Z4843,Z287,Z287⟩,⟨Z1317,Z5774,Z1317,Z1317⟩,⟨(R (R Z2184 u74 74) u98 98),Z7109,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z590,Z4971,Z590,Z590⟩,⟨Z1481,Z6138,Z1481,Z1481⟩,⟨Z2334,(R (R Z7353 u34 34) u98 98),Z2334,Z2334⟩,Z3351⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5078,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),Z6402,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2475 112),Z7551,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3614⟩,⟨⟨Z1105,Z5264,Z1105,Z1105⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6721 u34 34) u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2933 113),Z7781,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1175,Z5342,Z1175,Z1175⟩,⟨Z2016,(R (R Z6845 u34 34) u98 98),Z2016,Z2016⟩,Z2991⟩,⟨⟨Z336,Z4913,Z336,Z336⟩,⟨Z1374,Z5974,Z1374,Z1374⟩,⟨Z2231,(R (R (R Z7192 u34 34) u74 74) u98 98),Z2231,Z2231⟩,Z3182⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5001,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1508,(R Z6206 u74 74),Z1508,Z1508⟩,⟨(R u48 Z2361 48),Z7435,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3434⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5141,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1647 96),Z6467,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 Z2673 116),(R (R (R Z7647 u34 34) u98 98) u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3675⟩⟩,⟨⟨⟨Z154,Z4754,Z154,Z154⟩,⟨(R u96 Z1229 96),Z5537,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R (R Z6949 u34 34) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3035⟩,⟨⟨Z405,Z4934,Z405,Z405⟩,⟨Z1407,(R Z6034 u74 74),Z1407,Z1407⟩,⟨(R u48 Z2261 48),(R (R (R Z7249 u34 34) u74 74) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3260⟩,⟨⟨Z706,Z5031,Z706,Z706⟩,⟨(R u32 Z1530 32),(R Z6276 u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2404 48),Z7489,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3500⟩,⟨⟨Z1017,Z5194,Z1017,Z1017⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z6550 u34 34) u98 98) u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2750,(R (R Z7694 u34 34) u98 98),Z2750,Z2750⟩,Z3741⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4794,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1281,Z5706,Z1281,Z1281⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7000 u34 34) u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u116 Z3086 116)⟩,⟨⟨Z531,Z4951,Z531,Z531⟩,⟨(R u96 Z1444 96),Z6098,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R (R Z7310 u34 34) u98 98),Z2312,Z2312⟩,Z3323⟩,⟨⟨Z771,Z5062,Z771,Z771⟩,⟨Z1572,Z6356,Z1572,Z1572⟩,⟨(R u112 Z2436 112),(R (R Z7523 u34 34) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3533⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5236,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6622,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7747 u34 34) u98 98),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4860,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1337,Z5834,Z1337,Z1337⟩,⟨Z2189,Z7119,Z2189,Z2189⟩,Z3147⟩,⟨⟨(R Z614 u74 74),Z4976,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1485,Z6158,Z1485,Z1485⟩,⟨Z2339,(R (R Z7359 u34 34) u98 98),Z2339,Z2339⟩,Z3375⟩,⟨⟨(R u50 Z896 50),Z5097,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1604 96),(R (R Z6410 u34 34) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2479 112),(R (R Z7578 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3618⟩,⟨⟨Z1124,Z5269,Z1124,Z1124⟩,⟨(R Z1946 u34 34),Z6768,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2939 113),Z7817,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4733,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u119 Z1187 119),Z5375,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u48 Z2032 48),Z6867,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z2997 u114 114)⟩,⟨⟨Z353,Z4922,Z353,Z353⟩,⟨Z1379,(R (R Z5990 u34 34) u98 98),Z1379,Z1379⟩,⟨Z2239,(R Z7213 u74 74),Z2239,Z2239⟩,Z3207⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5007,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1512,(R Z6228 u74 74),Z1512,Z1512⟩,⟨(R u112 Z2376 112),(R (R Z7446 u34 34) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3443⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5145,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1651 96),(R (R Z6494 u34 34) u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7652,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3699⟩⟩,⟨⟨⟨Z160,Z4762,Z160,Z160⟩,⟨(R u96 Z1238 96),Z5586,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R (R Z6982 u34 34) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3047 u115 115)⟩,⟨⟨Z473,Z4939,Z473,Z473⟩,⟨Z1411,Z6046,Z1411,Z1411⟩,⟨(R u112 Z2275 112),(R (R (R Z7255 u34 34) u74 74) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z724,Z5036,Z724,Z724⟩,⟨(R u32 Z1534 32),Z6288,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2408 48),Z7494,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3506⟩,⟨⟨(R u116 Z1025 116),Z5198,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u67 Z1800 67),(R (R Z6558 u34 34) u98 98),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R Z2758 u53 53),Z7711,(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3760⟩⟩,⟨⟨⟨Z261,Z4807,Z261,Z261⟩,⟨(R (R Z1304 u73 73) u81 81),Z5733,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2143,(R Z7050 u74 74),Z2143,Z2143⟩,Z3101⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4957,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z6112,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2316,(R Z7327 u118 118),Z2316,Z2316⟩,Z3327⟩,⟨⟨Z775,Z5066,Z775,Z775⟩,⟨(R u32 Z1576 32),(R (R Z6364 u34 34) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2458 48),(R (R Z7529 u34 34) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3560⟩,⟨⟨Z1077,Z5253,Z1077,Z1077⟩,⟨Z1899,Z6646,Z1899,Z1899⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R Z7753 u34 34) u98 98),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z3831⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4877,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1351,Z5856,Z1351,Z1351⟩,⟨Z2203,(R (R Z7129 u34 34) u98 98),Z2203,Z2203⟩,Z3154⟩,⟨⟨Z621,Z4981,Z621,Z621⟩,⟨Z1490,Z6168,Z1490,Z1490⟩,⟨Z2343,Z7381,Z2343,Z2343⟩,Z3393⟩,⟨⟨(R u50 Z901 50),Z5107,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1608 96),Z6424,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z7592 u34 34) u98 98) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3645⟩,⟨⟨Z1133,Z5287,Z1133,Z1133⟩,⟨(R (R Z1971 u98 98) u118 118),Z6794,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,Z2958,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4740,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u119 Z1192 119),Z5417,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2041 48),(R Z6904 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3006⟩,⟨⟨Z372,Z4926,Z372,Z372⟩,⟨Z1390,Z6001,Z1390,Z1390⟩,⟨(R u48 Z2243 48),(R (R (R Z7217 u34 34) u74 74) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3233 u55 55)⟩,⟨⟨Z678,Z5016,Z678,Z678⟩,⟨Z1516,Z6246,Z1516,Z1516⟩,⟨(R u112 Z2386 112),(R (R Z7452 u34 34) u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3451⟩,⟨⟨(R u67 Z979 67),Z5167,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1655 96),Z6508,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7665,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3706⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4773,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1245 96),Z5658,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6990,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3052⟩,⟨⟨Z479,Z4943,Z479,Z479⟩,⟨(R u32 Z1419 32),(R (R Z6061 u34 34) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),(R Z7277 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z738,Z5049,Z738,Z738⟩,⟨(R u96 Z1548 96),Z6298,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),(R (R Z7502 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3519⟩,⟨⟨(R u116 Z1030 116),Z5207,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1825,(R (R Z6566 u34 34) u98 98),Z1825,Z1825⟩,⟨(R u119 Z2821 119),(R (R (R Z7736 u34 34) u98 98) u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3764⟩⟩,⟨⟨⟨Z267,Z4820,Z267,Z267⟩,⟨Z1313,Z5743,Z1313,Z1313⟩,⟨(R Z2161 u34 34),Z7079,(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3115⟩,⟨⟨(R Z561 u73 73),Z4967,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1458 96),Z6122,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2328,Z7335,Z2328,Z2328⟩,Z3335⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5070,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1580 32),Z6374,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2471 48),(R Z7534 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3572⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5260,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z1918 u97 97),(R Z6684 u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2924 113),(R (R Z7766 u34 34) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3854⟩⟩,⟨⟨⟨Z310,Z4900,Z310,Z310⟩,⟨(R Z1359 u74 74),Z5883,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2209,(R (R Z7135 u34 34) u98 98),Z2209,Z2209⟩,Z3158⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4992,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1500,(R Z6182 u74 74),Z1500,Z1500⟩,⟨Z2347,Z7404,Z2347,Z2347⟩,Z3399⟩,⟨⟨Z920,Z5122,Z920,Z920⟩,⟨(R u32 Z1632 32),Z6444,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2515 113),Z7617,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3660⟩,⟨⟨(R Z1147 u118 118),Z5302,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1978,(R (R Z6819 u34 34) u98 98),Z1978,Z1978⟩,Z2965,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1160,Z5309,Z1160,Z1160⟩,⟨(R u119 Z2009 119),(R (R Z6840 u34 34) u98 98),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z2984⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4910,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1370,(R Z5962 u74 74),Z1370,Z1370⟩,⟨Z2226,(R Z7177 u74 74),Z2226,Z2226⟩,Z3175⟩,⟨⟨Z648,Z4997,Z648,Z648⟩,⟨Z1505,(R Z6198 u74 74),Z1505,Z1505⟩,⟨(R u48 Z2352 48),Z7425,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3425⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5138,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1644 96),(R (R Z6455 u34 34) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R Z7643 u34 34) u98 98),(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R u50 (R Z2548 u34 34) 50) u52 52)⟩,Z3670⟩⟩,⟨⟨⟨Z141,Z4750,Z141,Z141⟩,⟨(R u32 Z1218 32),Z5459,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),Z6919,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3026⟩,⟨⟨Z391,Z4931,Z391,Z391⟩,⟨Z1402,Z6022,Z1402,Z1402⟩,⟨(R u48 Z2254 48),(R (R (R Z7238 u34 34) u74 74) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u119 Z3252 119)⟩,⟨⟨Z695,Z5021,Z695,Z695⟩,⟨(R u32 Z1521 32),Z6260,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2401,(R Z7481 u118 118),Z2401,Z2401⟩,Z3467⟩,⟨⟨Z997,Z5186,Z997,Z997⟩,⟨Z1770,(R (R Z6538 u34 34) u98 98),Z1770,Z1770⟩,⟨(R u50 Z2745 50),(R (R Z7689 u34 34) u98 98),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3724⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4779,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5700,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z6996 u34 34) u98 98) u118 118),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R Z3078 u52 52)⟩,⟨⟨Z518,Z4948,Z518,Z518⟩,⟨(R u32 Z1431 32),Z6074,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2305,Z7307,Z2305,Z2305⟩,Z3320⟩,⟨⟨Z748,Z5058,Z748,Z748⟩,⟨(R u96 Z1559 96),Z6344,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2433 112),Z7520,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3528⟩,⟨⟨Z1044,Z5225,Z1044,Z1044⟩,⟨(R Z1866 u98 98),Z6596,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u119 Z2833 119),(R (R (R Z7743 u34 34) u98 98) u118 118),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3817⟩⟩,⟨⟨⟨Z288,Z4848,Z288,Z288⟩,⟨Z1328,Z5785,Z1328,Z1328⟩,⟨(R (R Z2186 u74 74) u98 98),Z7110,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z591,Z4972,Z591,Z591⟩,⟨Z1482,Z6142,Z1482,Z1482⟩,⟨Z2335,(R (R Z7354 u34 34) u98 98),Z2335,Z2335⟩,Z3352⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5083,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),Z6404,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2476 112),Z7566,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3615⟩,⟨⟨Z1116,Z5265,Z1116,Z1116⟩,⟨Z1924,(R (R Z6738 u34 34) u98 98),Z1924,Z1924⟩,⟨(R u113 Z2934 113),(R Z7789 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1177,Z5353,Z1177,Z1177⟩,⟨(R u119 Z2019 119),(R (R Z6846 u34 34) u98 98),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z2993 u114 114)⟩,⟨⟨(R u67 Z343 67),Z4914,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1375,Z5978,Z1375,Z1375⟩,⟨Z2236,(R Z7203 u74 74),Z2236,Z2236⟩,Z3184⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5002,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1509,(R Z6208 u74 74),Z1509,Z1509⟩,⟨(R u48 Z2362 48),Z7437,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3436⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5142,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1648 96),(R Z6474 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 Z2674 116),(R (R Z7649 u34 34) u98 98),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3677⟩⟩,⟨⟨⟨Z155,Z4756,Z155,Z155⟩,⟨(R u96 Z1232 96),Z5540,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),(R (R Z6961 u34 34) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3037⟩,⟨⟨Z470,Z4935,Z470,Z470⟩,⟨Z1408,(R Z6035 u74 74),Z1408,Z1408⟩,⟨(R u112 Z2269 112),(R (R (R Z7250 u34 34) u74 74) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3264⟩,⟨⟨(R Z720 u74 74),Z5033,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1531 32),Z6282,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2405 48),Z7490,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3501⟩,⟨⟨(R u116 Z1019 116),Z5195,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z6551 u34 34) u98 98) u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2751 50),(R (R Z7695 u34 34) u98 98),(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3756⟩⟩,⟨⟨⟨Z247,Z4799,Z247,Z247⟩,⟨Z1284,Z5707,Z1284,Z1284⟩,⟨Z2136,(R Z7029 u118 118),Z2136,Z2136⟩,(R u116 Z3087 116)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4952,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),(R Z6102 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,Z7318,Z2313,Z2313⟩,Z3324⟩,⟨⟨Z772,Z5063,Z772,Z772⟩,⟨(R u32 Z1573 32),(R (R Z6361 u34 34) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2437 112),(R (R Z7524 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3555⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5242,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6624,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R (R Z7749 u34 34) u98 98) u118 118),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4862,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1338,Z5837,Z1338,Z1338⟩,⟨Z2193,Z7121,Z2193,Z2193⟩,Z3151⟩,⟨⟨Z616,Z4977,Z616,Z616⟩,⟨Z1486,Z6162,Z1486,Z1486⟩,⟨Z2340,(R (R Z7360 u34 34) u98 98),Z2340,Z2340⟩,Z3384⟩,⟨⟨Z897,Z5103,Z897,Z897⟩,⟨(R u96 Z1605 96),(R (R Z6411 u34 34) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2480 112),(R (R Z7588 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3619⟩,⟨⟨Z1126,Z5271,Z1126,Z1126⟩,⟨(R Z1950 u34 34),(R (R Z6769 u34 34) u98 98),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2942,Z7831,Z2942,Z2942⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4734,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1188,Z5376,Z1188,Z1188⟩,⟨(R u48 Z2035 48),(R (R Z6891 u34 34) u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2998 u114 114)⟩,⟨⟨Z354,Z4923,Z354,Z354⟩,⟨Z1380,(R (R Z5992 u34 34) u98 98),Z1380,Z1380⟩,⟨Z2240,(R Z7214 u74 74),Z2240,Z2240⟩,(R Z3208 u118 118)⟩,⟨⟨Z671,Z5013,Z671,Z671⟩,⟨Z1513,Z6236,Z1513,Z1513⟩,⟨(R u112 Z2377 112),(R (R (R Z7448 u34 34) u98 98) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3445⟩,⟨⟨Z967,Z5146,Z967,Z967⟩,⟨(R u96 Z1652 96),(R (R Z6495 u34 34) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7655 u118 118),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3701⟩⟩,⟨⟨⟨Z161,Z4763,Z161,Z161⟩,⟨(R u96 Z1241 96),Z5603,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,Z6983,Z2083,Z2083⟩,(R Z3049 u115 115)⟩,⟨⟨Z474,Z4940,Z474,Z474⟩,⟨Z1412,Z6048,Z1412,Z1412⟩,⟨(R u112 Z2279 112),(R (R (R Z7256 u34 34) u74 74) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z735,Z5042,Z735,Z735⟩,⟨(R u32 Z1535 32),Z6290,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2409 48),(R Z7496 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3510⟩,⟨⟨Z1027,Z5200,Z1027,Z1027⟩,⟨(R u67 Z1809 67),(R (R Z6559 u34 34) u98 98),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u119 Z2815 119),Z7717,(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3761⟩⟩,⟨⟨⟨Z262,Z4808,Z262,Z262⟩,⟨(R (R Z1305 u73 73) u81 81),Z5738,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2146,Z7057,Z2146,Z2146⟩,Z3105⟩,⟨⟨(R u67 Z555 67),Z4958,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1452 96),Z6114,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2318,Z7332,Z2318,Z2318⟩,Z3328⟩,⟨⟨Z777,Z5067,Z777,Z777⟩,⟨(R u32 Z1577 32),Z6366,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2461 48),(R (R Z7530 u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3561⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5257,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1900,Z6648,Z1900,Z1900⟩,⟨(R u119 (R u116 Z2872 116) 119),(R (R (R Z7760 u34 34) u98 98) u118 118),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩,Z3832⟩⟩,⟨⟨⟨Z300,Z4878,Z300,Z300⟩,⟨(R Z1354 u74 74),Z5859,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2204,(R (R Z7130 u34 34) u98 98),Z2204,Z2204⟩,Z3155⟩,⟨⟨Z622,Z4983,Z622,Z622⟩,⟨Z1497,(R Z6178 u74 74),Z1497,Z1497⟩,⟨Z2344,Z7397,Z2344,Z2344⟩,Z3394⟩,⟨⟨(R u50 Z902 50),Z5109,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1624,(R Z6432 u118 118),Z1624,Z1624⟩,⟨(R u112 Z2484 112),(R (R Z7594 u34 34) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3647⟩,⟨⟨Z1138,Z5293,Z1138,Z1138⟩,⟨(R Z1974 u118 118),(R (R Z6796 u34 34) u98 98),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2959,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4742,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u119 Z1194 119),Z5422,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2048 48),(R Z6905 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3009⟩,⟨⟨Z375,Z4927,Z375,Z375⟩,⟨Z1395,Z6002,Z1395,Z1395⟩,⟨(R u48 Z2247 48),(R (R (R Z7228 u34 34) u74 74) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3234⟩,⟨⟨Z679,Z5017,Z679,Z679⟩,⟨Z1517,Z6248,Z1517,Z1517⟩,⟨(R u112 Z2387 112),Z7460,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3452⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5178,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1656 96),(R Z6516 u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7666,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3708⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4774,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1247 96),Z5661,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6991,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3055⟩,⟨⟨(R Z480 u9 9),Z4944,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1420 32),(R (R Z6062 u34 34) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2286 112),(R (R Z7285 u74 74) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z739,Z5053,Z739,Z739⟩,⟨(R u96 Z1549 96),Z6300,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2429 112),Z7503,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3521⟩,⟨⟨(R u116 Z1031 116),Z5211,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1827,Z6576,Z1827,Z1827⟩,⟨(R u119 Z2822 119),(R (R Z7738 u34 34) u98 98),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3778⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4824,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1314,Z5744,Z1314,Z1314⟩,⟨(R Z2162 u34 34),(R (R Z7085 u34 34) u98 98),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3121⟩,⟨⟨Z565,Z4968,Z565,Z565⟩,⟨Z1466,(R (R Z6130 u34 34) u98 98),Z1466,Z1466⟩,⟨Z2329,Z7341,Z2329,Z2329⟩,Z3337⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5071,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),Z6394,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2472 112),Z7536,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3589⟩,⟨⟨Z1095,Z5261,Z1095,Z1095⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6686 u118 118),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2927 113),(R (R Z7767 u34 34) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3855⟩⟩,⟨⟨⟨Z320,Z4903,Z320,Z320⟩,⟨Z1360,Z5951,Z1360,Z1360⟩,⟨Z2210,(R (R Z7136 u34 34) u98 98),Z2210,Z2210⟩,Z3163⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4993,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1501,(R Z6186 u74 74),Z1501,Z1501⟩,⟨Z2348,Z7410,Z2348,Z2348⟩,Z3412⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5127,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1635 32),Z6446,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R Z7633 u34 34) u98 98),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3663⟩,⟨⟨Z1148,Z5303,Z1148,Z1148⟩,⟨Z1988,Z6821,Z1988,Z1988⟩,(R Z2969 u57 57),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1162,Z5311,Z1162,Z1162⟩,⟨Z2014,(R (R Z6841 u34 34) u98 98),Z2014,Z2014⟩,Z2985⟩,⟨⟨(R u67 Z332 67),Z4911,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1371,Z5966,Z1371,Z1371⟩,⟨Z2227,(R (R (R Z7178 u34 34) u74 74) u98 98),Z2227,Z2227⟩,Z3176⟩,⟨⟨Z654,Z4999,Z654,Z654⟩,⟨Z1506,(R Z6202 u74 74),Z1506,Z1506⟩,⟨(R u48 Z2359 48),Z7431,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3427⟩,⟨⟨Z936,Z5139,Z936,Z936⟩,⟨(R u96 Z1645 96),Z6458,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 Z2671 116),(R (R Z7644 u34 34) u98 98),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3671⟩⟩,⟨⟨⟨Z152,Z4751,Z152,Z152⟩,⟨(R u32 Z1219 32),Z5508,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R (R Z6922 u34 34) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3031⟩,⟨⟨Z403,Z4932,Z403,Z403⟩,⟨Z1404,Z6026,Z1404,Z1404⟩,⟨(R u48 Z2255 48),(R Z7240 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u119 Z3255 119)⟩,⟨⟨Z697,Z5029,Z697,Z697⟩,⟨(R u32 Z1522 32),Z6268,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2402 48),(R Z7482 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3495⟩,⟨⟨(R Z1015 u52 52),Z5192,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6542 u34 34) u98 98),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2748,(R (R Z7690 u34 34) u98 98),Z2748,Z2748⟩,Z3733⟩⟩,⟨⟨⟨Z186,Z4788,Z186,Z186⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5704,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6998 u34 34) u98 98),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u116 Z3080 116)⟩,⟨⟨Z519,Z4949,Z519,Z519⟩,⟨(R u32 Z1432 32),Z6076,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2307,Z7308,Z2307,Z2307⟩,Z3321⟩,⟨⟨Z764,Z5059,Z764,Z764⟩,⟨(R u96 Z1560 96),Z6346,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2434 112),Z7521,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3530⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5229,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1871,Z6600,Z1871,Z1871⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7745 u34 34) u98 98),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3823⟩⟩,⟨⟨⟨Z289,Z4853,Z289,Z289⟩,⟨Z1333,Z5788,Z1333,Z1333⟩,⟨(R (R Z2187 u74 74) u98 98),Z7111,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,Z3133⟩,⟨⟨(R Z612 u74 74),Z4973,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1483,Z6144,Z1483,Z1483⟩,⟨Z2336,(R (R Z7355 u34 34) u98 98),Z2336,Z2336⟩,Z3357⟩,⟨⟨Z883,Z5091,Z883,Z883⟩,⟨(R u96 Z1602 96),Z6406,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2477 112),(R (R Z7568 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3616⟩,⟨⟨Z1121,Z5266,Z1121,Z1121⟩,⟨Z1928,(R Z6752 u74 74),Z1928,Z1928⟩,⟨(R u113 Z2936 113),Z7794,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3885,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u119 Z1178 119),Z5362,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2020 119),(R (R Z6847 u34 34) u98 98),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R Z2994 u114 114)⟩,⟨⟨(R u67 Z344 67),Z4916,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1376,Z5982,Z1376,Z1376⟩,⟨Z2237,(R Z7204 u74 74),Z2237,Z2237⟩,Z3191⟩,⟨⟨(R Z668 u69 69),Z5004,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1510,(R (R Z6216 u74 74) u118 118),Z1510,Z1510⟩,⟨(R u48 Z2364 48),(R (R Z7444 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3437⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5143,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z6488,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7650 u34 34) u98 98),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3680⟩⟩,⟨⟨⟨Z158,Z4757,Z158,Z158⟩,⟨(R u96 Z1235 96),Z5541,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),(R (R Z6972 u34 34) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3044⟩,⟨⟨Z471,Z4936,Z471,Z471⟩,⟨Z1409,(R Z6036 u74 74),Z1409,Z1409⟩,⟨(R u112 Z2273 112),(R (R (R (R Z7252 u34 34) u74 74) u98 98) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z721,Z5034,Z721,Z721⟩,⟨(R u32 Z1532 32),Z6284,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2406 48),(R (R Z7491 u34 34) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3503⟩,⟨⟨(R u116 Z1022 116),Z5196,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1796,(R (R (R Z6552 u34 34) u98 98) u118 118),Z1796,Z1796⟩,⟨(R u50 Z2752 50),(R (R Z7696 u34 34) u98 98),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3758⟩⟩,⟨⟨⟨Z258,Z4802,Z258,Z258⟩,⟨Z1293,Z5712,Z1293,Z1293⟩,⟨Z2139,Z7035,Z2139,Z2139⟩,(R u116 Z3092 116)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4955,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z6108,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,Z7319,Z2314,Z2314⟩,Z3325⟩,⟨⟨Z773,Z5064,Z773,Z773⟩,⟨(R u32 Z1574 32),(R (R Z6362 u34 34) u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2456 48),(R (R (R Z7526 u34 34) u98 98) u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3557⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5247,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6626,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7751 u34 34) u98 98),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4868,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1342,Z5852,Z1342,Z1342⟩,⟨Z2198,(R Z7123 u118 118),Z2198,Z2198⟩,Z3152⟩,⟨⟨(R Z617 u74 74),Z4978,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1488,Z6164,Z1488,Z1488⟩,⟨Z2341,(R (R Z7361 u34 34) u98 98),Z2341,Z2341⟩,Z3385⟩,⟨⟨(R u50 Z898 50),Z5104,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1606 96),Z6414,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2481 112),(R (R Z7589 u34 34) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3620⟩,⟨⟨Z1127,Z5272,Z1127,Z1127⟩,⟨Z1954,Z6777,Z1954,Z1954⟩,Z2946,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4735,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u119 Z1189 119),Z5379,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u48 Z2038 48),(R Z6896 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2999⟩,⟨⟨Z359,Z4924,Z359,Z359⟩,⟨Z1383,Z5994,Z1383,Z1383⟩,⟨Z2241,(R Z7215 u74 74),Z2241,Z2241⟩,(R Z3210 u118 118)⟩,⟨⟨Z676,Z5014,Z676,Z676⟩,⟨Z1514,Z6242,Z1514,Z1514⟩,⟨(R u112 Z2378 112),(R (R Z7450 u34 34) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3446⟩,⟨⟨(R u67 Z968 67),Z5147,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1653 96),Z6498,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7657,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3703⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4768,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u96 Z1242 96),Z5641,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,(R Z6987 u118 118),Z2084,Z2084⟩,(R Z3050 u115 115)⟩,⟨⟨Z475,Z4941,Z475,Z475⟩,⟨Z1413,Z6050,Z1413,Z1413⟩,⟨(R u112 Z2280 112),(R Z7257 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z736,Z5044,Z736,Z736⟩,⟨(R u96 Z1546 96),Z6292,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2410 48),Z7498,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3512⟩,⟨⟨(R u116 Z1028 116),Z5203,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6562 u34 34) u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u119 Z2816 119),(R (R Z7733 u34 34) u98 98),(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3762⟩⟩,⟨⟨⟨Z263,Z4816,Z263,Z263⟩,⟨(R (R Z1306 u73 73) u81 81),Z5741,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2158 u34 34),(R (R Z7058 u34 34) u98 98),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3108⟩,⟨⟨(R u67 Z556 67),Z4960,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1456 96),Z6118,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2319,(R (R Z7333 u34 34) u98 98),Z2319,Z2319⟩,Z3331⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5068,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1578 32),Z6368,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2463 48),Z7531,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3564⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5258,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1905,(R Z6678 u118 118),Z1905,Z1905⟩,⟨(R u119 (R u116 Z2873 116) 119),(R (R (R Z7761 u34 34) u98 98) u118 118),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩,Z3849⟩⟩,⟨⟨⟨Z308,Z4889,Z308,Z308⟩,⟨Z1355,Z5862,Z1355,Z1355⟩,⟨Z2205,(R (R (R Z7132 u34 34) u98 98) u118 118),Z2205,Z2205⟩,Z3156⟩,⟨⟨Z628,Z4985,Z628,Z628⟩,⟨Z1498,(R Z6179 u74 74),Z1498,Z1498⟩,⟨Z2345,(R (R Z7401 u34 34) u98 98),Z2345,Z2345⟩,Z3395⟩,⟨⟨(R u50 Z903 50),Z5110,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u32 Z1628 32),Z6440,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2485 112),(R (R Z7595 u34 34) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3649⟩,⟨⟨(R Z1143 u118 118),Z5298,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6805,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,(R u50 Z2960 50),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4743,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1195,Z5425,Z1195,Z1195⟩,⟨(R u48 Z2050 48),(R Z6906 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3018⟩,⟨⟨Z377,Z4928,Z377,Z377⟩,⟨Z1397,Z6003,Z1397,Z1397⟩,⟨(R u48 Z2248 48),(R Z7230 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3235 u55 55)⟩,⟨⟨Z680,Z5018,Z680,Z680⟩,⟨Z1518,Z6250,Z1518,Z1518⟩,⟨(R u112 Z2388 112),(R Z7469 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3454⟩,⟨⟨Z989,Z5183,Z989,Z989⟩,⟨(R u96 Z1657 96),Z6524,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2724 113),Z7686,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4775,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1254,Z5679,Z1254,Z1254⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6992 u34 34) u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3056⟩,⟨⟨(R Z483 u9 9),Z4945,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1425 32),(R (R Z6064 u34 34) u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2287 112),(R Z7291 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3317⟩,⟨⟨Z740,Z5055,Z740,Z740⟩,⟨(R u96 Z1556 96),(R (R Z6310 u34 34) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2430 112),Z7510,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3522⟩,⟨⟨(R u116 Z1034 116),Z5213,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6584 u118 118),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u119 Z2823 119),(R (R Z7739 u34 34) u98 98),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3782⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4825,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1315,Z5745,Z1315,Z1315⟩,⟨Z2165,(R (R Z7097 u34 34) u98 98),Z2165,Z2165⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z567,Z4969,Z567,Z567⟩,⟨Z1471,Z6134,Z1471,Z1471⟩,⟨Z2330,(R (R Z7343 u34 34) u98 98),Z2330,Z2330⟩,Z3339⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5072,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),Z6396,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2473 112),Z7539,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3596⟩,⟨⟨Z1101,Z5262,Z1101,Z1101⟩,⟨(R (R Z1920 u69 69) u97 97),Z6704,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2928 113),(R (R Z7768 u34 34) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3857⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4904,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1362,Z5954,Z1362,Z1362⟩,⟨Z2212,Z7137,Z2212,Z2212⟩,Z3164⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4994,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1502,(R Z6188 u74 74),Z1502,Z1502⟩,⟨(R u48 Z2349 48),Z7412,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3417⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5129,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z6448,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7634,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3665⟩,⟨⟨Z1149,Z5304,Z1149,Z1149⟩,⟨Z1990,(R (R Z6829 u34 34) u98 98),Z1990,Z1990⟩,Z2976,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25729 ok25729)
