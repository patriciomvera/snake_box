import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s20736 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9372026947921477763116) (lf 90119) (lf 90119)) (node (lf 4094074909) (lf 108856348868616) (lf 4094074909) (lf 4094074909)) (node (lf 1908841) (lf 129749620391986) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 1243022086335823893) (lf 9372026963314640552008) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 57729259987013) (lf 909809593067159564) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773485263) (lf 1126008766682005574) (lf 140203773485263) (lf 140203773485263)) (lf 3482023)) (node (node (lf 86441664369572614550765582) (lf 17247928332) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5436448785) (lf 78073110757390) (lf 5436448785) (lf 5436448785)) (lf 69827377979451) (lf 9372080980121890029592)) (node (node (lf 3288719377) (lf 10805084210) (lf 3288719377) (lf 3288719377)) (node (lf 16846151899) (lf 9076861018447473901594) (lf 16846151899) (lf 16846151899)) (lf 3547567) (lf 8043591150937750011934))) (node (node (node (lf 40134926016521) (lf 8855274923874838855732) (lf 40134926016521) (lf 40134926016521)) (node (lf 8523341855) (lf 82471156891656) (lf 8523341855) (lf 8523341855)) (node (lf 1117024664621449384) (lf 1107996566926999602) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3260743)) (node (node (lf 117659959279767) (lf 9372062995410194464846) (lf 117659959279767) (lf 117659959279767)) (node (lf 1486230763086635018) (lf 137447141097484) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 9445818464107209818288) (lf 9224444021117626990696) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3416479)) (node (node (lf 15369347241) (lf 141296774578190) (lf 15369347241) (lf 15369347241)) (node (lf 1786070) (lf 135247850012692) (lf 1786070) (lf 1786070)) (lf 68727732084829) (lf 9371657643955939688476)) (node (node (lf 30239992635415) (lf 111061479538756) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853197) (lf 1071947978161815590) (lf 14832853197) (lf 14832853197)) (lf 3326229) (lf 8043708244528061857822))) (node (node (node (lf 9887652997286160605194) (lf 7527172404258653405242) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1564833) (lf 111055640870920) (lf 1564833) (lf 1564833)) (node (lf 1639378441600868396) (lf 108859436351556) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3359063)) (node (node (lf 50031738707979) (lf 17247076360) (lf 50031738707979) (lf 50031738707979)) (node (lf 130306155323595) (lf 108859436351500) (lf 130306155323595) (lf 130306155323595)) (lf 8523817079) (lf 7822122127965194256400)) (node (node (lf 1384489) (lf 1125988427595989014) (lf 1384489) (lf 1384489)) (node (lf 16577650887) (lf 891795197376643094) (lf 16577650887) (lf 16577650887)) (lf 69826975227999) (lf 9371765730346996776988)) (node (node (lf 8120639529) (lf 1157562556476244038) (lf 8120639529) (lf 8120639529)) (node (lf 14967070927) (lf 111055640870954) (lf 14967070927) (lf 14967070927)) (lf 3359007) (lf 7600896320263237877800))) (node (node (node (lf 113261375897743) (lf 9298140900131284402234) (lf 113261375897743) (lf 113261375897743)) (node (lf 178126521466949) (lf 1062977062656868360) (lf 178126521466949) (lf 178126521466949)) (node (lf 9298240007368016167084) (lf 1126030756914511940) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3514795)) (node (node (lf 51129237069837) (lf 135250735710216) (lf 51129237069837) (lf 51129237069837)) (node (lf 61029271330831) (lf 747675606824828942) (lf 61029271330831) (lf 61029271330831)) (lf 66528440393817) (lf 8043618164838932889616)) (node (node (lf 59926403964941) (lf 1157536166049300518) (lf 59926403964941) (lf 59926403964941)) (node (lf 14564368537) (lf 84670180311066) (lf 14564368537) (lf 14564368537)) (lf 2105593) (lf 8043744272225569259548)) (node (node (lf 67624193450011) (lf 129753177555052) (lf 67624193450011) (lf 67624193450011)) (node (lf 1826977) (lf 1044946171204288554) (lf 1826977) (lf 1826977)) (lf 3326251) (lf 9298239969427482083368)))) (node (node (node (node (lf 2617319431) (lf 7600959373956556062766) (lf 2617319431) (lf 2617319431)) (node (lf 8389107741) (lf 7784726536) (lf 8389107741) (lf 8389107741)) (node (lf 66527500509225) (lf 137447141310514) (lf 66527500509225) (lf 66527500509225)) (lf 3473729)) (node (node (lf 30238650343447) (lf 9298086866831360507980) (lf 30238650343447) (lf 30238650343447)) (node (lf 99135754527527676485877768) (lf 1125984577425457164) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1144046262788374702) (lf 9224416983027188301898) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3342711)) (node (node (lf 8191210140627843072142) (lf 141296773791758) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14027448521) (lf 8707908115977032499214) (lf 14027448521) (lf 14027448521)) (lf 8523833435) (lf 6641539521041959993372)) (node (node (lf 7583703057) (lf 141300800766002) (lf 7583703057) (lf 7583703057)) (node (lf 138003407790235) (lf 891803990382428198) (lf 138003407790235) (lf 138003407790235)) (lf 3260685) (lf 7527109338470707314718))) (node (node (node (lf 2885787659) (lf 9298239976024551850036) (lf 2885787659) (lf 2885787659)) (node (lf 17114325175) (lf 1107970178647539720) (lf 17114325175) (lf 17114325175)) (node (lf 16846266603) (lf 1108013059601662002) (lf 16846266603) (lf 16846266603)) (lf 3195211)) (node (node (lf 84628054252200188107210760) (lf 9372026971011221946454) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 129206509478091) (lf 127550328553484) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007733) (lf 1108015258625015916) (lf 1007733) (lf 1007733)) (lf 3539325)) (node (node (lf 1482925) (lf 1157562552718147598) (lf 1482925) (lf 1482925)) (node (lf 64327135043605) (lf 82471157055510) (lf 64327135043605) (lf 64327135043605)) (lf 68727329366109) (lf 7527046286976412385308)) (node (node (lf 101717107859607) (lf 141303216980036) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 891803993469665318) (lf 14832803997) (lf 14832803997)) (lf 3473689) (lf 8855419026968287068190))) (node (node (node (lf 17043571204103) (lf 9298059835337991585850) (lf 17043571204103) (lf 17043571204103)) (node (lf 2105533) (lf 7785037832) (lf 2105533) (lf 2105533)) (node (lf 132507057873069) (lf 111058459639876) (lf 132507057873069) (lf 132507057873069)) (lf 3391835)) (node (node (lf 120407194837147) (lf 10804871176) (lf 120407194837147) (lf 120407194837147)) (node (lf 129756332400842) (lf 127551134302220) (lf 129756332400842) (lf 129756332400842)) (lf 8523800631) (lf 6862900443329807499280)) (node (node (lf 10920940896786848227336) (lf 141297579343898) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 9076798002144061472918) (lf 9076861016248450646038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 115457138711704186097745982) (lf 7822257242551085383708)) (node (node (lf 12416639145) (lf 1157555959674814538) (lf 12416639145) (lf 12416639145)) (node (lf 17114587351) (lf 7785037866) (lf 17114587351) (lf 17114587351)) (lf 3211559) (lf 7527172394363048755240))) (node (node (node (lf 26939175854089) (lf 9372026955618059157562) (lf 26939175854089) (lf 26939175854089)) (node (lf 1468220762757857351) (lf 129750157590536) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 69826572574799) (lf 8560199086184591867974) (lf 69826572574799) (lf 69826572574799)) (lf 3178861)) (node (node (lf 990895282853224602) (lf 141297310679052) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 131405666967751) (lf 909805195020812302) (lf 131405666967751) (lf 131405666967751)) (lf 113643749955258445950943288) (lf 5829873772398985314328)) (node (node (lf 1433647) (lf 17247387690) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 891797393312727066) (lf 1794139) (lf 1794139)) (lf 3195139) (lf 9371927859933582409756)) (node (node (lf 67623924883483) (lf 1157562559026380908) (lf 67623924883483) (lf 67623924883483)) (node (lf 1810593) (lf 1126010965704917034) (lf 1810593) (lf 1810593)) (lf 3522861) (lf 9371765739143089799212)))) (node (node (node (node (lf 4764852231) (lf 8855419035764380090414) (lf 4764852231) (lf 4764852231)) (node (lf 9298010295745849426076) (lf 78068681129992) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 136904835899593) (lf 1071965570347876402) (lf 136904835899593) (lf 136904835899593)) (lf 3178821)) (node (node (lf 10256777044238889312262) (lf 9298276018015710412876) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1044953874766045382) (lf 1062940778772611084) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1974385) (lf 9076870052035007725642) (lf 1974385) (lf 1974385)) (lf 3449251)) (node (node (lf 270361) (lf 141296773971982) (lf 270361) (lf 270361)) (node (lf 14027432081) (lf 1107963581578510350) (lf 14027432081) (lf 14027432081)) (lf 140204713140459) (lf 7526983236581629083676)) (node (node (lf 11879653521) (lf 141303216980018) (lf 11879653521) (lf 11879653521)) (node (lf 8389369947) (lf 91264028917798) (lf 8389369947) (lf 8389369947)) (lf 3244303) (lf 8043618172535514284062))) (node (node (node (lf 5033287691) (lf 8855337975369133785142) (lf 5033287691) (lf 5033287691)) (node (lf 516145) (lf 111055640805384) (lf 516145) (lf 516145)) (node (lf 16846250187) (lf 1108015258624950322) (lf 16846250187) (lf 16846250187)) (lf 3457357)) (node (node (lf 118759605141657) (lf 9372081028500401651824) (lf 118759605141657) (lf 118759605141657)) (node (lf 128657491853515) (lf 135247849472012) (lf 128657491853515) (lf 128657491853515)) (node (lf 1007667) (lf 9224480053213180903534) (lf 1007667) (lf 1007667)) (lf 3473791)) (node (node (lf 10846928735012546469894) (lf 88520752709654) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 65426780905495) (lf 1071939182068645910) (lf 65426780905495) (lf 65426780905495)) (lf 114852675792886373586534460) (lf 9371720694350722990108)) (node (node (lf 135801968320663) (lf 137449758998596) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376087583) (lf 1062940779310055462) (lf 6376087583) (lf 6376087583)) (lf 3244315) (lf 9298239963929923944478))) (node (node (node (lf 43433863553039) (lf 8043708259921224646714) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450145) (lf 135247849619464) (lf 1450145) (lf 1450145)) (node (lf 132507057823917) (lf 1108013059601662020) (lf 132507057823917) (lf 132507057823917)) (lf 3293535)) (node (node (lf 981886983952629915) (lf 141300532297736) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1695823) (lf 1126030756914511884) (lf 1695823) (lf 1695823)) (lf 136905775308983) (lf 9297870661063897497616)) (node (node (lf 128104984289447) (lf 1157554856941944858) (lf 128104984289447) (lf 128104984289447)) (node (lf 5973286937) (lf 747682203894595610) (lf 5973286937) (lf 5973286937)) (lf 9445881518900173848766) (lf 9150422815860589019164)) (node (node (lf 12416524441) (lf 1157562556744679498) (lf 12416524441) (lf 12416524441)) (node (lf 778321) (lf 129749620391978) (lf 778321) (lf 778321)) (lf 3424553) (lf 8855355982071061905448))) (node (node (node (lf 82209907429036952849072136) (lf 9298077857433082495048) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1468220762757849094) (lf 135247850012680) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1648386740367253582) (lf 9076707920249398837318) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3342701)) (node (node (lf 34636696870935) (lf 10804936716) (lf 34636696870935) (lf 34636696870935)) (node (lf 131405532717199) (lf 891790796242960398) (lf 131405532717199) (lf 131405532717199)) (lf 136905775456473) (lf 6862900447727854010392)) (node (node (lf 61026049810447) (lf 141300800765994) (lf 61026049810447) (lf 61026049810447)) (node (lf 12765696389844770185290) (lf 1107970178647736346) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3293443) (lf 8043537107742221467678)) (node (node (lf 104466222637210) (lf 1157562559160598638) (lf 104466222637210) (lf 104466222637210)) (node (lf 2105553) (lf 1108015258624950314) (lf 2105553) (lf 2105553)) (lf 3506479) (lf 8855274919476792344620)))) (node (node (node (node (lf 13745036271623) (lf 9372062977818008420398) (lf 13745036271623) (lf 13745036271623)) (node (lf 8523341883) (lf 3355607048) (lf 8523341883) (lf 8523341883)) (node (lf 136905372803241) (lf 1044946171204288562) (lf 136905372803241) (lf 136905372803241)) (lf 3342661)) (node (node (lf 118209782210711) (lf 9371927887421373104206) (lf 118209782210711) (lf 118209782210711)) (node (lf 1044953874766045382) (lf 111055640805388) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 111225898279994892218925104) (lf 8781713156148537688168) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3187075)) (node (node (lf 1319065) (lf 1157552657113350158) (lf 1319065) (lf 1319065)) (node (lf 14698602709) (lf 108856349179924) (lf 14698602709) (lf 14698602709)) (lf 1135045110511911098) (lf 8043492070646436053020)) (node (node (lf 64324987412501) (lf 141303753916466) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389369933) (lf 1071947978161668134) (lf 8389369933) (lf 8389369933)) (lf 3457297) (lf 9371783745845017919518))) (node (node (node (lf 24740957921293) (lf 9150666024534118629430) (lf 24740957921293) (lf 24740957921293)) (node (lf 466993) (lf 135247849406472) (lf 466993) (lf 466993)) (node (lf 68727060930605) (lf 1126030756914511922) (lf 68727060930605) (lf 68727060930605)) (lf 3391829)) (node (node (lf 50031738724379) (lf 88520216551438) (lf 50031738724379) (lf 50031738724379)) (node (lf 42336231399437) (lf 135247849619468) (lf 42336231399437) (lf 42336231399437)) (lf 8389566517) (lf 7526956208386795044880)) (node (node (lf 100617059377319) (lf 1157554856673509398) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564384919) (lf 82471157268502) (lf 14564384919) (lf 14564384919)) (lf 1153060608667254972) (lf 6862999529118679597084)) (node (node (lf 3825655861) (lf 1157552660871446598) (lf 3825655861) (lf 3825655861)) (node (lf 6375989279) (lf 1125991174495961126) (lf 6375989279) (lf 6375989279)) (lf 3440925) (lf 8855256902879259574312))) (node (node (node (lf 95668115996815) (lf 8043735281518988918842) (lf 95668115996815) (lf 95668115996815)) (node (lf 1459212463857270853) (lf 108859436351496) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 139104127590605) (lf 1108015258624950340) (lf 139104127590605) (lf 139104127590605)) (lf 3408225)) (node (node (lf 15944730714125) (lf 129753177489416) (lf 15944730714125) (lf 15944730714125)) (node (lf 52232104534031) (lf 675618012786769934) (lf 52232104534031) (lf 52232104534031)) (lf 136356019486902) (lf 8043555114444149587984)) (node (node (lf 1342097980676988938) (lf 141297579884570) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 16711885015) (lf 84665751126042) (lf 16711885015) (lf 16711885015)) (lf 1056889) (lf 8043699236229295472668)) (node (node (lf 33539064422427) (lf 1157560359734657128) (lf 33539064422427) (lf 33539064422427)) (node (lf 1056849) (lf 137447141310506) (lf 1056849) (lf 1056849)) (lf 3162411) (lf 9150512894450206359592))) (node (node (node (lf 114361021759633) (lf 9371873840927309676616) (lf 114361021759633) (lf 114361021759633)) (node (lf 14362984647) (lf 78068144259084) (lf 14362984647) (lf 14362984647)) (node (lf 132507192090799) (lf 1062958371496099910) (lf 132507192090799) (lf 132507192090799)) (lf 3309935)) (node (node (lf 52231030431771) (lf 141302814277644) (lf 52231030431771) (lf 52231030431771)) (node (lf 8191291231262545068174) (lf 1071934784022134798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1153058409375531192) (lf 8043618169236979400728)) (node (node (lf 131403384938639) (lf 10805477418) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832853195) (lf 9224263834251578359834) (lf 14832853195) (lf 14832853195)) (lf 3416479) (lf 9297933719155262193694)) (node (node (lf 4094124085) (lf 141304022384756) (lf 4094124085) (lf 4094124085)) (node (lf 1917156) (lf 1126035154961088554) (lf 1917156) (lf 1917156)) (lf 3227961) (lf 9150503889449974857772))))) (node (node (node (node (node (lf 17314168838) (lf 9372080991117006307372) (lf 17314168838) (lf 17314168838)) (node (lf 8389107765) (lf 111055640559624) (lf 8389107765) (lf 8389107765)) (node (lf 66528037642313) (lf 130849266237490) (lf 66528037642313) (lf 66528037642313)) (lf 3375425)) (node (node (lf 1243039680132513813) (lf 9372062992111659581512) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 40136939708425) (lf 84665214124044) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773485231) (lf 8707908148962381332554) (lf 140203773485231) (lf 140203773485231)) (lf 3506545)) (node (node (lf 87421577519247) (lf 141303753916428) (lf 87421577519247) (lf 87421577519247)) (node (lf 5436416017) (lf 891790799330131982) (lf 5436416017) (lf 5436416017)) (lf 8389615707) (lf 6198817663272125448220)) (node (node (lf 7583703087) (lf 17247535154) (lf 7583703087) (lf 7583703087)) (node (lf 16846119115) (lf 9224434971037418749978) (lf 16846119115) (lf 16846119115)) (lf 3383707) (lf 6863008537417445982238))) (node (node (node (lf 40134926082057) (lf 7527172400960118521908) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819325087) (lf 1107967979624251400) (lf 12819325087) (lf 12819325087)) (node (lf 1080992018976014504) (lf 1126010965704917042) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342663)) (node (node (lf 13745439023113) (lf 9372026969911710318676) (lf 13745439023113) (lf 13745439023113)) (node (lf 1486237360156401674) (lf 4563812364) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 9445818464106941382832) (lf 1108013059601760360) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3441021)) (node (node (lf 1482921) (lf 1107974028549603342) (lf 1482921) (lf 1482921)) (node (lf 1744981) (lf 747680004871340054) (lf 1744981) (lf 1744981)) (lf 68727732084797) (lf 6862945485923151052828)) (node (node (lf 65424633258023) (lf 141300800766020) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353243) (lf 91267250290726) (lf 16980353243) (lf 16980353243)) (lf 3277079) (lf 8855364983772758523934))) (node (node (node (lf 9887797121270329483274) (lf 8043681238323460374586) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 2105535) (lf 127550328553480) (lf 2105535) (lf 2105535)) (node (lf 1639371844329504812) (lf 1107994367903711300) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3424599)) (node (node (lf 10404368998033204142090) (lf 88520215609352) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 130306960629963) (lf 1107994367903711244) (lf 130306960629963) (lf 130306960629963)) (lf 69827109511255) (lf 8043483056850111528976)) (node (node (lf 57727112241161) (lf 88521021145114) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430036119) (lf 909809595886157846) (lf 14430036119) (lf 14430036119)) (lf 115457138711704186634747998) (lf 7379535384781250838556)) (node (node (lf 8120639513) (lf 1044946175029739594) (lf 8120639513) (lf 8120639513)) (node (lf 17114587355) (lf 127550328553514) (lf 17114587355) (lf 17114587355)) (lf 3408159) (lf 8043618178033072422952))) (node (node (node (lf 9346855575561) (lf 9371927876426256826426) (lf 9346855575561) (lf 9346855575561)) (node (lf 1630279) (lf 127551134302216) (lf 1630279) (lf 1630279)) (node (lf 9298240007368015970476) (lf 135247850012740) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3539297)) (node (node (lf 85837127663781805736280084) (lf 137449758998536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 100948774286038799349235726) (lf 747675611254013966) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 66528440393785) (lf 8043681215233716191248)) (node (node (lf 90673421238059478307651596) (lf 1157552658723962918) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16711885001) (lf 1107970178647670810) (lf 16711885001) (lf 16711885001)) (lf 2105585) (lf 8855419025868775440412)) (node (node (lf 32439015923739) (lf 141303082811500) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810649) (lf 1062960569982205994) (lf 1810649) (lf 1810649)) (lf 3391789) (lf 9372026945722454507560)))) (node (node (node (node (lf 4764803079) (lf 8855337970971087274030) (lf 4764803079) (lf 4764803079)) (node (lf 12685107357) (lf 135247849160712) (lf 12685107357) (lf 12685107357)) (node (lf 1621361844068098088) (lf 909835981346619442) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3506497)) (node (node (lf 47830836387863) (lf 9150666036628746534988) (lf 47830836387863) (lf 47830836387863)) (node (lf 99135754527527676485861384) (lf 91262820859916) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080995317913600174) (lf 8781713139655863271498) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3375481)) (node (node (lf 1318945) (lf 1157507577135939598) (lf 1318945) (lf 1318945)) (node (lf 16174948559) (lf 1044913186661007374) (lf 16174948559) (lf 16174948559)) (lf 8523833403) (lf 6715326497336932417564)) (node (node (lf 11879702697) (lf 141302814277682) (lf 11879702697) (lf 11879702697)) (node (lf 9224371956933029609626) (lf 1044926379994726438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293453) (lf 7600896314765679738910))) (node (node (node (lf 5033271307) (lf 9372026952319524274228) (lf 5033271307) (lf 5033271307)) (node (lf 17114325167) (lf 91267250044936) (lf 17114325167) (lf 17114325167)) (node (lf 15906726091) (lf 1126027458379579442) (lf 15906726091) (lf 15906726091)) (lf 3244363)) (node (node (lf 84628054252200188107194376) (lf 9372026973210245202010) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1053962173398221003) (lf 129749620244492) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 958515) (lf 1126029657402933356) (lf 958515) (lf 958515)) (lf 3359103)) (node (node (lf 15369412781) (lf 10804871188) (lf 15369412781) (lf 15369412781)) (node (lf 12544308438262711230484) (lf 1107967979624415254) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 68727329366077) (lf 7822194192156302082076)) (node (node (lf 135802102669479) (lf 10805477444) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087639) (lf 9076689888258703278118) (lf 6376087639) (lf 6376087639)) (lf 3490073) (lf 9150566932148176764958))) (node (node (node (lf 25839664226311) (lf 9371846811632964010042) (lf 25839664226311) (lf 25839664226311)) (node (lf 1515697) (lf 135247849472008) (lf 1515697) (lf 1515697)) (node (lf 139104127639725) (lf 1107996566926999620) (lf 139104127639725) (lf 139104127639725)) (lf 3490139)) (node (node (lf 120409073901723) (lf 17247322120) (lf 120409073901723) (lf 120409073901723)) (node (lf 1062970472298815690) (lf 1108013059601661964) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 13798732086666477617206) (lf 7526983229984559317008)) (node (node (lf 11879653543) (lf 909815645750247450) (lf 11879653543) (lf 11879653543)) (node (lf 8120901719) (lf 1071939182471790614) (lf 8120901719) (lf 8120901719)) (lf 140204578889967) (lf 7896044218846057807900)) (node (node (lf 12416639129) (lf 111061479882826) (lf 12416639129) (lf 12416639129)) (node (lf 17114587343) (lf 135247849472042) (lf 17114587343) (lf 17114587343)) (lf 3227943) (lf 7600959370658021179432))) (node (node (node (lf 44533509398537) (lf 9372062984415078187066) (lf 44533509398537) (lf 44533509398537)) (node (lf 12027664488512367419398) (lf 1108015258624950280) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 69826572574767) (lf 8707773038774536716358) (lf 69826572574767) (lf 69826572574767)) (lf 3195245)) (node (node (lf 120958896832669) (lf 88521021014028) (lf 120958896832669) (lf 120958896832669)) (node (lf 114912858267791) (lf 1062927584633110542) (lf 114912858267791) (lf 114912858267791)) (lf 113643749955258445950812216) (lf 6862891440528599253016)) (node (node (lf 25841409253391) (lf 17247535146) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626206978075) (lf 909811792090644506) (lf 67626206978075) (lf 67626206978075)) (lf 3227907) (lf 9372026939125384740892)) (node (node (lf 94905178124558541550665754) (lf 141303217029230) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777873) (lf 1062977062656868394) (lf 1777873) (lf 1777873)) (lf 3359023) (lf 7527109346167288709164)))) (node (node (node (node (lf 2617434119) (lf 9150666020136072118318) (lf 2617434119) (lf 2617434119)) (node (lf 4228341815) (lf 891790796242665480) (lf 4228341815) (lf 4228341815)) (node (lf 136904835899561) (lf 108859436351538) (lf 136904835899561) (lf 136904835899561)) (lf 3195205)) (node (node (lf 100615985504407) (lf 9372062994310682837068) (lf 100615985504407) (lf 100615985504407)) (node (lf 118761216090310) (lf 1107976775717404684) (lf 118761216090310) (lf 118761216090310)) (node (lf 62129856946281) (lf 1107996566927343690) (lf 62129856946281) (lf 62129856946281)) (lf 3473785)) (node (node (lf 270353) (lf 141296774037518) (lf 270353) (lf 270353)) (node (lf 16174948553) (lf 1125977980356427790) (lf 16174948553) (lf 16174948553)) (lf 1144052860663447770) (lf 7600770212876601507868)) (node (node (lf 16174686377) (lf 10805477426) (lf 16174686377) (lf 16174686377)) (node (lf 6241869853) (lf 891803990382493734) (lf 6241869853) (lf 6241869853)) (lf 3375377) (lf 8855274911780210950174))) (node (node (node (lf 2885902347) (lf 9150485880549023481910) (lf 2885902347) (lf 2885902347)) (node (lf 1056831) (lf 127550328487944) (lf 1056831) (lf 1056831)) (node (lf 1126030764565946570) (lf 1126029657402867762) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 3490125)) (node (node (lf 1269787) (lf 9372081032898448162936) (lf 1269787) (lf 1269787)) (node (lf 128657491869899) (lf 137447141163020) (lf 128657491869899) (lf 128657491869899)) (node (lf 8389599349) (lf 1126035154961088628) (lf 8389599349) (lf 8389599349)) (lf 3506559)) (node (node (lf 1324083581899038726) (lf 141297310842902) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12618104422856315822102) (lf 82471157121046) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 1153060609606910172) (lf 6715398554930970476572)) (node (node (lf 855785096552431766) (lf 141304022384708) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8523604055) (lf 9076861025044543668262) (lf 8523604055) (lf 8523604055)) (lf 3277083) (lf 9372026940224896368670))) (node (node (node (lf 81605370723245044522893318) (lf 9150512904345811009594) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 2105521) (lf 137447141310472) (lf 2105521) (lf 2105521)) (node (lf 139104396091597) (lf 1126027458379579460) (lf 139104396091597) (lf 139104396091597)) (lf 3318163)) (node (node (lf 119859250954395) (lf 111061479538696) (lf 119859250954395) (lf 119859250954395)) (node (lf 52232104534087) (lf 135247850012684) (lf 52232104534087) (lf 52232104534087)) (lf 140204310192311) (lf 6641602564839673528336)) (node (node (lf 128105521160359) (lf 1071945232335880218) (lf 128105521160359) (lf 128105521160359)) (node (lf 8120901657) (lf 7305658335394219212826) (lf 8120901657) (lf 8120901657)) (lf 2105473) (lf 9297996768450533867548)) (node (node (lf 16711622825) (lf 1157554862176436328) (lf 16711622825) (lf 16711622825)) (node (lf 761945) (lf 130849266237482) (lf 761945) (lf 761945)) (lf 3457321) (lf 9298077839840896450600))) (node (node (node (lf 82209907429036952849055752) (lf 8855365006862502707272) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 118211393167559) (lf 137447141703688) (lf 118211393167559) (lf 118211393167559)) (node (lf 1648379043718479918) (lf 1044943972986585158) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3162479)) (node (node (lf 52228882915351) (lf 10805084172) (lf 52228882915351) (lf 52228882915351)) (node (lf 122609439662223) (lf 909805195020877838) (lf 122609439662223) (lf 122609439662223)) (lf 1153058410315186392) (lf 8043492068447412797464)) (node (node (lf 91277957943850287122137102) (lf 141302814277674) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12765696389844770185242) (lf 84670180524058) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3318163) (lf 6862963501421172195358)) (node (node (lf 137451705696443) (lf 135250735710324) (lf 137451705696443) (lf 137451705696443)) (node (lf 1712289) (lf 1126029657402867754) (lf 1712289) (lf 1712289)) (lf 3391797) (lf 7527172396562072010796)))) (node (node (node (node (lf 40133315338247) (lf 9372080992216517935150) (lf 40133315338247) (lf 40133315338247)) (node (lf 4228309023) (lf 135247849226248) (lf 4228309023) (lf 4228309023)) (node (lf 132506789159081) (lf 1062960569982206002) (lf 132506789159081) (lf 132506789159081)) (lf 3162439)) (node (node (lf 117658348617879) (lf 9150666037728258162766) (lf 117658348617879) (lf 117658348617879)) (node (lf 127557846040777) (lf 129749620178956) (lf 127557846040777) (lf 127557846040777)) (node (lf 132507192107241) (lf 1062977063193772136) (lf 132507192107241) (lf 132507192107241)) (lf 3219847)) (node (node (lf 1319057) (lf 1062938032275816462) (lf 1319057) (lf 1319057)) (node (lf 14631485652) (lf 111055640870932) (lf 14631485652) (lf 14631485652)) (lf 1144052309766652090) (lf 8855148809891132719132)) (node (node (lf 11363716799950966136882) (lf 137449758998578) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241755165) (lf 91267250143270) (lf 6241755165) (lf 6241755165)) (lf 3490065) (lf 8043681222930297585694))) (node (node (node (lf 42333143965709) (lf 9372026953419035902006) (lf 42333143965709) (lf 42333143965709)) (node (lf 96718788214909369626001440) (lf 137447141097480) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 62129722466349) (lf 135247850012722) (lf 62129722466349) (lf 62129722466349)) (lf 3424597)) (node (node (lf 32437673615371) (lf 88521021857818) (lf 32437673615371) (lf 32437673615371)) (node (lf 59928551710733) (lf 137447141310476) (lf 59928551710733) (lf 59928551710733)) (lf 68727597867093) (lf 5829873768000938803216)) (node (node (lf 11678318759) (lf 1157555956185153558) (lf 11678318759) (lf 11678318759)) (node (lf 14967038151) (lf 1107967979624628246) (lf 14967038151) (lf 14967038151)) (lf 2089087) (lf 8043591149838238384156)) (node (node (lf 3825655833) (lf 1157554859894734918) (lf 3825655833) (lf 3825655833)) (node (lf 8523603999) (lf 9224480013630762303526) (lf 8523603999) (lf 8523603999)) (lf 3473693) (lf 9150404808059149271080))) (node (node (node (lf 113260302041231) (lf 8043744288718243676218) (lf 113260302041231) (lf 113260302041231)) (node (lf 1459212463857270853) (lf 1107994367903711240) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 139104127590573) (lf 1126029657402867780) (lf 139104127590573) (lf 139104127590573)) (lf 3440993)) (node (node (lf 33537051025429) (lf 130852689133576) (lf 33537051025429) (lf 33537051025429)) (node (lf 61028197556239) (lf 7305586271203111387150) (lf 61028197556239) (lf 61028197556239)) (lf 139654554370230) (lf 9297933711458680799248)) (node (node (lf 1342104577746755594) (lf 1125988427864424474) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14564384921) (lf 84666959085594) (lf 14564384921) (lf 14564384921)) (lf 1056881) (lf 9371864809538799108124)) (node (node (lf 67624059232283) (lf 1126027460996972648) (lf 67624059232283) (lf 67624059232283)) (node (lf 106390194915959185433296928) (lf 108859436351530) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195179) (lf 9298086847040151207976))) (node (node (node (lf 29139004497941) (lf 8855401035659521736776) (lf 29139004497941) (lf 29139004497941)) (node (lf 1646665) (lf 909805195020582924) (lf 1646665) (lf 1646665)) (node (lf 140203907735759) (lf 9076861042636729712710) (lf 140203907735759) (lf 140203907735759)) (lf 3342703)) (node (node (lf 86440483642843358226989070) (lf 141303082745868) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8781650092566125297806) (lf 78073110609934) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056315) (lf 8855355973274968883224)) (node (node (lf 855780697969049742) (lf 17247928362) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16846135515) (lf 909811794909413402) (lf 16846135515) (lf 16846135515)) (lf 3449251) (lf 6862972508620426952734)) (node (node (lf 4094124077) (lf 1157562559697469558) (lf 4094124077) (lf 4094124077)) (node (lf 15906709733) (lf 108856349327410) (lf 15906709733) (lf 15906709733)) (lf 3359035) (lf 9298077842039919706156))))) (node (node (node (node (node (lf 1006706695) (lf 8043618181331607306286) (lf 1006706695) (lf 1006706695)) (node (lf 4094009373) (lf 127550328242184) (lf 4094009373) (lf 4094009373)) (node (lf 66528037642281) (lf 7785185330) (lf 66528037642281) (lf 66528037642281)) (lf 3408193)) (node (node (lf 1237015) (lf 9372081006510169096264) (lf 1237015) (lf 1237015)) (node (lf 57729259986953) (lf 84665750994956) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773255855) (lf 1044946172009840714) (lf 140203773255855) (lf 140203773255855)) (lf 3539313)) (node (node (lf 122606218043535) (lf 137449758998540) (lf 122606218043535) (lf 122606218043535)) (node (lf 7583965201) (lf 9076689875064563744782) (lf 7583965201) (lf 7583965201)) (lf 8389615675) (lf 6346391615862070296604)) (node (node (lf 3288702993) (lf 141300532297778) (lf 3288702993) (lf 3288702993)) (node (lf 14698504347) (lf 1107970178648277018) (lf 14698504347) (lf 14698504347)) (lf 3178765) (lf 8043600158137004769310))) (node (node (node (lf 1006739467) (lf 9371864822732938641460) (lf 1006739467) (lf 1006739467)) (node (lf 17114325179) (lf 84665214124040) (lf 17114325179) (lf 17114325179)) (node (lf 1117020815994978472) (lf 1062977062656868402) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3490121)) (node (node (lf 48929945329673) (lf 9372081013107238862932) (lf 48929945329673) (lf 48929945329673)) (node (lf 1486237360290619402) (lf 108856349179916) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9445818463007429755056) (lf 1126027458379677800) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3473789)) (node (node (lf 15369412777) (lf 1157560353694859278) (lf 15369412777) (lf 15369412777)) (node (lf 48933972254741) (lf 747680009300525078) (lf 48933972254741) (lf 48933972254741)) (lf 68727732019293) (lf 8043537106642709839900)) (node (node (lf 65424633159703) (lf 141302814277700) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804045) (lf 8707755006783841157158) (lf 14832804045) (lf 14832804045)) (lf 3408153) (lf 9298086841542593069086))) (node (node (node (lf 9887797121271134789642) (lf 8855337977568157040698) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1548465) (lf 129749620244488) (lf 1548465) (lf 1548465)) (node (lf 1639378441399271468) (lf 1126008766681628740) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3539287)) (node (node (lf 10404369013426366930954) (lf 17247141896) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1062970472298815690) (lf 1107996566926999564) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 66528440148023) (lf 9371648630159615164432)) (node (node (lf 10920940892388331929608) (lf 141297579278362) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 16577650839) (lf 9076707893861119770646) (lf 16577650839) (lf 16577650839)) (lf 115457138711704186634747966) (lf 7527109337371195686940)) (node (node (lf 94300641405253634983526424) (lf 1157552661139882058) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14967070879) (lf 129749620244522) (lf 14967070879) (lf 14967070879)) (lf 3473695) (lf 8855274917277769089064))) (node (node (node (lf 26939175854093) (lf 9150666026733141884986) (lf 26939175854093) (lf 26939175854093)) (node (lf 43435608825863) (lf 1108013059601661960) (lf 43435608825863) (lf 43435608825863)) (node (lf 9298240007367613317292) (lf 137447141703748) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3211625)) (node (node (lf 85837127663781805736280076) (lf 141296773742604) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 100949364644900102929432590) (lf 78068681359374) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 66528306077753) (lf 9372026932528314974224)) (node (node (lf 11068532865974057410572) (lf 1125991177113255974) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14564270233) (lf 1125984577425588250) (lf 14564270233) (lf 14564270233)) (lf 3162371) (lf 9150566931048665137180)) (node (node (lf 67623924949035) (lf 1157560360003092588) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810641) (lf 111058459639850) (lf 1810641) (lf 1810641)) (lf 3457325) (lf 9298275998224501112872)))) (node (node (node (node (lf 1543626759) (lf 9371846805035894243374) (lf 1543626759) (lf 1543626759)) (node (lf 16980091067) (lf 137447140851720) (lf 16980091067) (lf 16980091067)) (node (lf 1621357445551554600) (lf 1044943972181000242) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3522881)) (node (node (lf 47832447000599) (lf 9298239989218691383372) (lf 47832447000599) (lf 47832447000599)) (node (lf 128107132035271) (lf 891803990382395404) (lf 128107132035271) (lf 128107132035271)) (node (lf 1144046262788145326) (lf 9076861044835752968266) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3408249)) (node (node (lf 270367) (lf 725164211931660302) (lf 270367) (lf 270367)) (node (lf 14027448465) (lf 1062927585170522126) (lf 14027448465) (lf 14027448465)) (lf 69827243499579) (lf 6862900449926877265948)) (node (node (lf 16174686383) (lf 129753177489458) (lf 16174686383) (lf 16174686383)) (node (lf 6241869909) (lf 91267250077734) (lf 6241869909) (lf 6241869909)) (lf 3326221) (lf 7822257243650597011486))) (node (node (node (lf 1812062219) (lf 8043618185729653817398) (lf 1812062219) (lf 1812062219)) (node (lf 516157) (lf 3355787272) (lf 516157) (lf 516157)) (node (lf 16846282987) (lf 1071986461069115442) (lf 16846282987) (lf 16846282987)) (lf 3293515)) (node (node (lf 972878685320454294) (lf 9298276037806919712880) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 119860593524939) (lf 130849266089996) (lf 119860593524939) (lf 119860593524939)) (node (lf 1007735) (lf 9224480052113669275756) (lf 1007735) (lf 1007735)) (lf 3383707)) (node (node (lf 125356406571176) (lf 111061479538708) (lf 125356406571176) (lf 125356406571176)) (node (lf 14765719765) (lf 891795194289471510) (lf 14765719765) (lf 14765719765)) (lf 114852675792889672658288700) (lf 8043555121041219354652)) (node (node (lf 105015642742935) (lf 17247928388) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087631) (lf 909818391979180070) (lf 6376087631) (lf 6376087631)) (lf 3522841) (lf 9298140884738121613342))) (node (node (node (lf 25840603766799) (lf 8043699252721969889338) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515681) (lf 137447141163016) (lf 1515681) (lf 1515681)) (node (lf 130307900154029) (lf 1126010965704917060) (lf 130307900154029) (lf 130307900154029)) (lf 3539291)) (node (node (lf 102265185861787) (lf 17247535112) (lf 102265185861787) (lf 102265185861787)) (node (lf 129757137707210) (lf 1108015258624950284) (lf 129757137707210) (lf 129757137707210)) (lf 140204444672215) (lf 8043492064049366286352)) (node (node (lf 12416524455) (lf 1157552657918656538) (lf 12416524455) (lf 12416524455)) (node (lf 5973401625) (lf 1107967979625021462) (lf 5973401625) (lf 5973401625)) (lf 9445881521099733975230) (lf 8043618171436002656284)) (node (node (lf 16711622839) (lf 141300801110090) (lf 16711622839) (lf 16711622839)) (node (lf 778333) (lf 137447141163050) (lf 778333) (lf 778333)) (lf 3309863) (lf 7896107275837910876200))) (node (node (node (lf 82208726765350394861289480) (lf 8855355999663247949896) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1468216364308684806) (lf 130849669234696) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 62129856700463) (lf 8781560015069509140550) (lf 62129856700463) (lf 62129856700463)) (lf 3244397)) (node (node (lf 1302559) (lf 141297579147276) (lf 1302559) (lf 1302559)) (node (lf 131405532717255) (lf 1107963581577904142) (lf 131405532717255) (lf 131405532717255)) (lf 113643749955258445145505848) (lf 7526974227183351070744)) (node (node (lf 61026049810471) (lf 141300532297770) (lf 61026049810471) (lf 61026049810471)) (node (lf 52232909840411) (lf 1062934181702942746) (lf 52232909840411) (lf 52232909840411)) (lf 3260675) (lf 9372080982320913285148)) (node (node (lf 138001394393243) (lf 1157560360137310318) (lf 138001394393243) (lf 138001394393243)) (node (lf 2105561) (lf 1108013059601661994) (lf 2105561) (lf 2105561)) (lf 3408175) (lf 7896044227642150830124)))) (node (node (node (node (lf 4764917767) (lf 9298239972726016966702) (lf 4764917767) (lf 4764917767)) (node (lf 4228341807) (lf 78073110315016) (lf 4228341807) (lf 4228341807)) (node (lf 128108474212521) (lf 1107994367903711282) (lf 128108474212521) (lf 128108474212521)) (lf 3227973)) (node (node (lf 118208171548823) (lf 9372081008709192351820) (lf 118208171548823) (lf 118208171548823)) (node (lf 127557309112518) (lf 3355787276) (lf 127557309112518) (lf 127557309112518)) (node (lf 111225898279995991998988336) (lf 1126010965705261130) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3506553)) (node (node (lf 1319071) (lf 1157533965415399438) (lf 1319071) (lf 1319071)) (node (lf 14027399313) (lf 3355787284) (lf 14027399313) (lf 14027399313)) (lf 1144052860663447738) (lf 7822131141761518780444)) (node (node (lf 16174686353) (lf 17247928370) (lf 16174686353) (lf 16174686353)) (node (lf 8389369941) (lf 909818389160411174) (lf 8389369941) (lf 8389369941)) (lf 3408145) (lf 9150422816960100646942))) (node (node (node (lf 5033385995) (lf 9371864823832450269238) (lf 5033385995) (lf 5033385995)) (node (lf 499769) (lf 130849266024456) (lf 499769) (lf 499769)) (node (lf 1941613) (lf 130849669234738) (lf 1941613) (lf 1941613)) (lf 3359055)) (node (node (lf 32437673631771) (lf 10805583880) (lf 32437673631771) (lf 32437673631771)) (node (lf 1679437) (lf 111055641018380) (lf 1679437) (lf 1679437)) (lf 8121131061) (lf 3539327)) (node (node (lf 1324087979945549830) (lf 88520752775190) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 14564384967) (lf 1107967979624480790) (lf 14564384967) (lf 14564384967)) (lf 1153060609606779068) (lf 6862972507520915324956)) (node (node (lf 1107989974287310998) (lf 1157536168196784198) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6376054815) (lf 1071947978564812838) (lf 6376054815) (lf 6376054815)) (lf 3375389) (lf 9372080983420424912926))) (node (node (node (lf 113810124972175) (lf 9298086856935755857978) (lf 113810124972175) (lf 113810124972175)) (node (lf 2105505) (lf 909835981346619400) (lf 2105505) (lf 2105505)) (node (lf 139104396091565) (lf 1071986461069115460) (lf 139104396091565) (lf 139104396091565)) (lf 3342687)) (node (node (lf 119859250970779) (lf 127554154201096) (lf 119859250970779) (lf 119859250970779)) (node (lf 61028197556295) (lf 137447141703692) (lf 61028197556295) (lf 61028197556295)) (lf 139654621749462) (lf 6862963493724590800912)) (node (node (lf 1044936280432255142) (lf 1157555956453589018) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14564384981) (lf 8707610884998695272474) (lf 14564384981) (lf 14564384981)) (lf 1056895) (lf 9371783744745506291740)) (node (node (lf 16711622809) (lf 1157555961688080488) (lf 16711622809) (lf 16711622809)) (node (lf 761937) (lf 7785185322) (lf 761937) (lf 761937)) (lf 3506473) (lf 9371864816135868874792))) (node (node (node (lf 936845490254913678) (lf 9150512912042392404040) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 13826064583) (lf 1126035154961088520) (lf 13826064583) (lf 13826064583)) (node (lf 13503584177088541343790) (lf 9076843028238220197958) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3211631)) (node (node (lf 34636696870927) (lf 17247535116) (lf 34636696870927) (lf 34636696870927)) (node (lf 131405532684431) (lf 1044913185855258638) (lf 131405532684431) (lf 131405532684431)) (lf 1153058410315055288) (lf 7527046284777389129752)) (node (node (lf 97318524477583) (lf 141303082745898) (lf 97318524477583) (lf 97318524477583)) (node (lf 104576584825608357357895706) (lf 1107970178647883802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326211) (lf 7527046288075924013086)) (node (node (lf 1126004373065261210) (lf 141303753916532) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9445732885817342951584) (lf 135247850012714) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424565) (lf 7600977387255553949740)))) (node (node (node (node (lf 22541666230281) (lf 9371765743541136310324) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228243487) (lf 82466727706632) (lf 4228243487) (lf 4228243487)) (node (lf 136904835670185) (lf 1071967769371164722) (lf 136904835670185) (lf 136904835670185)) (lf 3211591)) (node (node (lf 117659959230615) (lf 9298239990318203011150) (lf 117659959230615) (lf 117659959230615)) (node (lf 1663051) (lf 7784972300) (lf 1663051) (lf 1663051)) (node (lf 132507192107217) (lf 9076861061328427384936) (lf 132507192107217) (lf 132507192107217)) (lf 3375485)) (node (node (lf 12148121769) (lf 1157554856136638478) (lf 12148121769) (lf 12148121769)) (node (lf 1753300) (lf 135247849472020) (lf 1753300) (lf 1753300)) (lf 2072701) (lf 9150296715071022415900)) (node (node (lf 12617973941) (lf 141304022384690) (lf 12617973941) (lf 12617973941)) (node (lf 8389369885) (lf 1107976775717503014) (lf 8389369885) (lf 8389369885)) (lf 3522833) (lf 8043699237328807100446))) (node (node (node (lf 42334217707533) (lf 9372062982216054931510) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564861) (lf 4563812360) (lf 1564861) (lf 1564861)) (node (lf 68726792233005) (lf 137447141703730) (lf 68726792233005) (lf 68726792233005)) (lf 3473749)) (node (node (lf 50029859659787) (lf 10805583988) (lf 50029859659787) (lf 50029859659787)) (node (lf 59928551661581) (lf 909835981346619404) (lf 59928551661581) (lf 59928551661581)) (lf 68727597867061) (lf 6346382602065745772560)) (node (node (lf 12215189671) (lf 88520753315862) (lf 12215189671) (lf 12215189671)) (node (lf 16577716439) (lf 7453376400973216923670) (lf 16577716439) (lf 16577716439)) (lf 69827243729007) (lf 6863008536317934354460)) (node (node (lf 8120639541) (lf 1157555959406379078) (lf 8120639541) (lf 8120639541)) (node (lf 105785658223678075989245982) (lf 4563812394) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490077) (lf 9371765736944066543656))) (node (node (node (lf 113261375783055) (lf 8855419042361449857082) (lf 113261375783055) (lf 113261375783055)) (node (lf 178125984563269) (lf 1062960569982205960) (lf 178125984563269) (lf 178125984563269)) (node (lf 139104127393965) (lf 130849669234756) (lf 139104127393965) (lf 139104127393965)) (lf 3473761)) (node (node (lf 51129237069845) (lf 10805477384) (lf 51129237069845) (lf 51129237069845)) (node (lf 61029271330887) (lf 675618017215954958) (lf 61029271330887) (lf 61029271330887)) (lf 2039929) (lf 9371720687753653223440)) (node (node (lf 1342104577880973322) (lf 1157562553523453978) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14564368585) (lf 891797393312661530) (lf 14564368585) (lf 14564368585)) (lf 2105599) (lf 8043708243428550230044)) (node (node (lf 34638576115755) (lf 1157562558757945448) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827033) (lf 1107994367903711274) (lf 1827033) (lf 1827033)) (lf 3244331) (lf 8855401018067335692328))) (node (node (node (lf 46731190542357) (lf 9150548940839411433544) (lf 46731190542357) (lf 46731190542357)) (node (lf 44535120453701) (lf 111055640625164) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735727) (lf 9076870049835984470086) (lf 140203907735727) (lf 140203907735727)) (lf 3408241)) (node (node (lf 86441664234464075638292494) (lf 141303216979980) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8781650092566125265038) (lf 1107963581577969678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523849851) (lf 9371864807339775852568)) (node (node (lf 1071961176731410598) (lf 141303753916458) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832853147) (lf 8707908122574102265882) (lf 14832853147) (lf 14832853147)) (lf 3482023) (lf 8043564129339985739806)) (node (node (lf 4094124061) (lf 2818670600) (lf 4094124061) (lf 4094124061)) (node (lf 1908965) (lf 111055641018418) (lf 1908965) (lf 1908965)) (lf 3473723) (lf 9371864818334892130348))))) (node (node (node (node (node (lf 1543577607) (lf 8855274920576303972398) (lf 1543577607) (lf 1543577607)) (node (lf 8389107757) (lf 130849265778696) (lf 8389107757) (lf 8389107757)) (node (lf 62129453998121) (lf 135247849619506) (lf 62129453998121) (lf 62129453998121)) (lf 3440961)) (node (node (lf 17044108140551) (lf 9150512914241415659596) (lf 17044108140551) (lf 17044108140551)) (node (lf 57729259970569) (lf 1107970178647539724) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144046262788374734) (lf 9076843030437243453514) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 141304022384652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027448525) (lf 909805197839646734) (lf 14027448525) (lf 14027448525)) (lf 68727731871803) (lf 6420178592157042720796)) (node (node (lf 3288670225) (lf 111061479538738) (lf 3288670225) (lf 3288670225)) (node (lf 16846119067) (lf 91262820892710) (lf 16846119067) (lf 16846119067)) (lf 3244301) (lf 7379535385880762466334))) (node (node (node (lf 1812045835) (lf 9150666023434607001652) (lf 1812045835) (lf 1812045835)) (node (lf 12819292335) (lf 84665750994952) (lf 12819292335) (lf 12819292335)) (node (lf 16040960235) (lf 127551134302258) (lf 16040960235) (lf 16040960235)) (lf 3162443)) (node (node (lf 84628054252200188107210772) (lf 9150666042126304673878) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 120410416455883) (lf 111055640870924) (lf 120410416455883) (lf 120410416455883)) (node (lf 974965) (lf 9076870070726705397868) (lf 974965) (lf 974965)) (lf 3506557)) (node (node (lf 1876137) (lf 1125988427059118094) (lf 1876137) (lf 1876137)) (node (lf 64327672045637) (lf 82466727870486) (lf 64327672045637) (lf 64327672045637)) (lf 68727732019261) (lf 6862963500321660567580)) (node (node (lf 93696104730989123407855638) (lf 141303082745924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353237) (lf 8781541983078813581350) (lf 16980353237) (lf 16980353237)) (lf 3424537) (lf 8043744273325080887326))) (node (node (node (lf 1171471) (lf 9150485882748046737466) (lf 1171471) (lf 1171471)) (node (lf 1548449) (lf 130849266089992) (lf 1548449) (lf 1548449)) (node (lf 132507057873101) (lf 1062960569982206020) (lf 132507057873101) (lf 132507057873101)) (lf 3359067)) (node (node (lf 10404369013426501148682) (lf 88520752545800) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 120960239378634) (lf 1126010965704917004) (lf 120960239378634) (lf 120960239378634)) (lf 8523800663) (lf 6346391609265000529936)) (node (node (lf 89464347826477860678582280) (lf 88521021210650) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 135804116066455) (lf 1062931983217033238) (lf 135804116066455) (lf 135804116066455)) (lf 115457138711704186634616894) (lf 7600896313666168111132)) (node (node (lf 12416639157) (lf 1157554860163170378) (lf 12416639157) (lf 12416639157)) (node (lf 14967038159) (lf 130849266090026) (lf 14967038159) (lf 14967038159)) (lf 3490079) (lf 9150422822457658785832))) (node (node (node (lf 44531361898509) (lf 9298239979323086733370) (lf 44531361898509) (lf 44531361898509)) (node (lf 47833655336967) (lf 1126027458379579400) (lf 47833655336967) (lf 47833655336967)) (node (lf 1957999) (lf 1126035154961088580) (lf 1957999) (lf 1957999)) (lf 3309929)) (node (node (lf 85837127663781805736230924) (lf 17247141900) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 114912858300615) (lf 78069889318926) (lf 114912858300615) (lf 114912858300615)) (lf 113643749955258445950943320) (lf 9372080975723843518480)) (node (node (lf 129754989985965) (lf 10804936746) (lf 129754989985965) (lf 129754989985965)) (node (lf 16711884953) (lf 84666959151130) (lf 16711884953) (lf 16711884953)) (lf 3187075) (lf 9298140883638609985564)) (node (node (lf 67623924949019) (lf 1126029660020228204) (lf 67623924949019) (lf 67623924949019)) (node (lf 2105565) (lf 1107996566926999594) (lf 2105565) (lf 2105565)) (lf 3506477) (lf 9372062974519473537064)))) (node (node (node (node (lf 2617368583) (lf 9150512897748741242926) (lf 2617368583) (lf 2617368583)) (node (lf 16980091053) (lf 675618010907656200) (lf 16980091053) (lf 16980091053)) (node (lf 1621361843598065704) (lf 1062958370958917682) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3547567)) (node (node (lf 47832447049751) (lf 9372026965513663807564) (lf 47832447049751) (lf 47832447049751)) (node (lf 128107668906183) (lf 1044926379994693644) (lf 128107668906183) (lf 128107668906183)) (node (lf 1144045712696787118) (lf 9224434997425697816650) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3424633)) (node (node (lf 270365) (lf 1157509776159227918) (lf 270365) (lf 270365)) (node (lf 14027432137) (lf 1071934784425279502) (lf 14027432137) (lf 14027432137)) (lf 8255135803) (lf 7379409283991684235292)) (node (node (lf 16174686381) (lf 141303082745906) (lf 16174686381) (lf 16174686381)) (node (lf 6241869901) (lf 1107976775717437478) (lf 6241869901) (lf 6241869901)) (lf 3211535) (lf 7896044219945569435678))) (node (node (node (lf 2885804043) (lf 9371783759039157452854) (lf 2885804043) (lf 2885804043)) (node (lf 516153) (lf 108856349114376) (lf 516153) (lf 516153)) (node (lf 16040943819) (lf 129750157590578) (lf 16040943819) (lf 16040943819)) (lf 3342667)) (node (node (lf 972878685320454294) (lf 9372063014101892137072) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 128656686547147) (lf 7785037836) (lf 128656686547147) (lf 128656686547147)) (node (lf 974899) (lf 1108016358136643694) (lf 974899) (lf 974899)) (lf 3441023)) (node (node (lf 1368103) (lf 17247928340) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 1062931982679687190) (lf 1761367) (lf 1761367)) (lf 114852675792889672121417788) (lf 9297933718055750565916)) (node (node (lf 135802505322663) (lf 141303753916484) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523604059) (lf 1044926380800540710) (lf 8523604059) (lf 8523604059)) (lf 3195163) (lf 9371927861033094037534))) (node (node (node (lf 43432789811215) (lf 8855355991966666555450) (lf 43432789811215) (lf 43432789811215)) (node (lf 2105529) (lf 7785185288) (lf 2105529) (lf 2105529)) (node (lf 139104396091621) (lf 127551134302276) (lf 139104396091621) (lf 139104396091621)) (lf 3162463)) (node (node (lf 119857371906203) (lf 108862456250376) (lf 119857371906203) (lf 119857371906203)) (node (lf 129757137731789) (lf 1126029657402867724) (lf 129757137731789) (lf 129757137731789)) (lf 140204444672183) (lf 8855148803294062952464)) (node (node (lf 15637749927) (lf 1062938033081122842) (lf 15637749927) (lf 15637749927)) (node (lf 5973385241) (lf 1125982378402938902) (lf 5973385241) (lf 5973385241)) (lf 9445881521099197104318) (lf 8855274910680699322396)) (node (node (lf 16711622837) (lf 1157560357721391178) (lf 16711622837) (lf 16711622837)) (node (lf 778329) (lf 111055641018410) (lf 778329) (lf 778329)) (lf 3326247) (lf 9371846801737359360040))) (node (node (node (lf 82209907429036952849072140) (lf 9150503904843137646664) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1468220762355195910) (lf 1126030756914511880) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 69826438094895) (lf 909835984165224518) (lf 69826438094895) (lf 69826438094895)) (lf 3309933)) (node (node (lf 17044242358287) (lf 10804871180) (lf 17044242358287) (lf 17044242358287)) (node (lf 113813078204559) (lf 78069889384462) (lf 113813078204559) (lf 113813078204559)) (lf 113643749955257345633878072) (lf 8043483061248158040088)) (node (node (lf 61027123585067) (lf 111061479538730) (lf 61027123585067) (lf 61027123585067)) (node (lf 67626341195803) (lf 84670180376602) (lf 67626341195803) (lf 67626341195803)) (lf 3285391) (lf 6862945487022662680606)) (node (node (lf 138001528610971) (lf 1126030759531855982) (lf 138001528610971) (lf 138001528610971)) (node (lf 1777825) (lf 1071986461069115434) (lf 1777825) (lf 1777825)) (lf 3457327) (lf 8043618180232095678508)))) (node (node (node (node (lf 4765048839) (lf 9372026949020989390894) (lf 4765048839) (lf 4765048839)) (node (lf 4228341791) (lf 1107963581577674760) (lf 4228341791) (lf 4228341791)) (node (lf 136905372803273) (lf 1126008766681628722) (lf 136905372803273) (lf 136905372803273)) (lf 3293509)) (node (node (lf 118209782161559) (lf 9298140911126400680014) (lf 118209782161559) (lf 118209782161559)) (node (lf 127557845983430) (lf 4563746828) (lf 127557845983430) (lf 127557845983430)) (node (lf 111225898279995991730552880) (lf 9224480033421971603530) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3539321)) (node (node (lf 1319069) (lf 1157536164438687758) (lf 1319069) (lf 1319069)) (node (lf 16174948497) (lf 4563812372) (lf 16174948497) (lf 16174948497)) (lf 1144052860663316666) (lf 7895918118056491204636)) (node (node (lf 3959873587) (lf 135250735710258) (lf 3959873587) (lf 3959873587)) (node (lf 6241820701) (lf 1062940778772709414) (lf 6241820701) (lf 6241820701)) (lf 3440913) (lf 9297996769550045495326))) (node (node (node (lf 5033517067) (lf 9371900852629469298742) (lf 5033517067) (lf 5033517067)) (node (lf 499761) (lf 7784972296) (lf 499761) (lf 499761)) (node (lf 68727060930637) (lf 1108016358136594482) (lf 68727060930637) (lf 68727060930637)) (lf 3457359)) (node (node (lf 50029859676187) (lf 10805583884) (lf 50029859676187) (lf 50029859676187)) (node (lf 59928551710789) (lf 7785185292) (lf 59928551710789) (lf 59928551710789)) (lf 8389566549) (lf 6346364587667236257808)) (node (node (lf 1324087980348203014) (lf 1062938032812687382) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 16577667287) (lf 1125982378402398230) (lf 16577667287) (lf 16577667287)) (lf 9445872513899808129212) (lf 8043564128240474112028)) (node (node (lf 9076653869361651826838) (lf 1044943976006484038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604047) (lf 1107976775718043686) (lf 8523604047) (lf 8523604047)) (lf 3391773) (lf 7379517376979811090472))) (node (node (node (lf 113811198828687) (lf 9371873833230728282170) (lf 113811198828687) (lf 113811198828687)) (node (lf 9445588753034933305504) (lf 1071965570347876360) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 132507057627309) (lf 129750157590596) (lf 132507057627309) (lf 132507057627309)) (lf 3375457)) (node (node (lf 1286173) (lf 141302814277640) (lf 1286173) (lf 1286173)) (node (lf 43435743043599) (lf 1126035154961088524) (lf 43435743043599) (lf 43435743043599)) (lf 139654621749430) (lf 7527046280379342618640)) (node (node (lf 32438747504683) (lf 88521021751322) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564384969) (lf 747682208323780634) (lf 14564384969) (lf 14564384969)) (lf 1056893) (lf 8043681221830785957916)) (node (node (lf 1531963) (lf 141302814376040) (lf 1531963) (lf 1531963)) (node (lf 1056857) (lf 135247849619498) (lf 1056857) (lf 1056857)) (lf 3522857) (lf 8855364989270316662824))) (node (node (node (lf 936845490254913678) (lf 9298086864632337252424) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 14362935495) (lf 693632409685573644) (lf 14362935495) (lf 14362935495)) (node (lf 1648386740299874350) (lf 8781713137456840015942) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3285391)) (node (node (lf 52228882915343) (lf 111061479538700) (lf 52228882915343) (lf 52228882915343)) (node (lf 8781650092566125297862) (lf 1062927584633176078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9445854497302006923448) (lf 9371765728147973521432)) (node (node (lf 105015105872015) (lf 141303216980010) (lf 105015105872015) (lf 105015105872015)) (node (lf 12765696388745191309338) (lf 1125984577425801242) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3350935) (lf 8043555122140730982430)) (node (node (lf 1126004373065261210) (lf 137449758998644) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1925349) (lf 137447141703722) (lf 1925349) (lf 1925349)) (lf 3359031) (lf 8043699245025388494892)))) (node (node (node (node (lf 40133852274697) (lf 8043618184630142189620) (lf 40133852274697) (lf 40133852274697)) (node (lf 8523341871) (lf 891795194289242120) (lf 8523341871) (lf 8523341871)) (node (lf 1117024664621449416) (lf 111058459639858) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3227975)) (node (node (lf 963870386419859607) (lf 9372026966613175435342) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 50033081294923) (lf 135247849406476) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057856721) (lf 9224435013918372233320) (lf 132507057856721) (lf 132507057856721)) (lf 3391869)) (node (node (lf 1417385) (lf 88520216444942) (lf 1417385) (lf 1417385)) (node (lf 1786068) (lf 135247849619476) (lf 1786068) (lf 1786068)) (lf 68727732084845) (lf 9297870667660967264284)) (node (node (lf 1499191) (lf 141300532297796) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 1125991174495420454) (lf 14832853205) (lf 14832853205)) (lf 3277077) (lf 8855355976573503766558))) (node (node (node (lf 42334217805837) (lf 9372080996614564446262) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564849) (lf 108856349179912) (lf 1564849) (lf 1564849)) (node (lf 1639378441600868428) (lf 1126035154961088562) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3539285)) (node (node (lf 50031738740763) (lf 10804625416) (lf 50031738740763) (lf 50031738740763)) (node (lf 100344827939109294114947084) (lf 1071965570347876364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2023543) (lf 6862891436130552741904)) (node (node (lf 12215238823) (lf 141297311449110) (lf 12215238823) (lf 12215238823)) (node (lf 14967038103) (lf 8707754997987748134934) (lf 14967038103) (lf 14967038103)) (lf 69827243663423) (lf 8043600157037493141532)) (node (node (lf 3825541145) (lf 1157560357452955718) (lf 3825541145) (lf 3825541145)) (node (lf 14967070935) (lf 108856349179946) (lf 14967070935) (lf 14967070935)) (lf 3522845) (lf 7379535391378320605224))) (node (node (node (lf 927837191354318991) (lf 9150566947541339553850) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 178126521434181) (lf 1107996566926999560) (lf 178126521434181) (lf 178126521434181)) (node (lf 9298240007368016167116) (lf 1108016358136594500) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3490145)) (node (node (lf 33537051025421) (lf 17247928328) (lf 33537051025421) (lf 33537051025421)) (node (lf 61028197523471) (lf 693632410759413774) (lf 61028197523471) (lf 61028197523471)) (lf 66528440393833) (lf 9371765723749927010320)) (node (node (lf 1417261) (lf 141298384797734) (lf 1417261) (lf 1417261)) (node (lf 16711885013) (lf 1062934181702877210) (lf 16711885013) (lf 16711885013)) (lf 2105597) (lf 8043735265026314502172)) (node (node (lf 34638576050203) (lf 1157555961956515948) (lf 34638576050203) (lf 34638576050203)) (node (lf 2105567) (lf 1126008766681628714) (lf 2105567) (lf 2105567)) (lf 3309867) (lf 9150548923247225389096))) (node (node (node (lf 46732801187861) (lf 9298239987019668127816) (lf 46732801187861) (lf 46732801187861)) (node (lf 48933166964805) (lf 82466727706636) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507191861423) (lf 1107994367904088134) (lf 132507191861423) (lf 132507191861423)) (lf 3457393)) (node (node (lf 86441664369572614550798350) (lf 10805477388) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5436465169) (lf 1125977980355887118) (lf 5436465169) (lf 5436465169)) (lf 69827377979483) (lf 9372026936926361485336)) (node (node (lf 1071961176731410574) (lf 141304022384682) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967070923) (lf 9076843004048964386842) (lf 14967070923) (lf 14967070923)) (lf 3514795) (lf 9297942726354516951070)) (node (node (lf 8389107771) (lf 3355541512) (lf 8389107771) (lf 8389107771)) (node (lf 1941733) (lf 127550328700978) (lf 1941733) (lf 1941733)) (lf 3506491) (lf 9150666019036560490540))))))
set_option maxRecDepth 524288 in
private def p20736 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43c2b088af0aa60fc412a8253097a06f444786ff00ce0f3c1a588a9127e025404b87b30dbe086c11d8101008e01d437280690ac615741f6824f0462019408087b3012a02ba034c55d0ac615844578067069622a41e785a5111e1bfc0de86050b86157c4588209021e154c4748095012e1ecc36f821b0476040403488c080cf15742b18561115e157c45884bd12020954127855d0ac6158445785a5111e1bfc1f68893015a06f42af88b1097a154c34684eb0c0a170c104810f07e2094c06c80671152025404b87b30dbe086c07d823b008e019446640678cb2170c2af855d0ac622c41ce810f0ac222bc2a983f104aa094c26286df01261ecc1da83db01fa011c03388cd80ea1b92449c55d0ac2158c457855f116212f4497488f837a043c1a9807b014d2206088839d00f61bf22e9c6810ba51676088859c8c0f08ec05486070b4f1a442d3483f8c0e08ea41ac1f510d120962b1855d07e234542464801822202ac03987fd8b4e1a442cb45f78d5a17da3f4c4bd033a20aa2d5c6610b551f564b589a902da257a3e7c5630aba05e4244475b9372271416a89d48dfb082407346f7897a34d22c0c5810dee267c14289a48be7158c2ae85f308061bf22f9c5630aba17cc440467f8b82195a31dc3db0b33169c348865a8afb15f42cc45c18d5a17022bdc6a30af618ec195459d815619fc07345818dee0a1c2ce443b8ac6157c2ae8581087622c237ec4090fc517d64d782b7139d17ce20287ce887710ec40145818ac615742c0459d850626e22c0c437087a20020cdc5810b3904a609482530492059c0cd855d0ac6223c094855f112a1ff421c89e2833715742b088930ac6223c0cd84050faa157c44a84bd0be5066e0cd86fd0ac60ff42b08420833715740cd85f382462092274c3fd0ac615840a78420833715742af88950ac2224c0de8203097a154c3ad819b0be617d42bc857b0d1a1a8c27784e907a612b4296475b8dfa15842ae88930abe225425e856307fa10840a784af19e627d237ec55d0abe22542b088930966275a33fc5b70d421692232c57d0cfd04a62af85630252118e23283f708c504a621a85610aba224c2af88950ac6223c2a983ed07ce095412782490252047c41287d5016203ac25e81bd080a1bf43ad835310791bde46888cd0502235a2ebc1490b02175a36fc55d0dee20d41f8825504a601e43f486de8def1bdc41dc3f107ce0b3a3f4c55d0ac620ec2af883f086e1bdc129824911f600f43f44d3d84de34ee12f8d398c22186a69bc189060a126269ac2030a6120f6104839d09de14c441bc68d105f1a8434f46178ca6185a37bc6f70f7b0ffc1fc45ad8b0216b237bc7bd0ded2076124824f03391bde2ae8561107a157c41f881d097a1bda3dec42908560fdc2ae8561107a158c41d855f107e0fc4124824303e620bc69a84bb106e3474232811d0f7a1084202898b12e607944ee4d3593f225ec0f289948e83158c2af83f107ce0ffc230846508560b1a37bc55d07ce0954124892f01d61d042ae83ed04aa093c6768837016201f437b47e982ce1fa2699c031054134c64e082d513e134be2b1855f084e117a696c1f301a934ae08180ce999b33344f24d2993d2349e258898e9a4b12c44c84d23883213e2690cd2103fe07ec3974d218e4e081c3a94d1f861e0a4a68ac3df0aba345222cc45907f134261ed85470d56195a47ac5611a1112962b18313094923ce47988f504ad34761d282c69a3710541fc4d198ac6129268bc605047511ce24984729a1b343411d457f8b7a07ac2bf85fe9a2b0be417e842f0911344e2c086628d1f15ec34745e38d42178a688c42f07f118e635086388cbf15fc32f83da9a1f0f7417c46338cc218ca686c6030d571ab435545b18d0e16c2685c1e71779342620e84f89a0f10c41624d05823202bc1f682569a0710a4310c3fb07f1168e1ff82c48adf168c2b7862104dd02be08c80ae8bf71ab42fd4d01885a0fe267fc6a10b6d33f62ad849719c708ec33f86810c1111062ab855b0881190635686408c6b1ab431a46998bb219a634c866899bb337467047c799c6176a2b3c5670cd210fa3e2c6770b451efe2b185610f8e1efc20187c499cf339c152456b8ad6000a67dc03719f30a94453ccdd02b917862b18561114d15de2bb85e099e3177c2b9c0030ae315cc2b84ceb825e33cc6758cf099ef18a41364ceb99ee33aa2e7c5770b9d33de0978cf28b5f173c13885770c45031e07780c700a616bc2c7c69b0b1d20e62b18561080e102441c48a7880e1024453462b8d0e18aa67ac02701b201124f6c16d02b126fe4f682d5137d33ae2558cea99e715842ae824f0486135426b834503653326664851499e326642538994810703640414cef895627d2676c3ed07ce0cb2675c4af13e933a625589cc8b0b1a642c24cd199a22642673c0030c563396343856a99c717240994ce1806e0a8a44ec4b31139337e66a825c99bb177c316c6530c59336e4468cd98966222a314ccc50c51335e151826119ab189c308c6990c21334e2b0855d06821352668c4ab13d5333e4e784a71399333625389e2998f331c4bd4ccb856e0982664c249048607c2663c4a712f9331634d861c8bbb1a1c2ee4cc382da32ec660c137197f176c2e4c69b0b9132f616a8270997700cc0b6815c9973005c09b4cb787e20fb465ac2730521) (ReplayFast.packedGroup 6 0xebc27f839106e103fe08680fe81f7043407d4071822601c2080c10d0201019e08c80668697044c1a5481d8ab634da40dc35d1a3d205e1878d1c80f3046c03c4075823601d2074c11701d1041e08a81068947158c25144a18ac61282058c119016114e62af853889f3158427c45518aba154227bc56109ed13d62b084f489e71584279454f8aba153a2a6c55d0a9914de2af85368a6b157c29a45338abe14ca2e8c6910ba1183611d83db1a261832301c6030475205611d860f0c19203e17a82789013040c06a4591805a1642401c4af130917ae35685ea8fd30adc4cf47e38fc61f9e4ce84ab13f11f8e25884a913290cc6492833112151b9e69c826e8adb15b400146df896612e441346c59a7609b230dc6c50dce157c2ae86de8b5f15842ae84d709aa067c19785ae84b30a0430d861104b11f864b687d792e60a044b547b98abe15743dc47cd937a124c4dd47218ac61c843e68409080a21ca3e6c5630ac2226c20388748f83050c09a47bf8abe15741c185128e631f744ee464b8f6e17cc234864a8e43158c2b087308e0315843eb87be8c971edc2b0855f0c9614043e0840510a517862b087cd0ac21c842f087008fb733bc4cc47cd8e4221f420287cc8c971f6c203887686e30dc42a3864b0cc21aca2ccc5630aba16623efc5c90c251f76258898a8fb304dc2b8c0030ae217323ebc405108d16be00b85ae8fab1bf44f847cb925212c448947bb9142203c235889a8e43158c39047b98a2614541248243070e07c23dbc5f30ac6158437f85010f7e219420488448dff158c2b0855f0dfd1c863ee85e110f517ce2b0855d00aa17cc390840711051ece1c282b284e309c430ec0030c3a1a6c2b4476d8ac615843b6883910621014419476d8ac615843dc87bb08061eda3b5c8070a0220523b4c50109fe33e23aac4b113091cc63eb87d908061f2a390c5610aba17cc3f346758d3619d22d7c5af026d1c0620187de8dff22b43f0840910fd1bf625684b113311b9e286850700ad1b96285850500ad1b7e36288990a02225a36ec9df05aa26ea362c55f0aba214442b84ff10a91a7e27e88608d1b12a44e6467f8fd61c9c01d86d48b6f0aec0b085b68c0b0a0412e45bd91fa05844ef45b799ba056a237c46f08da01522dac95503d227c22d2c4a713f1166e02780510ef91666404887908d621ca2c8c0ef001a014c0018ce50b21160e087807d037e02aa2bcc01f030a00e440042978c5a19e214ac29507d60a5a2a9c30f07420fd224bc55b092d03ae08b80ea86b70824297425587b619fc08040ad821e081401c80e680ef070c1a983db0b32029a033c35b0159015e2af855d0ac222cc02a856304aa0fc41f68253049201e43738067112a015c0b3807707fe0a6c22f88850856100c4e289a5057223e202bc55d0abe2254401803d00ad01de200855d0abe019c44a83f104a6095403c86e7022601dc02380550ac6154c121843507f634dc22f8d2f0d0613a4215866102fa166c40d834b0faa0ae44b8896102da2722033c3f104a6095403c807707da0f9c12182c7059e10ac2bc82ef00ba019c0be827509d20a6a2bcc55d0abe0fc42b0856307da0a4c44283ff083e160203bc55f0aba09541f882530af201dc37345798aba157c12a824f07da02c438083e7049203ac2bc876d00fa0cb4452457991ce23140318908898b17540a441c183820522231c683087719842cd434b83120c1403741f58686026a02bc5630abe015c09441098d4e03f633085bc80d301a43b48755017e1c82034c0690f3202dc43140d792aa124c4a64095812a035c0f381e912d1035e4bf81e3133902be05f895c812b25144ae81e512910216671849880d302e405a87ae80cf158c2ae848680cb0194362803f0db9019601d803d0e61015612483e704aa15742b1805501d61daa02ac55f0aba158c4588561115e0fc412a8253049e09241218065010a01e468286e50dfe0154094803b118200743f18901097a20ac08e805788c610ec47d405587e201541f382c680ab019c2b1855d00aa0e1445540558ac615740348065010a0f7c1d6889f048609541d887b30212157c458839d00ce02cc14e83d1008e01543728057102e060404a85830c8e0ddc27d836901ae034c12481f2812b0194042855f0aba158c4588209073a043c129824f0492090c2c985b500e2038c0518d050dfd01a62af855d0ac622c403488690a0e0252034c069012f092412181f2812b019c059829d0abe15742b188b104120e742b088af0aa6093c12483750c8e160c34e87e90a5901a61b4855f0aba0252033c065010a158c2af855d07be095412181070f66019c45580b700d2257404ac4310a2501a62af855d0ac622c4124824309f6141c41a406780ca02142ae856307da09541278067015a1bfa033c55d0ac6158445780690abe22c403388a309762562033c55d0ac6090c1ef8065010a095408380670f65024e104839d0a5a20dc27540698aba158c12183df00ca021412a81070f6602d44348249070607d2033c08b063222a2032c5630aba01942bc806719da228a033c55d0ac60fc4129825500f21b9434f85b70abe22c4104839d021e1584457855307ce12ec298843500ce1bf401d82cf0251019e2b1855d07da0954127807d01621bfa032c55d0ac6019440e882a80cb18142e185a50abe15742b188b10412)) (q (ReplayFast.packedGroup 6 0x1a3626085468c9712fc2a3461b898227d22d7c17b07e20f9c16545998ac6157c44e446188c210042c0446188060154260846119a60154260817b0ac6157c1f883e7058a17d44fa84b3111911860bd89e519a6107e0bd85991375025e20f805509fa107c2af856309f6025c3728866883f118420f459982f60a044d34461880613ec2b0855d0dca13f404b886a88bf334c4f2441f8d1a100c20f817b1a4d107e2b0855f02f60fc41f3841f058a224220fc2b7095226b20bdc17b1316107c4e884290f71107e4c5817b0d19101e453896882f7117c23082d102f61d0408f861b080e25cc20f89a4880f117c23082d10b5e09ec2cc81690be6101c3b4896b050e232a203c27b0ac2157c37f840708061f9230dc9130852169422f44618b5e09ec13a445f87fe16640b4845f12da118440989c088c31d5422fc64b0fb6265422f82d507f210a46928d3088bf16640b485630abe1f5c30d846108be057c15a88548c371f5c01b864b0b321f6c0bd85af02d210a43a0815f02b2177c406862d054a0da404b861a8faf05ec3eb85ae8fb7262c1f883df05ee0be421387ce8c9705ec2d7859902d2158c2af8253048605f421389951a5e118416882b502be21543f045af8c9605ec2d789d70e03129c66989d88b5f192c0bd898b0b3205a41f883df13721f6c4eb887505ee0be40bc89630b5e1c0243ac64b02f61f6c4eb83ed07e20a442b0855f10ea12cc43b47db93160b444ca875a883f262c4e280370b3205a40af815911f2177c15c862d12d105ee2b1856107e20fb41fd841f02f60a4a274c25d0c2217620bdc4e902f51c0625389d88c971ef43ed8401131616642b0855d07e20f7c12982490486109c21484d702fa04e40f987e719a60bdc4d9864b0e0226424d9c3f107da0a42380c64b0f6e25dc0f2870090ab00dc42a49958ac6157429f47db8fb6129c25789949347109c1fc485590aa0a820bdc5990ac61574129824302fa05ec21382f5090d242e48589769033206424a499d93aa0a044de498b934626cc4c584ab133926ce21587be934712a44c5c9a3131526be66989f4934712c44ca41b5836a04f24c5c42b0f7e27e237ec4ab1331166637e859907fe0fe421485a58b4a334c4fd4769806e1da23b5c5630abe1daa3ddc82f0c9d1bf637e8cd30b3111be23785630ac215743dd4985895227724b4c0370541018e0128062921725fc29e897c8b3325a42cc481988ca1ac2409c0370ac6157c214845f08c20ad40af898502b111be23785630ac2157440984691031202e4da82811345166640583ed07e20a4448583df12b20bdc2c08598930b157c2ae85df0c5a33841b4851292270fc44ac85630abe0f9c1638912901b27044d9828113b9202e4858cd08b33158c2ae859908de202c234880c92e300a40ac49698ac615841f883ed07f6257e149841e92b30ffc4a6c42b07f1252600588d6927f0a0412e892f9a7209b2489c3ff08bd242e2b1855d084e122229fc427090d13960c4830504120e7408786a70d0614bc29884950932139429f823a92130e7c1c548fd831a1282473c387063d235e30e826c91a30b5415048cd87960bda462c82f1a2d230615b8261054622ce1918369063d22c6678815a915f036402288ab8b0e15aa454c32306390c6e191831a914b0e1c19048a385760adc55148a180061844665418f831e128244fc52b0722183209ac013026922661858274912f00242ba4895829e04ea449cd0d0a91223e0b0804290ab2154317488584c20c8c18f46638ad621a43158662841b146c289820d0a71220e1c6826090ff073427a487d851a09d243dc32310f320ac130466384f6198a1c0c369065e0c821bdc37b07020fd2439c5190a7208f42a84869905609720d4c153035204f2431c58d0c31215e0d28013026d21562bb815890a7070c306483d82e2056241cc5c7047520de1b482a4906b33040ac4833802e09ba418ccd5054120ae30880028f8b05ac0ac456d850a09ba0f7c0a3000e02443e2856c83db07b40f782568def052c09d46ad856e0972031c06300851a8618586a08cc7198c13a46a18326346234dc0070ae51a462c585de8d0f05e409d468185a209d233bc1690922122a336c65f0d6519960b082bb0889198e16882a08cc315a4662826e8cbb0aec150465b892a194e23286548af30c0c2bc40938aae024a03bc11100ed160e2ab883c869f0d3c2c1435b8aae0d6a312c5590ded183e2b08d2289df156427744ed8ab213b2273c55909cd039608780e481c7043c07140e7821e039a2a3c5550a8d15262aa85488a8715542a145458aaa1512036c11300d913ae2ac84ea80e7044c039406f822601ba24cc55b093102ae08880aa814f044405340a9822202a2296c5570a5914c62ab85308a5f155c29744958ab612522f4c60f0bd116fe30785be8c03198431245c78cc2171a2bac6010ae9168630085a08b1b18042c645f98ca617e22c5c6530b1518de34086368c631a0431845ef8d0217ba2f2c6810bc9190e34886428c931a8432446478d5a191a2d9c6770b65167e33b859e8cb31a1c33645878d0e161a32bc69b0cc90f6e33183da8cab19741ed46518cb60f6a327c65907b5182e32b83da877b19541de46098c9e0ef22fcc651077908ee305823a8acb182411d41c58bf20712001c565000515d62ba80028ad315a400143718aae) (q (ReplayFast.packedGroup 6 0x12340bc8918824f05ec02a809713a625cc0b088f8824b01542b1856101af0fc41f6895e815f05ec4f28161120501d643080b50ecd015605783f700aa01d406b8141122d035e057807507e215741fb856300aa121c1ef804701ae0be2076c331111502be1fb855d015e157c09540af80ea05ec1f883e705960ff40638129024e03b44eb89f909fa02ba076c12501d9090e3348626824b049c03a817b07e20f9c16580c702520fdc2b1855d00aa12240b4848705a202bc092851f0ed225d2092c3f70ac6157402a848902d2121c168817b13d225fc483816110a903b61fe8984818f094c12782490486031c15d88f3056e031e0bd89a7057223ea02ac05507da031c20a83f10535031e03a817b018e271c4e4805507fa04944e689c5092603b2063c3fd018d07de2b0855f08c21fea063c17b03ee031c4e943318ac2157c44884390ff103b62b185610abe03b441484b5115907de66883f100ea0f9c2d181f702f6158c4f189ad11be124c15b828710d907de25584a702f626644c78cd3081504ae28983870aba157c1fb8cc881db158c2b086de81d31a3c32840d7939a129c074405582f601d41fe805513c6117c0bd89d3138e0fc41f683df05ee0a4436e872080ab0fc403a83e70b460ff466885630ac201544e689c50926035c076843d096612e43ff812b104d03b64e289cd0ac615842af83f107da22b437f84df052203a666989ce81af158c2b08cd9015d01561fe8cd100aa031e4eb89a5056e1c041f8807507ce168c1fe89d70ac2157c1ef82f70eb62224259888680ab015415b89ad08160adc4d6807519a6129c2fa4055892601541f8807507ce168c1fe85630ac20fb4057888b0fa210244368291018e334c30d40c78ac6158466c40af8ac615842af888d0fa6101444840958cb2110a02bc055086e015a03ac17b00ea0fdc3df8d2880eb01d404a849307ee1efc07483fd0fb9025606b80ed00ea131c1fb87bf0492090c2f081f7012a0a9c05780ed0bc20fdc26b40af80aa158c2b0855f07e20fb44338865109e10f43f8812107fa04ac41084bd13f2275c29e87b713ea334c148409581da178402a8221012a0fdc3df8243049203b42f081f700aa01d423384c70ac6094c66982ef121605fc06381710ed6201c0578810812b0c841fb87bf048609240fb841f053a0fb41ef8349097e025402a85630abe219c1b8885c81af107c1fb817b07be090c19884c901ae16041fb87bf0492090c2de85630abe1ec4124824303ee2574280879281af0cc403a84670b6a0ff406b45b58b6a17861fb87bf0492090c2dec3851a5916d620f83f702f60f7c1218581820e20ec2f944c982f6015402b8437107604a2198c41f07ee1efc2ae83df0492090c059810703ee0cc404a879886630fdc3df8243049202cc0fb841f07be041c03a8563066202543c943318486092405981f707be041c2af849301d20cc4121824903ee157c2c087970a3e25ea198c1e909fa1e5a074c3fd13b9031e0bd891d1252249429e80570a3e248203ac4c70d020da41fb85e10be60b4420f87bf0492090c198804703ee1324176882502d20254129824902f6059c1f8804700ea0f9c07485bd018e254447685b5128916f6129824902f6059c49c893311d216d60b0867e818f00b400680c68993094c124817b02ce090c0fb83df020e24ec4aa89770b7a03bc2da877286630fdc2f085f3098e107c3df817b07da0f7c1298249048607dc0b384c90faa0bc4176890f1222245448e892911ca0d240f4833102c21fb2264c3f70f7e17842f9809519a61322340c3f70bc20ac22f9c385056117860bd883a899313241fb87bf098e0bc43e544c9848609240fb84c913e116963c78783011a1bc22ccc4ff0f311606372897e89af1efc04a44c9935205ec4ef855f07e20fb41fe89eb0522267428f8848898f0fdc263441f87ee107c263c17b07e20f9c16782ae883f107c1a183f7068a05ec263831910760ac2263c3f70f7e0c7c1c282a707fa32dc2c080950492090c0f9817b0ac615842af855d108a21244258847108210dc26089e4883f33b418e440b88ce0fc41f3829d012e102c16a85a30fd2107a205c467053a0fc41ef82f70926102a22fc17b094e117a237c52b0c19118625987f8883f05ec2b185610abe1f3466d440b8ac615842cc889a812f025c23083f107ce05ec16283ed08020a440db846f08160adc25589828817158c2b0855f10da21c4437841f097a10143f9840b104511be1f683f108020a440bd8253049226b415b841f02ce1fca230c17b13c605ec255898e883f158c2af886d087221c2205c11d0f9106de674898882831f3c0db4097812e050421687b8836f33ac4b041418282118413d817b0ac615842ae83f107ce0f7c129824305ee06dc237817d0816135c20f813909261c8426382d5058a267c15b888a898f0504405440b828211841f883df05ee06dc667840b137e0b544014473887a0562205c17b0ac6158444d8493199906de0a08401133a26a204bc0970fcd050604b85a519a6331c66981410dfa26ba0a0c4a7139a129c3a0827b08e606dc0a0827b08c21d0434083f9085a27ac249840b0cce18b44b482b7135906de669824f048617cc26484c70eda17841a1813b036d11ce01b816904ea0fe4168842d08e605640b0890088e7176c33a847313d51d060bd8cd31999) (ReplayFast.packedGroup 6 0x152c2508763126206240f186030bee069a035c3e1022a045c12383e90482046427d85370d3e15340ed84cf099a027c035836b0de6023405a80750ec2023c39f408d822a046404f83e9048e13ec29b87ad0f0a1e9c046833286d7045408c809f07d2091c27d85370f22218442d882d011f023c199c9370a3e24f2035c4fb07c209042a684bf0a9e0fa41238537022a042c08c836b06de08cc1da80570aae01ac05b85250b4a1e3c1a686510c860cca035c557022a046404f811b0216045c38686bf0e7a1d2c04481bb04360d3419989370c8a190429385ad0c06182c03580a88467045408b852283b71a7c1f4824709f614dc08a811703b608cc291c0bf0172141c38f423389f60f84120854d097e153c08d81170ee608cc2918525016e1afc18282ff0e9e11ec3a34523876a0d4c0e183e9048e13ec29b80570aae0dbc1b5811b0216045c1f9825101d2197c20086951a3213ac291860d0dd602dc35f81890e9d1bae08d81150d9206243c9423387d2091c27d853700ae0ed41f082410a9e119c2a684bf0dd608ca3b9c115022e1e5405b875080af045408b80568dd7046c08b8525016e087435f8735060a11f43a7452582360454364830505fe1e4c23d878a876b045408b81190dd602dc3784233846208bc119836f06d60454085811707e609441a980e90cbe100434a86831a3213ac28f84950f2602dc3a741db89f60f84120869f0a9e119c2a684bf07d2091c29b811b022a042c1f9825102320ed468c876b03b61e4437088610df2217c42e85570412070c1a98189060a14940cd85ad102a03d407887338696036405341db8236045408581db03c21bcc05a87ab0f5a1b3439987a88ed7046c085811702321d343b387650d861bbc3b181db03c21cce2ab81c306a6062418288150a4b1a5c34284eb0a3e12521dac4fb07c2090434f854d097e153c1f482470a6e045408b84010ed6079c0ed81e10a4a0ed4349c765016a1eaa1dac6f3097e046c08581170ab2070c1a984ed0d161a4c34b85f708ca20543b980e90eee02d41dc83b501e61b0c3ae8761034e060424284d30e651dde233811b022a1b342d781810f5211f43be477388ce046c08a8773016a1b342d782ff0f5211ec3d0477388ce046c08b86c30b5e0bfc3b1847b0eb914961f4824709f614dc08a81170eda1d9c290852513c11db605a839d0f591bce08a811702321bcc05a86ee81d315640e1835301d213b23b5c46702360454085811702321e4437088610e9a1be442f8557073a070c1a984ed0d261a5423285af10ba11ec42883b905fe197a3b4c3f304a2106468c469f822a045c34f80688eb701c42be85648d3f0fa412384fb0a6e1d543a0869e8eb302240dd883902011d5608a81170a1a14040574741822a045c27f805780ae1e5a398c94b0e4323ac15d894e822700bc3e24041821e044c0148040839f073c27c4701805a15d237fc0330ae91bf600b85748dcb09dc18482788dbf10a428d430785620c1c15946dd806e22822dbc0290b6d102618381ed0642102418f46a1829e108a1fdc3f307d20fe41fd82ce8d23046c08a82ef00b519fe28f89568c37141422240cd822a045c12382410199093e33f861a819b093c06641f5822a04640fa46818d0225bc019894a8d0300d401b89428cff00dc01488f68c3723bc015896e8beb169c41f45e1841214b22dec01d117d16d61438281119d16be0c48305092d07260e1835301521ff4038418b809a087408041558392062c09c81548b470d741aa82768b430bbc157422984f2122c246842d0451131e26388990945129625288991a31160621782f1055d158e2d086188ac3072c09e4123824604ea0e6c14f039a04f2243c487091e063468c417b877e05ea2afc493088515763dd852c8aa70ae4418826089af163433844c9850e0972263c313094512e60bc813e896b30341418bfe859b053c09e42c9859a0f9416443cb8796153a23cc28304b911861c1832082f70d5c0bd445f839a13e221ec32904bd107e0a78424882b00bc2ba40cd83e60332205c30b08fe0634251440986aa0f1e1e380ec878b152c26a42238912123c350813a8197088c1e280cb020d0fd621882b087e3073468184f887db134443f43e7868a0c721efc1d311e906e610981b91a2d03961ce882f19fe178c29780e503d2058a1d0c1bd097a13aa114c3c90452134c2a641d586ce07540584195832a01e21bdc44908f212821b8c161111e1a444b8425787fa04b2129c3830561092624d848a83db0e841d2831e80ab01541bd41b780aa07b20bdc0550aa503b602a83f481af095c02ac0550fc610c43df40c7802209b2057c0750f59015e05b875280ab01542d78253049205ec0b381b7018e035c0768cd3015e015a076c5630ac203b21a4c3bb04423422198c2210a9107de1dd82210c1902be260817b04a609244be89f502ce02bc0fb42f98eb21e7405a884c849f0e1c06741418fd61ca405a877482571c143bb80b90ee504a6027804d10a9049e19188e6824b03941a5857d0b75035e0bd8ccd19a6015202bc0570251025e0f4815c80ab33ac02a85630ac2035c0928055012e258c02a809707e20f7c17b82f90f9e10b4398412580aa025c0928963024e04ac0bd8055012e274c0db83f107ce094c12482c5134a0adc0b387f48257015404b89b9036e158c2ae875b05ae)))) (q (q (ReplayFast.packedGroup 6 0x45c05b86bf060a06242ad808d0762042c12383e901d2183420287230a72015c69082038406095608e87388293046c08b80b70d7e0c140c4855b07620ed408a810b048e0fa408c837b099a1cf404f874b011206ec49b834d0a7224f444f80568127046c08b80b70d7e0c142ad83b1076a042c23384850e8e013c09880930ee60dec266873d0e9602241a6825481270d4c0494131822e091c1f480f3872214e43a940938236045c35f83050312156c1f7810b07e6197c30586830c6a125c17284010806098c14c8742811b046c08b8075016e1afc05e83b500d60454118822101ea03c410e821b00d21cd439e83b706f61d3c3b983050392006400e85730e4617342fb81390262180c4b284830a96190203ac115022e02343c880f310ba01d4110821d00d20edc4024075822e02343a681150f220fcc12880f310ba12842fb807504120e7423381190df2024c42f83530386052408d86e100d6042c19880690776152435986b50cbe205417f818110a211fc402433187e60944250811b0dc204543c8810b076e11ec402885103020ee417f860c81f30eec19840f38232023437c809310be052408b874d02361b8408a87910216091c1f480770d15037607983050312183411d80dd01c210ec2d5834b01de029a079c18901e501de0c483530386082403b80f381f203dc079823b087616ac399407784120e74182818906a6070c30683db01ea03c40cd834b01b201da049c149011a046437c81170e9a046c37081150f2201ac1f7824d0216091c1f48093037e06ec3e1882d0ed20dec42e8069060a14e427a83df00ea12fc421839d06a20d220a4c08d022a1e4408b824707d2155c3454093811a1cec34f809302321be408d86e107de0934085883f0ba219b43e1801d09f210040a4466d811a1cec34f80930cd91cee08a8791022e088410d806906f620b234fc117011a1d3408a8791048e0fa4104868b8a7201d2336c1190df2045c3a6811b0dc20fbc085823b0c8a0f7c42146458b5610ec1a885a48127046c370818703121f0c3b4885c811b01ac08d81150216045c379808d016a07f43668093079e0f5c1a6835106a61e9c3cd87ab0a52133403485d30c8620540c381890ee217d43d4464387de04540df83df0ee1174e1f7824d0d6a16a62a384bf09e913361f7824d099a13d2294c115022e084c10c87850a4f0dec0344093822a023405a811b0d9a07f4379806b0216045c0498771003a061c0df852700d2190c3d4855b060a076c109878506f61eac202852900e6165c2e881c08a5306fc0c3801d01b202ac2d485d30381076e0df8187003a08ec0ed843b0a51190e08d81150d9a042c1f98251094211ec1db87a100be1df417f859b042a22e43ad45278de606fc08d8115016a1b340c3801d03fa042c1f982510aaa08640ed88150476036435a843b00e60f4418285490f52119c2504093822a023405a811b0d9a1bcc035810b022e091c1f48527012608bc0dd81c30f0a1eac3b487a9060a0dec03484cf097e13443d383b30a8e1acc32f85390ed9133e1f7887e86f70fbc267887e8127023405a811500d6045c1bd8215042608643be878500d204e42fb87ad0c06120c049864187c2090428c854c8127045425f84cf0f5612cc049460384a209040be45f7848e0fa429c43b787e6094423e84a086f7023405a852702360454366806b0216045c12383f307d209442fb818503020624095877d0f520dec25085f508ce11fc23e879b0f4201a428d8303076e14dc2a4876d0cd917de04680b50a4e046c08a86cd03fa1bcc1f7810b107e08ec2d3843b0b4a1e6c2fb83df0f5517de04680b5022a1bcc08d86cd0216149c0fe883f0b4e08ec21d85a50f3617d43d488150d52091c1f48539011a07f405a806b022a045c3b687ad06b614b425e84390f02047409545f587e6094420d8d188b4b007c1818545815614a606c80728a4f04542ad85590f521da43d5436b88620fe2046c117048e0fa404685390ecd076e00e81870bea02aa046c115022e1c6410b811b0d861bcc1f9851d03fe02343b281c306a6076c28b836b0802149c0c2818103121cb439b876308fa063a293c3530386155c08588150d2e12cc277436b83860d4c0ed8557022e046c361810b07e6094468c876303122054354811707e61474035811507d20dac297839905f2148e683851886d7045c12883f31a321d8c08a843705f20cce1f983e9059d076e2ab811702361b0c08a871900d60f8408583f304a209044f381db0a9a01a41dd8333080234643b181890926224a199c115022e1c641dd855702361b0c08583330ec6062418288150c1a1a5c29484ee8667045408b87190776155c08d86c302160fcc12884a108ce152435786b30d6a1a3c40a84ef030214a439b865f08fe0bfc3ae41db8aae045c08d86c300d6045408583f3097e076c20084ed0d161a5c3558815030a06040c4872d0e6e1d8c0c7847d08ce151403441db897e01ac4f38557022e046c361810b07e6094468c89db0ec606242028439102a1c9439686970742047439d408d8a3a1bcc1f7824d011a145c27c806b022e046c36188e3003e00743ab841d0e49069e00e88e2811b14741f08241011a15442a6808f885a1462046c1ff0aae045408b8719042e046c36186f300d6042c1f98251023212fc26784cd0e7e027c04481bb1282) (ReplayFast.packedGroup 6 0x151c385871d097e21fa09ac11700ea023405f811501720fa412385390e3e07fc1c8809f02361aec049871b060a156c03583e102160fcc120854f026214643278431105e14bc21b82cb0e2104c608b811502321ba41a683530e2e133438e409f80ea023405f8117022a02e41f0824707d209041d583af075a1c5c03487130316045c03a808d017202fc08a824707d2027c0ff80f38a721c7a04fc08d00ea02fc05c8115022e0ebc03483ad0e261214383821508ce046437483ab0e2e133438e81c302361aec049871b060a06241f7810b07e633f42008403196a1c3a049c075011a02e405f8115022e0fcc12884a101260ebc1d6806908f61c4a049c075011a02fc05c809f0126045408b83f304a212842fb871f03fe0e442ab811b0d760464374806b07de0934085865f0d4e175429680f30e1e007c098871d09ea238c2a585168263045408b83ef07d212ec196871481e7045408b83f304a23464200811b0d76046437481310bea1c74381801d030e070204fc1150232045c374835106a61c3c098871c8127023408a8075017e02e408b83f304a212842fb871f03fe155c233811b0d760464374806b02160f4417f83030e261c3c09a847f026201a4383871d043206040e18892811b01d4035811b022a042c08b824707e60fa412883b5011a1c34364809301e61dcc0e1809f07a20c1417f87930f16128409a847f0a72119c034877b00ae087c0c082091125027e03a83b501e61dcc1a981c30126045408b808d0e1a0e4c08d86c900d6042c1f98251013e01a41d7865f07b61acc0cd85ad028e128423385490462169417b8787003a17d43b7414780ea0ed4079877306a6042c08a8117011a1c341c98093013e01a41d7865f0d4e1a5435981c300d6091c1f481a7028e119c07485490a8614dc11684df0a5a015a0d3c4c109d9051e08a811b011a1b2403a83b5022e1c34079877306a6024c1c9810b013e01a41d787930cbe01ac12383e90a72045408b806900ae145c272849313dd027e03a83b501e61dcc1a981c30126045408b808d0e1a0e4c1f0810b048e0fa412081a70cbe1a5404f8551097e13ac29c84b300ad027e0498075076a03cc3b98353022a045c046870d0726042c0d383db0336046c36483490f16051c1db877b0302014404f806e828f0454046809300ea0ed4079877306a6045c38683930216069c1ed85ad0336070c08d86c907de0fcc0a34349812601d41da80f30ee60d4c08a8117011a1c341c9810b034e0f6c2d6819b0386046c36483ef07e604d40a3c6eb028e169414d878685ef16b40cd8544834f01d40798773022a045c046806b048e0fa41d583ad0f1e1e2c09a8793034e0bdc24081490a6e279c4ed80570872101409583f902421dba198c11504e60bb43c384031385052612383e902910bde1f0824707d209040c5c5510a9e062c1f083f306820bda0d3c08d022a01d41d6878b026a1bac1d5878f076a03cc3b983530386046c36481170e1a0f8412383f307d2090420081470aa2153c25f84ed0d2a19143c38273119a062e21881498a7214620a3c401011a04543c98075022e1c341c9811b0d9201ac23385f70b5e015c33e882f06b610dc1998788826b0fcc128847b094103ce0498115011a01d408b8135028e03cc1d583af0f1e13340344093822a023412383e90aae024a0a3c115011a045c03a83b507de09341a683510f1e1e1c2668069013e13e409886eb022a1e4c09a811b0d9209441208401083a1dbc00e81bf00e6165c21d85d10d06051c24b812f08ce11ac0be877a813f045408d86c9022e1c341f983e90076027a098c3f304a204c209ac11502361b241f98251060a0c0c3c987870263105c68c40f380ea045408b808d0e1a0e4c08d86c9076a042c1f982510cbe0f6c353819b0b5a03cc3c98d190ed2105c3b78787030e06fc2d240f380ea045408b808d0e1a0e4c035824707e60fa429c805706b610dc04fc2cf0f11024e29c8796811b091c1f4853901e6046c08b8075016e1afc04f874f060a062408a809300d2155404683b1076a01ac08580570a2e0e444f389ef0926276c098877303860d4c306865f0a561a5427741318236045c35f88e3003e00743a1841d0e4503ce08d811700ea02dc35f809f0e9e0c140c48115012601a42aa808d07620ed403583ef049a042c12383e908ce152435886b308ca125c20080e90a6e015c1c8865f06a613e43b940e9885a146a04fc115022e024c0348555011a046c03a80b70d7e0ec41da806b07e609442508d1908ce10042fb854900ae145c35786b30d6a0e444f3868f013e1dcc3b481a70e45027e08d81170d7e042c0e1835309de197c29582ff102a1d1c0c0847f0e69024e046811b022e01d405b86bf076201ac1f7824d022a042c1f9825101261d3c25083b708f617dc39a874700be04c402b8181009a0bfc48d89270aae152c49184f5123e1dcc27084e308dd024e046811700ea02dc1da806b07de093408a8119012603a4079877306f6133439e809f011225042a584f481e7119c08d8117016e1afc39a804d060a06242ad80bd07620ed408583530262197c30585f10d0617040b984970316101404480870ae204d2074c075016e045c04683e1048e0fa412080e88127023403a80b707c2045c12383e90482024c074c551097e05243b980f300ea0ed41a981c30236)) (q (ReplayFast.packedGroup 6 0x217401c81190df20fbc126814701e6183c2de87c2828f0fbc1f484bb065a216208ec11b0dc20fbc12680e7015e04d40c381890f86217430780f3097a047440f413581ce02bc1ce811b0dc204543c8805f086a0f841f9812510ba115c4268301007604d42be863100de0afc023804d009e0a74402885108fe0bea09ac11b0dc2017c07380af024a217422b884d0076046437c824d048e16ec4408131833a207a092c39d0aae036c08d86e102321be408a8791011a017c21a83ef049a042c08b8077060a03cc27c873b08022074341868508ca10ec40a812503761f0c07483df06f6210c034835107761952073c0db02361b8408c86f900be115422e885d109a00ec1cd81310b76039c09a807b103d04d61268247033904c608d86e1060a062402f843507c20fcc2be863108ca0d2c15f8495008e0b6c14e846705f6214206dc08d00be08d411b820501be080406d82090fde207c430845510ba04c408d86e1060a046437c805f086a0fbc039880108760d4c34180f3093210040e741318fde207c08d86e102321be400e811d0f8502160c48305010904a61828653103903fe08a81170ec602d43d44023822a045c04683e10482153403483ef049a13dc379805f0236126c20c8417025203fc00e80230dc504a608a81170e4a02d43b84125803a06fc03980df102903fe47188e10a7a236a079c08d01e6217a057c08d022a045c05740f3822a045c34940e9811a045408b882d0f0602dc39e40d180be10a428c80a588521162046c115022e0344046409386820c82047c62109f101d60c4849480d70624182865a80cb0d4c429405f80ca01ac08a811701a2250c4a7811b048e0fcc1f4825111d6059c0b0805f05961cc436b405f822a045c068806b00ca09441238167129e250c475816102361b5436c807509f61af40fe839300be0ec408c86b7049a0a741ba864d0b7e038c03d819d0da501d608d824707d214dc4ad85070db501960358115022e034403a872112960ad412383e904820ac41568431085e14dc4ad83cb1286253c08d8117048e0944475816700760584032872d09fe1cba03ac115022e0344035894f128601d40b088ea80eb0ccc0358115022e03444a1805f129e091c128811911d6059c01487290dea1fdc3f583930762085c0fe807512960fd412383e90a6e256c28387fa80eb22ec085812901fe170c2e285c119fe15f4071808f05fe01d43058159014a176403886690312110a047c2a110aa189c31781810cd215d42218019060a01c2046c9570956251a02fc3e9048e14e404680e90126017c08a811701a201ac4a7808f0a3210c44a180f3024a10dc08a824707e60fa412882cb02ce1dd2092c115048e09440b3877881e707f408d811504a2090421c815702c21eb4368877f07260494023817e811f023c04940e9822a03a4049805f022e0344035894f07e60fa40a484310a221e5c21b82cb0f1103a604985f70a2d027e04f85070a021eba04fc5990f21024e08a811701a201ac4ad894f0cfe045408b80d100d6256c1f482470a6e1eb4287879680eb05a408d811505a201d202fc06b022a045c068811b048e0fcc1f4825100be14dc4ad80930942027c3d687970da214343da83b708f604d403a877e813f045402f806b022e03444ad867f129d024e3c987a90a0e1ec202fc08d022a045c068806b129e017c04f853b012605a41db87a3090a254c074851d08ea146433c867b086218b42bb86811296250c23982a08127027c02f8115048e0fa40798093026204d608a847b0bee1e92079c09f00be02340358115022e03441f0811b07e6094425087a301d2147428c843100b20bea074c94f12a6045408d83f304a21284367853b08e219cc334843f007623aa04fc05f00d6045408b80d10a36145c218851d0d02252c4a787310542159c313405f80d6045408b80d107e60fa412880f300be03a428d84a10862027c3d4405f85a2046c08a8135076e017c48685f70da201443bf407580be01d209ac3e9048e0454098c5390f6103ce0358115022e03441f983e904a2147404984a10f521464218809f92960a7c165879e81271474047408d80d6045408b80d102360fcc128870d0e321aec049871b094217dc38f850712b6145c1db847b0119024e08a81170e321c34068806b129e0fcc1f485f70e3e141c21b895b0a461c42046c70700be1c4c03ac051121901ae1f7824d023604540858117048e0fa408c806b00ea023405f80b90dd21aec049871b0ab60624182809f026a119c079806901d2086429b85490e3e1ac4355839108ca182c24b8353080213e438e40f3826a119c04f811700ea023405f811b022a02e435d80930e360c142ad810b048e0fa409881470b5e1a0c079865e828f01d404680bf017204c409a809f022e046c08a86bb01261c6c182855b00d60fbc126810b048e0fa42008147097e152c29b89e70e3e0e4421c865102561a3c27c871d080a0e84381811d0e11051e2008117022a0fbc12684f70e3a100c0a3870e81e70e44079414787de0fcc14d4135813e045c03a808d017e046c08a80b90d76024c38d83050312156c08c86e900d6091c1f983e90a721c7c1c881ff026a01a428b821913ce27bc21b846909261c4438989db028e0d441a9870f0e3a104416282a907f1051e08a8119022e1ba41f7810b0c16183435581bb0386) (q (ReplayFast.packedGroup 6 0x234032806f00461c6408d86c307c20fcc02380ef009e25043ae804d03ea0bf2026c023022e045438c811b0d86013c3ae804d0e6e0234045806900ca01bc03b874d00be10d4233847f01f2206407f408b822e045404680af00ca0e6417c80230e32046c36183e10482023c3ae808b009a1cdc24280d10a9d022e0118117011e1d740578065072a1d7c08a808d07320be41e6874d03fe155c03b8719042e0464377811b0d86042c3ac873f06f603cc0e18565047615f42e380710202007c04587570ec209cc40d408f822e008c0578065072a1d7c08a808d07320be41e6874d03fe155c03b8719042e0464377811b0d86042c02787590e7e0dec07981c30aca15f431b8071003e1d5c40b881b053a098c171406f815e045c011874d011a07a4290897880cb045c011874d015e07fc2ab8077022a1c6410b81190dde046c361808d0216029c280806900de1d7402783b90eb2019439f837b01e501be27d83e10482045408b808d015e008c3a6850100d2153425f854f08ce017c1f7824d00de1204047876a814f045c011874d03fe155c08a8719042e0464377808d00be10d41f7824d021614bc34e86a90d5620540dd81c30e7e03cc1bd8069077616a203bc11700461d3408a8719042e0464377811b0d86023402f843507de042c1ec83d506020c1417f82f901fe1d7422b8453015e3484037852f0d5220540df81bb03861c9439f80f30832117a037c08d07c2045408b824109f61404036c06908f6153a011c08d00be10d408d811500ee1bcc05a86cd014e036c011822f03c2085429480f306a601bc057876d06b61a8c35286a90b4e15f406e80ab05ee02a406c82ff0b2201b206ec08d00ee02d408a811b0d9a1bcc05380db004608bc02f843503c201bc3b680af06b61a9c322879b0d4a119410a877d04261e1400e877102aa100420d881d01fd01be04680770de602d405380db004614a40798353022a045c10c8069042a1df4109878503be046c36681fd00be10d41f0810b07e6037407f830501ca04ac22e879d00760e6c07e8683087618cc32f806f057e0b64023829d0f42121417d40fd82360454366830504a2090424c8075080a119c3b880f5827205f2072c3050072058c2f385e3087619f40398499003a10040aa877081bb045408d86cd08a61e7401d88ee81b7046c08a808d00ee02d4366805f0ab6155c07f87ad08a61e7401d88b6815b11f428c854e814f046c08a808d00ee02d4366818901fe017c08b8185025601ee228844907f1008e08a808d00ee02d40fe86f30216045c12383e900460f3c1a6835306a21e9c079879b099a190c03488150ba613ec29a8754804704540468077016a1bcc02f8435022e01ec0dd81c30f0a03cc1bd8069014e02bc3b685170eaa0d6c353869d0d56008c1d987a709a2133a011c11b022a023403b80b50d9a042c32f83050a8e03fc25f8022814f017c12383e9013f1b7c29a407b823604540468077016a1b340fe86f300be10d41f7810b022e0fcc2b288151a2e08ec2f2863108ca1aa4322879b014e076c03d809f0c1a1db41cd82f908a603fc14d84010109027e0468077016a04543b8879b02361b340fe805f086a0fcc12883cd015a125407f841b0946036c057852f013e11ec23e859b0f41036e08d8115011a01dc05a86cd03fa017c21a811708aa04ac01c8164815b0f340238115011a01dc05a811b0d9a017c21a83e1022e0fcc120846705c21e8417d82fd053a10ac13987a7076601a42a78519014a1e7401d82be80f7042c03b81fd1a2e029c40a86a90aca11942be811b022a023405a86cd00be10d41f08117048201ec03783cd007200ec09582f908ba115c05780ff0a5e01d427d809f08ce153a053c11b022a023403b80b50d9a07f402f8435022e0c0418282f901fe114c22b80af025600e4072407b8aca18342be80e100dd01de08c86f9015a03cc1a98559014e036c08d86e1022a1e44046805f0216091c1f4807b10ba01dc0c4830501ba218407a80f1043a086c29a81c9100a03a4214801d003e1f0c4218d1b02a901ee08a8791011a017c1f0811707e60944120807b04420874034880508fa128c073cd030a9d01ee08c86f9015a03cc1a980a700f6036c08d86e100be042c1f9825101fa100425180e7026a1fbc01c88fe81cf046437c80ad01e60d4c2ac807b01b6046c37081150f22023402f84350216045c0c281810fde2014073845708fa02bc4268069073a14c418083bb0f7503f62ac84350b0613bc430869708aa20540c287ee815b029c03d80db02361b8408c86f9011a017c21a83ef049a042c39d88bd09f21004042885d0c1e1f0c00e88dc814f046437c81c301e606ec07481bf0f8608e402f83ef049a091c1f4860f07e2217429a8125015d01ee08c86f900be0fbc12383e9028e218429a807b0376070c07483f101e501ee12381190df20934053807b0261029e08d86e1023a1fbc0c280db02321be4046810b014e0f5c1e98353015a03cc07e873b0475029e02f824707d2051c43085350852046c370811d0fde00e40c281190df20fbc1f985791086029c1ea8801003a1f0c68d829a814f046c37081190df204743f78579108600e40c280db022a1e4404683ef021602b42ce85b901fa00742d387c3014e0f7c07880f30ab208ea0a4c3ef07d20cb20a3c11b0dc204743f78185024a) (ReplayFast.packedGroup 6 0x1afc00f874f060a15641d8810b00be10d409484010386029c391821d04361cd40aa80e880db008c1a9810b00320ec42ac865f0d4e070c046805f086a0f8408a81170482081c29781f709f6153c034401f8236045c00c808d009202dc35f83b100460ed40e183530ab2017c1f0811502160904057806d0e4601ec1ed865f03361a9c0398727030a007c3a28453011e015c69084fb09fe1834034821d0a9e11f439a4073815e045c21a845500ae189412a401f8236045c35f83ef07e6061401e8073003e1d0c20d829a811f02bc21a811708ae114c690852f00ad01ee00c808d009202dc08b806d0e46046c35f8023076a070c2ac805f022a0c0417f83030e8a1d1c3a1845708361c9c03d818500d20884055808e80db017c0468019016e02bc08d81170d7e0ec401183b503860d4c2ac83e1022a042c12080a706020bfc3a2874708a6015c05a84fb09fe01b205ac0b7022e046c35f810b076a0ec405780a706021d14229805708ae348400e8187086a023c29780f10d46169c05440af822e0e441c7805708a61d12053c01d030e022e04583db013f066c038408f8236045c35f843502160f54180874508ae114c6908057102a1aa42974049811a006402f811b022a045c364870d009201a404f80ab06020c143c4879308ae114c095851700722412024c11500921dbc08d86c900460064046805f07c209040478301060a14943c487930a9e111c2298518811f0ed408a811b0d9200740c381170e1a0e4c0e183530ab210d4085824707d20bdc354868507b60dbc1d6835b0f16015c29a804f0f26340c03d404f880a2072024c11502361b24046805f022e0fcc12880490dd606140c0812b0ef6115c3c48301013e013c23e84a28093006408a81170e1a0e4c08d86c9004602341da81c306a6156402f84350216012403483af011e1e1c05380ab013e0c0418282ff0f121e4c3c5845708a6102c09580570ef60814297821f1189027e0468019022a045c03480ab075e1c341c98023076a0d4c2ac805f086a042c12383e90cbe1a9c1ad809f00ad02ae12383e909f614d43a040a7822a046c364810b0802106c053408f803e0c0c17b83da8093006408a81170e1a0e4c08d86c9004602341da81c306a6156402f8435021601240478401009e029e0948792809f0f84120804e811f045408b870d02361b241f7810b07e609440538793094601ec233852508fa1e2c30583db0ef618d40cd85ad00a20b942d28263011d029e21a83e10216090403584670155012608a808d00320ed4011805f086a0f8412083d106da0eb41d5878b0f1e012403d8793014e02ae037854e814f045408b870d02361b240e183ef07e6119c19880750d061914047c2990f0d01ee1f9825108f6128a024c11507a210d41f082410802012424c8793009f126c0734049822a0dbc08b870d072610d412383e90cfa20bc1ad80571a0614d2011c019011a017c21a83ef049a046c08a810b022e046401180b7072602e436486f10f2a013c1ef84f90c1e1e1c20080490f261bac1a8855b103a1a0c322865f03760ebc29380e8809f00640468023016e045405c876f011a006401180b90232045405b86f102361b2400e81870f2a017c1f7824d022e13e4024804f00e600e401d812b0f1211341fd404f822a046c36483ef02321bc400e83e90b2e169c1a7832d0f19012618283030f26105c3c340238032023402f843507de093408d8117011e01ec27c8023014e0ed435f8049009e0c14181874f082e1d0a027c11b022e1afc391801d030e02ac03840498236045c35f8723003a061c0df81150e1a09341f784f9080210d402380ef009e1d1c05780490e9d02be1f083f3082e126c17e88c7068e09da055c11b022e1afc391801d030e045438683b1049a0fbc27c840102160fa421d819b0d0612643a784170e8622d41a883db071a0cb43a440a7849a0fbc00c84f90802023402f811b022a045c08c80bf0d761ba438181bf030e0074053871b082e126c38788db098a045c08d81150d760c0c08c86e906a20f841f9843b0c0201c4144804704c60b7c17e8712814f045408c8117011a006405f86e902361aec00e8187037e017c21a8049903a175c3424023811a0064047824d07de13e4200805f086a008c1ef80a7023604540858117076a1afc386874f0e8602f41d8855b03120c1440e8351003e1a0c21d86010cbe01c4145838f071a012443c40a7849a0fbc00c84f90802023402f84350236045408581170232030405f86bb0dd21c6c387855b03120c1440e8351003e1a0c232843b0c0201c4144828b002215d430c80a70caa0e3c44140a78032023408a8117075e0eac03484cd0e2d023e08a81170ee602fc38e407b87de093427a402387de093408b80230c1e1d42011c019011a0fbc1268115022e02fc307871c8033017c0118019011a045c3a6811b0d86062407f818500f61cb2045c0ef01ee18ec054407786a6070c30340198032019602f806500df10a43de4065848e0fa429a404d8896116c1fc401980ee045c011874d011a045438c80bb042e046c36180af00ca0f341cc806f011601a428b804d003201c42c9808f0d56192a00cc119022e1bbc08d86c3003e006443489b0811f045c011874d015e07fc2ab81150e32085c08c86ef07de0934085843b0476070c27a80f2809b022c28b8115022e))))) (q (q (q (ReplayFast.packedGroup 6 0x5e402f40ad885610bc25040a385ea203c25c817904ea0d5c056829a8123001c051809085b700243e042d9805229ea165c1e717e50b1615e825c857f12ac5db40978066025a159cbad085e2ed2158c0070db90aa601981e30ae6177c65d42a1851a128214fc4af096232c214ec4ab095e328a14ccbcb095a2f32148caff09522bea112c2250aa108a617a8179045212e2145c01305150a3e14784a7095a30f2147cc3f095230ea145c1e30342330a144cb9f095a2e72139cc3704ab129c61a4253986e12b461c424d894e307a124cc230952307a11fc037047305b400981a10fb108de1fe8c72846b12ac6374233856e335a118c4ab168101ce2ac8072845f028c37d422d8956087e2538b9c843b0a1c00388688437129c57e42198952305a10bc4ab15c5084e5ca84ab1759083e2558bda840f001c06840838572020a102c03500662f02101c5bf0c7d080617982eb01d907ee1c482b083f300a455341f7804e0af406c816304c107d604a826083c3083c28a40778d2201da0edc1e717bd073e006841480ef1684177827500ee09e20e4c1430265070e19488788383136c22f84d4837f12ac62b41a787fe069a0dcccd50c0903e601980f8836b2bac3438bee834f0ff464d419599ee0a820c5c62f11a1020e041856304c1061e2558b7a830b00ac43c417d805200cc542417b82c201120b2c16102b5058e431804482b312ac54e4157804e22ba0aac54b0a35054615e88788293009c2ba414789562ada09cc2bd0c0904d6013857282630094434412b89562f52094c00b002a2882092c389056503d614180f481e3002c078411d801621a2088c2df04e1042e26e840e81ff2f645bb81e3181103f6008870081f3078c0ad40f5925e11e2079c4ab149d03c600a8a1c81df12c453940e989522932073cb0309562bc2072c2830879025604a861481bb07a401988b081b7007c003882a81a30adc33140c1856e21a205fc355065902f600a8572817708fc1258151036902e619a85a3063902de1598307078d02d61f283eb065902be2a5851281570c740558320815b0ba424e822881570e7c19640a7866a0a3c13b40a5874614ca047c39f074a0ac2046c2811065022e1c1804d08120aca042c39f01d901ee57982b715ed01de0bd82b280eb196430a4073822201da036c02906e101ae0fc81b880d300a44474065873a178202fc4270491015e0b08970809f0ff420f404d8862094a024c35907d9008e18b8194803f0a1c12f401d8306125a00cc3e1022a045c120805f086a023400c801d017202fc02480690046007c1e683d1075a1c4c032871f03fe14bc3528465009a153c2148518809b045c08d81150d76119c23d80750e35008e12383e909f614d4119401f822a045c046804900d2008c00c801d0172046405f86e906a6046c35d855900be10d41f0810b0482013411682150e0e01ec00f871f0a5e1a9c32f8301060a1c4438d84470159007e02f80230ab2023400c801d017202fc08a8119022e1ba41a9804d045a084c38582150e0e01ec03685e903be08c408d86bb086a042c1288241003e195423280730e22021409584550e3601ac0278056810b00f40b14073803e10d408a811708a601cc38d407b822a045c12383e907220e3c38f8711014a14d2039c1170236045435d82510482013c24a80578e06119c07a404d822a045c046804900d2008c00c801d0172046405f86e906a6046c35d855900be10d41f08241009a1a1402b812b03f6061403683d507220e3c38f871108a61c6c24a8467014a153a036c6a9086a0454085811707b614bc00f871e80af045c08d81150d76042c02b83db06020c1438884570e35015e08a811700ad0136011808d0032007405c81150232045c05f86e90386046c35d855900be042c036812b009a015e1c8838f0e3e1174388404d811a045c08a8019003a02fc08580230ab202e408d86bb02321ba40e1806d0256017c02b804d0e3d01b60fd81851029015e011808d0032007405c81150232045c05f86e903860d4c08d86bb0ab2017c21a810b03fe14bc40a86a70312061432f871b02560c0422b87108093008c0468019003a02e408a8119022e02fc37481c306a6046c35d855900be10d4085850d075e0864024871f072207fc29786a70d52197c40a8301060a0614388871b08ae04aa024c01d043200641d7850d0046023405c81150232045c05f86e90386046c35d855900be10d41f7810b07e601241c7871108a6117438d812b031207ec04288150802100c35a870f0a92151c23484c305221c4c13987168093017c0468019003a02e405f801f04320ebc2868023022a046408b86e906a61564085860b0d561a3200fc1170236045435d8301060a1c44229871a803b008c0468019076a070c1a9855900be046c085811700920ec405b86bf003e1d3c0c4830500da1c9c00e808b07220e3c02b845d0e89007608b8019011a012405b806d0e4e017c00e804d00ad007600c808d009202dc08b83b502361afc00e872300da1c9c00f874f060a06241d8802303860d4c2ac810b07220f6c0398203102901b6046801900da012405b8117071a05243a4406d8236045c00c808d009202dc35f801f0e9e0c140c483b100460ed41a9855900be10d4085824707d201ac233806d00ae01bc29a40738046023400c83b506a6046c08b8049016e) (ReplayFast.packedGroup 6 0xf221e5caaf09522aca1e4c0310ae5042e197810a878f12bc566410d821a043c06143c18ad615d431583bb8c3223020d5c1ab05990ee61fb820c82f70aec06c817a8267050c09943b7894e30520f7c1ef14e10ed661784a71861086e10d8afa83a307442b043b3895e2e021d8c4ab095e31fa1d7c3ff037d0eb62558c48875712ac58043a5895631021d0c4ab095e318a0b3c379019904c615e813082ab059c0aa8a9503ce2a82110c02b0572087207ac00b01e90426104810882030884080401b8606006a1cfc02f10790cce25783328737002c2b642a5806e0a921ccc2f504e90b1e1ae82c6871f00dc6734151805205421acc3590199072600481c883770a0c14081ba85bf0b7c16b8c8a871b12bc549438983c60d4a036c2bd00d90c2e185848e82030eec080437b995e12ac61b410980ca0e740844375894e2cca1b8c4a717350d6e50b84af142108961e4822482d70e541ad406382c2018a089c00b05060b5446b400f82d6044c00787c686df002c2b94343826632fc1a1409b8bb619d428484768097026c096401b803606040258070862b12bc51c420b841628ea184c309062a016a105c4a9146d0756196826e81d734ac404820b01d5027604e81d509b1042e08584d886db129c524436387d6343a1b0c34101090476141811c86b715ec296435786c613d2150c425054210821aac3fd07f10d3e2578bf086970af40b0844486930af423c434382da25c2125c4af09562e1202cc059049601820dbc4af036d0cf625884ab19290cce25884ab19650cc61b48cd6865b0cbc454825e862f0da4442430d87fe32aa180c45b0a29023e1c2808f0641031e1a280c707cd0bf625884ab18c90be61a1808485ef12c42578c66859f0b3c5a2834318e10b3e1a083451679023e1fb8385011e0c7a122c2810dce04e2042c085064108f61c1831e8457152c216848882ff08f4122817e837b08ac2a641559506055454441bb8b5e118c08d40a9837a13ba044c089037602a2163c3a5061e033208dc30502350a9e19e832084f3126c29f426b85aa05b467d424f806e20d2125c30d05f1087e10f8b9a848f090451e8a3f0502290a120c4b5050a0a1c5fd420195fa07ce2558b1083e312c45fc41d39796072e2558bf4836f12ac5a6419d905e1652084c10901c5063660082b91835059e0aa8ab303c62a220aac1e903ca2a120a0cbe305722f4208dc18900e1026e122824b033900fe04d80a106c200fa08cc1030135033e067820b03e5045e216815480ef10c403b400180020bda08ac0010319023e000808e81db0004100408b8002022a02ac00100a9035e00081b6819b000407640b98002035a042c00104f20f04372831d01720212063c1b1027a136420981d306be13e2062c011018d02ce0158552810f026c01fc1cb016100f62ba862304d500ee16b8d32803305b41a9400180760d2401e803f00760004123824103e209d41538018807b00ec000803f0d2200f418b82b504f60d54434403f80020fcc1f482cf000200fc066803d062e0ad4467821d136e00ec21583fb000100fe01e803b000200fc21583fa807f033400a8001062e0ad443482fd062d00f601e88eb0052250a01ec033004e23ba01dc3e907e60b1c000c001062d00e601f80c480030c0402681410002093c06682470482059c01d83310072021c2ba862f007a250c4a5835719c100f612780cd02ce00ec1988039010e0c0443d88e6807700f401d4039822e0464376811b02321bd401c86b8807b046c08a8117007a1c4401c86ca807b046c08a8117007e00f435d400182ce05040138001065a0ae40598979038624aa196c3ef07d20cb4013811b022e24b44e5833301b20ca41a586c08167052431780b3048e09041ab835086630ae41984141869e23c2000c30102ce0d6c000814111de078c4784141819a001c46481d7022a045c15c8141019a001c0b0806f11b10d6e066800711a5000608d835501660454123824100b2016c0b482d100020ae44778cfb06af0da40f88018800305a406680070002101c4644355819a001c00688c28077046c08a81170eea1c1401d86c686a733c40ae4351857233821a7c4ab11fd0c0618084ab096227da0adc5df0cde186c0ad434d802215ca1a4c115022e0d221a5c03d0e550d261c280ce819b033449a84ab12790c1e015865c819b0334183409799e2025a066c0cd048e09040f88349128e259c1f083e90696059c1c5898711e2045408b83f307d2260416382b902820584037898c86970d241c1899b0692045408c809b068a12b44cb4349895612bc4f9811502320d1404d43478572070a199c9cb125a070c4d04331930e12ac4e54307822a045c0678306818f1874063425187fe268a0b3c0cd04a209041f0824707d207c400c838b00de059a18bc981095626aa183c019048e09040f84301932612a44cd42fd8b6a235414189b685f70ae466b42f9832201e217bc355074e03b20d9c13b036505d60148568826705b409940b782ea1bda047c08f016d089e185847f11f90636113818d01ad02de1aa80b6815f10b405742f3850a2522151c02b05720a8a14fc4af171d094e14f8252811710c404540a384521a1c05181938326129200fc7df003d0bae176827885d30c4c0c742e586260d5c14942e385de09e20fdc43103f50496218812482ef06bc0bb813e85c3)) (q (ReplayFast.packedGroup 6 0x9ca053c0010126028c21e4083814e024c17782e305ce0cec0b340018106000414740bb806e00a4562408380020cca033c4b11959000600083f1036e0006233808300ce074c06b800080cf02ec0538d03027d000623380010126092c45288e7064602dc03784c700ce03b40a98c19148600dc003844c82a7054c5208207154d054e01b815309260adc0fa816101b627fa0a9c0db148903b61648bff17fa300451e8aa303322c5a06bc1d308ce020c257817b0002024c68180a70176072c452838711ce03b420483a9074e034c11280d707ee054c15041cb830e2dd45c08a29006e10420bdc08303a612bc2338001012605ec45288e7064602dc03784c700ce072c6438c51193a0ac453241cb839607bc52f8ac5040f00a406d41ef806e036c5358a0b09260adc0b081f483970b246258c5915722c7c528819989260aec117417b88ce00040c38b7516fe01bc01b8b81056e08745144085895e072a041c085010606dc1f8413f88120ff40a782a0810b024c03b842e810710bc03783b7006605ec1b680831842292c1038c30810700cc042832f0106001c1c48169027e067c25581ee810729c452f8a1b14160ca40cc808286db00cc257836d000e129c22e83d3878230ba0bdc03300de0f4c5288c4b163e316455c8007115605ea1dbc06f076e28e45f38007006a11520e9c1d3076f12bc1db43d3895e0f4a049c36101250d06012802f1505024e217834106d60d0415783ff0125117e2588bc0874322940c3434188be0e8404283410775049e093818688bf0e8422ec4af04990eee1dd8c2085cf0b9c43e4357895a129c64a42c1875202fa155c357084107462588c9680030e0c218836108c208f419d822500020b0417382aa80cf07440334255895e095222dc4ab088b111461844599812115e2548c0488ab2f5c229c0d117e1114663180d1195111365ff80d11849112e61a84a9187110e661584a9184d0f3e5e484a917990ed628f83ce83df07bc5904031805600c401b8a7887430d8421c83a1043607cc1d0c3a1076a00c417c83ef01a200341f843b580de0ed2223c4a7185d10f6257843c87430be422381b70062003406883a088930c1c15d805700a201a2223c06f083d11160688c06887f317c0688ca683e712bc0f9443d895632ba21cc361085d10de61984ad186110be199828e884f30cc2548c2e855b0ab418e42bf895e0afa207c4b1081d0a262578288883f12bc2558ca885830abc160439d84120e721a3c02b068d05ee013817a88131024279426d806a09b220ec3fd0d41061615c8184871300cc1c440ed866a03b220dc40f173d085e10b8ae08827104c2588288882f105c258829888332c545e483471529105e5fc84af1799104e5dd84a71771104600383c0881f12ac5dc440d896212ac5a7440b896212ac589440989ea21fc0a9813c880f29342568a4a880b12b4604440399be25a2200c66f0abd0fee2578bec87eb0e1c07588e687e72cac2538b2887e30dd459a43ef87a6301a198c33117b90fb61f68aca8393173433381c887db129c56440ed867603b2075cd2b075203aa1f4c033004e2a62112c513044a14621f0c3df07822a6a1efc5750c5e0ae415188b310f10b3e167880e81bf037c0b543db9a02295a0f0cd01148d045e216854b03c2045a1eccd0118050f5e6808c1087ab12ac52c403f807e0c721e9c4a718090c2e216854b061608aa1e8c4ab16710f162558b4287872f2c1dbc4a717910e8e1db8c12822f152c21681170a2a0e8c29c43bb8956324a1d5c4af17cd0e3e0148a76870312bc54f437f82562ef21bccaf509562c2a1afc3ab15dd0d660138033005a29e218cc4ab15810b06230809306760cd4160420d960a12bc5784093847a11841c1843101260cec10683a70a320c642894331894e2f6a172c2d505c909b60158037150508a6141826c83270e6411481930d0d09b6362826d0646187c18f862b106d09c616a827107020e3a172c2710702339a146c4ab16e503b6066828d01d90a961e181c083171bf40c5429796ca12a45b0427796c212ac5ac426b8b9a215a04dc16d05aa026c285850f08ee0a5c152409b85aa05b4135809b014103b6076827684970b941254311806e0f02125c24b16e10b9625784a716dd0b2e0a7842105ca013a13ac3231a79007e00f82da81db03b413a4187830e2daa156c54b078a0d7c0e04133801204ca06ac3bf06b1033e06780d481db0cd407641ed97ce05b464841e789522f220c8c19103ce0b2c5af41e783ca078c5c14191978a30cc0f48b6c814300dc0ae4087810e028203cc191062201e20edc1e7177e076c5ae41e783da079c0f48c1683db2da40f28b7883cf079c0f18bde82cf059c06681ed05590836106822510e50c6615783410449080e10180e2861f0f9c1a2832306620c82176c8d10c5232f2175c62f0775064e20d8192858f0af41e94095857a025412e41c9839219dc1e842c38fbe132207cc16101f10abe16382ed058609d4176842f061e0aba161c2c3063d059e1bf816685870dfc1bc82ea85830b0c16042eb819a0cd418e42c185820332163c2ed085e09d4175833b06320b1c15540ff81fe0f540f481e516cd0f566858b5a82c7058c12e43d389d2015a098c00502610f460a1840c8173052c0a680b8879f0adc222439d821e0e742ae43cd9562129c55743c9801a) (q (ReplayFast.packedGroup 6 0x1bf412d409b83da05545598aa7006e026c55689a31556228c08e415589622b1c01b8113023a2b4415b89a3159d0066141801702a607b41548d1103962ab40aa817d00310aa600b84b11a22072c56882a9151107b655084b11529068614182b102ba054c01a82bf05810396141801703da068430c8b1b01ca307a160c1530506005c16081a117810b060a98283002e12ac0d08be482a70a0c00b81528563081401482830561024600b8037014200c453e88a507ea0cbc0488a80857f00a4158c01703da096e33086190659068615c85750cc218bc30c832f0546096c1b4831a81230684048429b85020a6a157c2fd08b1094e00084ab0962064c2068ca504a629ca155c03700522ad2152c2b9061d0a861ee83bf05490a7e189842085370a0c519427980022a945df8c0f1826302c13c84a702d205b460a8c1104460ab41858055866e015214cc00117f505260c3814915310a1600b8289190a0a145f242918c2e18b413a428f8646239c13b428b802e1bf40bd42599a023172129c1a104a5023612c808c84a7005c12982da851300ac1ef428583da05ea13cc03700ae15dc175427585720c5c1a8426d97fe0ff41ec42499a0228d20f6c0290df900c60f6803083c7078c2db4205840a0f3a117c33d0491072614282f304ea0b440e44035806a09b40c34031806208bc57441e583ca030213ac02b06dd042e0a1828502160e6a0adc02902b5045e216811684e700ac17d427187fa0b2a115c557073900b6016822a84d7102c14841ed805e07b2006c015001900b6016834082b705840ad4149829205ea08bc54b1a020c0408b426380ae1a641a542538b9e05ea127cd010706088a126c6ff02f508ae1ac8ade844b0fac1b18486804b00bc0128a9e8447152c112831e82f71864311817a815f3404216854b0456088c22780ae834f15d430c81a70502092e196866084870b5c18340e981d22922118c08f1a2104460128110845f009454c4225815e0e9c1dc421f856a047203ac34900ea0d2a0a9c23d02a61182107c4b117d108162558204840f12c45ec420589622fda077c4ab01dd07ee0058a0e83e3305c2548c1283df00040c9c4ab032507b601b82d883ab00045df41d18002083a0e7c0010461003600680071425072e1c28164837b12bc63e415d8506002c0ae41b78abe090c46841b185aa0c1a0d2c027057a047201ac03507d103460f280d083330af40148868832712c464040918ade024203cc2ab0845017617881790b02017403c813a81630d94058417b8502075205fc42906420c7c11283a7017d059e14181658642054c18f415d914a239c0a9c32f04e904fe1c280eb063d04460088110824b04940fd80ed85a20ad407a40d7868a0c8204ec1b1068a0272069c03704e103460148cf1018300a40b240a78052029a05dc16d1971025e0198096814f33c402b4093865e021600582850cc1020e0cb835280ef00340e783c9000618bc2ef85850891017e1ff8bb080030be41b08000803f00dc0158a9680270b0c16d400180ee0a3c03b805f1796007c0418c21006e2cd40008b9d0026340c222405f80ee0dd403b801f010600040428357003e01dc0008085014e024c05d880f05ea0cec02f839904f60a642028013006e12b40608c328177000400f8077010a020c1ab801f00ee00040428253017600dc25680a7017605b442b85cd003e01dc00080850d36293205dc001003e01dc0428298814f01dc000801f0512021604183710026021422e80a31a06029c01b801301a230b4522816d0d3609aa053c013034a300c600816d049e0584551408597822ef454a802b083101de00f80830126098c03b82f50732203c13d833b010a12bc0538b2b059e2cec51180370012028c02f80c11691029e257801f00ee020c05181d10126007c0418077073209ec407833b095e021400982f50146017c0538037096215d46338cad0c321ab2053cbe717ae2fc415b886900562a7a051c3fd1a01017e02f81bd04f101de0db84af010a007c217808300ee068400980a303da04dc52f80bb01a5028e6818013006e08fc21f4077802607c45f38d0317ae2a7c01583e0803f007c1f88077014610bc049880f066a0e6447380b50535028e0008077055e007c051813f055e029c5ce8c21002630ec128845a814f0abc1b8824d0026129c602825107a5028e00f8077055e00045c38bc317962f045ac81a5006a035c51640a1806e00cc0c3401f803e01dc00082bf036e0abc00984af09560eec128803708a1007e00080a1085e239c191829f036e06842578bd717da007c51c40a1800201dc14f83f3055e004c2578b6317ae2f9c01a825108a5021600082be80ef02141f8808504e6021407680a7078605b40508c2900ee054a050c16d10ae01de2e585dd085e01dc05181d7014207e40ae41538266292a076c085014e03b421783ef002601dc09f8153184230ec58e83471561054e0b680130ae2215a09fc037040a061a076c0850785035e16d80d38d361732053c001010a087a051c8a5070e239c16080d2810b06dc21e80010146021425782bf034208fc21788e700ee0c8c6258c87003e297a051c001010a0afc145824a80ef01dc04940018126028c00082f505c2064a000c0a3010600040538bc7183a300c5238b31000e00dc33182b91559029e000843c8147024c05180a70002) (ReplayFast.packedGroup 6 0x36c001861101760a6c1628bea817705b410240358142067c0578021002a00a401380bb006a022c0a3827b05060a6c0278a25029e0e1409e80490641051e0e58296806b02ec0508029005602bc01a8a3102ba083a05dc017014200a40458206814305640a38021015e005405080030c2202ec141824a817702bc01080150142036c25880bb1409036e2ba817a81770ff45068d0102da281c0698a0281430284155808b017502860578021002a12c401b803301b60a0c050808b03962a22050c037158e057405040db9406022c50640af80020c6406d8021000202bc11a81a1051102be0f780af06d5036e00083a4815f00041d2800101b612ac11b405582f20ab41858055015d036e0e8802903de00841ff80db00020f5206dc00101b608741108323057a08f463541a18956001c52c402180420f14045840c8253084c045841a804306840e784ab081a2ca409480d3004106861ff83d1039e12ac5948b47006e04a41e0419f801200620cac38b0641063e2588c5a80bf000402f4067895e019a0c5c2e518c105fe0008af0816700ac059417d87620e8a0a4c3130941039607283fd029e01e41748149031d05d61f584f481cb0ff407281cd05d2013a059c2b905aa0bb4059832f1151053616a893e805f00bc20d40e5829a03920b6c43106a90556004821280ef00ac03b40f383722342023c0091645001600280f2801b00045964005808e00440068005143d04c614381308297127c184841c8097052c02540ed894e2eaa073c2bb01cd03960e6842080bf00245c9401989560062017c4a9003300640928bb502aa34045dc401980022ea400c800b145500660008ba917460ff45d78b8d003209345ab401980022ea45d18b8d00322c9400a802f01ca0c4402f40e580022ea45d1802f14560a0c5c6803700322c9400a8125176a15d430c86ad13462ec2017c125176a08c41094019945600bc10b83f502060064209402f80022ea45d18125005e084c15987b301da17ca017cb8d005e00045d4800b01ca2e8a0a9c3870215049651580011752054c0b6821317462e340928b570066087c026416d97462e3401b8a2b0002044c5d4415589622e6a0a9c40f173505261f5813b89ea013a08ac14f013a04ec0d482cd02fe045403c413789221072099c26b00f701ec09940e782c206da03dc07b000203cc04e8001041a01ec005835a818f0004073807b002a031c56e84ab15b1031e063813681e700340fd8ada80f701ec00080e680f701ec255806f0292022c5878b07161a0b5458082b701ea285203dc06f0292022c57c8af315ca284401b8aef15e601ec0794149811610b4128835506be0de4140813702160ab41c3832f006a19820a1c49302c20af40fa4137840212bc10d41338012085a046c009171100b6046802c804b0094576412180221052085c2231a0103ce16a828300160652077c015164503a6101832a81cb0b5c11440bf895e12c456b40bb89622aea053c9a31839026e00083d707fa3032046c02f011902465b18027153d020e28280c0803f0a84153400f9942268c64f4009801e002451e8009001e03ca004c00f01060ffc1fe82af0002022c14a82c9001230045518bbd17fe09045fe81610576050c3f981210f91002600083f7001212ac6248ab71882313c00f82e503923172041c083001e0a645518bbd00520024157808b17fa0b941ec4083800212ac0078bd5001e020c688836b09622aec0148090810712ac00782ab05fa31040418258812312c463080831889005e1558016811b00cc1c740219a022d2a00cc345007d005e00f8bce802700dc0fc400f80320ffc1fe800f0026000400b8a2d13fe28645248a45148628fc1948161057a02340fb832f114a289a00bc4ab141229645348a63050a118400b832f0489004e007801907fa0ffc0098001001200845528aa902a605740bd8035112d00860048021177e2f0c045815d05120522010c0290042054c0724021811609e2009c00f0032000425583fd00262f6c54e81530509004e25583fd07fe004c5608ac90506054c048828a8027002401488970c32004c1a482bd099208da009c1a718f1003e05d801907fa0ffc1fb809b000208141208427085e10e41e5816100420b1c0a182bd012a003c22581690992004c248826b0c26067c2458cc50cae042c16882f10806302a04dc205003200241fe8333095612c412983e7061a2b54191815080330064077809b026e12bc0008a2f1402296c01483db0472287c05f82a514a9026e077801901360004053402182da002401040a7977e022c55281551815026e00084ab01de00645ed836b0012026c55e80371a0215cc55f85cd01d1026e255800902aa05d468085c918da04cc0b68c69014e026a0aac02900120f7a09bc001147d03be00c81ef000207c2010c161058e01b4010834281d305b41a98197026d02fe1c180d6813731bc01485750c5e15cc2e6835106d2026c0de816d026e068c05f8c7a8137035c6818c77047e2cfa00cc019013627f44ff84b1141a34045038083006e022c501409b8032026c05d80e9005203bc52082b903160782077c4ab0052020c6808a6c8107005c2b985cd010503a6518802b0572062c12440bb81de03a204dc08b041603a40148017096234440ba8a6f0b92020e0b68083017500660d080190136057401a8283002e)))) (q (q (ReplayFast.packedGroup 6 0x16c007804d02c20af40d284a700a609840fa86150c32161c32c8069008a0d2c0c4830500ca03f401b86a480a7016c007804d094e069415e81610082009c191831f063a0da41978053058e058c12e80950306184c30a8cc50b0e1964137826900d20d2c00882ff00e206740324053894e069415e8161004e09fc13e828100a619c4344834b088611041ca806f0b12162c2cf85b30bbe015c060818303be07640b5852d01b2055c34e86a3105e030c0868011002a170434785a7020201ac26580a900e60202035c06b01120202037c02719ea037c022405382c2009c2c6857700d233d402280570302038419580fd013e18fa026c04d001e00bc223404d895e003e03b806f00a6013404e8027005e30c40078c9d01b6002c535407780b6069415e806f00a6013404e802f00ee177c30b82910c0a04f40b68a5e80ef03e4525406f80a6013404e8041004e00bc65682bd023a29d2026c05300de000c02d8041004e00bc59b8c33002a04d406d866f009a30aa037c00300a6016c013802f00de005409a80db0cde01dc612816d06aa306c21682e5185901de0a88311009a0c8c11e8c1880df2cbc15e811d1439014e0378003001203bc03b805b0082002420d81510622014a03bc003001200bc5cb406f80120104094805b004e0ae41878027005e2ecc5ce82eb0aee03e202dc06f0012016c5c3406f80de022c02d802700ee016c04e83c280ef00bc0218bc5178200541e0406f80822f3402dc0090082000c02d806f0835016e004802700b6036c1ef807702aa05b45c54077800602741fd800f8146003a02dc08b0006009c017805b17c60504187834e80b7022c00180090082009c15e805b025202741d5405b8016000c187831480a70c8c11e82128087000c5934041804e01dc0f4805b02c20af406085db0bbe17642c7858b0c2e19a40208043008a33d409c834904ba09841a5844108860c0c1cb827f0a3e0624195863f0c7a18e40cd84650c9e046c24b82dd01ee00440b8805280b713ec02d802f096200245cb809d086d01de25881e680df027420b405b89f60814001802f03d2016c59780c10bbe185c1a48a1c80b70024013802f002a025c06e80db02d2057c0b08c25172e0ff40a78123025900de2be8070805f016c01b802f0006027403b4037805e01bc2588009083500be01b802e808f00a405982b9002a0c3c023403787fe024401b825112b2029c523800b05122ab201bc08f00de00dc2038959013a290407880d2806f02441ff808f00de00dc1fc842b045d00de01b8112812301bc157408f80de0812043c001011900be037802e80ef01bc217405b80b60004037819280b70004609806f043100fe27d8128805f00240174033812200cc0148a8680730024001809d003100d61c28be880470024010c019001f000c000809d001e00d401082cd112a0cfc19c8099019a052c184841d0046089c02d4021863a000c00781a90042027405b814f07fa0d5403c80b501590086001800f0042000404e80b7035200d40a783fd007e04140ca831d1a0601e405a84a0806b06a41f183e5052604ea010c003059a06b40d4813f02060fd4067837d0042046404380b106ce013a010c00104e203541aa814b0865003e00183fd0229000e01a800f000625640578021002a12c4128806f03163132001c0bb014200d400780390006023c03b80af004202f42ef84b1024e03fc045809318a5049e1b58bd881ff03041b580fe81270e1404583210126294a05dc00f00060eb2047c077015e008405e85df025603e4146808f075901de62383af06d6063a001c00f006a028401080af002a15ac315819f025e01dc05d81b100062f4a05dc015017501de01080af033e04bc233812b037e000e00a856b0c56000c2c280bd0cde177c0f28161057601dc060805701f20c1c332804319c2077416983910302049a01cc00f004202bc00a80350ad618ac050819f029e00e45e881370362090c5e9868715cd04de0078039040e05b45e74039833e02bc0078021006a02f42ef80a1096200e444a816900ae311c0b68c5a807300840578015006a067c258856b0c56000c2c280bd0bbe028409780390362058415d80770182015c07c830700d2011467081dd05a606041c9812782e60dcc32485ec807300840578035002a12c4007803901770b9462a403987fa340462d400f804202bc00a80350ad618ac0018611017a19bc050819f0072003c05d814f024e013413a819f015e008400a84b1059a04dc0a784af191a29740d581af050606cc3308169065e0e241d04127804202bc00a80030c22067c0938a3106922f8a093c56b0c560ae4468803b078206d205dc039015e008400a803501b6028405d83df17c102ee0078039015e008400a803501b602f42ef80a107be320c0f280f902a2049c644400f807200d405d80af07fe10d4010801501b601bc2588a671912044c00740bb9a0602bc01c8021002a00d405083df067900e601080af002a00d405e866f0142067c05d803907fa05b4258804d129a04de2558caa809b058415e8199088609ec09b4039814200d405d80af0042005406d80bd0bbe256401c8a6103ca022c5334039815e008400a80030c220d2414180db0ad616c412f811d06460ad418f804d06d20e140c88b7d007222c209ecc9d0692299205dc035014202bc4ac8021002a) (ReplayFast.packedGroup 6 0x441e54015801e027400180170029006e007809d000600bc0008c17154a2efc51f8c13181e05fc5fd82bd0a3e018c26b834a802f00bc54a80111789003e007802f002e107c25584af18c60044569401783a600bc1e68017094e30bc00d8c04802f00bc6188011180d003e000817c801b0c7448483208017001c01780010449001e0038009001a002c011802f059a003a006c00d0016001c0118009005e003e5cb8a8b00222e42006c00b005e0004010800f009e09c4006835d0639003e02484f10155003602780250525001e003800f059a002a003c017001e0004013809d000600345fd802f0002303c6098a3f154a001c01482bd03862c62013c00f001600bc0104025829e0ff414f804e8043053c1fe80e50096095c0e38079004205d4250402180f205242124017801e005c00ec001013a000c5df401780020cc2007c0870002003c0048ba6801f003c000800901da0492007c00100be064c02f800301ae0e0c0aa8345114a0da4004802f00022e945a981e31519002e00b800f001600bc0008c0f17f62a946088c0d02c20af40a1855f064619bc338831f052215dc60580c101160e140ed4017801e002c0ea400f801600040c9800b000612bc00b802f0002022c0cf812f013a003c63a8c4318f631c415b8ac302c20a4420040178002023404e8bdc801f000c0058001174e02740de400b80420074007802f0016005c0128c0117fe2a8c604816101162ff445181b6804b003c00e800b002e0084017803905ee12bc0458c5918a22ae40738c4a8017003c017800b09623002005c4ad001e002c51e803914a1002e00e800f08ae002c01c80d11571005e014801701162aea010c00f004200940048ba0804b02740018c02804309541bd401d801e0dfa00ac09d00062ef2007c015001e0fb400780151552000c04e8009151d00560078015003a0024545401d801200e41c64015801e005454a8003013a0e0200ac281003a003c00a8025155a0084553817b02ca0e1437f8a84804b003c00a8003013a000c0bd812101b602fc25781f307ea00ca00ac00b002a009404e8027095e282a013c00b13fd00960018a7e80430adc0a6401d801e00740178aab001e00bc001809d078d0076004802f1521003e00e8011001e00bc6128bc516da30b40148021070a29140058166804306340798c1a803b12c401280030022003c017801d0502009c01083e7068a035c19188a506d20e141398c8e804f00bc0048b54804b000c008800f005e0274258801d05020ecc010c011005e000c010808b07ea01ec01882df01890086008802f00cd0076017802116fa327c452832f00390086017802319310076001802f08ce04440118b09193e0fd45be4011804a05840148021057a003c2548027025e12ac015826103ea18542c385dd0cb201a4022805701820d2c0c08305041208540f585ff0bfa10ec2f78465002201c40b9846d01e900461828011073e014449f801c805712ac0b08029057a12dc193832904c60d2c33786710b1615dc02280c103fa08542bf80e2804f0084254800f006a00245cf802b070e00940138035004212a40048b9f005e08b40858047173100d62558020804f009c010402b80122d42013c4a90956002401f8b9e804b003c0128369004e00ac119828f04090096012800f04ed009618f82bd0646098430a862b004a00ec0158021094e00d41878041008500d65e58aed01d6000a012c021057a0c8c253803501d6035c0128aed002221e201ac0031782022c1024021857a003c00d80210646098430a862b16c200dc0268be501162fdc2568bf501ae00d2026c01b057a008419182610c2a18ac0078b61006e00ec09980eb1652010600a8184804f0104013838508bd01060c38383052d00de1b4838505462f92010c01b001e00842568bf507ce00d60018bc8804f0e1c01a402197ee239c5b0401b857a003c0148161004e006c0b1804504fa0a042c585df0cde015c060834b088607fc1ca81830042125c33e882f0a0a14b2010c3950bbe015c060821503fe0c8c0b0802908ce27b40ad852d0d3a17ec0f5800300420f9c14e401b804e0c8c01482bd001e043c1cb801b00ea098c1a5866b0cde19c432c86750b16185c2bb806902720974060818104fe09f40fe8215008201fc03e80bd069a15cc37e807104ca099c2c98597087615f42e085eb0bf61a3c2e880fb02e6051418f8369006e11c42aa850b047619540f58541032e139c0e240378ab611ac2fc865480370e5c0b08029057a00dc0848065064a1a9408e857d0036097404a81990c2a00442c3811b00d1006e03286a508ca15f434e86470b8200a415e811d02c209f4140822b003601b403485870b1616142b585df0cde189c008801504ca099c0608443060e085400e837701f611ac304401b82c200a400d85df0bb20d34334811b0885006e0b0802900ae060400d80710ae60e7c33785af088500de0b082bd009a01a401b84430ce215dc041404d8b16177c04140378aae0e5c0878029057a062418280370692097413f85050182176c2ef85dd0aee19d405e856b069a099413380710376164c2be850309fa170432a8477077a05bc07d4041872e03a201bc6150bba020a013c16100520af413081f50c2a18642c385dd0cb201a402280c106960624182850500ca1a942be8121023a01c2007c0270082)) (q (ReplayFast.packedGroup 3 0x5dc0838003002a004c000824701e2018400dc2d10079002e007809d000600040058bfa802f003c02a800680170004007809d00062a940178c0f000e001402e8c0b057600740b08c130d0e0a4416485df0cde053c06083b5052a091c0eb8c17022e1fca002c00f013a000c0038467005e000400b8d01018e001404d8c0f154a2fec0988a3e800b003c0038017085a0d5404e8003005e002c0028aa900223092002c00b000e005c007809d005e054c0008005005a036a005c007001e005c21683550a9600bc127800b03820cbc0a9802d013a000c233826d010a28f200bc2af001e0274001802f084e006c007809d0006) (q (ReplayFast.packedGroup 2 0x17a000c00f013a000c003802f0002001402e8687097205e40bb800b016e053c05c80f1002e00541238013001a048c08f8059003a0c7c19080b5065e134c68c801b0919007605280cb01920842006c005000e1a1c0a78017001e017400f801d065e003200ec007000a05e40058687001e027402e814f003e) (ReplayFast.packedGroup 0 0x12000c0008018800700040178b9700022e440008a8b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20736 : (runProg 6 (evenMask 217) (s20736,get4 s20736 0) p20736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h66 h67 h82 h85 h89 h105 h115 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s20736 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5505,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 Z1531 32),(R (R Z6722 u68 68) u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2628,(R (R Z7692 u89 89) u98 98),Z2628,Z2628⟩,Z3613⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5785,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1821,(R Z6924 u70 70),Z1821,Z1821⟩,⟨Z2827,(R Z7795 u122 122),Z2827,Z2827⟩,Z3830⟩,⟨⟨Z749,(R (R Z6092 u70 70) u122 122),Z749,Z749⟩,⟨(R u48 Z2045 48),(R (R Z7134 u98 98) u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3109,Z5056⟩,⟨⟨(R u32 Z1209 32),(R (R Z6494 u89 89) u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u105 Z2333 105),Z7481,(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3339,Z5242⟩⟩,⟨⟨⟨Z160,Z5604,Z160,Z160⟩,⟨(R u32 Z1582 32),(R (R Z6776 u68 68) u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2676 u115 115),(R Z7710 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3647⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5836,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6981 u70 70) u85 85),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2890,Z7839,Z2890,Z2890⟩,Z3875⟩,⟨⟨(R u82 Z922 82),(R Z6160 u122 122),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R Z7290 u74 74) u122 122),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,Z3164,Z5072⟩,⟨⟨Z1374,(R Z6538 u98 98),Z1374,Z1374⟩,⟨(R u112 Z2376 112),(R Z7593 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3420,Z5287⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5708,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1646 96),(R (R Z6831 u68 68) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7738 u98 98) u122 122),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3716⟩,⟨⟨Z638,(R (R Z5956 u68 68) u70 70),Z638,Z638⟩,⟨Z1953,(R (R Z7006 u70 70) u122 122),Z1953,Z1953⟩,(R u57 Z3000 57),Z4761⟩,⟨⟨Z989,Z6290,Z989,Z989⟩,⟨(R u105 Z2229 105),(R Z7367 u122 122),(R u105 Z2229 105),(R u105 Z2229 105)⟩,Z3228,Z5137⟩,⟨⟨(R u32 Z1431 32),Z6600,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2429 112),(R (R Z7635 u85 85) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3460,Z5365⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5745,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6869 u68 68),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2782,(R Z7765 u98 98),Z2782,Z2782⟩,Z3763⟩,⟨⟨Z680,(R Z6022 u68 68),Z680,Z680⟩,⟨Z1997,(R Z7096 u89 89),Z1997,Z1997⟩,Z3055,Z4854⟩,⟨⟨Z1105,Z6420,Z1105,Z1105⟩,⟨(R u112 Z2281 112),(R (R Z7431 u85 85) u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5178⟩,⟨⟨Z1482,(R Z6678 u122 122),Z1482,Z1482⟩,⟨(R u112 Z2476 112),(R Z7661 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3525,Z5413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5543,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1535 32),(R (R (R Z6728 u68 68) u70 70) u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2648,(R (R Z7696 u89 89) u98 98),Z2648,Z2648⟩,Z3617⟩,⟨⟨Z518,Z5794,Z518,Z518⟩,⟨Z1843,(R Z6945 u70 70),Z1843,Z1843⟩,⟨(R Z2835 u115 115),Z7807,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3857⟩,⟨⟨Z775,(R Z6104 u74 74),Z775,Z775⟩,⟨(R u112 Z2061 112),Z7158,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z3117 57),Z5060⟩,⟨⟨(R u32 Z1221 32),(R Z6504 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2341,(R Z7569 u85 85),Z2341,Z2341⟩,Z3376,Z5259⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5648,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1605 96),(R Z6791 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2712 113),(R Z7721 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3663⟩,⟨⟨Z590,Z5859,Z590,Z590⟩,⟨Z1900,(R (R Z6986 u70 70) u89 89),Z1900,Z1900⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z7846 u122 122),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩,Z3879⟩,⟨⟨(R u82 (R u66 Z926 66) 82),Z6168,(R u82 (R u66 Z926 66) 82),(R u82 (R u66 Z926 66) 82)⟩,⟨Z2156,(R (R Z7340 u85 85) u122 122),Z2156,Z2156⟩,Z3175,Z5093⟩,⟨⟨Z1394,(R Z6556 u98 98),Z1394,Z1394⟩,⟨(R u112 Z2387 112),(R Z7602 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3436,Z5303⟩⟩,⟨⟨⟨Z305,Z5715,Z305,Z305⟩,⟨(R u96 Z1651 96),(R (R (R Z6836 u68 68) u89 89) u122 122),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2764,(R (R Z7745 u98 98) u122 122),Z2764,Z2764⟩,Z3735⟩,⟨⟨Z648,(R (R Z5982 u68 68) u85 85),Z648,Z648⟩,⟨(R (R Z1973 u70 70) u98 98),(R (R Z7024 u70 70) u122 122),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,(R u57 Z3012 57),Z4773⟩,⟨⟨(R Z1015 u18 18),(R Z6308 u89 89),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z2240,Z7390,Z2240,Z2240⟩,Z3235,Z5141⟩,⟨⟨(R u96 Z1444 96),Z6616,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7640 u85 85) u89 89) u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3500,Z5373⟩⟩,⟨⟨⟨Z359,Z5749,Z359,Z359⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6875 u68 68) u122 122),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2795,Z7770,Z2795,Z2795⟩,Z3810⟩,⟨⟨(R Z721 u70 70),(R Z6040 u70 70),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z2009,(R Z7110 u85 85),Z2009,Z2009⟩,Z3074,Z4904⟩,⟨⟨Z1148,(R (R Z6452 u85 85) u89 89),Z1148,Z1148⟩,⟨Z2295,(R Z7435 u89 89),Z2295,Z2295⟩,Z3319,Z5186⟩,⟨⟨Z1486,Z6688,Z1486,Z1486⟩,⟨(R u112 Z2480 112),(R Z7666 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3534,Z5453⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5577,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1570,(R (R Z6737 u68 68) u89 89),Z1570,Z1570⟩,⟨Z2668,(R Z7701 u89 89),Z2668,Z2668⟩,Z3632⟩,⟨⟨(R Z536 u9 9),Z5814,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R Z1865 u98 98),(R Z6966 u70 70),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2840,Z7813,Z2840,Z2840⟩,Z3861⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6124 u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u112 Z2071 112),(R Z7170 u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3133,Z5064⟩,⟨⟨(R u96 Z1244 96),(R Z6520 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2351 48),(R (R Z7578 u89 89) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3385,Z5263⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5668,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1629 32),(R (R Z6821 u68 68) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2724 113),(R Z7725 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3675⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5871,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6990 u70 70) u89 89),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u57 (R u49 Z2911 49) 57),Z7851,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩,Z3884⟩,⟨⟨(R Z957 u17 17),(R Z6246 u85 85),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z2209,(R Z7349 u89 89),Z2209,Z2209⟩,Z3184,Z5101⟩,⟨⟨Z1406,(R Z6566 u98 98),Z1406,Z1406⟩,⟨(R u48 Z2405 48),(R Z7624 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3445,Z5308⟩⟩,⟨⟨⟨Z310,Z5727,Z310,Z310⟩,⟨(R u96 Z1655 96),(R (R Z6846 u68 68) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2773,(R Z7757 u98 98),Z2773,Z2773⟩,Z3755⟩,⟨⟨(R Z668 u69 69),(R Z5996 u68 68),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1977,(R Z7033 u70 70),Z1977,Z1977⟩,Z3035,Z4782⟩,⟨⟨Z1022,Z6332,Z1022,Z1022⟩,⟨(R u48 Z2260 48),(R Z7412 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3262,Z5145⟩,⟨⟨(R u96 Z1456 96),Z6628,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2458 48),(R (R Z7647 u85 85) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3510,Z5386⟩⟩,⟨⟨⟨Z378,Z5759,Z378,Z378⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z6881 u68 68) u122 122),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R (R Z2808 u51 51) u53 53),Z7774,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3817⟩,⟨⟨Z736,(R (R Z6058 u70 70) u89 89),Z736,Z736⟩,⟨Z2019,(R Z7119 u89 89),Z2019,Z2019⟩,Z3086,Z4926⟩,⟨⟨Z1164,(R Z6464 u85 85),Z1164,Z1164⟩,⟨(R Z2316 u41 41),(R Z7442 u89 89),(R Z2316 u41 41),(R Z2316 u41 41)⟩,Z3325,Z5203⟩,⟨⟨(R (R Z1513 u85 85) u89 89),Z6700,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2484 112),(R Z7680 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3542,Z5460⟩⟩⟩,⟨⟨⟨⟨Z146,Z5585,Z146,Z146⟩,⟨(R u32 Z1576 32),(R (R (R Z6753 u68 68) u74 74) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2672,(R Z7706 u89 89),Z2672,Z2672⟩,Z3641⟩,⟨⟨Z557,Z5831,Z557,Z557⟩,⟨(R Z1869 u68 68),(R (R Z6974 u70 70) u85 85),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2866,Z7833,Z2866,Z2866⟩,Z3866⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6148,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u105 Z2110 105),(R (R Z7239 u74 74) u89 89),(R u105 Z2110 105),(R u105 Z2110 105)⟩,(R Z3156 u121 121),Z5068⟩,⟨⟨Z1317,(R Z6528 u89 89),Z1317,Z1317⟩,⟨(R u48 Z2362 48),(R Z7584 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3395,Z5267⟩⟩,⟨⟨⟨Z261,Z5702,Z261,Z261⟩,⟨(R u32 Z1636 32),(R (R Z6827 u68 68) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2749,(R Z7729 u89 89),Z2749,Z2749⟩,Z3708⟩,⟨⟨Z628,Z5883,Z628,Z628⟩,⟨Z1931,(R (R Z6999 u70 70) u98 98),Z1931,Z1931⟩,(R u57 Z2953 57),Z4742⟩,⟨⟨Z967,Z6276,Z967,Z967⟩,⟨(R u105 Z2219 105),(R (R Z7359 u98 98) u122 122),(R u105 Z2219 105),(R u105 Z2219 105)⟩,(R Z3210 u122 122),Z5116⟩,⟨⟨(R u32 Z1414 32),Z6580,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2410 48),(R Z7631 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3454,Z5359⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5733,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6853 u68 68) u122 122),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2777,(R Z7761 u98 98),Z2777,Z2777⟩,Z3759⟩,⟨⟨Z676,(R Z6010 u68 68),Z676,Z676⟩,⟨Z1992,(R Z7057 u89 89),Z1992,Z1992⟩,(R (R Z3049 u115 115) u121 121),Z4808⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z6340 u122 122),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u112 Z2274 112),(R (R Z7423 u85 85) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5160⟩,⟨⟨Z1474,Z6668,Z1474,Z1474⟩,⟨(R u48 Z2468 48),(R (R Z7651 u85 85) u98 98),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3517,Z5394⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5767,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6889 u70 70) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2817,(R Z7788 u122 122),Z2817,Z2817⟩,Z3824⟩,⟨⟨Z740,(R Z6080 u70 70),Z740,Z740⟩,⟨Z2025,(R Z7124 u89 89),Z2025,Z2025⟩,(R Z3104 u122 122),Z5007⟩,⟨⟨Z1193,(R (R Z6482 u85 85) u122 122),Z1193,Z1193⟩,⟨(R u105 Z2326 105),Z7460,(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3331,Z5220⟩,⟨⟨(R u32 Z1520 32),(R Z6708 u122 122),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R Z7687 u85 85),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩,Z3583,Z5478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z5508,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1532 32),(R (R Z6723 u68 68) u70 70),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2645,(R (R Z7693 u89 89) u98 98),Z2645,Z2645⟩,Z3614⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5787,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1822,(R (R Z6934 u70 70) u85 85),Z1822,Z1822⟩,⟨Z2828,Z7803,Z2828,Z2828⟩,Z3831⟩,⟨⟨Z761,(R Z6096 u70 70),Z761,Z761⟩,⟨(R u48 Z2048 48),(R Z7142 u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u57 Z3111 57),Z5057⟩,⟨⟨(R u32 Z1210 32),(R (R Z6496 u89 89) u98 98),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u105 Z2338 105),Z7482,(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3341,Z5247⟩⟩,⟨⟨⟨Z161,Z5608,Z161,Z161⟩,⟨(R u96 Z1601 96),(R Z6777 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2677 u115 115),(R Z7711 u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3651⟩,⟨⟨Z567,Z5849,Z567,Z567⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R (R Z6982 u70 70) u89 89) u98 98),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2891,(R Z7840 u122 122),Z2891,Z2891⟩,Z3876⟩,⟨⟨(R u82 (R u66 Z923 66) 82),Z6162,(R u82 (R u66 Z923 66) 82),(R u82 (R u66 Z923 66) 82)⟩,⟨Z2136,(R Z7321 u89 89),Z2136,Z2136⟩,Z3165,Z5077⟩,⟨⟨Z1375,(R Z6540 u98 98),Z1375,Z1375⟩,⟨(R u112 Z2377 112),(R (R Z7594 u98 98) u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3427,Z5288⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5712,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1647 96),(R (R Z6833 u68 68) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7739 u98 98),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3719⟩,⟨⟨(R Z640 u9 9),(R Z5958 u68 68),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1958,(R Z7007 u70 70),Z1958,Z1958⟩,Z3005,Z4763⟩,⟨⟨Z999,(R Z6302 u85 85),Z999,Z999⟩,⟨(R u105 Z2230 105),(R Z7374 u122 122),(R u105 Z2230 105),(R u105 Z2230 105)⟩,Z3232,Z5138⟩,⟨⟨(R u32 Z1432 32),Z6606,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2430 112),(R (R Z7637 u85 85) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3462,Z5368⟩⟩,⟨⟨⟨Z354,Z5746,Z354,Z354⟩,⟨Z1765,(R (R Z6871 u68 68) u122 122),Z1765,Z1765⟩,⟨Z2784,(R (R Z7766 u98 98) u122 122),Z2784,Z2784⟩,Z3764⟩,⟨⟨Z694,(R Z6026 u68 68),Z694,Z694⟩,⟨Z1999,(R Z7104 u122 122),Z1999,Z1999⟩,Z3056,Z4863⟩,⟨⟨Z1119,Z6428,Z1119,Z1119⟩,⟨(R u112 Z2285 112),(R Z7432 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5183⟩,⟨⟨Z1483,(R Z6680 u122 122),Z1483,Z1483⟩,⟨(R u112 Z2477 112),(R Z7662 u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3528,Z5414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5547,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1548 96),(R (R Z6729 u68 68) u70 70),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7697 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3618⟩,⟨⟨Z519,Z5811,Z519,Z519⟩,⟨Z1844,(R (R Z6960 u70 70) u89 89),Z1844,Z1844⟩,⟨(R Z2836 u115 115),Z7808,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3858⟩,⟨⟨Z777,Z6108,Z777,Z777⟩,⟨(R u112 Z2064 112),(R Z7160 u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 Z3118 57),Z5061⟩,⟨⟨(R u96 Z1232 96),(R Z6512 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2345,(R Z7572 u85 85),Z2345,Z2345⟩,Z3378,Z5260⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5649,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1607 96),(R (R Z6815 u68 68) u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2713 113),(R Z7722 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3665⟩,⟨⟨Z591,Z5865,Z591,Z591⟩,⟨(R Z1918 u97 97),(R (R Z6987 u70 70) u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u57 (R u49 Z2902 49) 57),(R Z7847 u122 122),(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩,Z3880⟩,⟨⟨(R u82 Z927 82),(R (R Z6186 u74 74) u85 85),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z2159 u41 41),(R Z7341 u85 85),(R Z2159 u41 41),(R Z2159 u41 41)⟩,Z3176,Z5095⟩,⟨⟨Z1395,(R (R Z6558 u98 98) u122 122),Z1395,Z1395⟩,⟨(R u48 Z2402 48),Z7603,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3437,Z5304⟩⟩,⟨⟨⟨Z306,Z5716,Z306,Z306⟩,⟨(R u96 Z1652 96),(R (R Z6837 u68 68) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2769,(R Z7746 u98 98),Z2769,Z2769⟩,Z3739⟩,⟨⟨Z660,(R (R Z5984 u68 68) u85 85),Z660,Z660⟩,⟨(R Z1974 u70 70),(R Z7025 u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R Z3024 u51 51),Z4775⟩,⟨⟨(R u82 Z1016 82),Z6318,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u48 Z2248 48),(R Z7392 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3248,Z5142⟩,⟨⟨(R u96 Z1445 96),(R Z6618 u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2435 112),(R (R Z7641 u85 85) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3501,Z5374⟩⟩,⟨⟨⟨Z372,Z5751,Z372,Z372⟩,⟨(R Z1787 u33 33),(R Z6876 u68 68),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2796,Z7771,Z2796,Z2796⟩,Z3811⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z6042 u70 70),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z2010,(R Z7113 u85 85),Z2010,Z2010⟩,Z3075,Z4910⟩,⟨⟨Z1160,(R (R Z6456 u85 85) u98 98),Z1160,Z1160⟩,⟨Z2305,(R Z7436 u89 89),Z2305,Z2305⟩,Z3321,Z5189⟩,⟨⟨Z1489,(R Z6692 u122 122),Z1489,Z1489⟩,⟨(R u112 Z2481 112),(R Z7673 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3536,Z5455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5581,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1573 32),(R Z6739 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2669,(R (R Z7702 u89 89) u122 122),Z2669,Z2669⟩,Z3633⟩,⟨⟨Z544,Z5815,Z544,Z544⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z6969 u70 70),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2841,(R Z7815 u122 122),Z2841,Z2841⟩,Z3862⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6128 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u112 Z2073 112),(R Z7171 u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3152 u121 121),Z5065⟩,⟨⟨(R u96 Z1245 96),(R (R Z6522 u89 89) u122 122),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2352 48),(R Z7579 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3392,Z5264⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5669,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u32 Z1631 32),(R (R Z6823 u68 68) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2731 u85 85),(R Z7726 u89 89),(R Z2731 u85 85),(R Z2731 u85 85)⟩,Z3677⟩,⟨⟨Z618,Z5872,Z618,Z618⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6991 u70 70) u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u57 Z2947 57),(R Z7852 u122 122),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3885⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z6248 u85 85),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z2212 u41 41),(R (R Z7350 u89 89) u122 122),(R Z2212 u41 41),(R Z2212 u41 41)⟩,(R Z3205 u122 122),Z5103⟩,⟨⟨(R Z1407 u89 89),(R Z6568 u98 98),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2407 48),Z7625,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3446,Z5309⟩⟩,⟨⟨⟨Z326,Z5729,Z326,Z326⟩,⟨(R u96 Z1656 96),(R (R Z6847 u68 68) u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2774,(R Z7758 u98 98),Z2774,Z2774⟩,Z3756⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z5998 u68 68),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1988,(R (R Z7034 u70 70) u122 122),Z1988,Z1988⟩,Z3044,Z4800⟩,⟨⟨Z1024,Z6334,Z1024,Z1024⟩,⟨(R u48 Z2261 48),Z7414,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3264,Z5146⟩,⟨⟨(R u96 Z1457 96),Z6656,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2461 48),(R (R Z7648 u85 85) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3512,Z5388⟩⟩,⟨⟨⟨Z379,Z5764,Z379,Z379⟩,⟨Z1796,(R (R Z6882 u68 68) u122 122),Z1796,Z1796⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7784 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3818⟩,⟨⟨Z737,(R (R Z6062 u70 70) u98 98),Z737,Z737⟩,⟨Z2021,(R Z7120 u89 89),Z2021,Z2021⟩,(R Z3099 u122 122),Z4932⟩,⟨⟨Z1173,(R Z6472 u85 85),Z1173,Z1173⟩,⟨(R Z2318 u41 41),(R (R Z7450 u98 98) u122 122),(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3326,Z5211⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z6702 u122 122),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2485 112),(R Z7681 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3564,Z5464⟩⟩⟩,⟨⟨⟨⟨Z148,Z5586,Z148,Z148⟩,⟨(R u32 Z1578 32),(R (R Z6762 u68 68) u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2673,(R Z7707 u89 89),Z2673,Z2673⟩,Z3642⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5832,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z6977 u70 70) u85 85),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2867,(R Z7834 u122 122),Z2867,Z2867⟩,Z3868⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6150,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R Z7240 u74 74) u89 89),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,(R Z3157 u121 121),Z5069⟩,⟨⟨(R Z1329 u18 18),(R Z6530 u89 89),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u48 Z2363 48),(R (R Z7585 u89 89) u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3397,Z5272⟩⟩,⟨⟨⟨Z262,Z5704,Z262,Z262⟩,⟨(R u32 Z1642 32),(R (R Z6828 u68 68) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2750,(R (R Z7730 u89 89) u122 122),Z2750,Z2750⟩,Z3710⟩,⟨⟨Z632,Z5895,Z632,Z632⟩,⟨Z1934,(R (R Z7000 u70 70) u98 98),Z1934,Z1934⟩,Z2958,Z4751⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6280,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u105 Z2226 105),(R Z7360 u98 98),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3211,Z5122⟩,⟨⟨(R u32 Z1419 32),Z6584,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2411 48),Z7632,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3455,Z5360⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5738,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6854 u68 68),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2778,(R Z7762 u98 98),Z2778,Z2778⟩,Z3760⟩,⟨⟨Z677,(R Z6014 u68 68),Z677,Z677⟩,⟨Z1993,Z7059,Z1993,Z1993⟩,(R (R Z3051 u115 115) u121 121),Z4811⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z6346,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u112 Z2275 112),(R (R Z7424 u85 85) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5164⟩,⟨⟨Z1476,Z6670,Z1476,Z1476⟩,⟨(R u48 Z2471 48),(R (R Z7657 u85 85) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3519,Z5395⟩⟩,⟨⟨⟨Z471,Z5775,Z471,Z471⟩,⟨Z1818,(R Z6893 u70 70),Z1818,Z1818⟩,⟨Z2821,Z7789,Z2821,Z2821⟩,Z3825⟩,⟨⟨Z745,(R Z6084 u70 70),Z745,Z745⟩,⟨Z2027,(R (R Z7125 u89 89) u122 122),Z2027,Z2027⟩,Z3105,Z5025⟩,⟨⟨(R Z1195 u85 85),(R (R Z6484 u85 85) u122 122),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u105 Z2327 105),(R Z7465 u122 122),(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3333,Z5224⟩,⟨⟨(R u32 Z1521 32),Z6712,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2549 113),(R (R Z7688 u89 89) u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3589,Z5479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z5537,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1533 32),(R (R Z6725 u68 68) u70 70),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2646,(R (R (R Z7694 u89 89) u98 98) u122 122),Z2646,Z2646⟩,Z3615⟩,⟨⟨Z512,Z5788,Z512,Z512⟩,⟨Z1828,(R (R Z6935 u70 70) u89 89),Z1828,Z1828⟩,⟨Z2833,(R Z7805 u122 122),Z2833,Z2833⟩,Z3832⟩,⟨⟨Z768,(R Z6098 u70 70),Z768,Z768⟩,⟨(R u48 Z2050 48),Z7143,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u57 Z3112 57),Z5058⟩,⟨⟨(R u32 Z1215 32),(R Z6500 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u105 Z2339 105),(R Z7486 u122 122),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3372,Z5253⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5624,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1602 96),(R (R Z6781 u68 68) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2678 u115 115),(R Z7718 u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3658⟩,⟨⟨Z580,Z5852,Z580,Z580⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6983 u70 70) u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2892,(R Z7841 u122 122),Z2892,Z2892⟩,Z3877⟩,⟨⟨(R u82 Z924 82),Z6164,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z2151,(R Z7329 u122 122),Z2151,Z2151⟩,Z3166,Z5083⟩,⟨⟨Z1380,(R Z6548 u98 98),Z1380,Z1380⟩,⟨(R u112 Z2385 112),Z7600,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3433,Z5290⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5713,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1649 96),(R (R Z6834 u68 68) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7740 u98 98),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3724⟩,⟨⟨(R Z643 u9 9),(R (R Z5964 u68 68) u74 74),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R Z1971 u98 98),(R Z7014 u70 70),(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z3009,Z4767⟩,⟨⟨(R Z1012 u18 18),(R Z6304 u85 85),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u105 Z2231 105),Z7375,(R u105 Z2231 105),(R u105 Z2231 105)⟩,Z3233,Z5139⟩,⟨⟨Z1437,Z6608,Z1437,Z1437⟩,⟨(R u112 Z2431 112),(R (R Z7638 u85 85) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3464,Z5369⟩⟩,⟨⟨⟨Z356,Z5747,Z356,Z356⟩,⟨Z1772,(R Z6872 u68 68),Z1772,Z1772⟩,⟨Z2786,(R (R Z7767 u98 98) u122 122),Z2786,Z2786⟩,Z3794⟩,⟨⟨Z695,(R Z6032 u70 70),Z695,Z695⟩,⟨Z2002,(R (R Z7107 u85 85) u89 89),Z2002,Z2002⟩,Z3067,Z4900⟩,⟨⟨(R Z1121 u18 18),Z6446,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u112 Z2286 112),(R Z7433 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3317,Z5184⟩,⟨⟨Z1484,Z6684,Z1484,Z1484⟩,⟨(R u112 Z2478 112),(R (R Z7664 u85 85) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3531,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5550,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1549 96),(R (R Z6730 u68 68) u70 70),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7699 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3619⟩,⟨⟨Z522,Z5812,Z522,Z522⟩,⟨Z1850,(R Z6962 u70 70),Z1850,Z1850⟩,⟨(R Z2838 u115 115),Z7810,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3859⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6110,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u112 Z2065 112),(R Z7164 u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3121,Z5062⟩,⟨⟨(R u96 Z1236 96),(R Z6514 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2349 48),(R (R Z7575 u85 85) u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3380,Z5261⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5658,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1627 32),(R (R (R Z6818 u68 68) u85 85) u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2718 113),(R Z7723 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3668⟩,⟨⟨(R Z614 u74 74),Z5869,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6988 u70 70) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7848,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,Z3881⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R Z6202 u74 74),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u122 122),(R Z7344 u89 89),(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122)⟩,Z3181,Z5097⟩,⟨⟨Z1403,(R (R Z6560 u98 98) u122 122),Z1403,Z1403⟩,⟨(R u48 Z2403 48),(R Z7609 u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3439,Z5305⟩⟩,⟨⟨⟨Z308,Z5720,Z308,Z308⟩,⟨(R u96 Z1653 96),(R (R Z6838 u68 68) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2770,(R Z7747 u98 98),Z2770,Z2770⟩,Z3741⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z5992 u68 68) u98 98),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1975 u70 70) u98 98),(R Z7029 u70 70),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,Z3031,Z4779⟩,⟨⟨(R u82 Z1017 82),Z6328,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u48 Z2249 48),(R Z7395 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3260,Z5143⟩,⟨⟨(R u96 Z1446 96),(R Z6620 u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2456 48),(R (R Z7642 u85 85) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3505,Z5376⟩⟩,⟨⟨⟨Z374,Z5757,Z374,Z374⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z6878 u68 68) u122 122),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2797,Z7772,Z2797,Z2797⟩,Z3813⟩,⟨⟨Z724,(R Z6044 u70 70),Z724,Z724⟩,⟨Z2015,(R Z7116 u85 85),Z2015,Z2015⟩,Z3077,Z4912⟩,⟨⟨Z1161,(R Z6460 u85 85),Z1161,Z1161⟩,⟨Z2310,(R Z7439 u89 89),Z2310,Z2310⟩,Z3323,Z5192⟩,⟨⟨Z1502,Z6696,Z1502,Z1502⟩,⟨(R u112 Z2482 112),(R Z7676 u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3538,Z5458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z5582,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1574 32),(R (R Z6745 u68 68) u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2670,(R Z7703 u89 89),Z2670,Z2670⟩,Z3635⟩,⟨⟨Z545,Z5816,Z545,Z545⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R (R Z6971 u70 70) u85 85) u89 89),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2864,(R Z7816 u122 122),Z2864,Z2864⟩,Z3863⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6136,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u112 Z2074 112),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3153 u121 121),Z5066⟩,⟨⟨(R u96 Z1247 96),(R (R Z6524 u89 89) u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2360 48),(R Z7580 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3393,Z5265⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5679,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1632 32),(R (R Z6825 u68 68) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2734,(R (R Z7727 u89 89) u122 122),Z2734,Z2734⟩,Z3680⟩,⟨⟨Z621,(R Z5875 u68 68),Z621,Z621⟩,⟨Z1924,(R (R Z6993 u70 70) u98 98),Z1924,Z1924⟩,(R u57 Z2950 57),Z3886⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z6250 u89 89),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u105 Z2217 105),(R Z7351 u89 89),(R u105 Z2217 105),(R u105 Z2217 105)⟩,(R Z3207 u122 122),Z5104⟩,⟨⟨(R Z1409 u89 89),Z6572,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2408 48),(R Z7627 u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3451,Z5312⟩⟩,⟨⟨⟨Z335,Z5730,Z335,Z335⟩,⟨(R u96 Z1657 96),(R Z6848 u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2775,(R Z7759 u98 98),Z2775,Z2775⟩,Z3757⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6006 u68 68),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1989,(R (R Z7035 u70 70) u122 122),Z1989,Z1989⟩,(R (R Z3046 u115 115) u121 121),Z4802⟩,⟨⟨(R Z1040 u68 68),Z6336,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u112 Z2269 112),Z7418,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5147⟩,⟨⟨(R u96 Z1458 96),Z6660,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z7649 u85 85) u98 98) u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3514,Z5389⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5765,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6883 u68 68),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R Z2811 u53 53),Z7785,(R Z2811 u53 53),(R Z2811 u53 53)⟩,Z3820⟩,⟨⟨Z738,(R (R Z6064 u70 70) u98 98),Z738,Z738⟩,⟨Z2022,(R Z7122 u89 89),Z2022,Z2022⟩,(R Z3101 u122 122),Z4957⟩,⟨⟨Z1180,(R Z6476 u85 85),Z1180,Z1180⟩,⟨Z2319,(R Z7451 u98 98),Z2319,Z2319⟩,Z3327,Z5213⟩,⟨⟨(R Z1515 u89 89),(R Z6704 u122 122),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2487 112),(R (R Z7685 u85 85) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3566,Z5473⟩⟩⟩,⟨⟨⟨⟨Z158,Z5597,Z158,Z158⟩,⟨(R u32 Z1580 32),(R (R Z6768 u68 68) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2674,(R Z7708 u89 89),Z2674,Z2674⟩,Z3644⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5833,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1871,(R (R (R Z6979 u70 70) u85 85) u122 122),Z1871,Z1871⟩,⟨Z2869,Z7835,Z2869,Z2869⟩,Z3873⟩,⟨⟨(R u82 Z920 82),Z6152,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R Z7246 u74 74) u89 89),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,Z3158,Z5070⟩,⟨⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R Z6532 u89 89),(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u48 Z2364 48),(R Z7586 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3399,Z5280⟩⟩,⟨⟨⟨Z263,Z5706,Z263,Z263⟩,⟨(R u96 Z1643 96),(R (R (R Z6829 u68 68) u89 89) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2754,(R (R Z7731 u89 89) u122 122),Z2754,Z2754⟩,Z3712⟩,⟨⟨Z633,(R Z5943 u122 122),Z633,Z633⟩,⟨Z1943,(R Z7001 u70 70),Z1943,Z1943⟩,Z2959,Z4753⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6282 u122 122),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u105 Z2227 105),Z7362,(R u105 Z2227 105),(R u105 Z2227 105)⟩,Z3222,Z5127⟩,⟨⟨(R u32 Z1426 32),Z6588,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2427,(R (R (R Z7633 u85 85) u89 89) u98 98),Z2427,Z2427⟩,Z3456,Z5362⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5743,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6858 u68 68),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2780,(R (R Z7763 u98 98) u122 122),Z2780,Z2780⟩,Z3761⟩,⟨⟨Z678,(R (R Z6018 u68 68) u122 122),Z678,Z678⟩,⟨Z1994,(R Z7065 u122 122),Z1994,Z1994⟩,Z3052,Z4812⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z6348,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u112 Z2279 112),(R Z7425 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5167⟩,⟨⟨Z1477,Z6672,Z1477,Z1477⟩,⟨(R u112 Z2473 112),(R Z7658 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3521,Z5404⟩⟩,⟨⟨⟨Z472,Z5776,Z472,Z472⟩,⟨Z1819,(R (R Z6909 u70 70) u74 74),Z1819,Z1819⟩,⟨Z2822,Z7792,Z2822,Z2822⟩,Z3827⟩,⟨⟨Z746,(R Z6088 u70 70),Z746,Z746⟩,⟨Z2028,(R Z7126 u89 89),Z2028,Z2028⟩,(R u57 Z3106 57),Z5028⟩,⟨⟨(R Z1196 u85 85),(R Z6488 u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u105 Z2328 105),Z7474,(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3335,Z5230⟩,⟨⟨(R u32 Z1522 32),(R (R (R Z6719 u68 68) u70 70) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 (R u82 Z2552 82) 113),(R (R Z7689 u89 89) u98 98),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3594,Z5480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),Z5538,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1534 32),(R (R Z6727 u68 68) u70 70),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2647,(R (R Z7695 u89 89) u98 98),Z2647,Z2647⟩,Z3616⟩,⟨⟨Z517,Z5793,Z517,Z517⟩,⟨Z1834,(R Z6944 u70 70),Z1834,Z1834⟩,⟨(R Z2834 u115 115),Z7806,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3854⟩,⟨⟨Z773,(R Z6100 u70 70),Z773,Z773⟩,⟨(R u112 Z2058 112),(R Z7149 u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3115,Z5059⟩,⟨⟨(R u32 Z1218 32),(R Z6502 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u105 Z2340 105),(R (R Z7567 u85 85) u89 89),(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3375,Z5258⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5647,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1603 96),(R (R Z6782 u68 68) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2708 113),(R (R Z7720 u89 89) u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3661⟩,⟨⟨Z588,Z5857,Z588,Z588⟩,⟨Z1899,(R (R Z6984 u70 70) u89 89),Z1899,Z1899⟩,⟨(R u57 (R u49 Z2895 49) 57),Z7844,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩,Z3878⟩,⟨⟨(R u82 (R u66 Z925 66) 82),Z6166,(R u82 (R u66 Z925 66) 82),(R u82 (R u66 Z925 66) 82)⟩,⟨Z2153,(R (R Z7332 u85 85) u89 89),Z2153,Z2153⟩,Z3167,Z5091⟩,⟨⟨Z1383,(R Z6552 u98 98),Z1383,Z1383⟩,⟨(R u112 Z2386 112),Z7601,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3434,Z5298⟩⟩,⟨⟨⟨Z300,Z5714,Z300,Z300⟩,⟨(R u96 Z1650 96),(R (R Z6835 u68 68) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2763,(R Z7743 u98 98),Z2763,Z2763⟩,Z3733⟩,⟨⟨(R Z644 u9 9),(R Z5966 u68 68),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1972 u70 70) u98 98),(R Z7015 u70 70),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,(R u57 Z3011 57),Z4769⟩,⟨⟨Z1014,(R Z6306 u89 89),Z1014,Z1014⟩,⟨Z2235,(R Z7389 u122 122),Z2235,Z2235⟩,Z3234,Z5140⟩,⟨⟨(R u96 Z1440 96),Z6612,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2432 112),(R (R Z7639 u85 85) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3465,Z5370⟩⟩,⟨⟨⟨Z357,Z5748,Z357,Z357⟩,⟨Z1774,(R Z6873 u68 68),Z1774,Z1774⟩,⟨Z2787,(R Z7768 u98 98),Z2787,Z2787⟩,Z3799⟩,⟨⟨Z697,(R (R Z6036 u70 70) u74 74),Z697,Z697⟩,⟨Z2004,(R (R Z7108 u85 85) u98 98),Z2004,Z2004⟩,Z3073,Z4903⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R Z6450 u85 85) u89 89),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u112 Z2287 112),(R (R Z7434 u89 89) u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3318,Z5185⟩,⟨⟨Z1485,Z6686,Z1485,Z1485⟩,⟨(R u112 Z2479 112),(R Z7665 u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3533,Z5416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5563,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1560 96),(R Z6732 u68 68),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7700 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3620⟩,⟨⟨Z531,Z5813,Z531,Z531⟩,⟨Z1852,(R Z6965 u70 70),Z1852,Z1852⟩,⟨(R Z2839 u115 115),Z7811,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3860⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6112,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u112 Z2067 112),(R Z7167 u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 Z3124 57),Z5063⟩,⟨⟨(R u96 Z1242 96),(R Z6516 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2350 48),(R Z7576 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3384,Z5262⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5662,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1628 32),(R (R Z6820 u68 68) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2719 113),(R (R Z7724 u89 89) u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3670⟩,⟨⟨(R Z616 u68 68),Z5870,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z6989 u70 70) u89 89) u122 122),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7849 u122 122),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩,Z3883⟩,⟨⟨Z936,(R (R Z6224 u74 74) u122 122),Z936,Z936⟩,⟨Z2189,(R Z7348 u89 89),Z2189,Z2189⟩,Z3182,Z5100⟩,⟨⟨Z1404,(R Z6564 u98 98),Z1404,Z1404⟩,⟨(R u48 Z2404 48),(R Z7620 u122 122),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3443,Z5306⟩⟩,⟨⟨⟨Z309,Z5721,Z309,Z309⟩,⟨(R u96 Z1654 96),(R (R (R Z6845 u68 68) u98 98) u122 122),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2771,(R (R Z7756 u98 98) u122 122),Z2771,Z2771⟩,Z3750⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z5994 u68 68),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R Z1976 u70 70) u98 98),(R Z7030 u70 70),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,Z3032,Z4780⟩,⟨⟨(R u82 Z1019 82),Z6330,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u48 Z2255 48),(R Z7396 u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3261,Z5144⟩,⟨⟨(R u96 Z1452 96),Z6624,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2457 48),(R (R Z7644 u85 85) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3506,Z5381⟩⟩,⟨⟨⟨Z377,Z5758,Z377,Z377⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6880 u68 68),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2807,(R Z7773 u122 122),Z2807,Z2807⟩,Z3816⟩,⟨⟨Z735,(R (R Z6054 u70 70) u85 85),Z735,Z735⟩,⟨Z2016,(R (R Z7118 u89 89) u98 98),Z2016,Z2016⟩,Z3078,Z4916⟩,⟨⟨Z1163,(R Z6462 u85 85),Z1163,Z1163⟩,⟨Z2311,(R (R Z7441 u89 89) u122 122),Z2311,Z2311⟩,Z3324,Z5197⟩,⟨⟨Z1508,Z6698,Z1508,Z1508⟩,⟨(R u112 Z2483 112),(R Z7678 u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3540,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5583,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1575 32),(R Z6746 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2671,(R Z7704 u89 89),Z2671,Z2671⟩,Z3639⟩,⟨⟨Z548,Z5830,Z548,Z548⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R (R Z6972 u70 70) u85 85) u98 98),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2865,Z7817,Z2865,Z2865⟩,Z3864⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6140,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2076 112),(R (R (R Z7238 u74 74) u89 89) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3154 u121 121),Z5067⟩,⟨⟨(R u57 Z1267 57),(R Z6526 u89 89),(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u48 Z2361 48),(R Z7583 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3394,Z5266⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5692,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1633 32),(R (R (R Z6826 u68 68) u85 85) u122 122),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2748,(R Z7728 u89 89),Z2748,Z2748⟩,Z3684⟩,⟨⟨Z622,(R Z5879 u70 70),Z622,Z622⟩,⟨Z1930,(R (R (R Z6998 u70 70) u98 98) u122 122),Z1930,Z1930⟩,(R u57 Z2952 57),Z4736⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z6274,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u105 Z2218 105),(R Z7352 u89 89),(R u105 Z2218 105),(R u105 Z2218 105)⟩,Z3208,Z5110⟩,⟨⟨Z1411,Z6578,Z1411,Z1411⟩,⟨(R u48 Z2409 48),(R Z7630 u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3452,Z5353⟩⟩,⟨⟨⟨Z346,Z5731,Z346,Z346⟩,⟨(R u96 Z1658 96),(R Z6852 u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2776,(R (R Z7760 u98 98) u122 122),Z2776,Z2776⟩,Z3758⟩,⟨⟨Z671,(R Z6008 u68 68),Z671,Z671⟩,⟨Z1990,(R Z7036 u70 70),Z1990,Z1990⟩,(R (R Z3047 u115 115) u121 121),Z4804⟩,⟨⟨Z1044,(R Z6338 u122 122),Z1044,Z1044⟩,⟨(R u112 Z2273 112),(R Z7420 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5152⟩,⟨⟨Z1466,(R Z6664 u122 122),Z1466,Z1466⟩,⟨(R u48 Z2466 48),(R (R Z7650 u85 85) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3515,Z5393⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5766,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6886 u70 70),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7787,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3823⟩,⟨⟨Z739,(R Z6070 u70 70),Z739,Z739⟩,⟨Z2024,(R Z7123 u89 89),Z2024,Z2024⟩,Z3103,Z5001⟩,⟨⟨Z1191,(R Z6480 u85 85),Z1191,Z1191⟩,⟨(R Z2320 u41 41),(R Z7452 u98 98),(R Z2320 u41 41),(R Z2320 u41 41)⟩,Z3328,Z5217⟩,⟨⟨(R Z1516 u85 85),(R Z6706 u122 122),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u113 Z2507 113),(R (R Z7686 u85 85) u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572,Z5476⟩⟩⟩,⟨⟨⟨⟨Z159,Z5603,Z159,Z159⟩,⟨(R u32 Z1581 32),(R Z6770 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2675 u115 115),(R (R Z7709 u89 89) u122 122),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3645⟩,⟨⟨(R Z563 u67 67),Z5834,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1873,(R (R Z6980 u70 70) u85 85),Z1873,Z1873⟩,⟨Z2878,Z7836,Z2878,Z2878⟩,Z3874⟩,⟨⟨(R u82 (R u66 Z921 66) 82),(R Z6158 u122 122),(R u82 (R u66 Z921 66) 82),(R u82 (R u66 Z921 66) 82)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R Z7255 u74 74) u98 98),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,Z3163,Z5071⟩,⟨⟨Z1360,(R Z6536 u98 98),Z1360,Z1360⟩,⟨(R u112 Z2375 112),(R Z7587 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3417,Z5281⟩⟩,⟨⟨⟨Z267,Z5707,Z267,Z267⟩,⟨(R u96 Z1645 96),(R (R Z6830 u68 68) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7732 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3715⟩,⟨⟨Z634,(R (R Z5954 u68 68) u70 70),Z634,Z634⟩,⟨Z1948,(R Z7005 u70 70),Z1948,Z1948⟩,Z2999,Z4757⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6284 u122 122),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u105 Z2228 105),Z7365,(R u105 Z2228 105),(R u105 Z2228 105)⟩,Z3226,Z5133⟩,⟨⟨(R u32 Z1430 32),Z6596,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2428 112),(R (R Z7634 u85 85) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3458,Z5363⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5744,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6861 u68 68),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2781,(R Z7764 u98 98),Z2781,Z2781⟩,Z3762⟩,⟨⟨Z679,(R (R Z6020 u68 68) u122 122),Z679,Z679⟩,⟨Z1996,(R Z7070 u85 85),Z1996,Z1996⟩,Z3054,Z4848⟩,⟨⟨Z1095,(R Z6412 u98 98),Z1095,Z1095⟩,⟨(R u112 Z2280 112),(R Z7429 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5173⟩,⟨⟨Z1480,Z6676,Z1480,Z1480⟩,⟨(R u112 Z2475 112),(R Z7659 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3524,Z5405⟩⟩,⟨⟨⟨Z478,Z5784,Z478,Z478⟩,⟨Z1820,(R (R Z6921 u70 70) u89 89),Z1820,Z1820⟩,⟨Z2823,(R Z7794 u122 122),Z2823,Z2823⟩,Z3829⟩,⟨⟨Z748,(R (R Z6090 u70 70) u122 122),Z748,Z748⟩,⟨(R u48 Z2039 48),(R Z7127 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3108,Z5053⟩,⟨⟨(R Z1198 u85 85),(R Z6492 u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u105 Z2332 105),Z7477,(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3337,Z5233⟩,⟨⟨(R u32 Z1523 32),(R (R (R Z6720 u68 68) u70 70) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 (R u82 Z2555 82) 113),(R (R Z7691 u89 89) u98 98),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,Z3595,Z5503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20736 ok20736)
