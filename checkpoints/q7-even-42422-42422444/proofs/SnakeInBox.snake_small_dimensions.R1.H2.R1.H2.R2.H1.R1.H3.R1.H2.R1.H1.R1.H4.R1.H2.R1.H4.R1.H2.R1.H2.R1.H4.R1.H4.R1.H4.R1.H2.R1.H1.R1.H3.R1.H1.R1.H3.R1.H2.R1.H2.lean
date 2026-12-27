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
private def s37549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 16510402630) (lf 57349)) (node (lf 52231030431771) (lf 9372062965723380514840) (lf 52231030431771) (lf 52231030431771)) (node (lf 14362935495) (lf 9150512914241415659596) (lf 14362935495) (lf 14362935495)) (node (lf 1827037) (lf 1044946175029739594) (lf 1827037) (lf 1827037))) (node (node (lf 24740957921293) (lf 3211625) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 9371927859933582409756) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 141304022499336) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 8560199052099731406856) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7674638256168252833928) (lf 6420241635954756255760) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 6641611585233067819048) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150803) (lf 141297176625172) (lf 14430150803) (lf 14430150803)) (node (lf 136905775308983) (lf 127552879132686) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119307280507017) (lf 7527046284777389129752) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309023) (lf 7600977388355065577518) (lf 4228309023) (lf 4228309023)) (node (lf 14832853195) (lf 1071947981584711718) (lf 14832853195) (lf 14832853195)) (node (lf 3252619) (lf 16778444822) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 2048246) (lf 1543626759)) (node (lf 270361) (lf 9297870667660967264284) (lf 270361) (lf 270361)) (node (lf 128107668906183) (lf 9372081013107238862932) (lf 128107668906183) (lf 128107668906183)) (node (lf 1917156) (lf 1071986464491683948) (lf 1917156) (lf 1917156))) (node (node (lf 112711552966797) (lf 3457393) (lf 112711552966797) (lf 112711552966797)) (node (lf 34637770743847) (lf 8855211861385427648542) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232104534031) (lf 17248124940) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574799) (lf 81373255860236) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 86321931657363) (lf 9150666003643397701648) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120639529) (lf 7896044225443127574568) (lf 8120639529) (lf 8120639529)) (node (lf 14832803989) (lf 747686058896179222) (lf 14832803989) (lf 14832803989)) (node (lf 140204713140443) (lf 8559964871516177481748) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10404369013426501148682) (lf 7379508360984463310872) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 516157) (lf 7896107282434980642868) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 129753177489450) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 891803990382428198) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1324083581899038726) (lf 7379481341585722294300) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12175256455500821782538) (lf 108862456733766) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 136904835899561) (lf 7453124191697502322696) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81605370723237347941498886) (lf 3473789) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1071961176731410574) (lf 7600896314765679738910) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439694991) (lf 725162012908371982) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773255855) (lf 909804095509184524) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 17044108140551) (lf 6346391613663047041048) (lf 17044108140551) (lf 17044108140551)) (node (lf 104466222637210) (lf 9372062974519473537064) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967038103) (lf 1157555956185153558) (lf 14967038103) (lf 14967038103)) (node (lf 1153060609606779068) (lf 9932455956) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8043618172539944263818) (lf 7527109335172172431384) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515697) (lf 9372026953419035902006) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 15570575464) (lf 16980353181) (lf 16980353181)) (node (lf 3162391) (lf 1107994371124936742) (lf 3162391) (lf 3162391)))) (node (node (node (lf 5033271307) (lf 3391829) (lf 5033271307) (lf 5033271307)) (node (lf 11342766217) (lf 9150422815860589019164) (lf 11342766217) (lf 11342766217)) (node (lf 42336231399437) (lf 141296371318792) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 909801896485928968) (lf 16040943819) (lf 16040943819))) (node (node (lf 927837191354310794) (lf 5829873768000938803216) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11879686313) (lf 9298077834343338311710) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 1157552657113350158) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464107210014928) (lf 82472901722126) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 100615985488019) (lf 6420223625954293252120) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107373) (lf 9150503889449974857772) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 1157554856941944858) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099197104318) (lf 8781559987581718446100) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 86322065875085) (lf 7600977376260437671960) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840344261) (lf 9372026955618059157562) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038159) (lf 1157554859760517188) (lf 14967038159) (lf 14967038159)) (node (lf 3359007) (lf 1044946171204288554) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3506477) (lf 130855440597066) (lf 1204363)) (node (lf 52231030431759) (lf 6420178592157042720796) (lf 52231030431759) (lf 52231030431759)) (node (lf 40136939708425) (lf 9298140910026889052236) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 1071967772794011722) (lf 1826977) (lf 1826977))) (node (node (lf 42334217805837) (lf 3178861) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964941) (lf 6641584558137745408030) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 666609719321985036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 1108013060809621512) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403111059) (lf 7895981161854204739600) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 7600869298665473605672) (lf 135801968320663) (lf 135801968320663)) (node (lf 119861130461330) (lf 882794047583322132) (lf 119861130461330) (lf 119861130461330)) (node (lf 1144050661371592886) (lf 16778379278) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7969822190145161576584) (lf 6715398552731947221016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341855) (lf 9150512897748741242926) (lf 8523341855) (lf 8523341855)) (node (lf 16846151899) (lf 141304022745126) (lf 16846151899) (lf 16846151899)) (node (lf 3318163) (lf 137449288581146) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 1108015264262094922) (lf 4764917767)) (node (lf 1319065) (lf 7379454319987958022172) (lf 1319065) (lf 1319065)) (node (lf 114912455598217) (lf 9372081014206750490710) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 141304023318636) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828892453707914) (lf 3178869) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 61026049810447) (lf 7600842271570151194654) (lf 61026049810447) (lf 61026049810447)) (node (lf 100948774286038799349235726) (lf 1157533965281181708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648386740367253582) (lf 1125981280098484236) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 117108525670547) (lf 5829873772398985314328) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639129) (lf 7822320299542938452008) (lf 12416639129) (lf 12416639129)) (node (lf 990910679573102740) (lf 10805755926) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 138004481663163) (lf 7231817312605183361044) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 120407194837147) (lf 8043591147639215128600) (lf 120407194837147) (lf 120407194837147)) (node (lf 499761) (lf 9298239976024551850036) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 16510099498) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 108862791794726) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110511187435657) (lf 3539273) (lf 110511187435657) (lf 110511187435657)) (node (lf 100067236446375) (lf 6862999529118679597084) (lf 100067236446375) (lf 100067236446375)) (node (lf 120410416455883) (lf 725156514947497992) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789159081) (lf 666607514460258312) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113809185431691) (lf 3383707) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288719377) (lf 8855274911780210950174) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 747686058359308302) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788145326) (lf 127552744914956) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 47832447000599) (lf 6862900447727854010392) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 8855220876281263800364) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 141304022614038) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720445434923434078) (lf 108861583835156) (lf 1720445434923434078) (lf 1720445434923434078))) (node (node (lf 15944730714125) (lf 9150422813661565763608) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105521) (lf 7896107285733515526202) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 15973228654) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 137455463612454) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2885902347) (lf 3490139) (lf 2885902347) (lf 2885902347)) (node (lf 128105521160359) (lf 9150485866255372320796) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344237589254090412032012) (lf 891801246032773128) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 107761266884616) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361898505) (lf 7600761199080276983824) (lf 44531361898505) (lf 44531361898505)) (node (lf 16174686377) (lf 9371873817837565493278) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 1157555955648282638) (lf 7583965201) (lf 7583965201)) (node (lf 9445818463007429755056) (lf 747675606287958030) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 963870386017198226) (lf 7379454317788934766616) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685058205) (lf 8855419034664868462636) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 91270269976614) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 84672461881366) (lf 1056893) (lf 1056893))) (node (node (lf 121506572181645) (lf 8043708241229526974488) (lf 121506572181645) (lf 121506572181645)) (node (lf 125358554284229) (lf 9150503904843137646664) (lf 125358554284229) (lf 125358554284229)) (node (lf 14966972575) (lf 141304022990916) (lf 14966972575) (lf 14966972575)) (node (lf 3227943) (lf 135255768793130) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 4630585349) (lf 3424565) (lf 130857453863016) (lf 4630585349)) (node (lf 7010483411371519295630) (lf 7379409283991684235292) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 99135754527527676485877768) (lf 9372062994310682837068) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810593) (lf 137452510781514) (lf 1810593) (lf 1810593))) (node (node (lf 95117487743115) (lf 3162479) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686285) (lf 7822176178857304195102) (lf 11879686285) (lf 11879686285)) (node (lf 8707854107422429315212) (lf 725164211797442572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 639588115719241740) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 15944596496389) (lf 7600842263873569800208) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651826838) (lf 7379517376979811090472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 909815645347594260) (lf 1744981) (lf 1744981)) (node (lf 8121032793) (lf 8560181040999756775438) (lf 8121032793) (lf 8121032793))) (node (node (lf 50029859676187) (lf 7822203197156533583896) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325179) (lf 9372026949020989390894) (lf 17114325179) (lf 17114325179)) (node (lf 16846119067) (lf 107762944606250) (lf 16846119067) (lf 16846119067)) (node (lf 3449251) (lf 127553684439066) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13745036271621) (lf 3227973) (lf 13745036271621) (lf 13745036271621)) (node (lf 15369412777) (lf 7379472334386467536924) (lf 15369412777) (lf 15369412777)) (node (lf 8560262142083443769540) (lf 9298276037806919712880) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 5460866824533992112136) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 25839664226311) (lf 3473785) (lf 25839664226311) (lf 25839664226311)) (node (lf 131403519221927) (lf 7379508364282998194206) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 1157554856002420748) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090831) (lf 7231817308207136849932) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136316053) (lf 6641530511643681980440) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622837) (lf 9298077839840896450600) (lf 16711622837) (lf 16711622837)) (node (lf 1540282755513507910) (lf 1157533965952270358) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 9372081034554964132026) (lf 8707556838504631844884) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120407060603019) (lf 7600878297068635340824) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564857) (lf 7600959378354602573878) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 13153894433) (lf 14832853197) (lf 14832853197)) (node (lf 3375377) (lf 130853024677926) (lf 3375377) (lf 3375377)))) (node (node (node (lf 109961364504713) (lf 3260747) (lf 109961364504713) (lf 109961364504713)) (node (lf 12215238823) (lf 9371765730346996776988) (lf 12215238823) (lf 12215238823)) (node (lf 1053962173398221003) (lf 725160912994074632) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1080992018976014504) (lf 6124994647185017716744) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 96217938911371) (lf 5756068777307456864272) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703085) (lf 7527172388865490616350) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 10805690382) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129722695729) (lf 16778362892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10256632915856673923078) (lf 7822131139562495524888) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8389107771) (lf 7379535393577343860780) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 10805788698) (lf 5973401685) (lf 5973401685)) (node (lf 140204578889967) (lf 130851816718356) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 51129237069837) (lf 7600959361861928157208) (lf 51129237069837) (lf 51129237069837)) (node (lf 46734412161093) (lf 8855355991966666555450) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 2048161) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 15570108458) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10403029131) (lf 3375457) (lf 10403029131) (lf 10403029131)) (node (lf 15637881001) (lf 8855355975473992138780) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 1044923633363648520) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639378441600868428) (lf 129751499767816) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 82209907429036952849072136) (lf 9371648630159615164432) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622741) (lf 9150566932148176764958) (lf 12416622741) (lf 12416622741)) (node (lf 14027448465) (lf 141304022548494) (lf 14027448465) (lf 14027448465)) (node (lf 1024053) (lf 9529802766) (lf 1024053) (lf 1024053))) (node (node (lf 13745439023113) (lf 7895963151853741735960) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091037) (lf 9298276000423524368428) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 1157532867514368038) (lf 14564270233) (lf 14564270233)) (node (lf 2105597) (lf 10066673686) (lf 2105597) (lf 2105597))) (node (node (lf 8117414157133615939724) (lf 9371873814539030609944) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027664488512367419398) (lf 9371873840927309676616) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 778321) (lf 1157552660871446598) (lf 778321) (lf 778321)) (node (lf 3424553) (lf 129755526299716) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1006706695) (lf 3473723) (lf 16510713964) (lf 1006706695)) (node (lf 8191210140627843072142) (lf 7895918118056491204636) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595147973) (lf 9372026966613175435342) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105553) (lf 1157555961688080488) (lf 2105553) (lf 2105553))) (node (node (lf 112711552835723) (lf 3309935) (lf 112711552835723) (lf 112711552835723)) (node (lf 15906218125) (lf 7379472335485979164702) (lf 15906218125) (lf 15906218125)) (node (lf 52232104534087) (lf 88520081621004) (lf 52232104534087) (lf 52232104534087)) (node (lf 9298240007368015970476) (lf 1107963583054069772) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10182836931263069331460) (lf 7600959357463881646096) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8120639543) (lf 9150404808059149271080) (lf 8120639543) (lf 8120639543)) (node (lf 12544200349672429617172) (lf 1157554856539291668) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1153058410315186392) (lf 1108013061212274702) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 50031738740763) (lf 9150368770466037219352) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 9371765743541136310324) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 111061479538730) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 16778477594) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133852274697) (lf 3211591) (lf 40133852274697) (lf 40133852274697)) (node (lf 15302295720) (lf 8043555121041219354652) (lf 15302295720) (lf 15302295720)) (node (lf 8560262142083443769480) (lf 88519813898248) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361844068098120) (lf 5534662808028219293704) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 25840603750407) (lf 3375485) (lf 25840603750407) (lf 25840603750407)) (node (lf 131404458745999) (lf 8043600158137004769310) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439695047) (lf 137449759145996) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191861423) (lf 1107976777193799692) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 954862087250813074) (lf 7526974227183351070744) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1531963) (lf 7896161319033439420456) (lf 1531963) (lf 1531963)) (node (lf 14564384919) (lf 1157552657650221078) (lf 14564384919) (lf 14564384919)) (node (lf 8389501021) (lf 7305658332095684329492) (lf 8389501021) (lf 8389501021))) (node (node (lf 120407194820747) (lf 9150404799263056248856) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548473) (lf 9371846809433940754486) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 13288874054) (lf 16980353237) (lf 16980353237)) (node (lf 3490065) (lf 8707745999584586399782) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1138699) (lf 3457357) (lf 1138699) (lf 1138699)) (node (lf 89464347826477860678582280) (lf 7822257242551085383708) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1053962173398212746) (lf 725164211529007112) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040960235) (lf 84671522357256) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206245908618) (lf 7526956208386795044880) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11879702701) (lf 9150485867354883948574) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 1157533965415399438) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279994892218925104) (lf 1108015260101345292) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118207768879251) (lf 9150296712871999160344) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094009373) (lf 7822320301741961707564) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 909815645750247450) (lf 5973385241) (lf 5973385241)) (node (lf 140204310388959) (lf 8707745989688981749780) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85837127537679366701088780) (lf 8855337958876459368472) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459208065542299652) (lf 8855419042361449857082) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070935) (lf 909834887673495620) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 2048042) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624369291) (lf 3490145) (lf 13624369291) (lf 13624369291)) (node (lf 1342104577880981547) (lf 8043744272225569259548) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 121509793849485) (lf 1071945231127920648) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057873101) (lf 7453367386077380771848) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114908697059469) (lf 7379409277394614468624) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772698647) (lf 9298239963929923944478) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948553) (lf 1157509776561881108) (lf 16174948553) (lf 16174948553)) (node (lf 8389304373) (lf 1044913185855193102) (lf 8389304373) (lf 8389304373))) (node (node (lf 84628054252200188107210772) (lf 9297915701458217795608) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341807) (lf 7600959373956556062766) (lf 4228341807) (lf 4228341807)) (node (lf 52232909840411) (lf 1157536166049300518) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 127553416003606) (lf 3187075) (lf 3187075))) (node (node (lf 34636696870935) (lf 9371909843336049639448) (lf 34636696870935) (lf 34636696870935)) (node (lf 118211393167559) (lf 9372026963314640552008) (lf 118211393167559) (lf 118211393167559)) (node (lf 729169) (lf 1157555959406379078) (lf 729169) (lf 729169)) (node (lf 3162411) (lf 111063962566726) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90117) (lf 3375405) (lf 16778838086) (lf 90117)) (node (lf 34636696838159) (lf 9372080980121890029592) (lf 34636696838159) (lf 34636696838159)) (node (lf 14362984647) (lf 9298086866831360507980) (lf 14362984647) (lf 14362984647)) (node (lf 1827033) (lf 1157552661139882058) (lf 1827033) (lf 1827033))) (node (node (lf 42333143965709) (lf 3228009) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131661) (lf 9372026939125384740892) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 725157614727577612) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091621) (lf 8707773004689676255240) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 7379472327789397770256) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 9150368779262130241576) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698586259) (lf 10805739540) (lf 14698586259) (lf 14698586259)) (node (lf 140204310192311) (lf 129751902421006) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6789122479188201341064) (lf 7600833261072361553944) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8523341879) (lf 8855355985369596788782) (lf 8523341879) (lf 8523341879)) (node (lf 16846135515) (lf 1157555957258895398) (lf 16846135515) (lf 16846135515)) (node (lf 3260675) (lf 91269800181786) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 1107996572161491012) (lf 2617368583)) (node (lf 270353) (lf 9371657643955939688476) (lf 270353) (lf 270353)) (node (lf 119310502125705) (lf 9150666042126304673878) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906709733) (lf 1157555961956515948) (lf 15906709733) (lf 15906709733))) (node (node (lf 774704907479523466) (lf 3482023) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 25841409253391) (lf 9297933719155262193694) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 882794047046451212) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 7231790286609372577804) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516071190675) (lf 9372026932528314974224) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639513) (lf 8043618178033072422952) (lf 8120639513) (lf 8120639513)) (node (lf 14295802005) (lf 1157516373765963798) (lf 14295802005) (lf 14295802005)) (node (lf 139105067032763) (lf 6125012668180596998164) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 87421711769747) (lf 7527082313574408159256) (lf 87421711769747) (lf 87421711769747)) (node (lf 516153) (lf 8043681235024925491252) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 141303082745898) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 1044926379994726438) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605864921497911300) (lf 3424585) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1324087979945549830) (lf 7527055294175667142684) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1486230763086635018) (lf 141303082745889) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 128108474212521) (lf 1107963582785634312) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81605370723245044522893318) (lf 3506557) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8781505959783715618958) (lf 7822257243650597011486) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717199) (lf 1157507577135939598) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374734) (lf 107761535320076) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 30238650343447) (lf 6420178589958019465240) (lf 30238650343447) (lf 30238650343447)) (node (lf 137451705696443) (lf 9372080988917983051816) (lf 137451705696443) (lf 137451705696443)) (node (lf 16577650887) (lf 135250735972374) (lf 16577650887) (lf 16577650887)) (node (lf 9445872513899808129212) (lf 882786895388819476) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8043618171440365453450) (lf 7600896311467144855576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515681) (lf 9372062982216054931510) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 17248878696) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 1108013062822887462) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1812062219) (lf 3424597) (lf 1812062219) (lf 1812062219)) (node (lf 15637749927) (lf 9297996768450533867548) (lf 15637749927) (lf 15637749927)) (node (lf 59929625469003) (lf 10805641224) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 1044909887320309768) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187857) (lf 6420169578360718196752) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 8043708244528061857822) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 1062938032275816462) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464107210014896) (lf 7305586271203111387150) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 118209782210711) (lf 6641584554839210524696) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107357) (lf 9298077842039919706156) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 1157555956453589018) (lf 14564384969) (lf 14564384969)) (node (lf 9445881518900173848766) (lf 8781695095570539806740) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 121506572230805) (lf 8043699234030272217112) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377215173) (lf 9372080998813587701818) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587351) (lf 1157555959272161348) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 1062960569982205994) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1196170) (lf 3522861) (lf 16510435402) (lf 1196170)) (node (lf 86441664369572614550798350) (lf 6641539521041959993372) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729796874311) (lf 9150666036628746534988) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810649) (lf 1157555959674814538) (lf 1810649) (lf 1810649))) (node (node (lf 81000834017446539126980612) (lf 3244397) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068316686594672508940) (lf 6715371534432717832222) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8117504253868195217548) (lf 1157506477490077708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 1108015259832909832) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237139) (lf 9371720687753653223440) (lf 1237139) (lf 1237139)) (node (lf 855785096552431766) (lf 7822230227550390878248) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14363033746) (lf 1157532866306408468) (lf 14363033746) (lf 14363033746)) (node (lf 136356019486902) (lf 7305793436785970806798) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 7969822190145161560200) (lf 6862972505321892069400) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325111) (lf 9298086850338686091310) (lf 12819325111) (lf 12819325111)) (node (lf 14967070875) (lf 1318954) (lf 14967070875) (lf 14967070875)) (node (lf 3326211) (lf 107762474844186) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 137455463907402) (lf 4765048839)) (node (lf 1319057) (lf 7600815248872875294748) (lf 1319057) (lf 1319057)) (node (lf 128107668906181) (lf 9298239996915272777818) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941733) (lf 141303754899566) (lf 1941733) (lf 1941733))) (node (node (lf 918828892453732493) (lf 3252619) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 61026049777679) (lf 8043564129339985739806) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 909815644810723340) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648379043718479918) (lf 82472767504396) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 117110136283283) (lf 6198808653873847435288) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622839) (lf 7896107275837910876200) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 17248206870) (lf 1761367) (lf 1761367)) (node (lf 1144052860663447770) (lf 7305604288900155785236) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 102814874558611) (lf 9150395792063801491480) (lf 102814874558611) (lf 102814874558611)) (node (lf 1056829) (lf 9372026952319524274228) (lf 1056829) (lf 1056829)) (node (lf 8389369885) (lf 17248993322) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 111061815083046) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261177481) (lf 3162443) (lf 110512261177481) (lf 110512261177481)) (node (lf 100067236446375) (lf 6863008536317934354460) (lf 100067236446375) (lf 100067236446375)) (node (lf 129206509478091) (lf 1157502079175065608) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835670185) (lf 81372987424776) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96217938927759) (lf 3473791) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583703087) (lf 9150422816960100646942) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491791) (lf 1157516373229092878) (lf 131406606491791) (lf 131406606491791)) (node (lf 1144045712696787118) (lf 129751768203276) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 47830836371463) (lf 7379409281792660979736) (lf 47830836371463) (lf 47830836371463)) (node (lf 4094124085) (lf 9297942734051098345516) (lf 4094124085) (lf 4094124085)) (node (lf 135804116066455) (lf 747686059164614682) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720445434923302974) (lf 111060607123476) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 33537051025429) (lf 9297996766251510611992) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105505) (lf 8043681238323460374586) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 17248927854) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 13153894442) (lf 3424537) (lf 3424537)))) (node (node (node (lf 5033385995) (lf 3539291) (lf 5033385995) (lf 5033385995)) (node (lf 128104447402121) (lf 9371846795140289593372) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 1157533965012746248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 108860778528776) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82208726765350394861289480) (lf 7822122127965194256400) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16174686353) (lf 8043735266125826129950) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 135250735906830) (lf 14027448525) (lf 14027448525)) (node (lf 1024121) (lf 91268994875406) (lf 1024121) (lf 1024121))) (node (node (lf 963870386419859607) (lf 7527028270378879615000) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091061) (lf 9298140892434703007788) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 141298384584742) (lf 16711885013) (lf 16711885013)) (node (lf 1056889) (lf 91269531746326) (lf 1056889) (lf 1056889))) (node (node (lf 121508719730829) (lf 8855364980474223640600) (lf 121508719730829) (lf 121508719730829)) (node (lf 125358554316997) (lf 9298077857433082495048) (lf 125358554316997) (lf 125358554316997)) (node (lf 17114587295) (lf 909835987185123398) (lf 17114587295) (lf 17114587295)) (node (lf 3260711) (lf 108864805060676) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1409392645) (lf 3359031) (lf 16510681192) (lf 1409392645)) (node (lf 8191075032088930599054) (lf 7526983236581629083676) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485861384) (lf 9372081008709192351820) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1777873) (lf 141304023040074) (lf 1777873) (lf 1777873))) (node (node (lf 112709673787531) (lf 3211631) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906250925) (lf 8043537107742221467678) (lf 15906250925) (lf 15906250925)) (node (lf 8707854109071898083468) (lf 1157509776025010188) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167116) (lf 78074720927756) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 29139004497941) (lf 9371765723749927010320) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 7822239234749645635624) (lf 1515577) (lf 1515577)) (node (lf 6241820741) (lf 1157536164841340948) (lf 6241820741) (lf 6241820741)) (node (lf 8121032761) (lf 8707754993589701623822) (lf 8121032761) (lf 8121032761))) (node (node (lf 50031738724379) (lf 7895990173451506008088) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 9298276001523035996206) (lf 12819292335) (lf 12819292335)) (node (lf 138003407790235) (lf 141300398063658) (lf 138003407790235) (lf 138003407790235)) (node (lf 3482023) (lf 129752707727386) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541129293829) (lf 3293509) (lf 22541129293829) (lf 22541129293829)) (node (lf 15369412781) (lf 7527046286976412385308) (lf 15369412781) (lf 15369412781)) (node (lf 7969930299079227113608) (lf 9372063014101892137072) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642281) (lf 76974940848136) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 25840603766799) (lf 3506553) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015105872015) (lf 7600869293167915466782) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 1071945231396356108) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090799) (lf 91268860657676) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136348821) (lf 6715317487938654404632) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416524441) (lf 7822347321140702724136) (lf 12416524441) (lf 12416524441)) (node (lf 12617996333166656798742) (lf 909815645481811990) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 1135045110511911098) (lf 8781343814799604269076) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 102815008776339) (lf 7822239225953552613400) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564849) (lf 7822320307239519846454) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 13154656324) (lf 16980353243) (lf 16980353243)) (node (lf 3408145) (lf 16510140454) (lf 3408145) (lf 3408145)))) (node (node (node (lf 109962438246537) (lf 3293515) (lf 109962438246537) (lf 109962438246537)) (node (lf 1384489) (lf 7379535384781250838556) (lf 1384489) (lf 1384489)) (node (lf 981897982156300426) (lf 1157506477221642248) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1117020815994978472) (lf 82472499068936) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 113810124955787) (lf 5829855753602429288464) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288670225) (lf 7600959365160463040542) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 882794047180668942) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991999184944) (lf 7453367388276404027404) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10256777031044749778950) (lf 7895918115857467949080) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094074925) (lf 7527109346167288709164) (lf 4094074925) (lf 4094074925)) (node (lf 8120901719) (lf 882794047985975322) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889951) (lf 16509992980) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 51131384569883) (lf 7822320290746845429784) (lf 51131384569883) (lf 51131384569883)) (node (lf 42336097181701) (lf 9298077849736501100602) (lf 42336097181701) (lf 42336097181701)) (node (lf 8523604047) (lf 2105594) (lf 8523604047) (lf 8523604047)) (node (lf 3195163) (lf 15838576682) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 15637749897) (lf 9298077833243826683932) (lf 15637749897) (lf 15637749897)) (node (lf 121509793849541) (lf 1157552656710696968) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639378441600868396) (lf 130851011411976) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 82209907429036952849055752) (lf 6346391609265000529936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058197) (lf 9298140884738121613342) (lf 12685058197) (lf 12685058197)) (node (lf 14027432137) (lf 725162013311025172) (lf 14027432137) (lf 14027432137)) (node (lf 8389599317) (lf 882783596853936142) (lf 8389599317) (lf 8389599317))) (node (node (lf 31337759301653) (lf 8043537104443686584344) (lf 31337759301653) (lf 31337759301653)) (node (lf 9298010295745849426076) (lf 9372080991117006307372) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711884953) (lf 891803996489564198) (lf 16711884953) (lf 16711884953)) (node (lf 2105593) (lf 107762206408726) (lf 2105593) (lf 2105593))) (node (node (lf 8117414157133615890572) (lf 7896161310237346398232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1468216364308684806) (lf 9150539933640156676168) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 761945) (lf 1062958374515998790) (lf 761945) (lf 761945)) (node (lf 3457321) (lf 130855037943876) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1543577607) (lf 3506491) (lf 16779149420) (lf 1543577607)) (node (lf 1318945) (lf 8043492070646436053020) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 9372062995410194464846) (lf 110514274869385) (lf 110514274869385)) (node (lf 1712289) (lf 141303754850408) (lf 1712289) (lf 1712289))) (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877965025420) (lf 7527046288075924013086) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197556295) (lf 141296639754252) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298226494919463764140) (lf 5682263784414951669772) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182981046451145187332) (lf 7600977371862391160848) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 3825639449) (lf 9371765736944066543656) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 1071945231933227028) (lf 14564368581) (lf 14564368581)) (node (lf 1153058410315055288) (lf 6124994653782087483412) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 50031738707979) (lf 9297942723055982067736) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325167) (lf 8043618184630142189620) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 141300800765994) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 1107993270807986202) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926016521) (lf 3227975) (lf 40134926016521) (lf 40134926016521)) (node (lf 15302295724) (lf 9297933718055750565916) (lf 15302295724) (lf 15302295724)) (node (lf 8560262142083443753096) (lf 88520082333708) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621357445551554600) (lf 6124958618387998687240) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43433863667727) (lf 3391869) (lf 43433863667727) (lf 43433863667727)) (node (lf 855780697969049742) (lf 9371765731446508404766) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405532717255) (lf 141304022532108) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 1125991175703281676) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954862087519248530) (lf 7600761203478323494936) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638576050203) (lf 9150548923247225389096) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804250415303) (lf 1062938032812687382) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389500989) (lf 8560036929110215540756) (lf 8389500989) (lf 8389500989))) (node (node (lf 6862900449933387776138) (lf 9297978751853001097240) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548465) (lf 9371864823832450269238) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 17248600134) (lf 14832803997) (lf 14832803997)) (node (lf 3522833) (lf 8781532975879558823974) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006739467) (lf 3490125) (lf 1006739467) (lf 1006739467)) (node (lf 10920940896786848227336) (lf 7896044218846057807900) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1679437) (lf 747686057956655112) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 91268592222216) (lf 16846266603) (lf 16846266603))) (node (node (lf 927828394321764490) (lf 7600743184681767469072) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11879702697) (lf 7600977379558972555294) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 909815644944941070) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 81373390077966) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985504407) (lf 9297870665461944008728) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107757) (lf 7600977387255553949740) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 1157536165243994138) (lf 8120901705) (lf 8120901705)) (node (lf 140204310388927) (lf 1107993270405333012) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 85837127663781805736280084) (lf 9150485864056349065240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459212463588810756) (lf 9150566947541339553850) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967070927) (lf 1157536168062566468) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 909834881834975274) (lf 3440925) (lf 3440925)))) (node (node (node (lf 909811796654784651) (lf 3514795) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1342097980676988938) (lf 8855419025868775440412) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 130305886871693) (lf 1157555955245629448) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 1107993269600026632) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 97316510998665) (lf 7526983229984559317008) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638307581975) (lf 9372026940224896368670) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027399313) (lf 747686058761961492) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156498484) (lf 107761669537806) (lf 1675407239156498484) (lf 1675407239156498484))) (node (node (lf 84628054252200188107210760) (lf 9371702677753190219800) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341791) (lf 7822320302841473335342) (lf 4228341791) (lf 4228341791)) (node (lf 1558297154291458074) (lf 1157552658723962918) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3195139) (lf 129752439291926) (lf 3195139) (lf 3195139))) (node (node (lf 52228882915351) (lf 9150666008041444212760) (lf 52228882915351) (lf 52228882915351)) (node (lf 117661570236615) (lf 9372062992111659581512) (lf 117661570236615) (lf 117661570236615)) (node (lf 1056857) (lf 141303754571846) (lf 1056857) (lf 1056857)) (node (lf 3195179) (lf 127556637229126) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 127556905664586) (lf 90119)) (node (lf 52228882882575) (lf 6198817663272125448220) (lf 52228882882575) (lf 52228882882575)) (node (lf 1646665) (lf 8855392030659290234956) (lf 1646665) (lf 1646665)) (node (lf 1827025) (lf 1062960573539254346) (lf 1827025) (lf 1827025))) (node (node (lf 42334217707533) (lf 3309929) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416811) (lf 9372080982320913285148) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886822541) (lf 1157503178955145228) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 8781559980984648679432) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403094675) (lf 7527046280379342618640) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 6715425583125804515368) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698602643) (lf 9933168660) (lf 14698602643) (lf 14698602643)) (node (lf 139654621749462) (lf 130851414065166) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 7969714099905612644488) (lf 8043555118842196099096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228243487) (lf 9150503890549486485550) (lf 4228243487) (lf 4228243487)) (node (lf 14832853147) (lf 141303754309670) (lf 14832853147) (lf 14832853147)) (node (lf 3285391) (lf 8707610884998695272474) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 1108015263859441732) (lf 4764852231)) (node (lf 1319071) (lf 6420223628153316507676) (lf 1319071) (lf 1319071)) (node (lf 128106595147913) (lf 9372026971011221946454) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 141303754883180) (lf 15638241477) (lf 15638241477))) (node (node (lf 918820095555379338) (lf 3506545) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 61026049810471) (lf 6862972508620426952734) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 1157532865769537548) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 7453151215494289850380) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108257235091) (lf 9298275985030361579536) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639157) (lf 7527172394363048755240) (lf 12416639157) (lf 12416639157)) (node (lf 119311307415701) (lf 88520752709654) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204578791643) (lf 693635709294297108) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 87421711769739) (lf 7600869289869380583448) (lf 87421711769739) (lf 87421711769739)) (node (lf 516145) (lf 8855364995867386429492) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 130852689133610) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 1062940778772643878) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605869319544422404) (lf 3457353) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1324087980348203014) (lf 7600842270470639566876) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1486237360156401674) (lf 17248993313) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 136905372803273) (lf 5534689829625983565832) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 87420906365067) (lf 3539325) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664227982) (lf 7896044219945569435678) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131406606491847) (lf 725164211931660302) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144046262788374702) (lf 108861046964236) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 47830836387863) (lf 6641539518842936737816) (lf 47830836387863) (lf 47830836387863)) (node (lf 1126004373065261210) (lf 7527055302971760164908) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14430036119) (lf 141303754178582) (lf 14430036119) (lf 14430036119)) (node (lf 1153060608667254972) (lf 1044916484390076436) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8043618172539877081226) (lf 7896044216647034552344) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2105529) (lf 9372080996614564446262) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 15839010924) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 8781713119864653971494) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2885804043) (lf 3359063) (lf 2885804043) (lf 2885804043)) (node (lf 97318121824393) (lf 9371783744745506291740) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551710733) (lf 882794046778015752) (lf 59928551710733) (lf 59928551710733)) (node (lf 1126030764565946570) (lf 1071931485487185928) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 9346855575561) (lf 6862891436130552741904) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686381) (lf 8855364983772758523934) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 1157554856136638478) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464107209818288) (lf 693632410759413774) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 819742003801809042) (lf 6715371531134182948888) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091067) (lf 8855364991469339918380) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 141303754211354) (lf 16711885015) (lf 16711885015)) (node (lf 2105473) (lf 1108015260638216212) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230797) (lf 7822347312344609701912) (lf 121506572230797) (lf 121506572230797)) (node (lf 116561924391109) (lf 7600977402648716738632) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038111) (lf 141303754555460) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 135253486813226) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 872488965) (lf 3457327) (lf 16778870858) (lf 872488965)) (node (lf 86441664369572614550765582) (lf 6715326497336932417564) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259986953) (lf 9298239989218691383372) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810641) (lf 135253487525962) (lf 1810641) (lf 1810641))) (node (node (lf 81000834017453136196747268) (lf 3309933) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90673421238059478307651596) (lf 6862945487022662680606) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 725162012774154252) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 1126030757854035976) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269907) (lf 7379481334988652527632) (lf 1269907) (lf 1269907)) (node (lf 1107989974287311014) (lf 7896017203845363302440) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14631469202) (lf 891801246838079508) (lf 14631469202) (lf 14631469202)) (node (lf 139654554370230) (lf 8781532962685419290638) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 1269787) (lf 7379481339386699038744) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 9150666020136072118318) (lf 12819325103) (lf 12819325103)) (node (lf 16846119115) (lf 1056810) (lf 16846119115) (lf 16846119115)) (node (lf 3350935) (lf 108861986488346) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3178821) (lf 1108015266275360872) (lf 1122313)) (node (lf 12148121769) (lf 8043537106642709839900) (lf 12148121769) (lf 12148121769)) (node (lf 119310502109321) (lf 9372026973210245202010) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876165) (lf 137454926700654) (lf 1876165) (lf 1876165))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 8855220868584682405918) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 1044923633632083980) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740299874350) (lf 693631311247785996) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 99516339658901) (lf 6346382606463792283672) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622761) (lf 9150485872852442087464) (lf 12416622761) (lf 12416622761)) (node (lf 48934106488855) (lf 1157532866440626198) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144052860663447738) (lf 7453178241490100633620) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 120407060603027) (lf 6863008534118911098904) (lf 120407060603027) (lf 120407060603027)) (node (lf 96718788214909369626001440) (lf 9372080995515052818484) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 105181121517887267174711324) (lf 16778534954) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3293455) (lf 127554489745446) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110512261243017) (lf 3195211) (lf 110512261243017) (lf 110512261243017)) (node (lf 11678318759) (lf 7379517370382741323804) (lf 11678318759) (lf 11678318759)) (node (lf 129207314784459) (lf 725157614459142152) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621449416) (lf 7231790284410349322248) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288703017) (lf 9297996769550045495326) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 88520215838734) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 130851279847436) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 7526983234382605828120) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124077) (lf 9371729710346070769708) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061472918) (lf 88521021145114) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093889002892771967038) (lf 127553281785876) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 51129237069845) (lf 9371783742546483036184) (lf 51129237069845) (lf 51129237069845)) (node (lf 9445588753034933305504) (lf 9150485882748046737466) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 2015393) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 13288128554) (lf 3473689) (lf 3473689)))) (node (node (node (lf 5033517067) (lf 3178845) (lf 5033517067) (lf 5033517067)) (node (lf 15637815465) (lf 7600977378459460927516) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114897932) (lf 909815644542287880) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 111059801817096) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907356971112272592904) (lf 7895909104260166680592) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1482805) (lf 8043744273325080887326) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 141303754113038) (lf 14027448521) (lf 14027448521)) (node (lf 991285) (lf 7231871352502177021966) (lf 991285) (lf 991285))) (node (node (lf 963870386419851410) (lf 7600815246673852039192) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12684992669) (lf 9150666019036560490540) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 11141390374) (lf 14564368537) (lf 14564368537)) (node (lf 1056881) (lf 7231871356900223533078) (lf 1056881) (lf 1056881))) (node (node (lf 8117288054694580748428) (lf 9150512885654113337368) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 8855365006862502707272) (lf 1630279) (lf 1630279)) (node (lf 778333) (lf 1157536168196784198) (lf 778333) (lf 778333)) (node (lf 3309863) (lf 111063828348996) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 4630618117) (lf 3359035) (lf 16779116648) (lf 4630618117)) (node (lf 8191210140627843104918) (lf 7600770212876601507868) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455614661) (lf 9150666037728258162766) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105561) (lf 1157554862176436328) (lf 2105561) (lf 2105561))) (node (node (lf 95118293049483) (lf 3244399) (lf 95118293049483) (lf 95118293049483)) (node (lf 12684992653) (lf 9150341752166807830558) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 747686058225090572) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 7305550241306580729868) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46731190542357) (lf 8043618164838932889616) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655861) (lf 7896026211044618059816) (lf 3825655861) (lf 3825655861)) (node (lf 6241820693) (lf 1044923634168954900) (lf 6241820693) (lf 6241820693)) (node (lf 13872528070709319761976) (lf 8781541969884674048014) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 32437673615371) (lf 8043564126041450856472) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819292319) (lf 9372062977818008420398) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 108862456250410) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 130852219371546) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133315338245) (lf 3342661) (lf 40133315338245) (lf 40133315338245)) (node (lf 12081004712) (lf 7600833263271384809500) (lf 12081004712) (lf 12081004712)) (node (lf 8560226109437932765320) (lf 9372081028500401651824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 7231754255613330292744) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789811215) (lf 3187075) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458746023) (lf 8043591150937750011934) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858267791) (lf 1157555955514064908) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735759) (lf 7231871351402665394188) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 810733705035423890) (lf 6862891440528599253016) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16711622825) (lf 8855364989270316662824) (lf 16711622825) (lf 16711622825)) (node (lf 14564384967) (lf 1157536164975558678) (lf 14564384967) (lf 14564384967)) (node (lf 1144052309766652090) (lf 91269397528596) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 120407194820755) (lf 7896026202248525037592) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564833) (lf 7896107283534492270646) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 13154394180) (lf 14832853149) (lf 14832853149)) (node (lf 3440913) (lf 16778575910) (lf 3440913) (lf 3440913)))) (node (node (node (lf 109962438312073) (lf 3342667) (lf 109962438312073) (lf 109962438312073)) (node (lf 57727112241161) (lf 7527109337371195686940) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053955576194228362) (lf 725162012505718792) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1117024664621220008) (lf 7305586267904576503816) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 113811198697611) (lf 6346364587667236257808) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703081) (lf 7822320294045380313118) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 1157532865903755278) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991998988336) (lf 1107993269868462092) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10256777044238889312262) (lf 8043492068447412797464) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094074909) (lf 8043618180232095678508) (lf 4094074909) (lf 4094074909)) (node (lf 5973401625) (lf 1157532866709061658) (lf 5973401625) (lf 5973401625)) (node (lf 140204578889919) (lf 16778428436) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 51131384569877) (lf 7896107267041817853976) (lf 51131384569877) (lf 51131384569877)) (node (lf 1459212463857270853) (lf 8043708259921224646714) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6375989279) (lf 891820489163980868) (lf 6375989279) (lf 6375989279)) (node (lf 3277083) (lf 15972810794) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10403045515) (lf 3440993) (lf 10403045515) (lf 10403045515)) (node (lf 8560118009301034123400) (lf 8043708243428550230044) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130305886871749) (lf 1062938031873163272) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639371844329504812) (lf 16509894664) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 79724190736521) (lf 6420178585559972954128) (lf 79724190736521) (lf 79724190736521)) (node (lf 103366442524820) (lf 9371927861033094037534) (lf 103366442524820) (lf 103366442524820)) (node (lf 16174948557) (lf 725164212334313492) (lf 16174948557) (lf 16174948557)) (node (lf 8389599285) (lf 891790796242894862) (lf 8389599285) (lf 8389599285))) (node (node (lf 48929945346069) (lf 8855193843688383250456) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 7600878309163263246382) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 1157533967026012198) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 108861718052886) (lf 2105585) (lf 2105585))) (node (node (lf 1302559) (lf 8043744270026546003992) (lf 1302559) (lf 1302559)) (node (lf 1468220762355195910) (lf 9150666034429723279432) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 761937) (lf 1157554859894734918) (lf 761937) (lf 761937)) (node (lf 3506473) (lf 16510386244) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 2617319431) (lf 3350935) (lf 16510730350) (lf 2617319431)) (node (lf 270367) (lf 8855148809891132719132) (lf 270367) (lf 270367)) (node (lf 128107132035271) (lf 9372081009808703979598) (lf 128107132035271) (lf 128107132035271)) (node (lf 9445732885817342951584) (lf 137454524047464) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112710479126669) (lf 3408241) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 7600833264370896437278) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 10805673996) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007367613317292) (lf 6124985642184786214924) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10182981059645284720644) (lf 7896125277042280857616) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8120639541) (lf 7379535391378320605224) (lf 8120639541) (lf 8120639541)) (node (lf 14564368533) (lf 141303754162196) (lf 14564368533) (lf 14564368533)) (node (lf 9445854497302006923448) (lf 82473304375316) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10404224882845128286218) (lf 9371729699350954491928) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325151) (lf 7527172400960118521908) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 127554154201130) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 11140415526) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926082057) (lf 3260743) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 9371720694350722990108) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 88520216551438) (lf 1663051) (lf 1663051)) (node (lf 1621361843598065704) (lf 78074452492296) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 81604190059559036492267526) (lf 3416479) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071961176731410598) (lf 7379535385880762466334) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 113813078204559) (lf 725160913396727822) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485231) (lf 9395585036) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087519273109) (lf 8043483061248158040088) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1414164371881812010) (lf 9298239969427482083368) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 14967038151) (lf 1157554856673509398) (lf 14967038151) (lf 14967038151)) (node (lf 14020102025498287898684) (lf 8707610881700160389140) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 8043492070650799079562) (lf 9371765728147973521432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548449) (lf 9371873831031705026614) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 13557309514) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 1107993271613292582) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1812045835) (lf 3359055) (lf 1812045835) (lf 1812045835)) (node (lf 11879653543) (lf 8043618171436002656284) (lf 11879653543) (lf 11879653543)) (node (lf 59928820162635) (lf 1157516372826439688) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726091) (lf 9127149576) (lf 15906726091) (lf 15906726091))) (node (node (lf 927837190414786698) (lf 7895891089861657165840) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11879702673) (lf 8043699237328807100446) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 1157536164438687758) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107217) (lf 8559955861018387841038) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118208171548823) (lf 9371657641756916432920) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107741) (lf 8043699245025388494892) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 1044923634571608090) (lf 5973286937) (lf 5973286937)) (node (lf 140203773386943) (lf 1126007668914814996) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85837127663781805736280076) (lf 9298059816646293913624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459212463857246212) (lf 9298140900131284402234) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114587355) (lf 1044942876494856260) (lf 17114587355) (lf 17114587355)) (node (lf 3473693) (lf 1071964470836232234) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 1342104577746755594) (lf 9150566931048665137180) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 130306155323589) (lf 141303754063880) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 1126007668109508616) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7674638256168252850316) (lf 7600770206279531741200) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1396149973103861782) (lf 9298275992726942973982) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 16174948497) (lf 1157516373631746068) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672215) (lf 108861181181966) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107194376) (lf 6420241640352802766872) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341883) (lf 8855337970971087274030) (lf 8523341883) (lf 8523341883)) (node (lf 12765570287955624935450) (lf 1062940782329954342) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3219847) (lf 130851950936086) (lf 3219847) (lf 3219847))) (node (node (lf 34636696870927) (lf 9372026936926361485336) (lf 34636696870927) (lf 34636696870927)) (node (lf 117661570236615) (lf 9372081006510169096264) (lf 117661570236615) (lf 117661570236615)) (node (lf 1056849) (lf 137452242346054) (lf 1056849) (lf 1056849)) (node (lf 3244331) (lf 129755660517446) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 141837671120900) (lf 3457325) (lf 129755928952906) (lf 141837671120900)) (node (lf 52231030431767) (lf 6346391615862070296604) (lf 52231030431767) (lf 52231030431767)) (node (lf 57729259987013) (lf 8855419052257054507084) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105567) (lf 1157554860163170378) (lf 2105567) (lf 2105567))) (node (node (lf 42333143932933) (lf 3342697) (lf 42333143932933) (lf 42333143932933)) (node (lf 33538124898317) (lf 6420223629252828135454) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306960629901) (lf 725160913262510092) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 1107996568134959112) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1220755) (lf 7600833256674315042832) (lf 1220755) (lf 1220755)) (node (lf 135802505322663) (lf 7379508369780556333096) (lf 135802505322663) (lf 135802505322663)) (node (lf 14631485652) (lf 17248190484) (lf 14631485652) (lf 14631485652)) (node (lf 139654621749430) (lf 16509943822) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 7969822190145161576596) (lf 6641611576436974796824) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341871) (lf 8855364992568851546158) (lf 8523341871) (lf 8523341871)) (node (lf 14967070923) (lf 137450094862374) (lf 14967070923) (lf 14967070923)) (node (lf 3293443) (lf 10335109146) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 1108013065238806602) (lf 2617434119)) (node (lf 1319069) (lf 6862945485923151052828) (lf 1319069) (lf 1319069)) (node (lf 128107132035269) (lf 9298276023513268551766) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908965) (lf 137454792482924) (lf 1908965) (lf 1908965))) (node (node (lf 918828891648401546) (lf 3539313) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34637770743823) (lf 7379481342685233922078) (lf 34637770743823) (lf 34637770743823)) (node (lf 61029271330831) (lf 891801246301208588) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826438094895) (lf 1107966881589002252) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99516339626131) (lf 9372080975723843518480) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639145) (lf 7600959370658021179432) (lf 12416639145) (lf 12416639145)) (node (lf 121510330671253) (lf 141297310842902) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204578660539) (lf 84672327663636) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 102815008792731) (lf 7896017195049270280216) (lf 102815008792731) (lf 102815008792731)) (node (lf 499769) (lf 9150666023434607001652) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 141303216980010) (lf 8389369933) (lf 8389369933)) (node (lf 3326221) (lf 107763280150566) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92919001391241) (lf 3490121) (lf 92919001391241) (lf 92919001391241)) (node (lf 100617059377319) (lf 8043564128240474112028) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486237360290619402) (lf 17249026081) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 136905372803241) (lf 6124985639985762959368) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96216999387275) (lf 3359103) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719405) (lf 8043618172535514284062) (lf 3288719405) (lf 3288719405)) (node (lf 122609439662223) (lf 1157509776159227918) (lf 122609439662223) (lf 122609439662223)) (node (lf 1080995317913600174) (lf 111060070252556) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 47830433718279) (lf 6715326495137909162008) (lf 47830433718279) (lf 47830433718279)) (node (lf 137451571470490) (lf 7600842279266732589100) (lf 137451571470490) (lf 137451571470490)) (node (lf 16577650839) (lf 137449759227926) (lf 16577650839) (lf 16577650839)) (node (lf 2089087) (lf 107762072190996) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 8043618169236979400728) (lf 1286173) (lf 1286173)) (node (lf 1450145) (lf 7822320309438543102010) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 17248911468) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 1108015261846175782) (lf 3375385) (lf 3375385)))) (node (node (node (lf 5033287691) (lf 3359067) (lf 5033287691) (lf 5033287691)) (node (lf 101716168335497) (lf 8043681221830785957916) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 1157532865501102088) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 135249057366024) (lf 1941613) (lf 1941613))) (node (node (lf 26939175854089) (lf 7379400270195359711248) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879653521) (lf 9298086841542593069086) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 1071945231530573838) (lf 5436416017) (lf 5436416017)) (node (lf 9445818464106941382832) (lf 84671925010446) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 963857191877664914) (lf 6862945483724127797272) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12685058221) (lf 9371873825534146887724) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 141304022646810) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 6125012669280108625942) (lf 1056895) (lf 1056895))) (node (node (lf 103914386137229) (lf 7896134288639582126104) (lf 103914386137229) (lf 103914386137229)) (node (lf 125358017413317) (lf 8855355999663247949896) (lf 125358017413317) (lf 125358017413317)) (node (lf 17114587343) (lf 137452108128324) (lf 17114587343) (lf 17114587343)) (node (lf 3211559) (lf 137452510068778) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1409359877) (lf 3391797) (lf 129757942218856) (lf 1409359877)) (node (lf 122608365592731) (lf 6862900449926877265948) (lf 122608365592731) (lf 122608365592731)) (node (lf 57729259970569) (lf 9298276018015710412876) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105565) (lf 141303754604618) (lf 2105565) (lf 2105565))) (node (node (lf 86321394720907) (lf 3342701) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068532865974057410572) (lf 7379454321087469649950) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8707854109071898132620) (lf 1157507577001721868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 5682236762817187397644) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 7527055287578597376016) (lf 1220629) (lf 1220629)) (node (lf 1107989974287310998) (lf 8043591156435308150824) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14631485586) (lf 1157533965818052628) (lf 14631485586) (lf 14631485586)) (node (lf 2039929) (lf 1107993270002679822) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 7600842268271616311320) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 9298239972726016966702) (lf 12819325087) (lf 12819325087)) (node (lf 14698504347) (lf 2105386) (lf 14698504347) (lf 14698504347)) (node (lf 3416479) (lf 111061009776666) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13745036271623) (lf 3195205) (lf 1108016365787005032) (lf 13745036271623)) (node (lf 15369347241) (lf 6862963500321660567580) (lf 15369347241) (lf 15369347241)) (node (lf 128106595131529) (lf 9372081016405773746266) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 17249026294) (lf 1908841) (lf 1908841))) (node (node (lf 17043571204103) (lf 3449251) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318524477583) (lf 6862999530218191224862) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967755) (lf 1157552656979132428) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735787) (lf 84671790792716) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525703317) (lf 6420169582758764707864) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 9298059825442386935848) (lf 12416622745) (lf 12416622745)) (node (lf 52232641372183) (lf 891801246972297238) (lf 52232641372183) (lf 52232641372183)) (node (lf 1144052860663316666) (lf 8559982885914686996500) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 102814874558603) (lf 7379517368183718068248) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564861) (lf 8043618185729653817398) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 17249026090) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 129753513033766) (lf 3326223) (lf 3326223)))) (node (node (node (lf 92369178460297) (lf 3244363) (lf 92369178460297) (lf 92369178460297)) (node (lf 12215189671) (lf 8043600157037493141532) (lf 12215189671) (lf 12215189671)) (node (lf 129207314800843) (lf 1157503178686709768) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621449384) (lf 8781316786604770230280) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 113811198713999) (lf 3539327) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288702993) (lf 9371783745845017919518) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 141296773971982) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 16509927436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832446984199) (lf 7600770210677578252312) (lf 47832446984199) (lf 47832446984199)) (node (lf 4094124061) (lf 9371765739143089799212) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 141297579278362) (lf 1777753) (lf 1777753)) (node (lf 14093889002892771967038) (lf 129752305074196) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 33537051025421) (lf 7527172385566955733016) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 8043699252721969889338) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 2105590) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 13556596778) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 12416524425) (lf 8043699236229295472668) (lf 12416524425) (lf 12416524425)) (node (lf 114912724082885) (lf 1157536164036034568) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 127552476479496) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849072140) (lf 8043483056850111528976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1387141674337476628) (lf 8855419026968287068190) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 16174948559) (lf 137449759162382) (lf 16174948559) (lf 16174948559)) (node (lf 1024085) (lf 8707610878401625505806) (lf 1024085) (lf 1024085))) (node (node (lf 1253401) (lf 7822176175558769311768) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 9372026947921477763116) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 882796797234806822) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 8707610882799672016918) (lf 2105599) (lf 2105599))) (node (node (lf 8117414157133615939732) (lf 9298086838244058185752) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1468220762757857351) (lf 9150512912042392404040) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778329) (lf 1044943976006484038) (lf 778329) (lf 778329)) (node (lf 3326247) (lf 127556503011396) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 4630683653) (lf 3391803) (lf 130857722298476) (lf 4630683653)) (node (lf 8191210140627843104910) (lf 7822131141761518780444) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 119310502125765) (lf 9298239990318203011150) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777825) (lf 1071984265468428392) (lf 1777825) (lf 1777825))) (node (node (lf 112710479093899) (lf 3285391) (lf 112710479093899) (lf 112710479093899)) (node (lf 15906349229) (lf 6862963501421172195358) (lf 15906349229) (lf 15906349229)) (node (lf 44535523139599) (lf 1157516373094875148) (lf 44535523139599) (lf 44535523139599)) (node (lf 8855504637150434525356) (lf 7453124193896525578252) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801155093) (lf 7527172381168909221904) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655833) (lf 8043600163634562908200) (lf 3825655833) (lf 3825655833)) (node (lf 5704818709) (lf 1157552657516003348) (lf 5704818709) (lf 5704818709)) (node (lf 136905775456441) (lf 1107994369514323982) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50029859659787) (lf 8855220865286147522584) (lf 50029859659787) (lf 50029859659787)) (node (lf 17114325175) (lf 9372080992216517935150) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 141300532297770) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 16510042138) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 3162439) (lf 22541666230281) (lf 22541666230281)) (node (lf 15302230184) (lf 7822194192156302082076) (lf 15302230184) (lf 15302230184)) (node (lf 8560262138234951729288) (lf 9372081032898448162936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500509225) (lf 1107962483273990152) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863553039) (lf 3219847) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384938639) (lf 6863008537417445982238) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 141303754096652) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735727) (lf 8707610877302113878028) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954848893111279762) (lf 7379400274593406222360) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16711622809) (lf 9150512894450206359592) (lf 16711622809) (lf 16711622809)) (node (lf 16577667287) (lf 1044923634303172630) (lf 16577667287) (lf 16577667287)) (node (lf 2072701) (lf 7231871355800711905300) (lf 2072701) (lf 2072701))) (node (node (lf 102815008776331) (lf 8043600154838469885976) (lf 102815008776331) (lf 102815008776331)) (node (lf 2105535) (lf 8043681236124437119030) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 17248583748) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 7305793449980110340134) (lf 3457297) (lf 3457297)))) (node (node (node (lf 900812294652559497) (lf 3391821) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 10920724719606218145800) (lf 7600896313666168111132) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1053962173263995018) (lf 1157507576733286408) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 9150666052578913616040) (lf 693629112224530440) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113811198828687) (lf 6420151563962208682000) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703057) (lf 8043681222930297585694) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 891801246435426318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991730552880) (lf 1126007668377944076) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10256777044239291965446) (lf 8855148807692109463576) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107765) (lf 7527172396562072010796) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 891801247240732698) (lf 8120901717) (lf 8120901717)) (node (lf 140204578824415) (lf 7453367392674450538516) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 85835946946058649289785356) (lf 8043681219631762702360) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953868503918762827780) (lf 8043735281518988918842) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8523603999) (lf 1157533969039278148) (lf 8523603999) (lf 8523603999)) (node (lf 3375389) (lf 2015274) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624270987) (lf 3473761) (lf 13624270987) (lf 13624270987)) (node (lf 32438747504683) (lf 8043735265026314502172) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713566560397) (lf 1157554855733985288) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639378441399271468) (lf 16778330120) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 97316511015053) (lf 6862900443329807499280) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 9150666011339979096094) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 693635715132768276) (lf 14027432081) (lf 14027432081)) (node (lf 8120868917) (lf 909805195020812302) (lf 8120868917) (lf 8120868917))) (node (node (lf 48929945346057) (lf 9150341748868272947224) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341815) (lf 8043618181331607306286) (lf 4228341815) (lf 4228341815)) (node (lf 51133398212635) (lf 909818394999078950) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162371) (lf 111060741341206) (lf 3162371) (lf 3162371))) (node (node (lf 17044242358287) (lf 9150548914451132366872) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757849094) (lf 9298239987019668127816) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1056861) (lf 1071965573770756166) (lf 1056861) (lf 1056861)) (node (lf 3522857) (lf 16778821700) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 4764803079) (lf 3375425) (lf 16779165806) (lf 4764803079)) (node (lf 270365) (lf 9150296715071022415900) (lf 270365) (lf 270365)) (node (lf 114912455614601) (lf 9372026969911710318676) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925349) (lf 141304023285864) (lf 1925349) (lf 1925349))) (node (node (lf 112711552868493) (lf 3441009) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189349391) (lf 8043555122140730982430) (lf 26941189349391) (lf 26941189349391)) (node (lf 61029271330891) (lf 9396297740) (lf 61029271330891) (lf 61029271330891)) (node (lf 1957999) (lf 666609713483513868) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645553156100) (lf 8855364976076177129488) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3825541145) (lf 7822257249148155150376) (lf 3825541145) (lf 3825541145)) (node (lf 14832804037) (lf 141304022597652) (lf 14832804037) (lf 14832804037)) (node (lf 1153058409375531192) (lf 7453160227091591118868) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10404368998033204142090) (lf 6715425574329711493144) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9371806279240076607646) (lf 7822320306140008218676) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869853) (lf 141302814277674) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 882796790993469478) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79790579942186610048679940) (lf 3293511) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10846928735012546469894) (lf 6862972507520915324956) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 50033081294923) (lf 91270270689318) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899593) (lf 7305550239107557474312) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81605370651179753903570950) (lf 3441021) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1071953480082833550) (lf 7527109338470707314718) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131406606491851) (lf 1157506477624295438) (lf 131406606491851) (lf 131406606491851)) (node (lf 131407411798191) (lf 882782497342308364) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1237015) (lf 6198817661073102192664) (lf 1237015) (lf 1237015)) (node (lf 1414164371881811994) (lf 9372026945722454507560) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 16577716439) (lf 1071945232067444758) (lf 16577716439) (lf 16577716439)) (node (lf 139105067049149) (lf 1107976777730670612) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8043618172539944263826) (lf 7379535382582227583000) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 2105533) (lf 9371900852629469298742) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 17248632906) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 8707755006783841157158) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2885787659) (lf 3457359) (lf 2885787659) (lf 2885787659)) (node (lf 12416524455) (lf 8855274910680699322396) (lf 12416524455) (lf 12416524455)) (node (lf 59928551710789) (lf 88519813185544) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 882780298319052808) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837191354318991) (lf 8043465042451602014224) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16174686383) (lf 8855355976573503766558) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 1044923633766301710) (lf 5436448841) (lf 5436448841)) (node (lf 132507191877809) (lf 6124994650483552600078) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782161559) (lf 6346436649659320827928) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 8855355984270085161004) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 1157552657918656538) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099733975230) (lf 8560199058696801173524) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 85837127663781805736230924) (lf 9371846792941266337816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747322053) (lf 9371927876426256826426) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 1157552660737228868) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 135253084110890) (lf 3490077) (lf 3490077)))) (node (node (node (lf 15944059559941) (lf 3178857) (lf 15944059559941) (lf 15944059559941)) (node (lf 1342104577880973322) (lf 9298140883638609985564) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 114912724033677) (lf 137449759113224) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 7453376393276635529224) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7674638256168252850312) (lf 8043492064049366286352) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107859607) (lf 9372080983420424912926) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698602709) (lf 88520618491924) (lf 14698602709) (lf 14698602709)) (node (lf 140204444672183) (lf 111060204470286) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84122774184073) (lf 7379472332187444281368) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309039) (lf 9371846805035894243374) (lf 4228309039) (lf 4228309039)) (node (lf 1558296054712582170) (lf 1157554857747251238) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3227907) (lf 16510009366) (lf 3227907) (lf 3227907))) (node (node (lf 52228882915343) (lf 9298275989428408090648) (lf 52228882915343) (lf 52228882915343)) (node (lf 13826064583) (lf 8855365009061525962828) (lf 13826064583) (lf 13826064583)) (node (lf 106390194915959185433296928) (lf 141304023007302) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309867) (lf 130855172161606) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p37549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2c1c885a906aa251c4ae81df062a1d9c869c7df075a1e5441349c1876a084c1c785df0bd227044e3843f138533ee04c800a965f0d04444821103062522444c225045225223d4ccfb19fa0f3219ec291052a06840e381f7006a00c401980ad002200b419e80990f520bc409a8333065208e4316824f1f4d1ea609f818d038e4314116823321ae1ea47d390d3049d1ea629183ea867b092421e8299038e07dc0c6813f006a00cc07180ad014a0cf43bcc3b107860bc4108813502760ccc2db8239151e18b42798488867b038c0e380a508b600b40568033006200d409f818d03ee0a543d48193069e092414882990502039c0748223001e00340018001218a08b486b8375076e16f44bc87690b5614c419e81df0fb21f7c222878f0f2a212c4268853113a230c3bc877d0f121cf443f88890f861ffc0a8827b0cea0c64154863d0dad25e64bc8d8d165d0cf61a7800f001a000c7e9833d102a11143cc884b0fae1de40ef88890b5619da86bd0d504220f3449f861510a143561128229127d363e6c78d8b0799433e2ef8212a19735a46b583cc8493071c071800f002209247a58073014a11dc7a3424985220a540d081c703ee04fc01a8031006600b400580731f56433c124825f049d092686790c5219608b4124839921a1433e86790c5219608b4869c39521a1432e6df8dbd07991ea63d490cb07620f0c1788211026a0ccc54647a986821ea41d890c5045a43465478d8d127d433e1788329026943361c58340a197431411689671b1a2c72864c2f104be08e2862c135218a04ea863caa71b1a250a2dec5bd0e8943162b688509a0333fc68083cca187000c13e50bb800641c6221907104f942d631486209b1b08a42b8818890a308a40c447a9844a0e3c10846fb8f5222dc42641a183421bec42848a981861f1441d4851801a3af23f5c35d0a611fa63f487c591561eaa3e0c62d0c411e163a8870c8f0300041f9474f8cbe18822fbc10708d117363b3874e8a631da42d583ad03be208417dc8bd0fb10be63b686d703a70eb445088a31049068637d81f701ce17dc0e980b7038e00d401880330446038c00882f9069e0d7417d81a10aea004407185cd05f6003c0018531014a116c22188a9109514c60048f411f9611a6291850c8343000c0d087d50f0a214422342fb85f602947e584771f9d0bee0398fce85f300440e385cd1b1a000417d800f001a0be440f88210f321e3c43287d903be17b42f985a90b56000423483f3000214c43e04469915220da0e9c1f70df617dc0e380e30022363485a835d03a611a42e6c5cd01563f2c2428fd28b9b0a647e9446980660004120803101d2088c008800d000600043f287e90fd61de43c0878511121eac3e280c302a614ac24a8d8d2176173424e852d0bfe21cc3c7885708d219da85dc4031f9942d6019803103ee42d437d85f7038e039c111800f001a000417c88210f1e1f640ef859f0b5216ac85d82408f8319dc0a98889116a1f0285dc0e30022000c3f287e70ef21df4444884d0cee42ec2228fce8bef00c401980e70446003c006800106b20a2c40288070f1e1e4c41087dd03be17dc17c82fb82a21f143c287eb04850be617c82fb07592176464885ca1831fe485fc8b5111142f685c827aa17701cc052847708f63fc285cd0790ff51bee37d80330546000483c8003193f1fec13d48a98ef2222433b46fb806600c40fb82a3216a0bec17c81c701ce088c071800f001a000414083590df6077c3ec87dd0f1e1e4c4108807075a0a3c3b4876d193e02ac22d867111121de43f282408df707dc018800100660a8c85a82f705f20bec85c81530a560d64007800d0446039c85b82ef0502071c071859f0b4a16a42d582410fca1f9c3bc877d1152213483b86fb0e1e42ec05180730e16402a85dc70b1d9d42e6151803300021f143c287eb048142de40788110f1e1e4441087db075a17dc0ef50b5800208fc0a887eb2167225c3e250b182160852857c3c9076e198415e50ada1260fca855c86f107d42a683e84468eff1dfc00350a780da111c838827e8f1b1e3440050a58ffe428e00387878f121e1a850c23d2106373a84fd06507e542763c687eea1371fbc1fb90998f1a210284bc8b70f51425601587750ee61934327840504a60fcc1209093907e21bc3f65091880a101c1f38de4909f22ac427508f88ee0faa3dec8b50f7942360158242a117040c005508980460aac12250879c56126c6fd5085880e0fca841c7730ede0f141db87050e0e151c1855081a0a21cb208fc1c90026047a83fc10700151e8645a87a0a0fb001c427907b91561dfa83cd041048141de0368444a0eb1bac60b5057a0de111a5a5c7750ee2415c5a55073a0c20f62838c7ff20df21bc429506d8dd6302a835c06b088d41a6223906787ee4196826884ca0c711141ee9061909620b645a882ca0bf38ac82ec7730ede150c382505b80de03d406e505999b2415465450578eea1dc4336866f171d2d2e5a5866916914156037800aa0a7117c1ee5051877e0edc1a0504f80d209fa826c8b710711ff645587fca097151428750498cda19bc6155047804e00ac6985045848a410e3fd9041916e1f9a81fc49b07ed40f66a082a51a4d40ee03482a504fd40e66cf82a51c3140de28b83dca06b00ac122503389ca0b5431a86d6a063186430a83f90861) (ReplayFast.packedGroup 6 0x4fc1e682e105d20b6c4a08957218e02dc4a7874d100607c4878c5bb0b82254475dc6f912b5200e11381e91d751d363b68353001a000c00085c30bce25741c386a321e205443e1877d0fa6067413b828b0e9a439440150f1862a43be1d685cd21d3207c872c8c9118d3aee276861d0ad2041c09c49e3916e1f0a108c02d001e088c0738033006200d40c681f703422ac409f80ad044a0844109839507320e744f18375075e180430186050bca17a449d81ef03e22b6474e8767101e2b5486e8ebb12c202dc4b650dd931a02dc4e84ebb8266049c01682311d6a100c2194eb58016025c1f5480f86960c541d6880f05dd3a764ce80b713e12b664c480b713612b564c380b7134924ee49780b712752ac609f80ad0452060c42886030ada15c42b9821315aa2b64508812d0dee2ac2407c80f117a2082650c31d0a612a6608381368b7b02ac051823b09e601cc3168627219e182c21d42498c4a0fa20d0c1a103ee063409f8035006200cc0748223015a003c008800d049216f41d883b907820f1486c8a99127e252c196825f128a0d540e38e9d1d6a328409e4a9987820ee419783330ef308d411c862b053516f612481a103ee04fc01a8031006603a4111800f0022003401690dd0ef216f4872893f153243ac0838ea9875e0bd254cc22d03ee04fc872894b153225141aa83b707660ebc0e3813d19423b5c754822f0c413aa61d983af0cb60a6a650c52707be25342d481df0fba1e4c42c846d0cce1d144ad866912ae13e432486e88b7b00b40068011001e088c0738033006200d40d08249027e43743bc83b707660ebc0e381f70b7a24fc4a58ca121c20bd40e390e1026e15a44a082311d52098c75d8437087613b420185431da93aee1ac852707be25342d481df0fba1e4c403828f0cce19bc3a2895a9d53250475a82751d760f7c324894d12ae19b48718eb6994300c4016813f21ba07dc019800d0022003c1118035049206843bc85bd127e08b40168031027e43740fb800d0022003c1118033006a09240d087790b7a071c09a8a999d523a8c31683b3075e435414d45bd876a071c09f818310a2153c2b6857102762a3c56a85a5045a2a641ac85bc8ef307dc09f877921ca24fc65090e921d708ec31681071d453286872894b045a25148758ca106de256c37c86f512a225642b490ed8c961c7a875c9451a0f1dc43b9895b0dea25623bcc1c70ef224fc68390e121d33a841798ca199423acc64e825d0799438e32d8696a1c304d475190db8c5a08ea683c22d026a3a823bcc1c7027e21443bc854f0ada15c454c8ad506b216942dec1df0fb61e444318518849306840fb818d027e00d4018803301ce088c056800f0022003401682490b7a0c4c1d883b921b2341c49f832d064e25144a38f370682270279bc35521c1341e1dc83b10666438c1a08a8c8b7b038c0e38009014a028c86e8d0721ca24fc4a583b7075e041c116894505323cdc4a886f90b7a256a79bc4f30ad20f7c86d8f36a1cf08a442886150799341e872893f020e341a872c2290306214409181250ae215cc5588ad50dee2b623bcc2290ef2060a86ec18d015a0894108818d13c6064c86e4d0785c20a5468350e3869e0c4c197833306522a2454590e186ee42de85b82eea16b196c85a50d18cb6188c31047798452214430a856d0ae204ec547834786ce0bc617083cc849306840e381f7031a04fc01a80310066039c07180ad001e0044006802d049202ac0518073068e0ec486c82f11e6a097c11a832f127d0bc63bc82f1165f18ac11d4347838e038c0518073015607dc0c6813f044602b41a38f59165e0ebc868819321ba252c4aa84f30b62433c86fc2f50475434609f8f5903ee06344f1894907160e341288f34965f3d640c690d9165e0d3c0c98f35128224fc4a5895504c6097427985b11a0e0efc867823b06d6256c2d581df0fba1e4c403828f0cce19ac3748956a19f18ac31684889eb308a40c14b2fa1b22cbc1dd83bd077e060c4a0894912960d7c1b284f30476256c315862d0c4e1ba47ac866b12ad0d1e0e381f7031a04fc05690c5068e064c86890dd219e04dc4a5856909e60f7c7d3843b04c624fa86ec3b5015a084c1cc86030bbe17a44288995016e27a2868c18d21b2434486290cf026e252c2b484f307be3e9c86dc263087543661128210868f04fc86282f303ee0634056833d13c6434409f90c505e608c41a350d787be10ea1a3d0cf026e25244a585b7068e13cc1ef848921ab196c31050cf82622144682c5670a15278e1da80ad04260e3c1cc86030bd22144444c9c3016e262a19ec341111208444a48d8d157909260d081f7031a04fc01a8031006602b4007802d067a09241d883c304223cd412f893f151e15c40c249c1951a0ccc4a44249867a0a4414a81f7031a04fc0188033015a00b4124822d21aa435c0c1893f04260e3c2ef8967032625ca124c33d001e004412482390c5a3d1a124c00f04920cf41488295034207dc0c6813f0062039c11180ad00220034016822f13820d3c0c98d0706ea0ed41db81831e6a33ec4f185a903be1f643c788211e8e34141f583e7075a15a48678945062a0c744a38959060e1c6a867c395073209424f1c94d219e278a683cd031a0e0f324e0c295031a00c40738223015a003c006802d165e0dd41da818319f627044a4894d128a)) (q (ReplayFast.packedGroup 6 0x75c17b87d902a21e3c3e188210efa1fec13d827d016e0de44f6831d0759203e15d8263101d29a61118ad91d3a24ec18a8a91070614c44e549a39352269421f89a290c704fc05682250432177c2e1822310c6258c495897306aa075c2cf8a4d8fae1e64433857a90c702b411282190bd617a42f286070c0a180c86c822301c6069c43190dd13be28ac520c767035128ae123830a90c7192c407c403087106a64d789a1152226fa0d3c225036606dc0d382e106c20f320d3c0a321c104b611281a1027e00d401980e701d2088c056800f00220034016812d06260ec41e0832f06660ca419b90d90432180c2ef85e50bd217ac0c2880f0352069c097886314562a4458b8b150e462c4a515cb2116461c8c58f4863961e2c2c3918b0c835300cc0d080ad001e00340d48811849e0aea407c7670ed62d023e9c69f058115463c888ac85df0764108c5ff0fb222f443941a9844606a4108835503ae1f6c3c8881105dd084651580b7144906a658080b7161104b6112813f030621442a786030ada15c42b98567042608640828375071e0e541cc839d042206a409687d310c615443b3876b17f5154652085990aa22e844078bb494832e8c4078bb690c72fcc5cf8bb30ed6203a3e9cbcd0ed62f1c5e48bcb0e4716642a8421186ea084458e8b2d162228a41a7876b0632146686981d6842304ec1ba8211148229345358a6914a61d9c18c822d14620d3413b83ad051620841d5c8bd1009084610881d70fb61f743c8879310c6201c11683ab0b4a14621d5cb59178e2dec13b828a84230d3c1ac822d16a1068609f8035006200cc07380e9044602b40078011000600040c681f7034208441d883b9078643641d58929127e0cb41938335128a251c4ac876b152206743e9877d0f86054c39181ef0b2f165c2da85bb12aa25442a8c5c50aa11c8e11180e7006600c401a81f703420844056813f031a0ec486c83ab127e0cd44ac80010006003c1968945064e251c3b58a91033a1f4c3be87c302a614ac4e08929078a0ee437b86f512a2256c2dd81290e821c8c2874ab187be029a548c377101d1d36094800a87570f0c09f802d065e0ccc19b8a05067b2a3c5448a950ae2061409786f7152108460d081f7031a00d4018803301ce03a4008800d005a2ac41088929127e252c113833d075e0ecc1db874d075607bc2dd85bf0b8225444a6895b045a25041ad8eba87571d3419e83b7076607dc018802d001a004407480e7006600d40c681a115620844494894b127e04cc4a8822d12822cbc4a683ab1d771684883895709f21924374866721e90eae597802d002200c401a800f044603a4019818d03ee06845588211125224fc19e874d045a04cc4a8894d0b422504001800107560d344a4819d07221f4c4ae877d0f86054c2e78550965f07dc018802d006a06340d08ab1042224a419e83af0e9a049c113910490c319843104803844e16fc05081f08e9b0cf41d781f7006200b401a818d03422ac41088929044e25143a690f103dd1d36016800d0022003c11180e901ce00cc0188035031a07dc0d08ab10422252c09f833d128a442c86380b7129e13b41db83b3075e24a4113893f10c225041a98b2f12ae1d3440181f10b7616fc4a8910712992cbe3248b2f0dd1218619e83af03ee00c40168035031a068455882111252089c886895110c207c42e08eba90c307dc0188211005a0044007822301d2039c01a818d03422ac48868951129604fc19e910b218e02dc4a784ed076e24a41138003000207a4050894d0b4244448898339222a25741cf876705ee05443e1877d0fa6067c2e4855112a6158c2f0861c8aa315442ff851910e622f4430511589da0edc1ba83970bce251c30e880f0ade1dac4ac511386ea000c0008949033a0e2c1c887d3128e25743be83150ece1f0c1d68153104e15442e788798f2a21e42ff510b871a442c4a451118b420cf41ba8211005a088c0748031006a06340fb81a11562000c00083ab069625240ce83910fa625743be87c302a615442e7910f8bfe21c43cc88c70e95443619e83af03ee00c40168035031a068455882111252089c2dd812903e20254005510b86ea0e4c1cd894712ba43ce3b3880e867b07dc018802d001a004407480e7006600d40c681a1156208444948227127e43cc1b4833d03de16fc2e0822d129a256c4a0910986b643da19ec1f7006200b4006801101d2039c0198035031a06845588211125243cc1b48227127e02b4093813312a208b44a09101079a0ba44ab833d220e2534882c5bf220a07c2883c5a10cda43d2882c0970015440e30184ce867b00b40188035027e00cc49f892906d208b44a0818d069a0cf2880c7710ee6256c3798958a1fb190c1f550f3805a003400880e901ce00cc0188035031a07dc0d08ab10422252c49f8929128a341c87990fd06920db41b8894112b643dc87d894d0b7e43fc37c8950a1ff0f7c29450fd844e07bc1e685bf0b820b844a6895b12820d5c87b50f383ee00c4016800d002203a40738033006a06340d08ab1042225144a5893f125243cc1a4836d06e225044ad90f7129a13cc87d90fd07c208ea87ec43b0c8608ea87dc56f0ad2256487cc6f712a143de2d3866f21eb0a3c236880910b721ec42d50f38446039c01881f7034200b40198035031a2ac410889451a0e24a4113894b127e) (q (ReplayFast.packedGroup 6 0x68409a8f268a1305344d84347876e0ecc1ba822312762b541aa81d70fb21e3c41083ad062a0c7456c89ab0c961c74183827483eb0d2409681a1006a00c411180ad001e004400681f5129624dc0598203040a02d44c689d105b60d1c28485bd845a25fa284c2db06b2075c3eb8799118e0b0434f86c10b9a277a1a3c13519ea33e47948e9b0c5a0f34136c295047507d61a4812d034200d401880e3015a003c008800d005a16f40fa826d19ea33e47948e9b068e028c055807309060f7c40785db0bc21422407c4ed139a187213bc947016626220fac0e30b7a04fc056826d19ea33e47948e9b068e02ac79284f309060f7c13b861d11120f341af81f50576203c131853d0871222616d825d1e460a8c58742778ac6142a0fac1f5111209dc587d0c7016a263a136c0e3026e09b46498d55154f08b41ef80aa84db038c116826d01563aba136c56909e60f7c21d8d5305e609b41e645bd826a33d467c8e9b0b7a0b84526c29507990d2609681a1027e00d40568011001a00b4114818310a2180c309856d0ae2159c1a48b0f020a2934553800a949b041409d8a69071a06ec0388a4c961f2c3c58bc0090a152c3e09f80e3034e041c8624349805a04fc42885710ada18541148183025a068401a80e3002200341a4810502760d1c4d18011001a293611883e91d850d2642885710ada08a40c180e3015a2934587813b069229a20d3c1a7162b08b40514aa780f22a9a587c8510ace15c42b686150c26180c1148183149a04ec1a381a7014601cc553c401099d29a653480b7016a2a9a534cad301662de21a4c2db0691293642885710ada08a40c180090246083c17090e7052a08bc1f48eb09267159c2b6850a869308a40c182f321cd083e05190db1d61069e758823107d104b60d0813f006a00c401980e7015a003c006802d025a069c1d890d90692083a145c74b21d20eb2107c13f015a08941d882190bbe170c111828b027e02b411283b1043217ac2f485e50c0a180c86c831304460cb4193820f126628040d981b7001524ce1e083b1101d083e1118e9d12762b5456c8355070642da0d3c12d044a04fc0188033015a069c1cc8933041e258405b8a4d12d9083e4998225027e02b41078a4d8bd229321cec5bb0b7e07940f183e51d45083e49981a7073a0e641ca838f076e0ebc0968225034200d401880e70446003c0088ad921ba3a74444876715222b5453486010c06179410781ef13061c240f88127026629ae7cd82311d6929a64998225027e02b4526c34904250bc61788ea7045a029a178c13303c20bc476a4933834e0e3c1ba812d034200c40198223001e0034499892b14d6259a499c1a7073a0e641ca838f07660dd40968225034204fc01a803101ce088c056800f001a24cc5858a4d0bd229a41094a4d873a0e641ca838f076e0dd45264b0b926e26fc535c34f03ae20563eb8799102a0cfa534c02d14d226a4325870694d3038c007800d14d2002c082822d13463a9a534c4ed00220034016807100f226a426784191da929361118ad921ba3a74444893b0ece0d3c0eb87d90f1e20841d68319135629062b790ec935727b405b89989267069c1ce8399072a0e3c1d9812d044a04fc01a803101ce088c056800f002200340168933140217a4109810d1355280652089de939b105c26749cb899e13544e4c6610d8926ae2768135001601c403c8ea3099e10644d4c25104e924ce1118ad9111224ec56a8531862a3cda0d3c13f015a43640d383498346069400541a7827e02b411282190bbe170c09681a1006200cc111800f001a069c145c92b12e6167c52681d8834f04fc0568225043217ac3038603025a00d401881a70ece24c487689de834f0d24006800f01ce00c409f81a1025a069c05690d9044a086430385eb0bd2170c298828a85e308c41f5428b868e088c49982db1d3a24ec0fa8ad906b2075c3eb87d90fba1e643c78793118e208440382f1051524ce071834713460f341798ea08693003400780e7006200d409f81a1025a069c1a480ad044a086430385eb0bd217942ef86030b86088c49990ed145643724d1c071014524ce49989838c961c3438e4933926e275c4ef89bf0b3e0df40ec88638e9643943eb4349815a089410c85eb0bd2179430386030b86088c1af83cd05c20b6c86e8e9d127643b40fa835903ae1f5c3ec87dd0f321e3c3c988c71042201c14582f106922b62178c3830b9a0eb41548319133107d64be80b71305069e09f80ad044a08642f585e50bbe170c09681a1006a00c401980e701d2088c0078011001a00b44318931034e258c495897712e625c41aa89a2834f00c4096813f015a089410c85eb005a0034008800f01d2039c01980350342218c49885e50bbe181c2e190d90446038c0d381f50a620bc2498c7670ed62802298c13f015a089410c85eb0bca0d26382830e85e326a4178834912620dbc2988a91137a26e449989bb06fa3282298c935139226b44e689cb063a0e0c29849a98012028c8754931935224c44d389ab1347167c0eb855304211f0e3cb887c83eb0034008800f01c604b4056813f21b2089410c8607034e00b40738033006200d40d088630bd617a42f285df0c0a180c30081f50446000c0008135038601c403c90e11d46322474f8ea505020b8411783cd06920dbc14b848f07ce268c407893b14d2) (ReplayFast.packedGroup 6 0x1dbc3ba89c8830700b4008800f01d2039c0188035025a04f409081a1044602b44a2818305b6442c431894711120c544ac4889827a089c096803101ce088c007876b152225241b183cd0ee21bd44ad486385b6091c15d42ef8ee643b20c1c945027e088c3f390c7030643ec17745978362002a177c9451a0e13b411381f512a6165c87689590ed60bba2cbc1f512a625144a390ed12b21dac54889490b2e170e1b1822703de14660d581d88307251487d8227128a341c52089590ed613b40fa895303060bbe17785970c390bbe18e876b0b86179c4ae838705de0c4c4a4834b86960a2a189c22706c60e2c1e642ef870e0c743b582e105d225044ab83530d4643ba0fac4ed044e17841fc861d087210cc2dd85bf21f9060e4a28d07148225643b589471522252487c84ed044e16ec30e85e70e1204a41b1818303b306bc00541838b76089c0f88f9b00160f8c04a823a8243089c09f818310a204bc0908d04834f0e4c515413d825a068401a80310066039c111800f001a04f418981a703ea25a45478a29065e0cdc1018b0703b22cb20fac313065a0ccc19a89a1129624dc0fa89da834f04f41e083b1062604b40d080310066039c11180ad001e00340d382ef127e24ac0598203016a25844b688530a320d544b183251021214e27683c507821d9c3b5876d12f625dc4ba86c10efb191437342ef862602b41978329066e0bbc1e083b110210dfe313823885df088c17780b304062c0451281d916050bbe5028a89152a2a2c54383550ed60dfc28c41a7827a0f041d88313025a068401880e7015a003c006832d064e0ccc19a81a705dd14c605683c10762069a177c22304ee0bbc059837f125225140ec895885df250c4978987133207d610181d986aa1dac28c41c1816e02d44a141a784be0aea09ec12d034204fc01a8031006603a4111800f001a00b40d3813d12d22a3c5148851040a153c2b6857316522cb42d2876b05dd04f60d3812d034204fc018803301ce03a411180e3015a003c008800d005a363449f892b0166080c10280b512c225b409e81c103b2322c7518c870c5a08e411b834706ce0b640df838d079907660068011001e00b409f8d8d127e24ac4b681c109da01c405281d912c607d41da83b7071a0e4c0df89650bb616c40a6861d0ac625c20fac9a305b208cc50082c083b324ac007800d03b20e341c989670a6225920ecc9a305b201c40528853021a06ea0e0ccf519f23ca467b862d047208dc1a382d906ce25cc1e6859f07360764431897a827b13b409f8d8d125624fc09e8eaf020a07d409b8569135201e44d5896b0b5207643ee879310b211b433381c108760bcc313877c8383041409b81f507c61df41de83bf03811df611b82d9053504f609f8d8d0efa04f4407c10506911df627683b5076e0e4c4b2814d12e2158c2f083f90c3a10e421984cf0c4a149c847413d827e3634495813d0efa259c1a781d70fba1e4c4038107027e3634495813d0efa259c1a784ed026e002c039880f12be02ac14783df0b6e199c244480f85b2148c444477d86be0d02107c3df086504f609a813d0012083c05282d907be22221a4c0710015069e0d380e3001e00343be8349101d2c2e2ed861c86930d240d38105026e003400889a900e2148c761480f845a203a3f3c7e7073d203e4d18ea083830d7c1a381bf838200240df434789da176c1a3880f0c3a112456cc56907d52b562ec861c94031afc31046e98eea13e437449cd994632941e649ab87be16dc24549a9820a002a4c4c6430c4124ee3ba86e88efb069c086877c90a7116c140800f00220ce41b08d012176214c1e68d1308ee342a429cd0908ee34423f3c0b7016a431a3bec349034e003c00681f5001601c475043478b5e16c41f543158ee629020fac1050269069e1a4812d034204fc01a803101ce088c071800f002200340fa8009068e252c0598203131a0c540d3812b0ef90c5616d8009041e1e044d48781134224dc18a813c8f030e6c1c6839314010c561aa81d70fb21e3c41082db111228ac29389af062a1fac1d689dd0eca1db41b787450d1227621a3c1f500120684071800f001a0d1c4c4877d962a3a6a1cfc94f0166263a1a3c9cd076e0ed40fa8009069204b40d08035006200cc07380e3015a003c008800d005a000c000820f050226247948e9b19ee0a640528f2508b613cc23b84831e5a214c1a38495101e1e0422186030bce10e4426839f04c61df417b8f230fce0a8c11f48538062039c111800f00060a7413d87ff0f12214c22180b5221625121a3c375044624ec56a834706aa075c2b787d913561e3c18e8a4d90420eb24e6c1f500120684071800d139a08b40518eae939b07d400481a101c6003c008800d041e0b844c489a999ea33e45268e9a9313041c0fa48899aaa3ac46a98a4c83eb0d2409681a1006a00c4111800f001a07d41ba8889129602cc4c6838d161522260d0800f1e4e22240fa83490342038c006802d13123abc27681370ad20edc1da8aa7086608b41fc80ab0b6e18742ed850e93130d2444481f5034200340168eaf026e15a41db83b501c62a9c11680ab09e616dc30e84330a7a100a400c6cf0d551e062768f31076e0ecc20c84c51e5e1ba479982a90d9e265a1cfc495001e0044794802d07660e7c4d483390832430c795880121321e02444c00f0692)))) (q (q (ReplayFast.packedGroup 6 0xb40d0812d027a04841e2812f030624fc4b480b30406081405a896112da214c0c2896f063a158c2b7897112ee05344b283250dee258a0c2c4ed078a089c2dd85690c3a179c2f0897b12e205344b2832b064a25dc4b1834b12ce14641dc90cc830714c4193812f015a070413b839f030602cc0a6898d1326158c18a4183825e0c9c13b8335065a088c4a5894512b21dac54889c121f207041cf84ed064e0cd41e282270b7615a430e81f50bce1c242e1812903b216ec19683b9044e07c47cd83e3047602543a6412f844e04fc197833306520cdc0c180b503522c1c5888b2d029a2cac2b38185025e1bdc59441a9866e0ca4199832f078a089c09f8571030a04bc0d482f106a62c3459d86f716710bc60a68b0516261bdc58c41a9966e2c2437b8b3283070cdc199832f044e04fc19e4121827a04b409f8035006200cc074822301c6003c008800d005a060c090893f12d202cc05a896112da06a417887710ee625e44bb83750de625ba1bac77512ea04cc6458d0b0c5a0f7c11b896b053219a468c42f185e20dd44b7831d0c16158c4b88723132e25ca1bac36909da089c2dd8569026618740f781f30bc201c44b8814d12ca0e4c1e682d9014e0f7c21d8627046d06a609f896303521dc43b989790dea25da0d4c96312d20bc40d4896f063a15bc37b897686c71a34310431d92de13b418e835312e61c8c4b841a992d215a40d442f18ed60bc44bb435389da089c2f083f90c3a10e421985bf0c4a0faa178c4ed0ece1db44bd89750d820b7c3be41a992d213b411385bb0c3a17844b8814d12ca0e4c0d483cd05b208d20e2c071014d06a61b68234830704f4113812d034204fc01a803101ce03a411180e3001e0044006802d0242060c4a580b30406081405a898d13a20b6c0d4836906a60f340e2839b0726153c30589df135e05344ea856113a626944eb89870b2e158417843538ee21dcc4ee89db06a604cc37989d286a71dd44ec877113ba322c67c8d0b045a01c44bf80a70cd6121468c41c586d20b6c11383cd071a0e4c4d7814d13aa17844df8227038a274c178839d0c3a13bc27589d9139e16f41a6910685e308c41f48f8a838b0da409982f483530b6c11389a10f0206a41e687710ee6277437a89da83530d8c1b889dd0ed2069c0d44183805a0034008800f01d2039c0188035025a04f40908227034204fc111818306d20bc41018205038a153c30586150ac615bc2b4835305b60f341cd83930b420dd44fc89a5132e27d21bac39b072624c44cb838286a702cc1118993133226443b58723132e26520e2c0b5040a080c11180e3015a0dd40e287710ee614243f3835313da27bc37989e48fcf218c3b9898a8b4326cc0a689f28a1304cc6458cf91a1608b40388ab0838b0b6c1b48227079a0e6c1c990ed126207141a989f1136227b418c899f13ca155c4d289e90b6a176430e84f309f227844f585a10bfe21c443988750f321e3c3c888c710ae22b42e6888908d907161b4822705b60f341cd838d072643b4498850909da0c740e2838313ee27e44f989f50aae26921c1c14d13661c8c4db41c586d2089c2dd813303de07cc038810d03890dd6059813f044602b43f38315132624dc4c883750ee21dcc4cd86f313310dd6276831d132a1c8c3b590ed13310bc611180e3015a25f44ce886306ea253c1a982ef1316254c4ac876b09da0b6c1b48227079a0c741cd89550e121c8c178895086eb218c4a383750eca1dbc3b887730eea25744ad895912ae174c1c183190d4217344638799103e0eb41ad895e86eb0b6c1b48227079a0dd41cd895d0ba6260c8768959133e25442ab894d134a25542da8ad4934b1d9c2cc910e933f0da411385bb026607bc0f980710a02002a4c1c369044e0b6c1e6839b12ba1d9c431895313061c2417889510e4625542da89870b2e0da41138a6b03e125362e9876709e613e44a689570b421a842ff85cd21ca21c2178c369044e16ec09981ef03e63d6c03883df05e125f611180ad0fce25f44cec60b0ac615bc2b4895312b225443b5872312aa265e285898786d2089c09381ad03dd25f6276831512a60bbc4ac876b126e2544391895522020c724afc22d128124de1b482270b7604cc0f781f3125f01c4495c10d00150c76113897c830700b40068011001e03a40738031006a04b409e8121034204fc11180ad0306080c10280b5063a24bc2b1856f0ad224ac0d3893713ee1bdc4f94937829a26e437b89b28a13279c4318508925f0b6c497893705de0d4c431822712be26d44fb876b152227141b1838d13160f324afc14d1372257c4c3898b8ede1c2468e8d6503c232da4c3c227079a0e6c1c689bd069626b24bec5b51615257e1b886f5137524de16d822710c626c449b82ef13da1dac54889c306c60f343b886f513dd24de1cd838d13e243cc4e1492f934a0d4c495c9a7029a267c431c39310c50d4e27685e107f210e426a864314010c76059813f0fce261c18e856f0ad2266437b8990863b13b405982050406088c05682ef13321dac18a8993029a09dc1a9831d0ee21bd44cd431d844e0c7430e43538b6a16ec4ca872313210c762a9831d0ed6179c4ce834b13160c4c17082e912fa265c1a983ad103e208441187990f1e1e444638805115a173414788898d9e1c521a5c31d0ed60d2a18ac4ed0bc20fe40fa84cf09aa) (ReplayFast.packedGroup 6 0xb04037800b02560bd23c0c61907960f2405580a900de03fa369c55f02f91a7631387750ee6098c32746998ede1dc460987730dd6304232bc7d9117a1f222d0c7931141165e048800a8a131a7430f869887070f241df800b045a014c048829a86eb09cc32a420798d6319c2038c7281971dd43b987710ede1d9430a860f178a2f045e180cb177213942ad86310b2e0dd44de82210646081c5a782d10cd61b6444f87910f96210c1c1817d073a104a1c1c38300fa1dbc1ba89bd01962ee430c83cb079200b401c810112250e0e3b787751782032c5dc84e50ee62f0c3188771178a081c5a7866b0eca0b4436c889d0f1e20141ad828e840f1dbc3ba8bc10ee62f0c0658bb90c620e0c3b88bc50dea2e641038bbb0cd238543ba8773046608b432b439d879e1e6a103c76f0ee62f0c1ba89bd064608840658bb90ab61dd45e084e5073a142403e80a1013e294448982d70f021ecc3da87b70f1e1e443c987d90f96209443b820702f514261ce876f0ee62f0c3b88bc50dea2e641ba89bd06461dd45e080cb177218c42ad84e5070618643078493079e08b42098b1b10920b5424fc25b0f2e1fda1cec76f06ea26f40658bb9005a00e4391891286eb165c3b7877317861dc45e283c5077e1bd45cc813105e90cf6139823681971dbc3b98bc30ee22f141ba8619093e00b430a80cb087218bc28483cf0ede1dd45e086d3177613843b88bc50cd2169c3b98bc30eca0cf403e846d10ae1e3c44e86d905a20b545a787951635032e28483cf07061dbc3ba8bc10ee22f143698bbb0cd2310c27085a7093e00b43b98bc30eca0f241e283b7083238543198b1b04ea094419e807d106611b43e988570f1e1ecc439889d0bfe032c48982d70b4203ba065c76f0c320f2c1e480ff019e032c1ce433d8ede1b4c5dd849f005a18641e583c9067914263b786d31776127c016861907960f24284833d82020cf448945099262127c01686150c3210cc41985089263127c01686150c3210cc3b7877517821dc45e286d3177619a41c183cb078a34640c589bd02e234f4085854502d120ce3b7877517821dc45e286d3177619a424f802d070618641e583c9001201c403780351ac203fc6728abb122607dc05a8d3d177a0fe40b645098ede1dc45e287731786002c09585088fdf042400547e780e6002a369c3830ede1dcc5e18771178a186430a860f0fde122424980730da62efc37a8529173204ac00547d3893e00b43b78773178618541e583c50abe26f40c5812500151b4e3b8876f178a1dcc3798bc2893f0e0c3b7877317861dd45e08771178a1b4c3198b1b093e31dc3358b4f0f2b08b4284449f8ede1dd45e0877317861b4c3198b1b0c5e0e0c3b88bc50eca1f9c026804b137a244c110855f09d21f4c5dd85a70cd20cf403e80f30f661edc3dc878f0f261e5442b8877114a11b423585ff0daa0f3c24f8bbd20621c24712433d8ede1dd45e08771178a19a41c183c9077e32c4042833c8fa71dbc3ba8bc10ee62f0c36986331636012c489804d137a20cc3f383830c32183c3e984930fdf0f7c2cb47d38ede1dd45e084e90ee62f0c2af82210c1e0f2c1df807d01e61ecc3da87b70f1e1e443c987d90f96209443b817d02f6043c1038a51012e24ac0f74207827e1dc43b78bc50eca181c1e583b70b560d742ff81dd075a081c0c6821515751b4e1c1876f0eea2f043b88bc50c32183c369866b0cd22d3c5dd85970fa6124c03e809f0142244c528822305ae16ac1ae87810f661e3c3ec87d18fa2077a3c0c07d013e244c11187808da71dbc3b98bc3070631dc4198e15084a10bc3ba8bc10fce1b4c44f87910fe21fbc2af89bd009a096c58d48c787ea22261ed8853905a20da419c32106462c6c02689bc8fdf0e0c63b8e15084a10bc3b7877517821f9c369889f0f2222b43b98bc30eca1c52369c3830ede1dd45e087650c32183c30386d90da6138426d84e90d3e2eec5de8913092603d426a47e785aa0b5c58d804b12251f4e1c1876f0eea2f043b88bc507be2eec3348c77085e38523e8c6150c1e1e6e08785288f0313a4079477d85ae13a436c474d917a22ea391c61907960f2404f81008d1b1dcc3ba864e8b8721bc4194383870616f631586208b431b5405687d28b2f1dc43b78bc50ee60dd45e1454f8f2e1f42298c3bf078a0bd21c1c76f0ee62f0c3b88bc50706142637a8b9887070e0c32e861f0ede1dcc5e1877517821dc45e286190de62efc28489ab0d3a08b458d864f0c66370a284c76f0ee62f0c3ba8bc1177219341f1c6311b850e765de85d515750e0e1c1810f0c3e01f4333876f0ee62f0c3ba8bc10ee22f1414c8b4f04760b441ad828f100e1e4c3ee86f3177e04c409989bd14a208842d581de8707187c3b7877317861dd43b88bc50c2a183c14c869d090a14a41bac6f3177d0d4e30783cb077e07cc08281f086970984127433d85362d3a18ec06708850c566d18e23054a35fa178c7750ee2196434942778ee61dbc382420f800e01143bb81f5916a1e6a0ecc7ef21320fd20d4c545080506860868075001506163b785e70c39060e2da81b103e10536323871e827b167c2e280e8825f04bc1a8834d147504be517835b14c504b63b585530b8a17fa090c4f3041d03a610881de81cf181c3b789ca806b0edc3038216806700d4018803301ce03a4111800f0022)) (q (ReplayFast.packedGroup 6 0x1dc461a85ab043e1e043c787d90ee630cc37a8bab0f26258c04186990f2a307c30a879121ad1e4e3ba876f0f2a307c30c83c9079600d4080892310ae1f643b88c350b56185430783c5021e1e4c0c5852913fa0f3c1ef86990106138c2368913189608b401b8b3e8f271dbc3ba83cb078a1854087818b13fa044c5d58619079200d4080892317f224c43c987d1845a02045b747c98ede1dd430c83c9079600d408089230c2a0f140c58c53007227f23cac76f0eea1dc461a87730de630ca3c9c76f0eea18641e483cb006a04044918771186a0d742d5821f0c2a0f140ef8c4b021e00e40c589fc8f231a743b787750c320f241e580350202248c3c883df0d32020c8508c968f23189c3b787750c320f241e580350202248c3c0878f0fb21dc461a835d0b561dcc619864f0f2202045b7822d04111e4610f87d08f031dc43b78775186a0d7410f80350ee630cc30c86150c1e0f2c1e487c9132e2eac4bc89fd0abe0c8c0bd8179005a043c08a8101183e248c01b8039167e2fe41168b6f010214a416783cf07be1a6427190f689b325f40c340358ee21dbc3ba8c350ee630cc01a82098dea2eaa076c2210b56044c4b140cb831e2f8201ac0350d3a032c1e283bf04120bd431680ed046d0b363e6825791461fca104c0cb0412186430a843b005a095a163c22112b1095e3b7877501962cfc01a823d0ee630cc4bc89fd0646157c11083c5077e0bd4087817d0f9a03b43c98b6f0fe60b3412b420992f2015449840ed8eea1dbc3b98c330ee230d41198621063200d43ba876f049a043c59f8773186625e44fe83230abe01f4095879500161afc04880991832248c34c84d9006e0b4c4ca40cb8ede1dd40768afb006a1dcc619897913fa0c8c2af82210ee230d43b28531021e08b45b7835b019604fc081817902ca1f2c12387911722208c1c282c70759032e3b78775045a00d4130869d0a621dc461a87731866032c18c87710ede1dd461a8b6f06b6043c0768afb12f227f4110807d0ee630cc095813300162a0c3c080930b56077c1ef89230fb22fe416788bd0411032e3b7877516de186430a83c5076e10ec5fc820708020ffc0658543061d2646084834881971dc43b78775186a0d6c0768afb006a1dcc619897913fa0c8c2af82210eca032c12881430702254c49182cf00720eb40bd8823131b22bc3e549538c320f2c1e480cf01fd03b63c480ed001520fe41183ac8f130f2c037895281db043430383cb076e42c201ac0ed006a042c00540358eea1dc43b783cb07920edc0378071131a0aec01a8b9115f602cc491809301221a6428489131b461e246bf40ed8ede1dd44bc89fd078a0efc076883f131a002c4c882f50eea1dbc5d589978ee21dbc3ba8c350ee61bd461949918eea1dbc30383cb078a0edc0828990931b01bc8508cca907f03b43b7877512f227f430383cb078a0edc0568219131903b641f80ec93071894326483f9a461dd43b78d270f12330c41f8b91207a1324364483f9a46349c3c48cc30ede1dd41e483c5076e0af426483ff0d861964857883f0832106c69c827518ae095459f483f9a6a34f430c860f1a5a122422f86988f131dd43b783c9076e02b415182bb172103b669187750ede0f241db80ed19860aec4cb8d2681db348c698904712f2266c14e8983015a1dbc3b98775186625e44fe83230abe088403e802d01ea05ec491804f00a21f2c12984050f2209043da87ed01da1e2426e883f07e5260e1db83c9057a0a746918d310eea1dbc4c18627212a12544cc86c29337348c3b78775172240f436289998cbe35224cbc2a31721039e3ba876f0c32039c3644995844205f407989938f9622bc3da4991842a263657d81430616032a4c5cc1f02662eaa4c1c6190c2a0f241e28275087224c24bfc6270c9925e64bc897d8ee21dbc3ba8c350ee630cc37986f5183e04c45d5497b8552360a409c8c9102525e63b787750ee230d43b98c33078a0efc410c6f505ea2eaa18cc6f3183d08263ba876f0ee230d42d584e70eca156c10f88730bfe174461288210f660d7430a83c501e603bc0168039041227f41d688510632057c0654211843e06442e5821103b925de43d87ce92eb40e46bd49739aea365c1528df892e3364c6f182a51ae125be03b800a929718d44a5496d8eea1dbc15b86c492d7103424d8c6e92d337c4701849b1c31259e291824892cb057c428496386ba077a49bc1070a15081e49b82071bae10346ef48058c6620124b0c5ff12bf1f2c457887492bb1e4c3db489f8372002a321c62907d50f463b8876f0ee630dc610855709c21d9430c86151bc20f445fe8431086618bc4ae864316860b5419086d9113e1e44456871492bb1dc43b78773186e308437b8bad04e608dc3ba8773045a193a4acc17d0cae077a068c3cb04a20594068895892b70f2c201816701a625660d2803492a31dcc3b7895092af1dcc3b7870692a701c401a49518a961c1249fc17f020605a249bc207081e24da489c7750ee21dbc489893f186925366f2845f1c1d252e01d8c72928b1dc43b78773186e1dd461a86190c2a10ec5fe8631007231ca49fc66d16e5244e3ba876f122524de2048df092631dd43b986550ede30cc4fe8b3f17f218dc01e8c72922719a43378b6e906710bc1f347978f2e1eea402c03718e51f4e0fb8ce08f2b0f241e283bf076e) (q (ReplayFast.packedGroup 6 0xdd421782d5005a1dc43b78773186e0f2c30c83c901fa012c0248b4314060c84110855f013a023c61083d116e6026c542811502fa1f3c43d88678fea096a1e8c76f0ee2304c01a8775050219b428483d0811f1dbc3b8809d18261dcc61b855f00fa18543078529021e041c005808f01222a145b985a906b20b1a04ec7710ede1dcc61b855f00fa18543078093013e02740058b73150a0d642fc8c21020e14a22fcc1150b4a0b1a26dc02d0ee21dbc3b98c37006a0f2c30c86150c1e0f242fc85f509d213844938c1301fa012c024809f013a01f45a18a0316e62a141908359058e04544914375808e0b5401a87710ede1d941e586190c2a181c1e48ce1086237c449883750dae13a426d84e1124e307460980fd08ee133a1bac04705aa00b43b8876f0ee630dc45088a7114620ac3fb8375140601345a188458642096a1bac8b10ee21dbc3b98c370eca0c8c2af871485ab00d43b8876f05aa0b5c5a1804b124d011e01687710ede1dcc61b80350eca2ff4272855b108a219c501817f06ea33846f88d171216104c423887b114a24c436b903305ae2d0c023892692631dc43b786190c0e1a7c25284d51839242e3b8876f0c2a183c1e78517121523c630c860707920edc47848b3975a1bdc61048678ee21dbc3b98c370eca0c8c5fe855b005a211409f822102f61f3c43d88b30e2921163b8876f17fa00b41e58607076e086457f886714060dd467088451a710dd63ba877306e92116102884490cf0f2c3ba87730c2a0f140c3837510cd22b605982bb172d219e3b8876f0c0e0edc1e5821915fe18646708df11a7207dc6af8105001601e44334845843a1dc43b78773186e156c01a863109ca1d9430a860f06461c5445688b1116622bc451887b10ea21143e785ff082605f428a83cf1247043c485c529184123c626a82c310ad22ee1618b9690cf380c267849d1839215e3b8876f183a00d45cb86a50ee21dbc60e8775172e1b2405b8ce8904721ec3dc482185ae13a407741498ee21dbc1e283b7029120164028b428fa71dc43b7878900e201bc57f87d31abd1f8623384931825082e1908323168601345014149861e05245e241d7844602d42ea80ef0f621edc46488a30fc21f7410583a103ad1fce4a58bfc8fdf15140b342098eea1dc410486988fbf00d43b8876f0cd6020454247d988360f9a0a4c7710ede052461447d790f61f7a3e8c41b00a905260a48d448a6314c45408a650332288a298c531159e06445ef4799995e357c0e48d168f2b0f7c249478f8216412a065c7710ede032a3c0c7710ede183c30385950cb61cb2398c0770c32183c1e583c9091e1a6418c8913020203247038cb107fe118420d8de086331dd43b886990a12244c18c41d383a61b62298c193031e2bd226cc7750ede1b0a18cc76f07920efc658829b063223c4044890a8633020c0428a3c81af106c02840cb8cb61cc2062c1f100ea0d4c0054035877e00d430783cb0ede1dd40628a8303e61dc461a877318661bcc37a898a818b00d43b8876f0eea30d43b98c330c320f2c1e483c5077e0edc062813f01960404873892313fa035c34c8083189600dc59f86f5175608b4104c509122632c206bc76f0ee61dd461983c9076e0efc1e280c5027e032c87389fd0c320f2c01a81011246035c3b88c350de61bd460f8bab13562fe449880390fa2312a065c76f0eea00b43ca8c1f041227f43b88c350b560d7426c87731866157c19183190226032c5d54319843e0c62104c0c5027e1dc43b78775186a1dcc619861507960f140c3813104111366062813f0eea1dbc30a860707960f141db818d042a2bec0c88c2d0a6213622bfc557043e0c8c08a831982fa195c0ed40d786321dd43b780d70b1e30b22bec0b519c9035e3ba876f0afa031409f86070b8e30641db83cb0b962bec10c8771186a16ac18c818d087a17c405680cd1246035c5c882c90f021e64433857e8f03031409f87710ede1dd461a835d0b56087c1e483c5077e0edc3d887d701e2076c016817121ce27f22bec319031a10f43b8876f0eea30d41ae85ab043e1dcc61983c5077e15f443387990fae076c08788208633031409f87750ee21dbc30383cb076e085457d8319185a06446b386630e550c66062813f0ede1dd430a83cb078a0c6426cc4d913f90c663b787750ee630cc3b88c35063214c63b78775076e181c062813f0796085457d814509fe3092062c7810f1e22ec3b8876f0eea30d41ae85ab0eca0314333873c818b03143b8876f0eea30d401a877318661864307853109260f7c18c45318d3214c434c803507920efc3ec8cb08a6300d43ba876f07920efc04485308fb30a6c48947c98c5a0faa062c7710ede1dd461a87731866031418c47938c5a0fa23c8c6670c32183c1e483bf00f20a6c24789130d3103163b8876f0eea30d43b98c33018a0822298c29b16dd04ae03a87ee818b0314065c10f0a6103163c887810f1e1f643b8876f0eea30d41ae85ab043e00d43b98c330c320f2c1e483bf076e258c0ed818d0dea2eac3c9892301fa14c4095800b018a0d040658afa8f271dd43b780e301022dbc11680528f231e043c787d90ee21dbc3ba8c350b56087c01a8773186618641e583c90202248c3ca8c1f0dea2eac3c9896301022dbc116879117f224c409887c88f2300d43b787750c320f241e581011246) (ReplayFast.packedGroup 6 0x40c005803509d20b5c02387650c0e0f141db82750c5e106436c86d701361a7c41082c3172e215c15584d300e6325a102c09d0ede1dc430c83c90796012407f892704460754087804707da185430383c5076e062410c8a0315fe00e401b8bfd16860b341fc8c1d10ae02d41028cc2859b1dc43b78773186e157c1918c29028a17440bc87c711922194299409d8092011c3b8876f0ee630dc1e58615078a0b340c48a030abe0c8c04e42cd8a8a09dc63e409d806a1dbc3b8861907920f2c02480ff124e13a416b822303aa043c3b98c37076e05bc0be89950f9e21ec45282cd0c5e18c4319894517fa2d0c04e869f0582313c3b78771172e0aa463042cd806a1dbc3b8861907920f2c02480ff124e13a416b80470eca31cc36c83d10832026a024c1d5021e1dc43b78773186e00d401684e505aa136c02580491686280c3198321108a08842af82cd02f9136e3b7877109ca1dcc61b80350da618cc5a1804d140609844938223008e106c26d82d5005a0754087876507920edc389871102fa26543e787cb10f622bc45287b501e2026c36a869f05862e5c15582a91ad5026e03e87710ede186430786670136124c542808318251b4e3b78771124e088c27280470836136c16a802d03aa043c3b98c37006a1d943cc869f0dae228445388a310561f343fb88451686013450183230da51e6602384e5084a0f241db879904c20b0412647999c3233843b8876f07920edc3e98d7a89cb00b402383ed0ee21dbc3b98c37006a1d941e483b717fa1394318855b0822211c43d88a507a233843cc892700a60b5c13086d71af61a7c3e9c2ab11751e661e58619079203f43c8c0470802011c1e880350ee21dbc3b98c3717fa18c40ea81070a8a002c3e98d3887a31dd43b9897e83ab011c3b8876f079618641e483c5077e075449380ff01fa1f7c1e8862d07ce027c86f41d5808e07543ef87710ede0efc30783cb03aa1fcc0f98a85005a00d427480e3008e0fb43b98c370eca18541e28bfd00a2014c318855b030e09cc3cc84110212211c005887b0f2222943be47f3805a00d427482d70446011c1f687710ede1dcc61b807d01e61eec41588490fe62ff4318855b08211fce02387df88360f46101890b20ba37920eac04707a20754101468d984215f637b81d68407417468e41d58ee21dbc03e857d17fa0f2c1e286150316280c07180470ee630dc01a860f03aa2a1408a8c210a52106410188048afb1dbc3b883cb078a18540c58a030ee630dc01a80390fbe242c62943d18ede1dc41e583c50c2a062c50180350c1e0efc0f983d1150a04540898c21175a14a4316857d0102020c5b98c13045a0f7c5a1868d0fe515f61e787710ede1dcc61b803518961f7c01b8bfd16860f7c116820883af0bd45d640478ede1dc430c83c90796011c07f89270c2a0edc0eb84390d3a23c415d80e683af075c3b787710c320f241e5804701fe249c3b98c37006a2ff4318857d19c231cc0728cae8afb15f4458c62d0eea1dcc326457d8ede1dc430c80470eea1dcc30a843317fa25fc10343d19916314c0728cbe83af1dc43b783cb0c0e0edc0eb857d15fd075e1e881d706eb01cc83f41d787a2043c3b8876f06ea2a1403e80350c320f241e5804701fe249c27482d70eea183c30384cf183a02d40eb8cdd031a06440c78c2f17c6165466c849b0e521b0c67447e188ee01cc05243d18ee21dbc1ba8a8500fa18641e483cb008e03fc4938773186e00d430a83c50316280c1e883cf0fbe2ff421c86250fc200dc5a18203197e343c05980b5212a1a7467e47e1808e1dbc3b8861907920f2c07f892706ea2a141e88615006a1dcc61b807d078a062c50183cf0fbe2ff421c86250eea314c101864e8fbf157c27482d7044618c401c80f308261eec415884887a31dbc3b883cb078a18540c58a030c32183c219852917fa308401c811518a50dd63b8876f07a21f7c57f837500151f7e1e58607076e15f610c8991042d0f4608383cb0c1e0efc08681ee86eb1dbc3b8861907920f2c02380ff124e00d43ba860700e6025404b84cf16e614246098c1d0cda15f2102c14314562f120eac3cb0c1e0efc0878204808f1dc43b78773186e00d41e586190c2a183c1df802d008e18bc318863317fa2d0c16a8431009a012c501892704420c8c2af84e906ea03cc4ca87b90f761edc087887b1056228c413887d0f9a05ec0ea8203040b24bc0f742038ee21dbc5428115022630845538bac83ab1dc43b78607076e0f2c09f821915fe043c3b2860f077e32140f98203040a2a141d681d50bfd0dd63b78771006a1dcc61b80470c622ff43198b430096249c0268a030c321854317843105aa00b41e5860f077e01f413088f10d3e027408781f3150a02040898b73041708b45d6409d80fa00d427487710ede1dcc61b8a030abe0c8c110876502fa1f3c43d88a50daa026c54287df01062dcc609822d07be22ca04dc3cb0c1e0efc1a981f10f22002a047ca8502262eb2023c7710ede1dcc61b80470416011c16a8375085e136c3b78771011e249c111802d013621ec3dc80f101e60274453882b0fee096c1398b42813b01f401a87710ede1d9430c860f0dae1b6449886670fc2375a04dc76f0ee2023c493804706ea10bc26d82d5005a1dcc61b80350eca1fd445286d70d3e23c411e826b16860c8412c408f808e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf20adc625106505260af8329009904f631483e6825b158c2f084ed0c39034632c86ca818b088c04185a903bd027610f83590102077a047c3230abe17fc4af8178809b159c0c34047809a0344023806f20fd01363078619011e0134249848b0cba011c03b809d005a1dc43b783bf076e002c1a98a85018a0d043968dd281a31dc43b78615011e183c2948c210ee630dc1e283bf0af9031604787710ede1dcc61b83cb0c2a183c1e283bf031a042408281870a520bd45018c21175a16941aa857e809b011c3b8876f0796183c1e483bf1826013414d8b73041202240628a84809b00d43b787711826138404e8773186e1dd41e483b70cce1424315869305e21974026892701a2012c139826117fa0af43188975172d045e70c82a51af5034604787710ede1dcc61b80350eea2d0c32786330259013604e802d008e02b43b8876f0ee630dc01a87650796183c1df822305ae03c43dc87b710f6228c45287cd0efa18c43198bfd168601341168a03175a0c8c2af817d021e044c0f98a84813b023c3b8876f0ee630dc01a87750796186430a83c9077e0404493809d1826045c14d80d10c5610ec3498bfd0cba18c4096ce031bbe118465741178ede1dc46098b73010a0822068c62f0ede1dc404e8c130c320f241e58101124e088c0478047015a00d43ba8765076e199c311877d0d260bc4452869d0cba21ec15e87b9172e20844b884611b3635e41528e0a813b18641e483cb0202023c02386150c1e0edc245849300ee197404e84bd01ba136415e83ff0d3a10ea04ec76f0ee2186404787730eea18542198bfd0c561934103408f808e02b43b8876f006a1dd43b987650796186430a860f07920f141df808f0c5e012404e806f00ea01dc0f88a85043e045c080892705ae13a409e86670efa229443d87b901e220840418c13025a03440c58a03007204545fe8121184104b63b787710c1e011c04e8075077e0f2c03781f1150a18641e487730eea023c03b81170202249c01a821f015a1d94317813d0cce1df4452887b0f7220840408b730106304c00480490c4a1854096864f024208b409d413d8c32183c1e483bf0536123c18c412d92ce023a08bc625085e1932068c047013a01bc64587710ede183c03a83bf079607c4542808f00921dcc61b86190c2a0f241e281010316314c4938a03006e00e4041808116862ff46098b73024208b4459409d813a002a065c1d904850276083808f0ee21dbc3b98c37079618541e283bf013a10bc0c58a030d1a1404085827702910276458808f808e02b43b8876f0ee630dc01a86190c2a0f141df808f013a30842ab8dc30c6218cc5fe8b430872012c026802d05aa249c501822309d203c419187b711461f340be810f022e075a04ecdc3013a023c02380ad0ee21dbc3b98c37006a186430a86310c662ff45a1843907be012c01682d51826002c49384e1044603c43dd882b10fa14042818c29185e166c096409d811e011c05687710ede1dcc61b80350796186430a860f077e01bc03a81f1150a087c6e186310c662ff45a18439009600b416a804d124e280c27483230abe03c43db88a30f9a05f408a811318420b0c5d6409b87ca0fa4314848e811f023c01a87710ede1dcc61b83e317f9023e02387710ede1dcc61b80350796183c1e483bf076e106c6e186331686023c82a800b00ea01dc0f883411ba6026c14d873081371e04065408f821a00241e287710ede0f2c30a8607076e023c0878103042a062457f8a03043a026c695408f8ee21dbc1e586150c1e0f141df818b040607bc17a808f1405026e3b8876f15fe011c1f683c5076e050c1668bc507f228ac07040498eea1dcc20c8982808f1dc43b78773186e00d41e586190792012407f8927013a011c5fe83d10c6233840728791195d011e04d816f013a011c3b8876f0ee630dc3ba840501a204f431384190c9e094c0ad8ccb19aa007400880450f3e207441a83d907b6116c37b8bad045a244c2848dc682b71dd409e86270ee6011c327841901a2101404d816f0ee21dbc0ea82050206002c04e861907920f2c02480ff124e0edc072801902b61e244568afe82b7094c3b8876f0ee630dc6528011008a1e7c40e883507b20f6c22d86f70416082209ec0d101361dc43b781d5040a040c005809d0c320f241e5804901fe249c3b98c37006a18541e2843b04ea18b45a18239046e18cc0988ce107d6039404c8cae81a3026c3b8876f03aa0814081800b013a00d430c83c90796012407f892709d2088c08780470ee630dc3b286150c0e0edc34e843b01a20fe4614855302ba085c0d281b702b606e45428be30e1230bc1a78ced01ca04f20aec62d0d3a026c3b8876f03aa0814081800b013a18641e483cb009203fc4938773186e00d457f816d061233b407280b3172e091c5a18239046e18cc0988caf01320faa068c047013608143b787710c320f241e5804901fe249c60e840302ba152c57f80b519d9026e3b8876f03aa0814081800b013a18641e483cb009203fc4938047140600e401b8bfd1686026c131894509b60fe442b824702ca034419044db820618641e483cb01fe059c4ad83218f1204dc09a82c387be08b418c409b8ede1dc430c83c90796012407f8927044607540878205027e1dcc61b855f064605e43e588af0f6a1f3c43d88a5013a00dc5a1803917fa) (ReplayFast.packedGroup 6 0x19424cdc99b10a92796221866d0d5527863c6889a93bf10bc12449db8a8a06a420084ed13b527761ee85110a19276e200850f084226ba4ebc77f1356213c43f49d58a1a142c29a89ae93a712cc4cb49cf8e6a1cac1b28744939716641ee49c986d61d124e2c32b0e35270e20e83fe93831024464487d893a21f24dfc5070a560fa4202897a90fb21f41f949bd8332030a4ddc7370e8e1caa4dcc511136f258c1ee49b5820e148428649b3820e148c49b850d07ca14d420a89ae90ff101443f49b18aea14ac28749af8b06162430e49ad8e661d141d787629357258c1ec49a78036003c3c149a589de1b924d0c6cf0c75267e0de822703ca18723d3c7a7106926762018401092a1014839844293371e3413d499988360fa24cbc41507fd262e154827a930f1f8c1d649838aea111a4bfc2a3004609124bed04504f525ee01583f492f3189412483e70ac216dc30e49758c4a18824b8c17f00a9259e830844292c720b4003495f8026428a4adc2a304f5256639b8670929710341fa49278c5a0a04493894584a608da498c2f704a6093a493c45b0cda0f9c202863a9247098411a491f804a127483384429233003c3bd49138562243e12e824c9217120c1f548f1801e428a464c45f00220f6245ec4ef117921fe43f83fe917b0ba449d48bb85ee094245bc52b116b125420148af8f4a1ffa455c2b70499228e1b78744912f12541ff4893853a1b3436346d180320394006877f0f46022a1b0c36105350a1636882850ce9222e43c88cc91030a24232867690ff1254221487d888621ee202845b07cd21de10e904d07e920ae012882a90df01c408281e1038521a62328442905712741fb48118daa087e2d0886c81d3087c074420989ce0822047c221011d08462cf8210834f0c9c0d347eb8d3e224a2fcc5590bf10e7e03a8810838307041cf474b843e1faa08ac559022905763b4815c829b1dcc0a647158ed61c520eec21f03b9076e10f81da83bf087c0ef47498ece1d2a111c7670e9103ae11180ea81e7088c07940ef844603ba36cc76d0db105f6110817c82f308840bc417b844205ea39ec7690e791b563b686d4901720ac405484790f621a240ec87b108d1f8e43d87e28ef720743bd47a7903a1e9a3cfc81d0f3d1e9643787a490bf228c42f485991462162406c8a31019201e4518806908722bc4214817917a205a3eac8970fa91efe44b87be90eb22ac44547a391561e8a439c8b711011e7645b879c8b5b22d42d64871916a21fa2ffc87d0bfd21b643b85fe904f21d42ff482590e617fa3c5c8710bfd16b643685ac875b209c1d64777904a0eb2003c777000d1dee3c58006843b1dec00340f1844603c2106c21d041906de3b881b6840b08ac10241d584560752026c2290099208611188208efb1db43be41218ad204820c1c227030522ce27989aa820308ac08040ff845603fa0f7c22703dd03f611580fc83db089c0f641f1844e07c210cc2250431085611282148dcf1dd437346e58eea1b92371c7750dc51b863ba86e0831708a40c541878452061a3a2c7710e891c7e3b9871e8ec71dbc3b1471d8ee61c7238dc7730e351c663b98718842708941094217844a085a3b0c76f0ec11d7e3b7875e8e871dc43a147418ee21d020a4c229029120a62da898690070db440147f1915e1fc23e1c3ad0bfe1f0c414481f903e0eb2458c3ad105620a2456c4c90805135e03780f5014d134615582a91f410b1626b860509a10afe15f83b3058919ce14086728587018c16148a18c1e18642448cdd19ca335422f82f0819700ac0654895804a41a2449c7bb0936337242bc3f70aea215a432c85307e9215e83284468f071e0c00348498dd61bc45d3483991120fca3d7c81d0f5d1eb643787ac9067101c41b882d07a91c4608687108e631dc43b78730900b11dc22a46d78eea1b5c40286370c662fb2402c7750ee6305431a8bee8fef095412147f3821605b23e3c7710ede163439546d78eea1dcc36b47bb8f8e1eec6fc47df8eea1dc45c3866b17151f4e3e982a30556369a3e9c97b1ad51f3e1fb87cba09a1fea3e3c4a3094a37b23ddc49d1c151ee63078607021a16523dbc3f70d561eae3c8883a8f331dd43b782e28f2322ac44a4789a08220ba3c3c0070f0e1fb2346c02b0d191e0660d8b890d463052398c72b0e5a0efc1db8591068117463ba87730ee21742388c58f0a1d1c261fb86f7800e20e445b877a8daf2cd459b8631164d1b4e45b88928d1b426c12245d198622cf431b8bf68aff388c24d8df48afb01b4838455796921a845a34553992e0a246bf45338ede2d9c30c843d0c1e123c3ba8b5b16ca2d1c35184da89cb101c1ec44e1996a0a2471144db996a119471144379976119471444358026022a1f1c6a70d4a00d21e8c43907cd0f2e487891b017623ea1a9c0b5016e2aaa190c7750ede2ba457286a315510c666048c070cd62d72178c6990eea1dc45ff86a116b619ac60140938f121dd43b88b8715ca305c059891f012602445ff866f16c90b8e5bc8bf10d462fb216acbeb16ae19ac5f342cd94d22462161c1f70042082e061800720f61eaa08ac21f022a0c7c0be420980720b3c0408994840b0b8c07e42038d56110c837889883e710d4309843683b313cc2d8861c83af1db436b41d589f603f20dbc5b90e81069611381f283130b8c14d415d86ba)) (q (ReplayFast.packedGroup 6 0x1dd43b88be70cd62faa4a9c65f168e254614e86c4912308b4592455b92da156a0a4cdd302921cc632f87308ab742846bc4279968e365a0a4c55b04f210143b9876f0c32181c1e483b7099a372c3c082bd11221c1c12386d70292126c6dd41498ab6181c448876f0ee61c141e483b704f218642668dcb0f020af43838405048e1b5c3178b131bda0fa4291896b02920152448c55b04f2186430384cd1b96383c8438b3b0eea1dcc60a86cf1c491fae1e483c5077e0edc6c7455ba0ba373a13cc2790ab61dcc3b783c5076e1fac4a887068fd742846c2451988b61f645a743838a02415213cc55b080a0ffc30c860714021fac2ad8b2b0ab610141ff84c9070628044a9829d092a2d642ba863116761dc43b786190c1e1cbc19c88911b36382c63786ab081e226c6ed878d07ce413c13c848f1ab60a0428c89a291231dc45ac85750ede1cbc19c8a010ab610141ff80d509920e0c4a9829d092a18c459d86190c1e2c446d18da716861aac1f3889108b6123c85f82030cea01ac1408d4f0a32028a588cb3b00da09fc3fd87ff0da641bc35584431c46116c22f83e71bc528062ad8251080a10042a28b408fd728042694383880a156c1c184008f770d0439746378c1e0efc037807503e10e0e59d8b7304c208dc11c824f0706048c0a4455b8ee61dbc2ad8b110e0e1c143b88b590aea1eec39783bf0c6e2c0486647bb9676381c6d1806d169918de2ad876f0ee62c4438285010c32181c3b88b590aea1cac32f84cd0c6218dc6f687bb16fe1dd43b8843f16cd1eee30c8607099a2cec307848f16fe01f43dd90588c6f18643038b110ede1dc45ac85750ab61cac32f84cd0ee61c1429586370c6210143178b3b0eea183c1e483b7080e2cd46cd8e0b16f6123c82a8cdd05821fac1548b86966b1dd43b88b8316a210fc60b8b350dea19bc5d2822d16c92d463ba8bff07ce2d425c1cb3b0c32183c22d848f170601640054b83923e2e0c24d8b7e970741546744b7f8eea1dc483a4b118ab618bc2028b3b0ee61dbc30c860f1c262c446d78dff00da0fa41f3845b091e1c142958501123e4154678455b9c5e1dc45ac85750ede1cac32f855a96f710141f38b128ab7186430384cd0c6200d45ac85c90ab61dd43b88765188a383c6d58dfb1c56421c036840b2122305c22d859d04062dbe43c8387119a1d225acc63116761864307860716b22dbc7178e0f1b5637ec036840d18fa1884848865f08b6123c71584cd210e080c14e82a920b633b25b7cb590c5e18c420287750ee61dc43b7870516de2c441f484ff16fd2dbe318876f0ee61c142a390830e0e101430783c9078a0efc1db8b7b0292439c0838b6f00162e0c27f8591027607c404a8b3e97071dd43b88b7e96f72d6431786310ede1dcc38290830eea1dc45bd8b7f8dd630aa5bdc40509fe0fa41038b7384c201525b7cb3b07062cfa5acc63116b2101482e8b6f0eea1dc43758c2b09fe10025b7cb3b0eea1dc430c860f07d212244a68b678dd630325accb3b0ee61dbc7038e250e0e1c146d1806d20ba2d362958b3b1c0e101430c860f1bea101c2068b4d1bc231dc22d848f07d2247c67280f500a2148c0a44b518936378a5a7ce1308be37a25a6c4051676101c1f38de0969341747124b478ee21dbc395872d0aea0ce48534b439b26103c6304b41a0ba0f141db830e967f098411b4abb9be20f241e283bf076e0fcc005802902162aea59ed05d1c351fe61ec882d0ff12cee2de865b1ba5266e036899a967342744434b378cb218824cdc99b08852c6e58d86d4966738642038df8965f07dc0614b2d8556008c120495192a20c2a0b0c16104292cae82e8e2e965318641e4834901f92c5682b87fe8f032c543ba87730ede1e02593c06d08851b4602d86d084871e1c1214b218f761f4c84a4b1f8f3e210258ec7cb04f5155e3ba876f0aad2c6e2d088ca963309841264b1587c61dd43b9876f171a1a845ca4b139c0637b42038dda962337fc6f484071c3d2c3e3508b828aaf2c3c2ab8b4c961f0f8c3ba876f16ca1a8c5b347998eea1dbc3cc83e316fa1a845bf4b0d80be09ea585c62b0cba1882584c01f15fd214e20383d903db214c1f9413983da07c41b48138960f16bc2ca4b0586da0a6a539cae1031e29ca581c399042d2c062c8810d0a192bfe37b83f295f710143284af585ba040245dc29d11752ba624d844295cb098c4f8824f04720c9456ac393061d2b3e2028400957734e469b83cc95631d345264aa78f22213c3fe806d09460aa44f2827a952b117c1ee8445152314442ba850c951f429413e4a8b83920234544c7a30efd26963138273084a279c11b83ff05ca2692543c10b1ef92a16288850a91e3006c4784847867e15ec423881a950714442834a818b220434287494585022512532c36b14ca2722535c02113ad29964da82f494a31e0c3ea819e9483043403a81c2947b08540704a3b86ce0b641e64a2b8036275a514c7350e5a16cc4e449f593ea09ea4e0c9c11f4d2896852827a93db18b44f682e907ce288e27a893a9407119422f8ec293fb001c416905293f30b9437249f78e7616743e1487d804a21f24fac281046d27ce27783fe9233007448c49f184c60932464c40f119127be196827493db18b437482e905ca08da102c4f7040927ae00b89e98a2e414a045c2890115279e3138273084a) (q (ReplayFast.packedGroup 6 0xefc06e8557031203d439183d08f33386459d8e151b3e0f241db8ce105820aa436b44d98cbe1362103c2330252387a073cb3b046604a470a8d9f1b7e1dd430c86150c1e0f241df84890862377c22f869916b6266c5ff8be505360a743518b33040e416c073464d846604a46f88dbf0eea1dbc4b4849d0d920adc670457f8aa608cc0948b3b07920efc1db864d167e2c6414d90550afd193611981291be2367c6df8b3b0c321854307843907ce116c247905519c21e6424e829d1335154e59d8233025238546cf83c9076e0a041448caf167e154c82a87990aff0b0426c855b8cbe387a2a9c233050215fc11d41179b7e08cc59d83c9078a0efc1db869d2196045c14085530476156c82a857f878a0efc08382f48ab735d459d8d7f07920edc15d8ccb01ce12743e987de822f1a746ba8b3b1afe0edc1e283bf0792432c6df81170576332c073849d0fa61b5a08bc69d1b7e2cec6bf855b08ca325c6ba87730eea08cc32783b7078a0efc1e490cb04e6317400f806d20aa045c13d87ff2146003c08387a8822f1a7411987750ee6193c1db83c5077e0f2486582731aea317400f876f053a1b2408b455b8d3a35d43b987750466193c6df83b7078a0efc1e490cb04e6317400f864d080a1dbc2ad829d0d92360c24d909f164d156e6df899b0936360c26c865f1b110c561298240822f15fc6df823302520c5403687750ee61dc43b786190c0e133436b811712e6193c3268253080a156c1f9883b0ffa213c13e8447067215d43978d888ab70a942ad46d78eea1dc43dc8b8a8aff08cc0948dbf00da1dd43b9876f092a1b244b4864f0c9a094c202857f1aea25cc85e457f89361b5a18acb3b0eea1dbc70a8df5062a1254364857e862b08cc3ba8b3b1afe1dbc84a83150d8a197c71447b9933619a45c34799846604a46f88dbf19c2127459d8e150c32185421c8607099e039c70c87990a660f9c10346d79b06156e2ad80cb05ee255c715455b8a5609dc71543498a960c32142cbdd031e29fa119c2850c3e08cc58983490ab633721a4c285162618643b7861f0eea08cc3618607015a2d6426742859626186430790cf0dae187c3b7877504661b0c24a86c5053a2d1c4248b130c5a189c1a482850e272cec5a78e28850b01b430f876f0eea08cc36184950d8a0a745a3869f16761dcc3b2899b164e1a64140884b10aa42fc3c6827f069a0df47148c471c3e0a1418c85c90b9a233c458871312a6302a1a4cb130c1e181c3dc83490b291b5e424892f0dae36ba424c61f0ede2cf43b8884886331dd43b8831896a342fc4254b3d8c5a174430f87750ede08cc362829d0d86125459d8e291b5e32ec4a8c289133517461e483c5077e0edc2e88465139a117c2e8cb3b1bc21184658423396262cec4a88e071c1608cc31382311c061b3c2e84b318c32181c1e483b709a60b042ab49518c4e2cec3168951167a38524a9c7730ee2303c3358b608ba31dd43b987710ba22ea43768c3092a3372c6e7905d12a5212639585910daf1dbc3b8861f210117463ba8773109115462a8882684672c4c31686270466254459d8e151c0e186430a8607099a10c42bf86d684671864589860f219e189c3168dcb0eea1dcc5a88e030d9e2cc42e8866f0dd61bc45b68233174d174670186190c2a17442188b59a0ba383a5a8c6270c5a372c5a88b3d9bbe117c59e86191626183c86786270ee61dc430384cd12d2300c3758c0096a32d444a9862d162641744a64b518d9e1864589860f219e2cc659887750ee641b2598c7750ee61dc46068b310c66303a5a6c06501812d2643a8674806b00d43348046968704340de4b358f5a030a590c0631355201603988049627187c3e38dd2940319b43358bd292a71a7c21e8b1292a32cec5a448918c32181c2698b3b11223392299c6190c0e134c29988918d9e2c42299c6190c1e2cec244862d0c32183c59d848908b60f241db82c10c0e134c3ba87730a661f7c1548d9f009219346cb84050fd514ce30c860f1676122422d83c9076e0f141df85331336367c024869d1b2e2c8486545338fa60aa434e8d9e85e32cec30c860f07920efc14d848f0a661f7c1788cb50552326a178c46505120bc46d344e187920efc59d829b0946369c2708905016e2d1213cc7750ee2417c36784a320ea1e02094cb13025209e23f5c49d004a427c18e42798ede1dd4361865f1ba504a613c8951162622446df81490c5e18643038495099e04a422d87ea825301bc30c86150c1e0efc1f583e7087203d4052800b025206840f7427996261dd43b782790d86197c6ff4279962636fc24a8dff0eea1dbc32f86c5053a09e24a8cb13140236fc0a48b3b0eea1dbc30c860f0c0e123c59a8495099e254c6cb8ca91bfe1194144865f12a2266a4a9c9530fd71fac3b9876f164e213482683ef07e614ac01587051c5e361432f896c92a71dd43b784651936254c65d4b41853a2d1a59acb3b0eea1dbc361865f086e32ec1e483bf16760a6c3b98b351b5e0a243758b60966b0f241df8b3b05361dc45b182891b5d2c4e30c8607099a36fc5008b131b752c463ba877316212c4e6e587750ee61b3c24d8b1196fe30524b5c6cf09362fb2448c149140218643078b3b0912185431784311b7e224422f8db691231dd43b9877117ce2fac5f4896b0dea18cc5ab88911739280659d8dc692d7) (ReplayFast.packedGroup 6 0x1c403a848f191e0a6c10c8b29198611942bf4047821634ac01ac20716761dd43b9877107920efc02382f1019a09dc01a8c27186219b45b8829b0292002c49781828293011c01a87730ee2052457e827707920efc59d820705e21dd4618866d16e20a6c119874f076e01bc04884db0582249467480b31725052609f82770ee21dcc023803507920efc59d820705e21dd4618866d03662dc201ac277019a36fc10382f108be116c02380e704662cec3ba877307920efc334866f18462db414d874f006a279c3ec8ddf1bc6052426d8bf500de03d482a83f9014a060c0d180da806b04fc13b8773008e03343ba82f1040e19a461183c9077e2cec3378b6d053608cc3a78dbf08be116c30a83c510a2088c01a8c6718f61f241c184da806b08843b980470eea0bc410386691b7e118c22e80350eca05dc270843715ed138609f82770ee6011c3ba82f1040e19a41e483bf167619bc5b681b383660a6a21bc5d70712443a13bc2f108b6011c09f820701ce08cc30a83c50e2614644288c8107d6088c0b885231a3d088e3ba87730ee227ec33489fe819f0e242e640cd85e2116c023813f040e039c11987750ee618541e280cd0aaa41744a68e2f00921f6421b8e1b10a21b3c4fd40cd8a5609dc0738403040e0bc401a85cf1b7e118c232845d008e1dcc3b887650c32181c43c886d119a257411187490d3e0e941c4838709a602b407780cd0cd22e4c0678924819b1dd43b98af7019a2482234c6cf0c7220043c8888284ef09dc62242f187a20bc421bc2330e9e11a2178c6190c1e2cec1788489040e10dc36780e70092370a21bc6190c1e2cec1788489091e0f4426d9055027e06cc02387750ee62bdc21b8183008e04fc07387750ee618541e284011846106c0a2885113f5060e282818289b71a7c02386190c0e0f241db84d305821e0221bcb3b0c32183c178892f091d0f8e25185328367181c1db8219042a06cc82a42f19b7e081c0c480470eea1dcc6058771181e19ac1e882330e9e0bc423483198d421a8c4cd42f18eea1dcc605818907920edc6d386cf0d46367c5c2869d0579025630c860720aa1cc42694047863204fc0738dbf0c32181c1e283b7012a011c17883d100164174094830f0e62060c8508505080612542698d8504a20a7406780a50146116c140899b1b550d165378add031e2f3a178c04700160f241df8b3b053608cc1e2810721bd060e3b8876f077e0edc3dd4129821a16440de40478012011c18c8095030604a40d78075165208cc1a2874f07920efc59d829b040e186430383b709a60b041788c8519d22cc41448cce85e32cec30c860f091e081c6df84e105e10d161e483bf16760a6c30c860f091e081c6df8607076e1194642873109a60b0417887b909b506be1e483bf16760a6c30c860f091e081c0738dbf20a241740d7832108ca32da190c7750ee206c41908a0117a10c863ba877114e619ac56f818f14e106c65a98a33031e2a6a0d7c0e720ba3592094c64d19762cec6df84370c1e181c2ca8d670c32123c10383c9077e0edc14d8daf068a04a414481ab03322d4a0c1c1830e620f420d5ca07153e064c54b418381ce417c850806f07920edc16086190c0e134c0388319008e081c6df8183050206ac19081af03ee024c6a786a30dad06be4488ccb0d3a33820d5c7750ee20f8c35086eb171d060e1e483b70582186430384d301ce36fc2ab818309464174676418387920edc16086190c0e134c10387df0d462c4204ac319008e081c07382331676186430383c9077e0edc34c81ab0c6e06bc0c181b1012e02543a784d305821c8c20184ff07d611a42ab87b90f3222823dcc3e316961ee2234d05f01cd06be31b8319008e36fc10380e704661dc43b7860f07920efc1db872f035e07bc0f88097012a04a43a782c10e4611a421f905f0f731dd41f18b0e88d3186430384d30012081c23481f70f322a72234c6190c0e134c59d8ce908d222823ccc77103ee024c3358ae68e470f241db82c10c32181c26982071b7e331c6a78d6309460aa43ef855683571a643b8876f0f321cbc005860f077e06ac39147998c1e0efc00581ad0e47041c0f746998c1e0efc34c81ef03e21c8c04a907e8e47183c34c83bf03e207bc6b38319040e1dc43918799020e002c037809719e207dc551866d15c11e66391860f0d320efc0f881ef1ace0c6410386690cd641fc037809719e207dc54d47238c1e1a641df81f103de359c18c82070eea1dc483f806f012e33c40fb8af915be19bc5504699863224ac326c2071b7e2cec30c860f07920efc03880751b5e0a6c24780fd086e32ec678857f85122a6c482855b816a02cc4cd455381ea014226ccb3b0c32183c82a848e87a32cac07341b38ee21dbc0da81b30e5d0c6609f8607076e085410c8075001604fc30383b7021a0852023c6eb008d081e59d8e2520ba039a0c4c0350d3104a63ba877102522d745b5866916d104a614087750ee2412418c4117892a213c59340e7a14236fc3ba876f0c32181c1e483c5077e0edc0738495099a133c08b865f12da1b145a090ca822f045c34e8d88822f039c11981291af608cc09486190c0e1334267855b12d9039e11981291b7e045c6bd8d9f00da154c32680e70afe002410384d91c321e640c4829d04f6266c3fd845b209a0f9c2028aba831308cc59d86190c2a)))) (q (q (ReplayFast.packedGroup 6 0x8a449a819112912e3e41081c902f12e3653e818f15e125560c785ab15e51c561128227045225540c7893c8aa31dac191855f0aa21c525c5c61b078e191c49d4b8981e225743bb498782860c5c4c3820c809301245664125824a061a5c2cb67005621041f94b838012198c2c6857f0a0e16dc539817696ff16d4299496d96ca25b24adc06512b52dee15486aa96e316d40f8416382c6179410a4b6d86621c7a5b5c0630ef52da6034877a96cf00ac3bd4b65880213b42014b638cb61cd25b0c45709d611624fec06d13f9195e14c862b1576121434b86570d352d7e20d84008ee300443b84b5d90aa111a5acc47708a52d4e33189ce8c2b13ac178850f0c2a1432124c51b04912d3e33084589697098c3284b478c3618442448b418456089c0524b3d880a2b9a1a4c3c3044a0ed411481650692059a59dc7510d852cd6112822902120c240b249758c3618444ba86210c46124a599d0ab07e52cc6115822501b52cae1158229009d2ca61158225097a036a589c40500a12c3e587822b044a089c02c8b2916262cac034805f16662cc40524b338b1e3242595cb2b161d2cc622480da965716346d64b29961e018c032858f1a992c4e5878ccd0b1e01a46624af9844a089c02c8b1319b6018c57c4b13844a089c02c806b00ce33140948cee961f0164588866d844a089c1de83b50cd92bf65878afc8cdb0434094866c95f32be46ac47ef844a08a408587ee96232c446cc80691ab12c46035806d1a992c3e036805f19552bf664c80611b312be60948e1095ef263441f43b787420e8c1db81de83eb07d40034ae7845608a4129803700ae3122570c40f080e31a256fc32d064a093a55dc29904752a8e21283fe8ef30f041dc83250ef12a862529084953f0b5c27481d693270c8c2af817b132603c254bc32705b6091c13a4a738ad215842004a718c021834269429185220a540a44a6f88be080a51dc36b036d28ce03782b301b20e541284a3180ee12f422a490587f224141f385b70f25280620186c70d92197c1f149f38dd227cc49d49ff87fe100c2b1843a93f70c1412849db82e204624eac2610c4e27c411c8b3f1367093c1c98325006926be3168238933f2cd444c497392e625e6194824e92e7013c0ea8b7292db10ec200495792ae25a64b484a3094a3fe24b4d009093a3ffa4b3c923064a0d2a4abcf051dfa126c77f49538c561a5a4a6c56f0ad61e4a495c5e7072e1d7a492c6c312431b2c16f893a920b04b42f087930ac205da481c62d0f92115c1f385690bb616bc276817691cf0ffc20181a38bb2068a45ec6cf0ce922de230896707b922be11d832d046d22861378236912309bc11c4849881e0f623efc4f90dcd1f4e130878e8f8f15bc38f47bb856e09423b9c77300851ee67fd84091fdd1e662db8176877f0bcc1df478f846e0d9c11c449184c6093a246c4910c1a12323c0c7070e1a159438f47758bce1d823b9c79f10691dc620483d88edf02cc01f476582e2011231bc6370c791cc62c6850e8347158c0d147298946111a391c32b0e3d1c4e418884f06391bee239841702ed1b5e25184470df6030a2f5c5e90bd61b2a359c51707b51a6611582290d311a760e48c508d330984027466f80ca1dea336c3430375195e1b58687036e1f22326c4ef0d720b7c3734637a156221230ec4f90dc1186630f841b0fb20fa420083ff090613ac30ac5610c1f17840bb46078ea21c122e8c6c50d9622f4126457f8b1a115a2b9c45f164d155e03780f509ae0294299c36d03dd148619590d10e3d146638089c485a319ac16844e18216151c28542ef866a0bba26dc5ab0e9a1cf2168c2d10da90f8e2f183e289b3037c06e85e502c60e5403a821487c70e5c381875e87a315cc19b818a879b0f34041808912050f36518808511cd0f262b98186878b19ec35986e4877f079c09a43b78cae05e21c1c289011622bc58643478ae61c7a190c58d08ae00242864319890a0f9a189c6db0d8d0bc62d885b70a1907a630581e904f3148409d8137065e214213bc6db0d2d08ce010909713c6030c45b815684470c041274035806a28ea110c0351365081e01a89da83b300d44bc41b3806a267a0d7c03513a906a601a89ae834700d40ec412d806a04b20c4c035068d060e01a831282ef00d430e4149806a0f32073c96307b500d601a8dd30cc61f1a069c02507e5033622d8095892a1152049c28515e501260c88a62808f18ec4a28674806b0f440248035008e039c6df82330016024c03780950ba21f641f580e70c2a0f142a281a90a46034c0c58166812b08cc07380470016024c03a86210e620f241df8b3b00de0a6c31b82070092062401a8dbf0eea06a43c780d30e520c846498d631a9e0a2418c8b5e812708cc3a780e7006a186430384d30351012601a80470e62136407386190c0e134c02484030a9633b2024c0e70c32183c59d8489009236fc103860707920edc26982c107c609e470c4035808e00d41038dbf00161cc46a08093019a13641f18cc2812700d43988d41040e039c6df83c9076e119422f8c8f1a5a01bc024809519860b0469c84a30d9e024a066c035008e002c3988d411a4e36fc30c860707920edc066806f1986134c16084a305522e02066c607076e011c00580cd042a183c1df81f1035d033601a8d27040e36fc59d86190c1e181c1e483bf076e) (ReplayFast.packedGroup 6 0x2af4169831f1739096e0fd8225044e08fc507859f045623dc49a861707860ef430d86110d9a0b5c3a2871f009218bc0ae86690cd62afc0d5825b15860a14557831b01da2e7403e879515790a16112822b11ee0a1403e80f3006e08b454642858c3618442498627045a0f7c328425b844a08ac47b86f9155e08b45468037063e096a12bc745159908fe1de86110e8a1544115822703f60644472828514be13a416b822504ae14c43b3823f0b9624d410d80490e5e16747138e2d0d9e38742e98b930646157c39d87c28ba708ac11388e5103e31fc01c803714a6192c51345518456089c0fd819111ca0a1452f84e905ae089412b85310ece08fc2e589350c2e0f0c10d83bd0c221a7c2e688cb119a16840eb862f086e1d0c024859d10f2157c38f8b92886f197c39a4285844a089c12b85310ece08fc11581fb032223942e589350c360f1c11486e512761a7c44585cd00921cbc46688cf0b3a389c1428b93171619144098a26850b08ac11388e504360c8c2af88790e7613744588a5705921ae451f42578456089c0fd819111ca089430d83c704ae297c37285d30d6a28fc06f80b319de1d446754257847e07ec0c88227077a18441428b9304ae07ec49a855f064608ac113819111ca13a416b876d047e172c10d83bd0c2215443e18633144e1d14024812f06af0d5c17ec22d14910a1611582270322239427482d70eda172c49a822504360ef430882290dfe1bf4525816b14b6050c18b8d3b0aaa1d144fb804884af16743a28a62847f08ac11381fb032223940cb8935044a0e941c481fd03f20e141c08531147e292c2e986ff14be2e4c2748993005e00dc01890a3144e1fb44458247047e2ad46c386bd0ea22e8a0fdc225044e095c56381fb17b20a141c483850a62174c5bb4285844e095c52e8225158e186c1e381fb17b21b94445828506ba16ac34f8229138e0bf45ed855f064620fc1158915043610dc29885d70b9a23344678879116213741648bd50d722dda21bc61b078e1b941158915044a2b1c10d85d30d6a2ddc5ea82c90baa13743e140cf8bae033a0fdc22904ae271c17e8bdb107e089c52e822b122a0894563821b077a18445c4808f85ae157c191835d011e08040ff81fb075a208c4bb8b8e811f0d742d584e905ae157c19187c30bfe07f40fc87971042072404742fd907e095c11489c7044e29741158915044a2b1c30b821b077a184417e831f062e2c8c5d78b8b0dfe2f6429884e90e8a0bbc1428bcb0b56157421b483f84ae08945638227077a18443b48b8885fb095c5d28b9705fa08a44e3822b122a185c1e1821b107e1fc45788b23006e1c7c317825a95e3095c5d28b9705fa2bc25d2c225158e089c1c483810a621bfc5d74b97844e095c52e8225158e0ef4308835d17131d141424af18452271c1138a5d0456245430b821b075a29f41778bca94fb25dc411855d17390bf6115891505a60b5c5918b8b17b1095e11582250436089c38a82fd031e0d3c47f82570bde17ec2aa855d0abe2bb456b8af1078a1bf42988a7d15ee22c416982d715262e7c5774af78c2e089418f82ef152529f646787488dfb185c1e186fd0e350f16112822706ee0df455c83538dfe14c212bc22505fa063c11588ff069e1c5410d8227078a2a4c01b82d3063e2bdc298835315de1db42748a7d06ee2ae437f8af10c66095c07987b50fe2211212bc31f05a600dc0e4817d0f9a095c4224a7d863e0b4c01b83ad14fa208c5cb43538456089447f821b0c360f1c37286b50ba62b8c06f8aab09ba0d4c1bc8c3d17112bde38a831f045608940c788ff05a600dc1a7821b0c360f1c3b3837d14fa22c41d681c9119e208c07985f109d21734577869f0dc90f1611282fd031e08ac47f87150436089c1de861115ee0f141d1831706462ae45788b8b15de13a437f853117421c0457685cf0e92233443c874512a92e8630b89c48dff185c37f89c4878b0bf40c78225044e0f141bc837706fa2aac55c8531048e222c5798ab50d7a2e845d1c609076a1ccc3af4ba1844a1bfc3758af0956b0f1c1da82bc91170ef430887448ba7186c1e386b70dc90f1617e818f15ee08ac11288ff0436089c1de861b0c220f1c55a82cf05920b5c0d58aab15de0f143728b9f0d3e1ae435b8ad715c614c439a84e70ba61d0c2e6895511152ad617e818f15ee08ac11288ff069e1c5430b821b107e0eb44c68823173a2b5c55a82ef15e12ad617e818f044a1c5411588ff04362bdc1a7883f131a0eb44118b9d15ae2e7c57788b1118a0ef4308874505fa063c112822712aa2bcc0ae86f50cd62ad411681aa973f186c1e3864912752e7601c84e7173305f45cbc1c901e52bde112876d0ed62bbc5c58af094ff198c31042fd844e0ef430882fd0e8a29fa53ec03705a62bdc0be4737805a10e217ec22705fa1bac53e42fd8e6e1c5430b83c305fa1cbc38f8227045623bc40f8c7f007200dc533864b1459207e1158229103e192c027481f845608a413980569027015c01b8c7e85fb1cdc30483b505fa1d8c3af865f0e650bf61a88769044a089c50d837b045623bc38a821b0c360f1c11486ff0dfa293c0b58143062e351c3a886e514f60b5c40f881305f92e56115822511ee0b5c5644b93844a089c565819114c10126112822700912e46115822511ee13a426e8ac90d6a2b0249ac225044e)) (q (ReplayFast.packedGroup 6 0x3a431f871f029a19145738b2281d308ac48a84e3018a2d5404082cf039608a44e38225158e112c30b86110de6157c1918bd701d2043c29483cf221103a62d587690e96080407440c58456245430b83c3039e024c06282d305ae2c8c5ec814d0c7e1bd41168b9a818b073c04985ab045624541128ac703f6199c304861b011e2f643458bcf09c6020c062895d10b203bc23580ad016602d421e8b7717aa1ae426940c5845624540fd81cf0126023c5ec868b179e020c0e58229138e0f0c1de87dd018a03b408781df85ea2e6a047c5ab0ed2072c11589150452271c1128ac7089607ec33386170786086c113808f09d218fc38f8ba50c5e1df445288a70b42208c4588669062e2c8c2e982ef0dfe2f2c298855d0bae21b20e7c1cb0456245411489c703f61a243488bd9179e020c2d481cf0fba077c087835502262e6a1aac3c3077a0bd20e7c22b122a13a416b81fb0cce182430d895d10b21684410846b0daa02b4251843d0d3e134c5ea41cb889607ec1d383a906b2073c1aa81cb06ba2d545cd8bdd0d122f64350822b122a13a411489c703f6199c30b80f3132a208c2af88a50c7e1b643178b6c8d432d545cd822b122a08a44e38037045a2c8a0e9c2d709d2074a10fc4e9043e1df2335c225044e29ec0c78aee8cd300dc18f80f3039e22c231fc44b0c7e2f6a049c44b044a089c049463f844a089c5c645d3889608941138baf156e064452545cd80e6115a2acc1fb0cb61ccc1b1c65b06c5112e1128227037e354221bc5430a1d0be62618b4e85a30b5c36a428585ae13a4408425b8cba01cc23d845683f7089411381bf03f6354212cc79710d5095e25182a9133508fe0378b3083f7185c1e1822b044a086c11383bd0c2208a40fd823f0332064c49488e104ae28743b682d709d2096412d869f050a14c421b837d0e86173451088cb21ca16742d0878b03ae157c317871f143d0a1612d869f04b2089c0fd823f033208ac112819311c2095c50e84e90eda086c1de861105f20b4454f88a5050a21e2168c1fb047e06640c9825b04b2089c1128257143a066c30b83c3077a184431782d10ea21d0c7138a210cd606ac38f8a1f0c661bd4502822d14150b4631782f9044e08ac11288e109d20b5c3b682291252185c30483c3077a18441da875f0e3a197c50f83230c6228442ac844b05a20a162ce828485a30be434f82270456089447084e905ae1db4114892904360ef4308882710da26344ae85a102fa03c407986d5002600843bf87a3050a0b44334808c8ab3185c30d85d28897089c115822511c208a4494821b0c3618440bd87cd131a257441380f30b36166403e8a130f2a285a12dc259044e07ec11f8199045608940c988e104ae2874274876d045224a41de861b0c221d14510859d04b614c4397837d1c4e38b433486a10d9e284c50a8e1d0baa15642ae855f142e284450f83df0c7e122422586208bab086c88743efa1ca1d2212dc22703f608fc0cc82250326096c5058611077a1d1451083510b3a096411588e104ae287427482d70eda08a449486090436186c1da876105f21ccc412886d0cc61d344ae873d0cd219ac50981ab091e01f411680f3006e281217cc227044a08a449485550abe286437e8a1e84b707ec11f8199044a089c0c98611077a1d143788a2084b307ec11f8199044e08940c98609077a18441da85c50b92171c50c8531142a096c11381fb047e064c0cc8225077a184412c8351050b1d145104259847e07ec0cc8193044a089c2e485310b8e28543608a0906f21aec34f82291252171450c86fd143e0c8c2f7822b11c2095c50e84e905ae1db40cd86170436186c17c83ad0c5e18c4411897714220fe421c8259005a0f8c6fe80f302fa09441f780131b0e2d9c420425783f608fc0c98199044a089c30d83c70dca095c2e485c70a621ad450a425783f608fc0cc81930baa095c11282270c360f1c372893b111628842ce87690c5e08ac47082291252185c1e1821b10f217fc41387f50a9e210c1428a110072104c1e786a3143e2e2c38d805718fe1d4439746a3844a08a411389290c2e184419186f302fa1e6c50b4285844a089c30d83c7127618bc11588e1045224a41428b9f143e281401b82d3108917561128229044e24a42ae855f14220a1450f4257847e08940fd81990326089c30d83c70dca222c51083510ed21a7c11588e1045224a410d85f109ba139c50a8a1104ae1ae414285311412287c1be82c9064643ba11fc1fb047e2e4c1de86110e8a1bac02445d3805a1f0421d45518a9e1e5c5cc42fb844a0fe425d8abd0c62380212cc3bd0c22096212dc7630ec2096c304861b0a86133212dc66304b31d1439942578c360f1c35a86e4847f095c112823f03f6089c17d825904b617142e48ac50dfa14c212bc225047e0ef4308876904ad0966112823f044e07ec49a8617078615642aa855d15862b1455e86fd0a62154438f8285172a089456482fb045623dc1e383b50c5e192c5468037063e03cc3da88230fe2229412c81d7047a1a7c35182bd15491546112822b11ee089c507861b0c2201f40418795157d0a1630d83c705090bee112822b11ee186c1e384e909ce2b2455e82858c8a24ea12dc1fb044a089c11f8a0f0b3e08ac47b89350436186c1e38879104a17fc46187f505f61e5c2a7825b159224ec5c58645151a) (q (ReplayFast.packedGroup 6 0x8ac112821b044e24d44728a0f14be294c0cb85cb0eda0b5c274877d0aba00e44528823103a21e407880f30826166c2cc80af002a26da0cac3c30c2e00bc38f862f089607ec333822b044a086c1138229033606644708929143a28443b682d709d21df42ae8039114a1684411881d01e203cc2088413004a00543bd8835032a21b42cd89ca832b00bc2258225044e17242e285310dfa2862090c225044e2e4c0cc8a1e81db185c1e1871a811f185c1e18227011e0534530408f805e112c30b83c3044a089c0cc814d143d00be0fd808f005e112c1138a5d045623bc16b866b059e03b451c411383ee07fc4b0817a81df0f1c1da80eb8d820b02017c02f018b07ec06280cf8cb616f2062c3bd0c221d02049c67f0d1e1882017c0c5044e023c52e844b044a286c0ca837b045623bc04980eb0bda169c2d1834514ee03bc298872f019e00bc07883ef0f6100be1148227127a08ac4778039006200bc53389ab07be379a067c0ef0e5e0894113844b011e286c11588ef0c12186c05681f7016a351c53a80cf0fde1352067c08f044e089450d822b11de02d453a80b3148e112c0778531018a29740fd86670d3e1ae40678b1b0cd503be11382250896024c07585a7068a023c50d822b11de18241da80ef14ea044c0598a470d8215643b04113811e089c0778a75012603ac2d18a77044a112c2d383450bda29741a88769018a286c1bd8229127a08ac477821b130e293c37f863f06461ddc1d6895d0fc603c4106802d007205145338a7907f20482077c227011e024c07585a314ee089422585a7068a17b452e83510ed2031450d837b045224f411588ef043602d44c38a4f0dfe18fc191877712ba217c07880ef005a00e403e8a671166048421e83ed095103ae0498227011e29741a88769044a286c1bd8229127a112c0fd866704361cf445c88c521ca22c418b8323149e18fc37f85310bae1d22062c227011e29741128a1b06f608a449e822b11de112c0fd86670c2e086c2fe85f509c613a41a2866b0d161a1c049812f0e7a2314458831f062e0c8c5168a4f0c7e191c391408f889607ec333822b044a023c38a818f11fe044c0e580c507460de41e2863f0abe073c049895502ba22fc46088c5131a25740e8817d0aa205ec0e4811109ba0b0c07541d18896023c0c78225045623fc38a8113039603141d181fb0cce073c4aa809302ba230c53e8ad7118216841bc8aab06ee2ae4016803715262a5c31786490efa19aa0e7c44b011e1c540c78113039603141e2863f0abe0894113837d0a620de4555837715720cec11588ff069e07ec33386090436186c0e7866b09d207440d5869115ba020c2d481df114a208c42d887901de11ac25080ad087a2b8c36084d283bf08ac11288ff09d20f1c1da86d905a218cc34f8a9303a7091c15e41d189d2020414688090756208c44e80f30db200b401b862f152e2a4a0e7c225045623fc11386870d122b7405580831931072e11582250896023c0c788ff03f6089c3b687690cd62bcc343868915ba02ac0418c3a82f31adc3998760822708ac112844b011e063c47f82d70cd607ec11382cf035603b6342867b0c410316112844b011e063c1a787150436089c06285ef0aaa157c2ae8aed0c7e2b5c37e8af7051614c2062c2250896023c0c7871503f6199c11380c5062e0c8c55c863f0dfe14c4076809312aa057445c90e50e92173c5768701174103b60fd83bd0c2203a65b18740818b08ac112844b011e063c47f834f0e2a07ec33386170436089c30d8777116229341d6880710b21684462897714fa2b5c07480c501da1f0c4aa85a9039a16941a2817d15d61a1c01683df0cd610ec31781d281db112c047818f044a2b5c1a781fb0cce17b408986d50cd603b411582250896023c0c788ff069e07ec33382270d1206ac040828e822717b405682250896023c0c7822b11fe07ec3338609044e186c1da869f094e2b8c26984d5087a19741fc8aed0b9e14c43b0873306c62b74041846a818b086c047834f149a03a445888c50eee257411582250896063c47f81fb0cce089c06280ef0bda020404181ab068a1a44076c73d012503a611582250896023c0c788ff069e07ec333822709c613a41a2866b0d0e136c04940c58eee1f0c4ae81d101dd02768688760811f08a44e381fb0c2e0ef4308808f17ba1d0404e83170646174c290863e813b0ef411489c707860274087811303bd02761158915018a2d5416781cb0452271c225821b01d217ec2f9855f013a18fc3eb8ba5075903a60fd83bd0c22023c5ee87410cb608ac48a80c516aa02041678229138e112c30b8225044e186c1048bcb01d217d42d485a5132a0d145eb802d006e0f7c5918989087503a611589150452271c0628b5504122f2c04082cf03960894563844b0c2e086c04e82c70fb61f5c01b898d164605e417781f90c7e1dac1d6408f845624540628b5501020b3c11489c7044a2b1c22585ab011e18fc2af832301d2043c3a581f9076d03a6047863f0de62f5c11489c7064603a41158915018a2d5404082cf0396112c0fd86670c2e184429483df051e2f2c53e8808811f08ac48a80c516aa0b3c0478bd90ed2072c11489c70896185c1e1821b0e3e2e940a6864516462f2c18f8a7d075903a61158915018a2d54167808f17b2020411489c70c2e0f0c1138bcf0156) (ReplayFast.packedGroup 6 0x1dac2ea4049844e08ac11288e109c613a45098687143900de047844b005e24d4191855f0ed607ec115821b044e02742e5819111ca03a452f82d709d203b45178037022616742cd80490d22295201bc227005e112c04e819101da28bc0fd80370126012201bc02f089602740c88227126a08ac4728037144e03b451780e914be13a416b85cb011e0c8c2af876b043616742ff811506ae22c2076c22b044e00bc225809d0322239449a81fb01da16742cd85990092295452c867d01de00dc0908a2681df07ec225802f01da1674024809d0322089c2cd8a550cfa0ef430887410b32296411588e501d2297c04789350cce04bc05680b3016a28fc52b80ef0e6904861138a550456239401c81211312294a097c22b044e239427482d70646157c30b861101e21ed4411898d114a05f43be810f0c6214a41ef8a52824308ac11388e50c2e186c016803921ae294a076c22b044e00bc225809d032223940748a5f09d224d40fd83bd0c2203b402480cf0e810456047844b005e24d42af822b044e02740c888e501d2297c274876b0b96086c2ff879703f6199c10f862f0646045451382d703fa0e141c080f1147e174c0168a9681db023c2af821b005e172c3b58879118607ec333835b0e7903a6113802f089602740c885cb011e24d42af876b03f6199c10d8121029a289c07485ff10da21e43cb885911860574517812f01da29520aec2270d12012437a82fc825f08ac11388e50c2e186c167808501e611b40168039079e294c324843a81db048433382270d161a1c097873d009103a6017844b013a0644113814d144e08ac472808f126a0c8c3b581fb044a138c26e84e714aa295c529868b0c9228bc07682cf0a620e24074414d83f6112c017808f126a0c8c2af876b0322089c11588e5043624d42e58121022a138c52a868700921a2c097803705a6199c074873d03f222fc4c6817a8243089c2ce859b00921a1c52a4115806e0b4c089c1130bfe1e5c07840e98456089c4728667043617d42718a550d161a1c09780491162231439e409d811e112c01789350646157c0fd861704560894113861111ee283c2cf809d151a00dc08a80e909c613a455f8ac90d161a1c0d5872f06b2020465c85f9058e12143cd8ac2822b089404e8a8d045623dc047802f089607ec30483b5022a138c2748b91157e2b243b086790d0e1cca08ac935044a08ac47b803705a6089c507859f0646157c3b5866704360ef43088551118a229c2ff85c702ba2b040248741015e2b2486880ec815f18cc3be409d844a08ac47b844b03f6089c30d83c7015e2e5416782c903562a943458abf09c603a404e86b70dcd02be0178225044e283c2cf822b11ee023c22589350646157c3b581fb0cce086c05785310b92045455e812101d2138c27484dd157e2b24560868b0d0e19340d58049154a0d6439e8387156103a6225802f044a089c29885c9141e167c04789350abe1dac0fd866704360ef430888791186057407480488243089411588f7043618bc3248120822b00e427385510bfd02be0178225044e283c2cf822b11ee023c22589350646157c3b581fb0cce086c05781150c5e0274090c21f1591027630483b5013904561128227141e08ac47b86170436186c1e3811515921b9c076869f17221adc560878b0bfe2a9442e87970a9e154405b84ab173a00b41f6843915790456333860904360ed4142869f024102be112844b005e24d404781fb0cce18241da85f10af2171c2e28ac1158a02bc0768ac9022a04860678760822b08941138a0f045623dc191855f0c2e186c34f82fb05a222944538a7d0aa21cdc55e40ed8c360f1c35a86e6815f08942f886670c120ed431780af0db22b2404ec6db013902be1128227141e167c33383bd0c2222743a6815d009243443a0408f805e112c0fd86670c2e0f0c11582250436089c114808f0322167c0c988f712922b2c07682ef0e3e053455e862f015e2b245ca855d0eda1df44528a7d10f20c5c2e483530ba503b6017844b011e06441128193151a112c017808f032608a41128191129208ac47b803705a62b2c0fd86670c2e0f0c113871f015e03b4079807d0102020c0d58abf0d0225d2076c225045623dc1e186170e3e02bc3178229129200dc169831f0c221ed4411898d1086229408a86d915862b243228abd0aba104c1ce817c815f13a42738ac90c8a2af2047c02f089607ec3338617078608ac113812101da1c7c0478195126a2394057819709d2139c52f864514a5065e115822711ca289c01b82d3032e03c2057c22b044e2394513803705a60c7c1128a0f0786185c38f862f0cce02b40fb80b514ae066c0578a5e83371824115861b0452191436d805709aa31542a58400832f08ac11388e5144e00dc169831f044a283c2e583c30c2e1c7c317821b0c2208a43da88230f2e263442188a50db2297c322805714a630e42ae84130bfe05f41e78599021e14a452c41958786185c017871f0c5e112c0fd822b044a089c114819911c224a4502831f05a600dc0ca8a1d0c8a1b6c02b8a1118f2219c113822b044a2384273822912521574304861b104620740788411015a0fb425284d5142906561128229044e112c0178199125208ac470803705a60c7c0fd8667015f1df424f88a6811f112c01781210786185c38f862f03f6199c04782ef032a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15722ccc10d1f0e16642e7c6271fa117363678837105a42fc1ea86ef0ce1172e01288a907e5157622a80a1092a15721bdc37b08b1172601480948b8b002426e8458812b01a430f800916d202522d7c3f3019a13922d5c29d092a0b0a198c33105e916a6083810d1e9a166479345a7880e005c4d544ab8c3e163422c8495095516963678b7a83db10240f6436d803e0db22d1c01f1355166620380250c3e00240318555012b26ac420845b012a0fca2bfc7ff12b515c615484a50f6d1596387863c8abf1d1c356455d81c602fa0abc49502ad156607a804e8aab00945b5455181ea028a2a7c2611155055e84b89e3018622ec0ab41ed83da1dc2299c253009d0db60148e52835b007c29940a1801206b405380a506da02820d6c0090b9a06b405244e381ea00242e684e30aad152e00784090d650f8624f86010c0a180c2ab853107c210c431184888a6303d4298453388120fca298c553015f02bc029452188f2013a26ec00909b914665a4883089ef102441c44e38b6a029226ec0f5093e177c06d44a18d9e1282254c0270951127e004849e89b7187c3a88921039d12ae36786a90e8e187c22b872b08b62562254c2a51449129e062801b12c5128630f845708b60f7441788310da621d435489bb0ce1127e07a905b01b60e661cc8214814307bc05085b50b9911e67ac81870ae2014a238c0a3014e16fc0f7446d8bb62c1a235c0ff01550b7e551826b049a093c08982de88970c8441a442b88be275a209c42500a91046197856710a10fbe113822b01450e9e1b48367074e0eec1b4836701fe028a1e4c5610a510f1601490a2876f20a405443ab8aea141445a906a8753187c38187350e560d9486643a7815213dc051438b87160522145c47105150e96039847108aa13c40528533014d0e8e28b8eda873b01cc282853708ae11e41ce43a18a6a29cc285439d80e60e2622c8b610c1d0e1e30f82b504a20e5c36543858c02180c29443838c1a184c29443818ea21caa1bec83507b50dee2ef821286ef0ca40c3435b8a160d6c287436389661b7450041358452089c09a42df87f20b7c1fc865509de1ae4372435b8b5e14a21abc5350842100216fc2df0ca90d4e4998186868f1d44383434589760cee22c88e708a90cde19a871e864f01cc30f821f0b1a11645b085e709a90c8e2d785b708ad0c86035877a863f101c4bd431980e612bc2388454862f14e428543138b1a065c30a845885fb16bc0bb42fb906a0bbe56783da85a71c3c30342d1884a1002165ceff08be3c0a163c2f70e150a363a8821e851711e40bb428585ba028a124c1a308b1087e039858d032e096c23c8b52841b21446c6856707f5082622d840513550806033887c83ff017c1c141b380e206ca0fec26112e507ee316890483f3105437d41df92061152045c05f0115075e033891e83a70c9c3bc41d1804a2a82092c56d0249073e32f8b3a839710ac12441ab80e62d620cdc6590625065e331857e832b0a24586417d8cc60c820bdc02b04810126315804882c70e540b141798ad62db20aec077165105363158aba825f1a644ea41218ade0bba08ac337068d044e2b2851881df18a418c40ed866e0f22074c62d07cd0316008840f07b502be1998186813b1294155868c81270c24128408f85b20aea024c299046d00de16581d6805f18241128227076a07ec333844b005e00dc0c98199013a14c402485ed0be2171c50a80c514420d4439e88c10b42023c3b0865b0e65023e113822b044a238434f86b505a22872024c225044e112c04e8531011e00bc01b819304520664494855f045623843b581fb0cce182410d83b501260e841bc8a0902260124510873d118621e427184e91426287433c8178809307ec047876b089600bc01b81930332089411482271252157c04983a106ee28341bc8a09022603b4405833b074a08ac470866704360f1c1da804910da16840778a13022a06ac3448a1d050a02bc0744115810a0a32077c0490cce0894113868701de2872089c225044e0ef4308859d0b36288450983630e8103be113822b044a23841e383b5015e1b54074ca050d3e074a049c225044e112c04e8531011e00bc01b819304520664494855f045623843b581fb0cce18241da8093114e03a40d5834d059e03b42fa859d0b3628845098687143a1b5434f83630ec103b64628667044a086c11385ff0e7a012451040e9844e08ac11288e1043603a42ff84e309d2284c3458a1c81d3089411380e88127023c225802f006e064c1128229044e06644948323045623843b581fb043603b40d5809301d316742cd8a210d22284a049c44b044e089401780370332086c047876b032608ac470822912520c8c07681ab03f603a40498a2081db0d3416788b081d3023c225802f006e064c1128229044e066449483230abe08ac470876b03f6199c10d83510e7a22c446182d7059e21e450e81ab09c61a2c509409d811e112c0178037032608941148227033224a4191855f045623843b581fb0cce086c2e4837d013a28842ce83510e7a230c46288791162138c27482cf1426287434581aa813b00dc1be802f0b92023c2258193044a08a4113819912520c8c11588e10ed607ec10d809d0b36284c3438691143a06ac16b834d051502760fd844b005e00dc0c9819900920df42e4808f044a08a411389290abe) (ReplayFast.packedGroup 6 0x28cc263824700a6013c2118376898f03d4004905b01b2131c10a473580d601a47e7471d85520b0a38ac2a904fd02f614e80bc8c2b093c12682f70c290e1e30f8009056e130c2e88459070e03842ee82148e0301ac21546ff898e12d40bb45498a92131c20146fd88062d9425c8b828b27164c22b46fb80be3b1a37ac05d0de91be614486f5802e119c0e485ed07b915fe851857e8de7119c02d89b68dd714641ee46e986de1cb236fc61f001215e236ec2ab0d411b6645684c90a92127a36ac4a304051b061b2853086f71b3c09f80ad03ee0afc350837b15591ae60fb82a90d41092630f80091ada092477546b781ea029235ac0210d470aa451246a1933e200216fc2df05a118ce0108b2089b322b426482b70f7622ac26c804b07fd185614e82328bff019c535453b8a76108c20045fd8c4e187c00484bb068a14bc1ff83b5078e057437482bb0d8d15e60ae82488a5f002425d83450c361a644ff4163801222b415b87bb0992058c070452d80422daa22ec6390d521c3c3a387048897008433743978e160e5c3ba43218a761002124ca31097a0ffc1248402812b18b419086710642189c31580950cd619542bb86690d0e01ac22f84070a2e169c1ea87eb005620c44278ae9150e042c1b6857904c23daa1a3c029081a05c412a8044864318b42258689021e04fc313862b012a0fb408683210026003c2e48e69068e3bec1f083650a6213b421843658c16184c2448556868f18b422586890642003c00980951fda04347c5806b0c56171431385a91b6a36c4014849d039a118c22e840b1fea3fdc297852d0bfe1e5c7e585fd212e1ebc4268633088e3fcc2ba834686430254225862d1fda04347c5806b0c56171431385a91b6a36c4014832110aa3fd47fb83651fe60d1c2ba850520d6181c3c284950656185426d4689820e3d1a225c62b0d12145400b80290c4e02548079007021a101c28b85e908960f6a344c6a3002e1a8422f80290d6a01ac34446b58d46005c35080290a2e27f42ea46a38d42117c014813f0c4e19f43228407031a01ac3f585f91356125400a8011020e02541f68edb1d420f8472546a1812a16b400b863f0052189c80284070a2e0f6c41a8b691f9d19ee12a82408b5b041c7a545799ed622ac770457782163dea28ac1071e9d102e0fb849d00d600a41fb8647107620f42bc87c5216602fc0618153059203cc0ba867a839b07dc24e806b0052075c3f5831d0a5e14b4205884d1096425c05f80c3059203cc4ae886d0aee14540e687390b59169e22f85a68d23117c346c0170d13145c4db468782163de2342c06b093a15545ae467f8e1a1c8c382467d820e3d3233dc7970bfd19e60868f908ce3042c7b9466b821a042c7b4466982163dda32ac10b020e3c72326c51713f9191e24e88948c8b04340838f268c7f04347c74365893600a4190870910aa14bc29684470aee18ca1a3c7510c3e1cd439583650e8a0d04866860b07621c7c1a346338d9e210444d83f310021aa42058b6e8c63073c26d86df0dd118be08581071e351856309871e8c1f1d1439645fd83ee030c05f829f01e517ee36681ce89cb418427245f9a13e110a2e7c85515d116be03089b6812b025408685af0b9e172402e862d1f1517ce02f80691d5d17be3158eca8bd318ac7c945cf8b5e00140018107012a187c00485cf00ba3a843138ec9080e145c41c849508b2163476845cf8b5e00140018107021a187c0048f270c4e3e4420385ce8b5f041c085810d012a00242d785c90c5618b42e28f731e8e3e2c01480130392001c3d08fcb0512023422d81971fed16be08380950b5e005400b8ea08b5f041c085810d012a18ac31385af00523dc42f48f1d1ef23da42f78f7a8b5f189c3158107012a1dec2d788351d92403c2f98f4c8bdf07242f745f5851202322f9c467206d17c6144827c86f712541bd45af80121dec2d745ef802a0a242f745af880e187c42088350b5d17be23383270bdb1e9c04645e982163aaa2ebc5e9042917560868f868ba7017454545cd8ea21cd22e4c62d1d8517163168ff08b5318b47f7455f8abe1c322ccc467136d1576233805d136d154e02e877a89c7013c0ea8054873b0b9449d432788ce1392146c05d2145087e02d89aa812b18b41f6861f0012025414681071b663d1c0078e691fee087c7fa428d812a0024086810b1f963e2c7b980690052428c44688990c56189c7f88fef1fee3fd4255828d1fe5087e1ce828d043e065c2c683270ea6141c14584798ad215b42a940958c3e043408581070aba0254000801700223b6c725862b0c4e138c2e28f4f1e9a116c24a84c3080e0fcc2e68f50812b1574083810b0b3216a404a802b00520db47b58ee101ea0984127804f065211e204ac10d0216041c20385c90c3e002404a85cf8a2e20e424a84590b1a3e622e4cf1d0b923c9a2d4c599080e041c085861f00123d047b880290a2e20e424a84590b1a3f622ccc55d020e042c086861f0b9e189c7a68f911e023de4034851700521dec4db883508b6152c2718e6e8abb041c085810d0c3e00242ae8003002e004478e8f271e82392c0fb86271e9a101c2cc85cb092a11642c68f548b330a741518b191e69157601285990cde20d42ae862f080e1acc2d4455d804a019410e9097020e042c086861f0012189c7a68f911ef2145c0fb89b708b6)) (q (ReplayFast.packedGroup 6 0x40842a184010806101424a844f0a0e14441ed882f10e61b4c22e41d383a616b408380a10c420dec7a8865f1ea90dee08386cf07c2117c05084010806101424a837b0006110c426884b10e642fc02341d383a604341d1806b09410e8e255810b021a0284310845f002e26744eb84c7203a197c1d1802700423ed40b18f06898f005c22f86cf06f610141ff84950886212c41689e88957043422f8017070e150c4ce84a180da3e1a18ac2a5004e12a410e828120820c5411b41d38c7e19a480580a103a640243a7900c83a7005c2a184011f9e1cd42018495080a042c367871d06f63bfc2338ec709423eac0e986151cd9128615280270c661aaa21fc4a30e390dee050837a870f005c035838688470a9481d89e10d550dee1ec882f106221cc43a8046814302541bd80a102163dd21d5c45f20c50e96011857e86f7028432a837b014218ac2bb437b82160dec050866a86f702841bd86270d0d0dee28b801701420e94333801701420f3c2fe837b150d0e967bb806b08be26741d1c5431efd0dee050800907463e020abc1071c89028604a80a11f9a055c31580a11fa50bee1af82f482af02843a580a105f6055c22f8017021a3e1c035899d0a863f5a17dc2fb020e02847a042fb85f6009c00b8701021a02847c342fb820e02847a08027014204347e78f870dbe3bc403183aa840701ac01381f709461b720cfc2ab1001028617d873d05f60284013813f079e18ac3138515020e04347a68f2700d2067c00a80111d42392c1bd845f074a3b6c7a9810d020e150c36c840304063d421d2c069020e009c15181f7074a1eb4061849508060f862a18f52874b0a8c3138107004e1fb43ff897f0482256c7a982f704a60a042a1853b046a2db4385437b9e4e01a43138f4d0c561454013823d0c3e00242d684c70bfa0a8c7a8837b0dc218341d2419f820e043479386271e9a18ac28a8009079e067c5b485ad111e226c2fe8f5509563d42101c495054a1b3c10142fb8c560bec04a8ffd07c201a421143e18142009c00b877b106a145c82980a1004e005c3bd883505f602540048ff90a2e0f7422d819720050bee17d806500d201b421f42fb87c218ac00b80a1004e1dec28b82fb0a8640621f0c0a1004e005c0cf83e100ca01a421fc63f0dbe043477342c385460b0a1f0c0a1004e005c0cf83ab802e1dec41a851707b61414202840106ef150c805419f80da10aa050c095020e067c0508f48867700441bb40a1833e18ac28a819f020e3cd4050806d0e76117c315819f021a041c09f861f1e4e392c1308b19049e0a7417b833b002a3a840e98edb03ee08cc3fd884d209e09ec1d5833905023d54399892312ce299219dcb1904c2093c1c9819f014201b4083813f0bfe267476d854303a60cea124c40102421c2a0cfc0950c56067c1f082491f7d0f860cf862b1f5e067c00b80a100da117c4ce85431f65067e3158095033e3ff40cf824886ef103c00d89aa8493005c050806d087a0434083813f012a145c4fe843f0042006c24a8f8d1dfa39ac1f086f91d89074e086810704c20ddc127419f8492067c313862b002e0284036810d020e04fc8078f030a2e129c73882611632093c15983771d96074c230830f070f150c4ce4249833e005c050806d021a04fc22f873b133a140429e854304910cee0e9830e8493005c22f86270c5610f41e78517087e12541ff8f0702c6187480e8e7520261b3c24f848d1809067e3158017014201b408685ff0042118422f87830efe08743ea87c50bd23b2c0fb819e814302841248107012a3d2408384c68493028404a82491f5218ac04a833b1ffa189c3158017021a04fc04a80091dfa3fec28b83871ffe400c1d1c61f0b1a116424a84a0867702547fc4249814209243138017021a041c30f8009079e0cec29785790baa0e8a30ac517094d0e8e7808ee7074638f403484a68bab041c1308b19049e0e4c16083bb07820b642d2c2f504690cee31590070c4e005c0868107027e3e3c80287351dfe145c2538e6d04c2093c1bb86f91d8d0316443889b08b90286083809506763d2419d862b012a3fe47fe8fa90042019400b877f0f8a19bc41a8627020e025430f80091ff6145c4db86f3018a116c7628e6b08aa028458c849501c60a745a6433b820e169479a862b020e16b47a783cf0676125430f86270a5e0194010810d020e3c9c7a686b91ea116960328021002e19bc41a85a51f56145c282c61f001226dc1ed845b080a115c28284008b4b189c315810d0c3e0f3c2ea852f067612542d285e9002e0b0c15490168b4b0f3c19d84950c3e189c2978021002e19bc44d810d0c2a3e442d28f948c2b0f3c19d84950c3e189c2978021002e19bc41a8065043a07dc16186150552098428b8e73018a40422eac6270c7e008400b866f106a019410e81f70c2a098473690050a2e0312124c2491f55055e7ce874902ae3bc436f8fce82af00843a580170a2e175403181f70a5a087441a81568e97041c7a04749812a3f3239ec107012a3d2239dc0110e73006c2154737a18219d20cfc615045e067a0abc3db080a10041ff852b02ad0cee313861f0012100c1ff84550676158c2798699087518ce369821c833f116c0318009033d15ce22d8632898f3b6c36f8f4a887f15cc8309052833f029c05480e3038e02fc21f819e884704347c6437781ea) (q (ReplayFast.packedGroup 6 0x10cc11582251bee31e46738409059b29a4166890d017623e2166c22b044a0b323fac61b0c1213541e786170866338c63a8df31c42102425282e28fe3182411582250c36036406d82b709991f8e2ba8339005d1f7669f8d2504ae33023edc6170c1208941de861b076a00bc0d983408fa701b483e8b268f9b1f346fb8cd704ae36523e6c3c3044a0ef41e383b504521f046d290cb199a349425182ab03ae263c0a28aa88f831ed46738cc90f6f0a9424d899a8f6b127412b899b05463602293c003000225f2292c5250a4e05da372c6270dc904864a6812108322db44d747b1880e231a3d5c07701c10b6e12782db04a1061e2b681868f4f190c218479b85ce040219ec62706791e662b085b902ed1e5e03880730b29084e1ca816904251e5631682368eef13f43bb478b821a142a3c3c2e1160906961b481a48acf0ca42b3438b864a0e2a120c2a504810abe157890e8efb0ad44fd47378e6e09ea2b3c56712c9061e098818687130c8c1c447798a56191a2ebc0d90bae03723bbc2eb01f90dbe0b8800f023906de34b869306de06da1c4c56107110e0632f83808eeb103458447678ece0fa23b6c06108c211123b5cb61030a11623b4c343071e06f23b3c3eb034614323b2c3e907ce15843cc476388ee0f9a3a6cfdd05563e7a3a5c2a305563f521a3c00f068d191e03386468dfb1bf43984571804a15c2193c015064d15de00785768627198c18941fd878207f20f4c10703d1164e03c85928633198418c43638a5e22ac1b1874985d227ca39ec7bf02351cee25d84028e3b1094329470189f227e21d1c62707451be68688fa48dcb09cc11c462f897a100a2bcc0770af1187630e862e8dc320043d583f284b7002412d462f8056413482083f30c5e05ea2c9c6630b251b76129908c8db308e411d825f05210ace18382b304a11af61638ece8aa700542a946b9856e066a358c02b06fd19e635e82508cd300ac41c463fa0f20872319c60d0aad0ede1db865b09b3197480643b7a036198c803425b84b611ec14c83b7029903fe17380fe86c7132445687bb056e13641ff856306c610ea317c25315f5187636686aa88271e1c8444233804619ba0acc1f7046503b607682d104e605642094615803a1fda2ffc263046d15fe02f8e968abb002414c80490096029a163c2530091091616382448a5b061c2ac44ab906a2154255450585ee05aa1d2c06507490e5e1cb8704851b005414644c783ee008435044a18cc6116222ec70d0d76100a0e9c69903a5011e367804686ff01a4091c2a521461fb43ff812286fb00542ae437b854a048e13d8945048103b61398425024603b4209412384e60dfc0918412862b107437240ed81da194a16cc0111c950b0e13183a304721e3c1e182f482af055c161845c83a71f4c58c8261167e093c11c82d907262b7c0a44157858604340838f2701420b0c083810b03a6199c18a8f1f19e63c8422f806b074618bc1bd8157098e26921bdc011003a275a18ac0a10586041c333831506f600441be84a1098e041c72544c78bfe1882250c9a51c9d0df616181d30cf90dee18a80a10586041c08681d30cce00241e7837b06fa14142d681070142117c03589d70036009c31085ff1c8d0df63338f61134a117c0358a2b1c9d0dee7af8f6308be01ac4eb8021004e3b740b18f3a862b0b0c08381d30cce1a7c18a80111e9a269472543158d3e0b0c08381d30cce16b47a689a508be01ac5158e4a858702840858315058621847be82c3062a005c80e80a10a860df431042c38142074c00b810d0cce00241e782c30cd63e3c33c850508be3e0c01384a085870c5400b810b03a6199c0508009079e0b0c7bb8f7d1ef2141422f806b1ed6275c00e86210bfe394a161c2c3062a005c0e980a10c4214b41bd865f20410dee33389a51ce615fc80442c3862a005c0858667014200241e7854306f6131c20190091eee125426485051f9e3bfc1618faa8bff2a8c35889e68957117c03584aa8bfb08e42eac78f05e914b6086902f204e117c03589d70042009c78c81631f850e8e4f88263047226cc11b4315862a0e8c08680a114fe3e621d1c3150d3e005c08581d30cce028453f9015134a14b42fe8fd700d2428c3ff85d51f6a0e8c7c045d593e2098c14e89f48a5b028453f86210216150c2008403080a12f422785070a220f6c41a8f0900c614b43bd80191ca50c5634f8017062a074c31f845f021a199c3358679134a396400d84a18942275a18ac1d3062900d656f8034862b1a7c00b810b0cce028400483cf062a117c03589d706f617547bc89a51ca600742828f6a8bab006c2ea45fd8216175400d8f7e8bab404c4d28e74862b02840858009079e40147bb83150a0a3eaa18acfcf0e6a0c52282c2630a0915fe00d870087230e443b1457780361d92297c4c9056e28043dd4505847208dc3c7824f049a2b7c16c829b07262d1c14843458cc20d121bec66106fa3f52263c0a10c42005c1e7854306f6100420190090cd2125445686bf0d763bfc7e78705058615bc7d58b1912d9083e00d8171081e083a255c87f07b10e1e22f806b13390dee22f838683a70dec0e9845d820e02841f0c6210cc63d521d1c06906290dee00b81d301421884330837b150e40747ea854306fb10042018405097a113c7828507089614441be437b8142188433180170d9e) (ReplayFast.packedGroup 6 0xa0402c803d00120894114811102ce02742958d771ad236046b9882b108a2c72088c22b044a182430d84cd078e0ed415e80df00b200f40e088250322044401c82a30552360201cc05904560894114827b131e244455487fb209a034c1fb8405007205140288c5482230f1c1da82bd044e08a46fb84d11a1a34bc522898f02221ad20e0c1c11bd620fc6fb41c1893a12947044191878e0ed415e86090c3613341128227045236646d28d951a4a33fc24e8845148a263c5548111028a1c2204ec225045205940b382f70a5606446d2809d1b2906464ad904312fd00f611582250c12186c26683c7076a0af406f8cd719ce333466d8cc9107e0a940c8803d193d02661de83c701321a0414d419199ce33342998cbc82d718241de8611078e217432f829b01731e5c3fa40b18cda209a018c0310456089406c852701b61afc2de407f821206f201ec02b044a08a4826904107ee40d4295850480630c4414083b515f2023c3da807f1bd635dc66d82a3016200c464f82a304560894114904d208225fc0bd82f704a605ac595852b007a31b2018cd591aee0a8c012822b044a08a469981f7128623d413d87fb0ffe4104851817b0062094c5958c6c816301fc66d87b51aee0a8c57c828104f601fc66d87b51aee0a8c1888deb076a023c57c822b044a08a43fd87ff209a41044bf817b05ee094c5958c6d016205ac295803d92f600f401d88d6816331b469989a911e23442043c74f104d01fe1888af9076a023c304861b099e1ed46688281045608941138229016212746b9895b05461ffc837807f11ea238c46b808720ee15d40c88d57074a06f408881051a19021e140845b1682329c04383a480ff256c3ff906f0546127411282270452070405a8a0900fe111422d80831682329a03fc3bd076a15d401783a5022201fc6868ca70fee1f6a058c281017206ec37b857d13362c9c2ad834f06f20a8c14f80b1109a213c6b9904d063601fc3bf431b844a08a40e080d3187e08ac112821b0452101401c84e718b603cc02b8823045a0eb418d8ab28def06ec114822503820a0422d8b4101063254653802b12b60a8c3fd904d20820fcc59e817a837708941138a450166285205cc2810456089411383bd078e08a448888fd11b623a415180b91ae606ec22d8b41053632543158461010e35bc1f384050dee034a0ddc3c3044a089c1de83c7076a15f45938339031e213c6a581bb020a1dfc08887a88f6b0c44304861b099e0ed40478af90a4e0f0c1158225044e0ef41e382291b32432c6ca8ccd093a1f0447e88db0f6a029422d87eb03ae0c74202852b028a2134692904102d60bdc8468253007a015c62f47b59b2a1274113822b11d208941de83c70536326431587b5079611840438d910f9b0f9c2028b848f6b19643da47c18f8212741128227077a0f1c11481c1016628543e6829b1932196404187b515b51f36115822704521f323e0c49d0456089c114898f12221f043e6c0a508b61fac202803900a2317a3e0c22b1222089c52283bd078e0a6c64c865901062e043dac68b0d8d149e1888609078608ac11383bd0c360f1c1da8229099a0af459887b50532149c6cc8da5219636546668c99107e0aac522891101ca020c62f8b130fd5149e3da82990c12186c18884cd16622be41e383b5057a0a0411582270a4e1f043e68df71b02339c659849d0546202a3e6c7c1078e0ed415e822b044e20fc3e68cc919060a94405ca45010624423e6c3c7076a0af411582270452211413d8a45131e24443fd8083209a410464a8ca702f62b9c20280d28a4f182430d84cd0a4e38223dac7b500151f063e08cd704ae37da3dac3bd078e0a6c1158227014a116c304861b0622133459883b5057a0a043da8d9902161f323dac80b1bee38243da8ce69017182430d84cd0a4e095c3e08cd68a4f089411382291bd635dc66d84a505560e94522898f1552149c08881431a22422c6994311877a0f1c433829b10be209c140861b0c220ed41a083110cbe16f4310874500de189c396808f12761d4436384951c1a0ef41da8341005e15d4588844710aa36a46b6878d10150c461888dc890cf217c067882690bf0c446e483bd078e19b4038829b10bb18ac59b431186222174336807519a114ce2998cc090bb0c441e383b50d3e0af4304822b044a0ef43088341005e1654067829b19a201bc06c4533854a09ec3fd90410ffe08ac114802711e209042998c4c8623182430d869f015a134c188885b8a86100a42cc0cf053516f61de83c70b7a188414d862d168d212e1de83c721a210645a3829a86231fbc1da86090d3e211430d80ad09a60f1c15e83c3044a08a4188884b131e2aa45ba81431a8521161e183bd078e0ed4422484b89463832422c2a90556432a421c22b044e0024052483f8936128c66b483d962a09ea414c4ff005d209e30486110b2a1fd2412c02300423482410c3c7077a1a9c14d86810b79207e00a89aa859b08ac11282cc903b08ac11480509017256c66847f7820a0d023fac02f077a0ed41a146a781320f3c14c8b4710161884050800a88671fdc40983c70c3624ec1e7861708661fd435382e319be12946f7481395c231c42048dee9023004400b8c5090170ef41da844d0cc6201e1a1802e8d4f186c1e7861708662b8436782e316fa1a9c5fc47f78c36182426a83cf0c2e)))) (q (q (ReplayFast.packedGroup 6 0xf343ff44e78456089c48d8b5b010229b2268c40917091336852827e88bb08ac1128229017602dc469443388c241da1fbc02103ee29421e6c14121450c460868310879718b401882368323041c0c8439f81022912188c225044e0c421a4c085146d0c6e113822b0fc218b4018823a8623163c03c81bc861b10143c942e3807234a216ac543080104260308868813b148c49b407f80ba257a021c45b01d100f60fa8042807301fc018810b021200bc30b822b044a089c1de861b0c220ed401c803d0d320d046de87db18c636cc64e81bd00ea122c2308cd1048e039421d8dc1081e245a01ec10b007900e603f80310c5a08dc01c8263067a01fc0858109005e182411583bd0c360f1c1da8d8b068236f43ed8d6d0692318c0958c9d099e36e466882bb093a0a8c0728910807301fc018862d046e042c084802f044a0ef41da822902ca0d046e0812b10c6334404e869918c600e43f78db8813b0f0c1e38d6d069209d404e8db880ff04240178225044e0ef41da8341037601fa15ec8ed1212022448e414384560894113814307960af45a2808114850af605980b715b505e600b877a821315d4112822902f204242c78dbd04ae334415e8166859b18a434d42bd8a561fbc3238db8853f08ac11383ef0d4e02920bcc3bd076a0d046a88d8b161e15d430483c3044a1844114810b0fde36e414f8c9d057a00c42ca8dbd059a064468180130d0a33440b381650a56151c18687f102f2101443b801f0d32318a166cdbd193a0894113861b0c2236cc245846103620a240678dc4857b16346e8429f8fde36e40858575057a064414f8d03001e318c34c809d1ad90af66d982bd00621a9c0398b40857b1fbc6dc810b0aea089411483ef00e601bc0b38dbd0ef2334214fcd510456089c3f080311b7a0fbc342806f19a1095e03a866c848f189c2ff41bb877a0ed403c83408323089c1148523026d05e61de861b0c220ed403a806f12de0d04414809a82d711d409e409d84560894114816502ce013c17b852b04e6027206ac49b0bf10266230868c806700cc04c40b988ca0a8c4a840b19a221a346ec40338e9e18441de885d0e86186c018822b044e209c4d1848f0c4201d411b823b0012182411283c7076a08a41a1802f01620aec05c84cf01aa059c01940d58786089c1de822909fe04dc17a403387860ed4185850b0e1a1c2c3578179067a192c074803301aa318c668822b044a050c07283ca828708ac112814302d6064404488f3017624020c8c22b044a089c47180bb11c105ae1128227010a02d40418a068287044404181ba822308ac1138907011223a206ac3c3077a0f1c1da8c49194e10244e64033859a00ca05cc3c3076a0d242a1830b08b902c659f8263166a02c42a184030a161aec0bc870481630f1c30d82631276184424786170c1208ac11384cf087203a40888033059a091c05883cd19563234653849d028502c61158225122e2b4405a8be4806708ac1138c8319c60f3416a40318062035401980b111561fc4117816a816302c40c880d50c12186c26780331b9a0ef430883c70c3e18ac2de829b09b602e2058c0b1006506460198627016305ac04cc74f016100ce1e383b50c12186c06a84cd053e0b0401886990c2e27c412684390dce08bc310803301621d8404c80e902220b3466d8ce7107e0b8a019c0310d32373406a86090c36133414f83c7076a0b044f8824d045e0af40498af905020ef4067800b0536210c22d81910622070418d80331bee31e401c8e16806708ac12b82a90d6a31b4019891086370f1c1da86090c360354266829f058200c434c8c5f1b2a00e46ce43118c360f1c3738617087218242668cdb189a337c6738ce319ae10344b542bd8c2e186c21c83c7076a0b041de80090c42033c04c829b01d21f6c0888725059a10cc669429f845608941de83c7057a036a06ac3bd076a03541a083c70635035601780d51b9a0ef430883c710ba0a6c49788270cbe1d4430740d5806237342a184030802182430d84d3053e27c406a884b01610a7e304861b006237342a1840309a612542ba8dbd161e111c42a878d109a1b4c34c82810c2e08ac112896d0622209c067829f0012036414e827b1b4a36844008d9c86370d0c067892f05350c4631686090c360684336816b09a5050e112822915a62ec40a189d0853f0ef41e3905510b108b666d8c6d0da232aa0cdcc6d02e234420c8c7dd1a65044608888131ba904d618782508073185c304861b07da10342678439059900c601880391ad900c60188009007b0f0c11283b5045205940b38547061900e601883110502182430d83b5007a34cc6928d2f00560c6c04784cf19820a8c24e8038807b00f409a819100620ef41e3874f104e01c459b829a83230c44304861b078e0ed430f862b063624ec0c841359b7a009c018831105020a7a01ec031001208b409a803d0c4e00c41888609077a186c1e383b50636023c267819b053601c4043431b80620ef41e382bd80ea01bc42c8826845b189c1e183b5061636f4013803106220a0430483bd0c360f1c116829f0e9e209c03a8071073e133c0cd829a853f36e46c586090456089430d83c7076a133415e8dc901be0a9441f803919a105ae0b586208323023c26786c68223204c6ee840d18c902761e1822b078e08a412982751626032a01ec0310622) (ReplayFast.packedGroup 6 0x1403882290456035c05f814f04a6052c6248129008a1e7c42a414b8452001411580d70c3618440a5814110ba123a0a7c29f00f200c43ca8004829702fc04180810a6608b20a3c66d053d04a62238caa810f00bc14f800505c608ac11282270452006c0a5814f028e24a44698947010e035c2be815d0062250404083f71891021e1718021053e00e41158225047e335c5958075034e0362017c29f06220fbc14f8225044e04a404382e315f20fbc14f80bf0072185c304802f1bd6335c6ca80210cde21542238a810b2207041ea854c805f00bc66841b38a862a02017cd8b0452001411580d70afa2be401881b3067200ba0d9c0bf0ef62154087829f0456089408685910366112422384cd016e23fa0d9c2e3033606ca224c77b10aa1414223402f853e164401743ef84ae37f457c80310452001411580d70afa0a7c086819105c61824308844919b6066c0d9844d19561e5c1f7444d8452001411580d718da0b8c0c8819b017e039446e821d09fe1e74186804083670a7c30b860904560894113861b045206cc49e88df130a02046554449877a0ed440380bf0452001411580d70afa2be43bd8855088e111422d8495000a100c27f87c884af095c14f443b893a0c721eac005077a18443a783810c521d121aac0bf13b60b8a18dc4750cba1a4a14fc0050c5a0014310822b044e0ef41e383b5068200bc14f87e10cba1134330844f0536156c1608c9d0286334214fc005077a00c40c883c321bd08fe1718029003631a2104cd110946346a05fc0bf000a06441aa831a836341bc5744117800a18b43108661006502fe64e8013010f00140c88d02800b045c188808707aa045c00283bd076a0d041ff8449005d021e08b8005053e11ec043848b07aa057411f8db308b61014212857d1355021e1048117000a0a7c23d83d502ba36cc0438cad19be005405f81b1080a20720d8c2e31b6615cc00240bf847e36cc1718209022e0f540ae808719be0084002829f08f632b400a877f0f8a07dc30b861b087631c407280be810f0b8c1048117000a0a7c23d83d502ba08fc6d9845b06761224202881d1892313400a80870d3a045c1ea815d0912101440e857d05c636cc002845b047e0cec08b829f08f6089c1148c49002a06c2244c48905c636cc002845b047e0cec08b829f08f60f540ae8c490afa207a244c11707aa05741718489004e008434c8cc88913045c002829f08f608fc6d9845b091226aa104c22b045217fc62c80511b66045c002829f08f6324400a82e307aa05746628021047e082205fc897017d17fe6d982e3000a116c11f833b1aba045c14f847b0bfd0a7e6d981170c22186c14f800487ab045c0028db30c3618441ea829f892601cc14f411982e2269c3df811887ab36e411f8117000a11ec1ea85ff8cba25d2245c0051b66208400a8011067a31221eac117000a11ec6d983d50913005464e43d585c600a40028db308b626ac6d988130c36185c218881c847f08fc1ea8c9100be35321eac059053e36ca11fc0591b660a7c034805d1931045e08b8db30c22186c002848b00b20a7a08bcdb307aa183c40886110c360014245845b05c6122428b868d07ba006c2be883118be31b408b823e891317fc308861b000a209c3078db307aa122422d82e318a20cec8688d148c1f36cc1ea860f0022318a307c3d50c22186c002848b1b660a7c037857d0452089c00481370a22016422d89b68afb15f417143d5800a36cc308861b0916116c115822704520a7c004805900a210143ed85750c1e04dc28883d51062213c2228dbc8c1f0ef4308861b000a122c24483c305ea05322ffc0050456089c30d8611079a122a299d07d08810fde1158227079b00c44d141bb86920504041819d811223520a0c22b044e08a41a4892d010a2342043c2e300421e0c3ea819c800b36cc0028015010e05046e840059ba200140a0c58d0cc600bc0dd8456800b021c00283f705c60ef41da803101620f341a481410ef621542998d4d1ab21a0483b453387ee0b8c01880b1079a0d240a08dd113722c021fbc07d15f902c605885328693089c1148349127104a603a8128869308ac1148981010223620cec1f7033a1f8c1fb41b1820e26e409b40b18456089411380b11426020447d40b1845608941138089010a2382002c031010e017400281b1016211842ff868d19fd02c630b86110a52017411582271a2202c40e48517069223aa2ffc55310aa06341de83b50d0210ca0d8c1b1044e08a454c41b1800a021c02e8dd10a220df40d843cd88c236f20d8c9b708c2033c70240878456089c01880ab193900166e8822b044e00c40558087000a3274171801b004e0f0c1de83c7076a06c430790ca83630ce4112822708c206c4171801b05120f3434c80cf18e90f3617180271ad9021e171801b004e31b434c8d76800b08ac1138dd1006202ac171801b004e00140c6861b078e17fc64a8d6918b611841e682891afa196c315833d0d2e021c37346818aea0d04017460f8d32317a2ffc22b044e37442de803101560b8c00d8029000a186c1e382470d32312462f8c6908c20f341b182890dce31d432d89528b7b0b8c010801b004e332434c8c4c8afb006c0108c4c8ab701dc5984533845608941138a9b140e020c479452785c6008402f8505817613321e6c2e3044a08a413e89811536)) (q (ReplayFast.packedGroup 6 0x4d61ff840109d604d204bc8030b7e002c11d809706d207c21dac2f70db9011658f8044875b05fc153c055009e13ec21841bd837a0a9c0e143a38aea418a1cfc52b150a0f6a1c5c57513b90e26347872c86e3117c3f540cda156170c1f980cd07b10d162c783450a1d02062a3808109c10d662a2808686ab148c5804139827204da1a4c411026d0d1630f858f00f206142864327880e21941934087810e143a1a1c40316ca02ca19ac58d0a190ca63a8865f0d89086610c8991042d0c4e038806f042d0b061d783bb05810c4620d83fe8607176c26942fd87361d7a17cc51f0f910ba6228861f07d50b8e00a85ae85af0ba432487de857b177c10b42a7871e086214fc5b709e602c210dc4e904350a4629f850e8517093412789af0f2a00d61c98034850f146c05842838cc209fe23b811684fb13b405842679cd2101c7354257847e39a473584071cdd08fe3dc822d881a103c7f5422b8ad2142a114c4b30161089e29e80b08427084c10b42259fe2118480342218b061cca10dc2d701e108461dd83c105e9082608385230009081e184854702da227c28741fb8122013a0fcc0950c41040e081817f02cd077e1328267011107762e0837103dd076632f85cc838313ac0dfc42707cd06ee2f083e709d6066a0d7c50b08da143a0d4c33d0c4e09cc0768597034d035e31283e708fe035a0d3c42500a5068e3318578800b0014285417ba13605ea0cec01109ed00160028766806b001401a419b800a1d920c8c0050a4906260028798830b00141c44177800a1daa0bac005071505ce00286d882bb00141d1414f800a1bfa0a5c0050df905260028312828f00141454145800a0d120a1c0050521050600281a2826b00140fd412d800a1862094c00503f1045e00281de822b00141104111800a081a06bc00503b1030e00281ae817f00140d440bb800a04b205ac005031102ce0028184816300140bb4089800a0522043c0050806176c5b2850b07420bf2041c56b022a1c7c181816881030c24127870b0c820cd42b5871e80eb00543d8403f80ee0be201cc7950c4e03a4345865080670a4c17487948063018445b402f82ce0ca40c54005800a089c115802f0fc20f3414f402f800a064414f814700ea16f403c8c9d010e02fc00282e3045608a401c803119b600bc6f580d718da066c072821d0f3a00fc12983ca805f0a7c0a3807900ea00e40188cdb1b320014308802f0c36123c31485bd193a021c05f82e30c12089c1e383b507da1dfc26787c5166e0b0470481c105521ad41cf8b4c806300c414f814700ea333405f85bd010e1dec42a80050c2200bc30d8079091e18a422d844309462cdc6d24031817e0a7c0a380750b7a021c3bd885521461ffc0028611005e186c03c848f0c5200c464e845b04560894113822920ee2c9c2ba81bf067209f413f82870506020c11d83cb05da094c0408c4d01ae20fc0198ce681030a7c0a380750b7a021c05f821d0f3a1e0c3df8c9d05c605c41aa8081007d020e2e3800505c608ac112821b044e08a424b849d054e02ec05b845d11c205cc0b881750b3e1f0c62080d7187100e60028611005e186c14f814700f2123c31480750b7a116c05f8cff1a2232f43378855164e2cdc104402f853e182430d8257005e00e464183110062133c66d8083107e339c0448033806633aa01cc02f04ae00e405a8ca7193230ec2de8087053e02fc00282e30c1208ac11282270c3608a41888191099e32ac643849d0252428c3bd85750ffe21540df8b270672133413e80b311b623a4058817506b2137c10840b5805e00e46538c991876095c2de8087053e063405f800505c6182411582250436089c30d82290622064401884cf1956321c24e8adb153a04a447e8a150efe0b3c1ac859b0f8a0774061894f0fae0a9c0b983ac807300bc12b829f062200e2058c087017e0b8c0a280858ef621041f840398072185c304861b0062133c0588083038202d404281170a99021617180b1028205141158227057900be04283ed005e15d41128227053e06fc19c8229000a08ac06b82570b7a021c05f82e3022232646248191190e05c44d3821d099a42cc3ce829d05463254128824d05ee094c3b78150822302141f6802f0aea04440188225044e0a7c0df83390452001411580d704ae16f404380bf007218241e1861b076a02c40a18c5f0a4e1334041829d0546134c0448033026a316a0a1c00503220fb40178575022200c40428225044e0a7c0df833904ae16f404380bf05c603940a0817119fe050c2664141845608a41a4819d0281050e04283ed005e15d40888031053a050c1128227053e06fc1de83b50686001414f8a8107f203a2042c229000a08ac06b8257190602146264111853e164c3fa4085853e0014171822b04520c440c88031197a05c40dd4083844e139c0888085010628d2043cb0f010d02263168004810f0a7c112822700b22d0a017c29f044a089c0178059161e2d0a017c02f010e36e4295829f017e0014171822b044e08a406b8147001201c403c80310802100c24a8089028a04a4058845b07be04dc299819a825302fc83e8128811314ac20184950802101414f814700f200c40388229000a08ac06b80bf044e052c46888d50ef6087442a879d02520104044844118d9052e304861b053e01d403c840309a6125420084050062) (q (ReplayFast.packedGroup 6 0x100a2afc079021a0522296c7e902810c5e18b83ac898f038c05544c18efe1dec4278205906a2a5204fc09f040912fe180849084ef1964311827683bf077c126448380ca0a8c31f446985121cda20bc61f139d06461ff819108010fd623281c9002617d2191c0950012423c3b18805064615a4190c4c101610b7e31080958c5a0252122c4170a6a1002110c1f700c605c41fa89a682df052c7ac4163897e02c20acc06d00ca3bfa0a0c06300422cba087c141004e043a0a0c1411dbe007471c4141804600840a04153882e0c820a5c33312f1050600c8e50821f008400d8e3a81d7120c1f240c580261e0a05ec62305bd02860f8824e812b02842af80a11f96028431385a90c56171404a8feb031a1a24338810f027e03147d380bd0042006c77d8e6902a61b7c1308b190f1a3fb414e827b032a0a042e4896706ca14b2062c0a10ce218ac2e286270b52009c0628efb014219c431385a90c56171404a8feb1fea052c7fb85431fda10041018ff30f0a181c2b78722818b02540508feb1fea150c42d88ad080212547f984050d9e0a940628469213a1c3c12240bd812a02847f58069001218ac31380bd1fda05040a286df092a3fcc77d82a9098d02f6050862b027e02547f5861f0d12043c05e878d16d2003c73482611632093c14e904f04f60ce41408ff7046a259c2368a2905ea150c29d83430e7e088205ec0a10d12043c31585c50c4e16a409f80951fd6063430f80bd001e39a40a98261163202b4127829d07260bdc0ac87fb209e09ec19c82811fee08d42368211145203ac42d41539136028477d8e6902c62c647f9829d1002125442d8ff4817b063405080bd1df6058c7f986cf1fea216c2a184950802101406240bd80d21e0c85980bd02e2054a05ec1f7043a425c3c190b3014239a40a9816f04c2013c58c80e30179054e0fb815302a214ac17b84030b5609422afc10d1f150e3e17b855e81b3002407a85af071e0362263cff31df616a426385c48297028404a8feb1fea3fdc2a1814a82830ffc30f8009080611640a084548c831a6c3208eec8d371d3415182a91f750d261a4813a8d331604058421f88ce087a1cac06705561b520b0c39502c11a5e184816c8d270184230833a812f18b404b468f80ca1ad2022c01f0089010600d80408b3300542cc457d80ca15f2244c025091111b6192846c86bf00441af426780ce1b5a0f6c01f03d908b611682668d1700ac0f645098a12436a1e3c56921fd081e03283c6820b04141034031802a00c2342c62715c903fe31680fe8d0301944c5467b803e252a18bc107062d0c6e314831a84f701b413d467780da111a076c62701d9044608581108cdf13241ff4345821a0d1214fc569053d0b0e31382c2894f004425344fb8e16178c38340ff81de121414c8049029a0b5c8718508809713ec02580fe8a131e54316864301d228ec284869b0cb20b5a022c40d04aa01144a54041802e05c4020459980be16620aac1710f3a278c2bb893102a919b600e867a83ff119c0ff44ef89de1b2a328c7510f0119063208f0c8ac7158c27d80b08c830a9477944b780da20f20bdc02b02f5036e06d84cb096d186e185870a8c33127457f461780ce01947e74611817e143a1a0c38d07e20d0225bc4b701610e462f1839085cb0b9437345b18b621764058460f8a860fea304c5330b1602c22b6c42d0f2615b402845ff881225ea2edc307060202221a4c3490a151736331858d08a110be23a862915b205aa0cdc4a3137a11320c3c19b08010566031815880af056c4ef842f067a1b94139809f00ae0cbc0c345c185020cf22dfc0bf0a0d157607784850ab9096e039825b001516f600f840909362bfa2d7c06f01ea175a2d1c2a312b6008c85c4119801e046201cc273085e00e22cdc1e11345165e1209043078510660078774838310640e045938d9e2e1a021c405008505fe0bf80508733065c331858d08b6116424a885281bb036c1cc80dc8afb0aa44c589e1100115e623780b08ae7101c1e6435982160d622b2c4ad132d156e31282088a9b01dc0a445338a1e1434293c53d0a4b147c05840a7814a2dfc0534505880e222418f44f7802a1bca1cfc0a1080e0e7c18f44e7896211520e0c62508020ffc0e0862503350fd6859815287a30e7c1fa404183ea0102141c073050505a60b483d10e1513162b2870a8453131411444b38b6e02c2245c75b060e1e0201ac253049e08e41268035046d08ae008848b0012005473a815d079e38cc737822b00e612cc73582671cda0dc473880cf1ced08ae2a18401045625b216dc2b305b6022224bd0c9092d12ce82a8e3c892f05cc1798088891741fc16c4489894a1b820eec0ab0d3607140ee42d9802e0b6223dc47b002e00540088e3088f711ec726800d1d4511ee009800f1c6911b6754830e88bb184c881444fa15641bc100444d80ce1ca2224c5df1605110e2a1808686bf10242d1417586be05d218ac653062a193a0cdc5e103350b5620c82d48883189c310442580e60522208c62d03a50fde202857687e30ebc1dd82ba87df119c144867687ab019438a43cd802e1aca186c62d047608dc176825306de15dc288830c832317840c843cb8a1a142c2c0853701610c5e28e8316878f262c25287cb01a50f0e1528b0c877b128c230831c83e30c04183814283230f9c1f484eb0321) (ReplayFast.packedGroup 6 0xd26083834885c71184171441d802216f213cc535083909a638d89c504d2093a0f1c10d03c609e20f2c1e51c7a008472941e58032006c77041bd80e2043430081e50b0a06f2279d073164d12d625a89968483090459c89a0886313cc319843088e303d429083b10772175c34d84708def415476146f3a0aa3b1217ec88505f91ba682a8ec8827b116c09e46e7a15641bc1ef447988f214c21efc49b15d20f7c1f946e19fb6055c7f1441d8a7a107236fc2412011166e140859a8dbb160c2c046d980d2017476043b580562ba406a8421109a1014295904107690fa6015849b07d20902353c06f211519663bd885508c21db454889b6876b25c41da893e8c0f1d3c73945b38cbe1d4437481768a5b1d3c7a844ef8e9e4042266c74f1fe512ce25182ab0a5a2cb2240c74f1ffd0c76251831c88b3126c32c444d8c52188c24080050a36160208ac523022a11fc06143e9a12606b20bdcb2d02f61fb4295906f0a1e15d422643a18cbe1d4427783288107151c27080830c0d082e29186a683b30e84043853d0965066601180630546082c2668199215105de3a8865f03b21cb42d98744817716343318009012a065c22c817708e6141c05d83e8816b02d43b1445185461142105c06500460a8c10546d780be3a3a066c40901990b7e331807305bd18f60fc814885a70b4c31e446f80ee198c16fc2df029105de23785b708ea163436b800902ed0f0e01584a50f9e0f0a36bc58d0e62114c2f1c5e316a504f6202813c8b9b125422d85cc8303060410944e780ba01a40318e90864711dc27383228dab007471f44838046120a369c53f09ab0e14283443785e213521d9c3350e62163433184370a7a0e442dc873307661caa362c51f02c50f7e22d840507bd1b0e08590548b03042c2c046a78d4e030a35fc49b0cad1ad6030806d1d591a7620486588cdf121426b452f85aa061a28cc66f0a5e1464455469b85020a7413d465990720fcc288883b0a1a213c4c146578e1226c48544649893640fc321c9b10ced161e2a385868b07160c4da426b84d61c7220ec0b1083a159231fcf930d9e3e52190c4850c85061e2a1824508022d94201867f017e061c17c83208bbb177433f43e788fe0f9a001c0d50006214a2e7cb670b9d18765b382048c33005442946118a5640fa304c6d30c3916c604e8523020e2d7c35383a10a7a16c435980b08bab2d7c20d81bb07fd10ee22f843a8acb159420041a980da13020d3c0ff0cb2195a09ac13501d105ee25282ab02f503261398aa30352279c0d380c90eed16d6316820904c612fc2ea89ae8b0f042c27083090102143c38686210bba1c94583456b8bbe040a2b4c511118d011600781710089104e01184128acb12bc1ff45618e4a1c122a2c835079913ae1558488843f005410f44b3816208a420f83fe8927101c1b8448f892a0bf2216c42d0d39099630c8452815f1d44303856b0cfd0146057805082ef124c247851b0cc605dc5a940fb89d612ca027c0fb04ca013a258c5dd0e1912be29a814e8427084c0b341858a1a0614287445180561034856866c84ef0a6413b402f821600ba1fcc51f0ad10b3632e82cc87970f2c2c3850c87cb01cc05341638cc211442578162836f18a40db432189da02ca0dbc65d036d04ee2588320813b148c04e83e50836091429181070a7a15141f2841507f214cc05885b5027505b6122816c8a4b05ac37143fb812a021a1efc09507cd0d8628f86990162115c32480090a1d06be28f85270c2218240d783fa82db05b42b28361097218fa0b6c2e90c3e0fac28d851f0802105405884b9080500be017816c830f13ac21b8507012a0f7c0c342878b6e0a1a1cec51b0d310d9e36782a508d10a6e108836705350bae51182eb07390bee86d88af05f513ce279843088a7158429242e985d214f429a8579095a0fe429383e485d3265c29e85350af2149c34c82e886c3159434c845085c30b841b0414781761d8a080c0770d3202c4229814705e20434080431189e20c4204dc41b0d4e1a6c1f282f1013510e605886af01d6189421c46b38a3e1432075c51f01d51abe28f890a8d4f10541f284eb132d0e464e7839113591a7621480b08d3702541f4427d8af2147c2e6827d07cd135626a85cc8767051434d410181ba040457a83b3147915e623985788d37150c1c846498bb2178422844e780ee139a31fc2f90161188e23e84290279186621483e6890318a4240851f07d5160605880bf0a82143a1d1c4e10a8e14441d1850e88432ba4832903e840b215410240d3894a42ac069420d96ca1084200413b8276083409b45198c921d2227cc01508ce18fa25dc4670a320f6217ec66d1126188a14fc0110f1221220a2c29f097605141ff86050c3212ec33084f309f2115436386c3162e150c17e41458b02051428646998b0e1a622c0c1450b0e160405885350a150a7e25d866107fe1cec29e84ff053e11421ceca23073a0eec23845ed839217b230cc1450c3117b600a85ed07b118fe3fc8194828b00240a24619897618642e6463b802a006410f462384aa18ea106c32f0419186625d873b066a0ffc29e829e884310840584173812a002404483a702e517d612e825f011116be03390a2898b14ac26245ab804a019c30c456986861c1216ec0950015075604a8442818f015402780c705ba07521f1c3e31256))))) (q (q (q (ReplayFast.packedGroup 6 0x1a404d9055018e11ec0678e7b20463d6c8128ed50036045654483f481bb026c82a809d010e0134063847b019e399c7f2801b00d6078a063cb1904c2031c005409d831a1a7c04d81070b06415404384af0aca14d429e8279080a158c05880dd083e016409281390a2213fc06783910c3e02747fa83db105e20c441a887310ea1dec00d8e871c6e3a2c7448465008d026e04d810f025204547fb814b0885054e1d887608297026c04a81570c42197480d412d80b601947564129822a4082092c14b10a1045604d8a7f0136051404a862b0765026e092811502a6026c8154115822a0492073c51101cd0496092809b20190496092809b03ca402a092c09b06ee0c0a08ac09b0a5e402a087c2e902da100420184b9025103f605d8730816712b44e1404d8296013204fc22903f5026e04d81b3021e10f404f80b30a5e0ef2059c1af0135027e2a1853b03aa2d7c2218b6508061d3c294409b8366043c0cf8359013e026c05980eb81d6003c0098e3281d7392c0068ea0813f06cc0cf8359021e04540758f1d001e027c72940eb8366067c316874f021e06cc0cf81c106b204540758097125e03fc7a9800f1ce239bc72d8e3d1ce6080c72c40eb833e0d6407540b3820e160c1aa85230bee24dc1a481390a6a2dc41dc885081370d6421e820b0836026c28d80510622146c1ac80bf01fa14cc1e082e7024a1f4204fc62d0d5e04541ac841b025a26643ec80ef0a3611fc0288527013e0ff486d82fb016628a208ac1070229067e087819f1fea005c7a9419f821e0e3c1228359033e03240d981c5101e3c1c7bf8fb3202640747cb820309660b1c80c4245861e043a0d9d0210a8610f4122840303aa18845b281b305a214ec33f4245887a40840a9810f048a0e4a1dec2d91cd2003c7a3439385b239f40078f5c85ab0b6472f800f1e85091681081af820e110a0a9c54305aa110c04a815316ca100c31081b30cfd067e0ef819e81d7106c21e840107fe09142ea85b10a7a025402884f1035e134c075809a871f3fd400a8ece861f3fd40088e748453004400a8e32812f39d404b800f1ea507f672d80111f4d07ee734800d1d85027604e8e7b002a38da04ec00d00223b5204bc107013a025a0efc1d304c22c6416e824f07260c3c4b3814b03f5067e13081fd16322b5412740eb883609141ff80eb0451043e1ac810f033e3b82090c62d0411043e0cf838f033e077c782810f004e048431581231de1089e3f687ff06f504860878227004e04820efc10f033e089c013838f10ba048609081de871f01b47784227833e3c1a0efc19f1df610ac781419f833e150c087838f033e019c08780230242089c0cf81e5019e019c087802303bd079632f844103c9067e0cf862b07f6019c0878023203a16bc3f687ff06f63f5a0cfc3fb021e008c1de81c10b5e226480e9019033e404a1dec3fb021e0ef47fa419f8946067a1fdc2270e9e18b442e8067021e008c1ecc3d9203107163a7809503890e3e15584a300ce008c2d7841311320e3a113c227021e408401185af1132019c2a1874b203e128c1c78412877b019c011877b10aa16bc3f683fb203a0ef435e8b2c87f7008c033842b20310bbe1d289450905089e8108067021e008c09082271fed048616a812084cf08e43c3823a844f043c033885d004610ac80d41e58a8602ba0f1cfdf08563fa20ecc45f03b1077e80b842b1fe50646030806700da3a4209bc0890562077a088c2a904cd025e31685b1048a025a04ec62d0221025e8648523013a214404b8136822309142ea81910a4610540f182270f15043e21e82ef021e150c29781d50e9e0c0a087c10f05de044478380cf06b20fec21f844b051604d420880c304a610140f285af110a268480e444b887e019c1ac8ff5085600847bf443f819e40621fdc06706b2403c7bc802108561dfc2d484ef154e3f421fcc10908ca065405b808a87b310ac7fa40c38e9e274c04a83fb0a4e030a1a1c1bd07910c0e2018b65010e134c181810709a90bbe0878111087a40842a1885b03aa10045b2862103661c3438283010f8d06ce2f386bb09a5043e7758fb306b23ed40d982ef0042043c7b342ef9f663ed4033811105de0d0a057c74f015e025428542ef8ef620d4067842b05dd0d0e7d381218a8604842ba850714e6147c1a1867e82431dec42a85432152111424a845b0c1e1f24122812107f10bbe2a182ef0a22145c49b8f3c870f18b42ea41d98e260f62087c3590a8600840878443070e16147b741c58b060762087c021021e2d7c7b6411182ba03243138fb502220704868874f021e07147b68eed1f723e7c3208fbb00ce16bc225868f0946226442a89e4838b0324088810f0c4e1d3c86885b700da1dec3bf842b10aa1f147b78eef1f8a10fc154868f09460c741de8f8501820a0422d8eb701c607122dbc0c90222043c37c8ee900ce10aa076c45f09e5032607680c9001514a60838a710a5216fa21fcfc5087e3bba17dc62d05f509f628d827c86c3146c1b0409980c202620f1c60b03c5020e08580828977005425d41b788ea06da1fac05d07e909a61348718889b042c226420b820e082a293c51b0a4d14963ef852484430064110447380d61ad2166c47505990be623982f8878f16dc1e34601802221222ebc6271695161604a90d482ab006c0aa419b80ce066a245c3b10915) (ReplayFast.packedGroup 6 0x23e1f8817706820e3403881e1011e0a1415d412d8ea20e84365845d099e178433f405b825a016a066c01101990c0e00e801102450bae00a805f024509d632787010ca500ce31684850532012445790e3006609d2174c07304fd09de13b80fe85c31e3484e805f06f504ce036813284ff198c13f41338c5a00ac24d8227215641bc1f9804315d1012e099804b015509de242827683c7008c174413d80da00ac3168227093642ac8378b27027a0fca0c8c1e308e63e3a02dc19100b63bda133c23b135e099c17081c285d300ac36a42d185ee0a2e12a840d098a19ea122c62d047626bc14082530b4505f632f82d081af00440be40638082035a01ec06305150036006803c825b0194122402180520082031c06302590886110840a85cf042c1d142e589ea0baa16bc7470cfd0b562a981ae85a31d443a783890b650a7e14f8676859b065486083ee82d701040b542c7a13a06ba161c74f0b1a09aa14fc84d212e2d32145c4e71dc909f6309845d124909e624e8271828a0502049c10b012509ae3a8826b0a1906be41a8841035d04460fb849d055204440a085750f8a143c41d8610836f1d3c32f875106521744341838082d7188c0b541b580ca018c7c3416b82d606d207ec51f0b1a03f42f1827c82d705ac21784750f4e1a6436241b5824e05ac2178475036a1e9c2dc8741036e0eec292405b80b63b02135c3810b72105a082c10502a5035e31280d6830b116c1af4101820206120ecc49d08120762134c74f202d092600f8e3883bb012c0ee41478b1e0d1408687110d66051c0d540b5816a1f9a122c06d0afd00f600c805b007908a624a85fb0e6d039623380e4841b2a041a18b0081cb019415480a4807b039401e420b80823f3205ac0950012201423b80b508ad0086010801b1c7d07ee03581fa82fb102400f817c840701040e58438807f00fc4b741fb8052053a0f7c8bd16a22ba20f2c45f06bd06d616682e50635033600f80cc82c301740f2403f856e1eec01f84c30cc21eac0da85eb02c10796233835e83c701ac36c41d588ce017c4d541c581ea14820e0c40708123a020dfc8c908be20c4427907682ab042c0aa41538216054a0d9c54d0cc60c8c05d41af880e0f420d1c10b12dd035e08680050a36035c287858b087205a623f81be81af14fc0b480d6833f119c2f6418d803e102422c4187881205b6287816d0a19024e2a3809302aa112434b417d95022c040b6c52b0ad105a6213845282af003c32b41558a8e143a0a9c3090a8e05a20a7c77b108221541ef414b85ae438a0a2c7c5212e20ec4268200827301b43e9887b15fd04d623280130fa504a602f8125001a4292093c4750c5219740be83610c0a09f207bc00d01ed049602f85f08233017c00990a50329043e2528b7a818b017406240fb8056103407d41018d3214741e540fb891e0fca07bc01f081a21da06ed06f0335034623382a3051213e439b86350b45032618e802320de089a05ec00901ea0a640a684d70146121c1b4812703dd0296367846881371b3c1ca404186b2026c0208443020e150c20088ad03aa216c05e80a5072e1c5c32585fc814b01042a1809b0a9202f410683570886041c0048b65115a075442d90d10b7e16ec07d82c3019208e4052829b046d029611c80a5015203dc14a833106290326200824904e2192c18587550e0902f604d80410a861004456885b0a9202f406483970ade030a064c1d50c42150c200818712da29cc2b785610a0d02f6020809b10b6150c45685490a7602f40618396818f00540098f46818719fc0a9871e817b010405e809b10b614ec0a781d50c42110c08380090a862d942a4865b0b7e16ec07d867f0d6e1d54061829b16da228430d40c3912208e41858248817b07540e9409783920462043c06d00c23afa026c015009901fe14f8614808340847eb807f010e402c0368f7f00823ecc01390d1038240647fa80c9061e10aa03fcf7f012e010403f81451fae029c810814501361d3c06180951f66402c013885d20aa0e3c1ec40b3802a196204bc1a1013501fe04b80b3203a3dfc02080971fae043c0538fb30136009c7cb862d044e08247a988f100fe39d4767841b08f22662059d02101362a0458084b50a4d0276140830c812f3dfc80e809b034202747eb90211fea009c04d8097014e402c80980b31ea6005c28b80990d1a12a42538ecf08b60a0426b8e748167026c0839055071e196476740a780da1cd47c7409d80823eca04bc1a3013501060208097013613243dd851901860adc1f180d08083026c04e804109921ae428c4041813a021c1ab80411faa40247f9806d04d2029c739822b01663df4739801b0456021c80489d708c224bc76640b39efa006c0368f950ef612ac80b90d1203d029e05e826a813b026c1b1809780824072043c357013612f431780b3154614f408040418082026c0d08f968083021c0208f7e810f026c0d1902080834084020820b1fae01a41c38f53012e39d400d821d051604d43ce825307ed01060209020809b1184839876c8083063404e80cf009a002404a868503a6021c0348ff505b2055c74590291eca40b400d840f0d26129c19d821d02aa010476c851108b614ac07180a70a0d021e37082d500d6399c00d81e2809b033c04e809b20aa021c02680c708f603740348125201639d439c9018824b)) (q (ReplayFast.packedGroup 6 0x17341af408f88c21dec43b8855106a14ac3b683d70aea2a0a03bc65d0cc2405a038c7bf023d0136203814a8047023c0908ff70082023c011862b0c4e406c80a90032042187c083802b080e013476890551e12124c275900d203e01cc07d404d880e041c193852b0a1e15d4026900d12de087c784402380ee041c020808f020641540a4811120423c24806810120063f64151802300ca12740388f9903323e040fb81410b96425c1e9884d164d01c60388575053e12dc071859a82230dd4081c041011e400c083808f0056040c4b78ed106764032081c08f1fb23b44784801505dd040684581550a8e04040dc81028203055427085470ad62c1a07dc319020e040203bc08f024201dc7fb40cd81f63fca03bc12b008206b4083808f031a18ac31390030c3e01040138fd91cee406c80a8111002206bc152909d203e01dc806806d066101de2048077019a130c17e418d8082023c8018107011e09b47ec900d00da39dc008818d0662407c59b901a8663117c3b8882f1062413442785ff13621112136c1ad020e25ba095c08f02423fdc0d681a30d4e04ac0c88121013e023c8108ed104da4032194c49508b61a2a184c06d00be3b4a0d6c1ad0c4e0104083808f02423fdc784900306123f62188c01109a106b60d6808f02423fda0d6c041011e400c19481ad011e3c24083808f06130a8c088d015022239da0d6c041011e400c0478f090652019402081e3011e0c2480f84a5044e42ac0d68e7686130ca4032804103c61104188866106110ca60478fd88623041c047849d03c239da184c08f201909b623082e683c3004434e41638c0617642ee40278056009c7ba414b8812398a038c1e100e21da4437414985e609b2047c121029602543158627011e01042c184250a9a0cd40a4851d00b2066c0b182c79f9a3fec7628efd01a23ff20b1c62b0336189c01580950e6214ac19a85110a9a10941a081631d263c041938f0282c700ac04a87310a560cd428884250b1a0a8c0ea8407063e01d422d85ef02c6122476641d5866a1444212900f09ee3b220cdc0411fd60254398852b0a9a10947fa8fcb0b8a172477d82c305120f0c7f940cb802a0752047c0cb0296189c315819b058e01f402080950c3e08f47fd8ffd1ff2117c80086f3011e3bf404d8ffe848301047fe8ffb012a007411f8255037e09042ba826b1ffd0b1e0cd80cb0296189c3158229808202547628fcd1ffa3fe4198829d054a40047ff826b015e0e840e7c537017d066e065812100823faa088c02b00220b1c33640cb8222032c1888229029618ac0e7880f0335073e04a90551e0e124c80c419b8622052c04a862b0452032c08881cf00da101c01583ed0c4e187c11e9055011e255c2fc83f308be20ec78185e9202e1f143fe884f0546066c1ea41cf9fa6124c82a8ef08223032c0a586270222203c7c841118296189c80983111fa201b4114862b201e117c065807d00560fb404a861f047a0d7c73783290dd21274151808f069204441da8f7881970c44114802b0296189c315809506b20cec184840700563b3c75e806d0bf2035424a8ecd039e136c31880cb09fa094c12a80531c650d660a5862704520c44015809506763b22188c31106b208a40a586270c56025430f84072016415480383ed047a023c77f84eb20110c46188814a86b308a40a583110c4e18ac1ac43619f1e0b547604359880e00ac8058ec71f9e401c19384f90a560a9405790088623189c802422986b208a403e83110296189c3158095024217147fa8fcb06c23fcc06e880f1f150d86090807d07da025430f823d0dee023a06ec02b09360a9436788010dee108c44c8efb0f5a0372114c3110b06052c313862b02420d6404380950b8a17245018ff51f960a240f782291fe50d660a5862702423fba188c1211fd9000e2038002845309ac05782290b1214dc14e83a10161052e53f804102960c4424043238e9e4072188c02b029605fc083804102421d3c266900900da0c4476683230c0e41544ab8f0505460d2486a90168693117c249899b0b824042191d009020e0104008869d20aa255a188c74f2012041c19d417f8e9e3f520a5c23d020e0104090869f02fe3fac7e68ff900da0a9480083111d8a41544078957057e0b1477e8f8d0192066422d845f07a63ff45bc829902960122188c06d0082005423082e71eea009c11382e18b8641bc191417f8242041c1a4817b063a05fc1708ec682ff0a94083831d00561a7c02083111cda415440789571dfe029c7c7822721561eb41f980c102821014071817f1eed0c4606b80a706050b86152831d0056005417088350c420edc23382cd0dde0f720bdc02b0d3e3f3c24d833b1d7a4154778874b02f6094c0248fd30622124c42686091fa10d5e39a8f8686ab14445808f8686933fb418e8fca868701b4015822709362cca0d8c02b0362089a18fc833063d0d067e880751d790cee03080b2811f023c096433180da00540ca878d04090ca63748f0086470054230838b08650c76036802b044e42ac837864885ab005416a431ba02e0a2476643158e9e3e52188cef108763f4a187cfef0c4e1332184c45f08c217ba169c74f1cc90aee0a18236850b218c328422980da08a44cd40cb880e1d4406582f70f0a1c1c295870f0c6e0c7a065d08d01961f94295887105a505de02f801516cd) (q (ReplayFast.packedGroup 6 0xef407e86270c5618b402080cd1fd6090480040cd80da189c3168041047e025430f821d0ef61afc43b904d208221cc41a852b0a1614441ed80cd0b5103f604a80411ce239ac30e8e68817f18ac316806d0211027607e80cf01fa01040368023013a02fc7a78f491c9607947a340bf80460ef4020806d017e00740808ffd0d223faa080c01d023601b4080411b80da048a080c74f099a079480b40bf808201b47388e6b1cd2117c0d88606813b03f404e80410291027607e80990202003c00e804100da02740b18480813b003c00e86af00da04cc09e83230e9e40440e5816900c6080c05f85811f2a1d4c29f85071efa0874003870d0a2205c404e89e30f7a0bdc08d818f02a104f6099804100da1d3c09e8f7d0d863c144ab8450827b003c00e81f5068d040602081011cd503f604c80fd009208f41298033008239dc05c8ff707d2400a07ec0231eaa01b407e8109808239dc80d8ff703ca400a07ec0fd00da0264011823d204239dc80a8441003a003c0b48665040614fc3ac82ef0e1a1c1478482f706561b0c121830b04a60ebc08440fd80463d5409580fd204201b473b825500562d9c1218841110e0b4207ec00f1ced026604c862b21aa3f6404c80cf01f9046659b900881fb40340208099019e02643158ed100da03f47fb80b908c206c480140fd81fa04f480140fd8c5602e659b901e8167010424086271ff5026605c80991fa63af47e7846500c201047e6802b00463d04059868d1f9502ce75e8fcf08ca01840118f41002601047e6862d0b9e05fa04cc07f0082008c07e80991ff23b1c7a58fed200e00ac0d24099808201fc07e81c3004602e404c8f491e8e3d3c015846105121edc7a8865f03f202ca04cc03b008201fc07e81c302323fc404c8ffc8233008c0638a03051200b41d281191fd63bf428b86f503423e3208cc289074a00ac5b38115000e0464547888f0f420a844408675011a10d41ae821b067e205c3d941c38046031c7508ec51d963b0c015864c81fb01fc01d80410172008c316814b01fa3b1c7a580130e9e3fe40158163201103f603f804101fa010401681c70292004c31682ef0385071e3168ffd026609a20e1c46503863fec1b3848083870a242328013005604e45b38007022a126442a888f0f4241dc33a808b011a167c10d82590af5052631680231e9204cc29640fd8c5a3b14099814881733f640e180fd0082400c01580231da2403480d80b91e1206847cc81151ea902e624e80b88387008c76880131ea9045e0328116835b0b640d68e78837300ac0b141ad85b2003c7ab41a588ce1a3204cc02b013102764d3821d151e1efc3ce809c82c718b409140c582c60a42038c0710189066621683e7016100ce0d382770065064e00b848283231abc2c480bf085a0f9a0c6c2b909961d743644177a0aa078a063c0c71d42005c761414b807204a619e829b0dc9042617a89ae80ef01e403b40fd8322068402d403b807603f472e8e69008218b47358e77017639b4080c1330c0d01de03b810d020103f601d80fd0c5a18ac3138ff70082066c0f9848d0b8a17247e58fef047e3fb4144846504aa2d5c1178b2481fb008c075803b029604247ec80411d7a3f340bf80bb01fa3f3a084c02301d600ec0a582ef003a042405d807f2146089c3a78f511e0a402485a8ecd000e1e843bd8855202e0c6c094846507ea023419c8445062a071c2ba8a408213042402f8ed08213008c075801d2146089c80f8ed1003a428c3ff80070f421dec44788550c422cdc330900d20360a240948465032a0424440808d20ee0a842e3859d06a2064c423414b804603ac00e8fcb1d86017c08fd0a3044e13347fb4047880a011a07ec061011d021e18480868177049c05d80fd0669045e03486d6811f126c04785ce82030be403c858f04ce0a6c0d282fb0385021e0438fda811f116c3e6407f80da1bea03bc65d08ea045a01dc02300ee18ac313803b00fe010472e8e331c9639c47378e6b0a2e0a24233831f0dea14ac5408e5880ff00ec03b86270c56008c16c8041003a025403f8ea11d8a3b2408f80d7035e064448c407f803a025403f8fcd1fa2040406b833b06c101fe02f807f023e023a03fc09504521534163403b9cee01dc313862b0c3e008c16c80411fb20f3c11f901b204240547688289007613e412a84670976168c80f829d0c0201fc3668f09105e0bdc363904d10e60a2c24a84c309e63fe203bc07702ee052c03b8041031900ee152801d007506367e68ec500be0c0c2404177808239aa0a5c07702570104801403b851213e40ff803b0b2d040e2c6815480ef01dc719807700460b640818e770256017c73684610b9e181a095c2d91cc2018423085cf05a5040e01580231cee198c2af810300be392c0bc88350046392c22085731cdd040e331802b0046392472b805d02f220d4220810280ef008c16c807702563b4406b81911d8e10740a4c74f1d9904ae08f8ed080ef008c16c807701ae047c0c8812b011f10240158177011e20d42a58f4a8257047c204802b011e3f3a08fc409005616340b68009032e0ca4250407780460b647ec807700be0f3c1af846108ce089459b8303201101de02f8409005605dc188887706be20d424a852b08b6119c1ed85110a16002422a830300ed04461cc800905a9040e02683cc8203157c7c3805d0622) (ReplayFast.packedGroup 6 0x9c00e8fcd007601cc01c86630c7900ee0138fcd0056007401d80391d7a004c2af80451f0e3f2c28b807102220bb43728fd0808b18b405d40399fb2009e0208045019e00e40418023003a011412d803b0136031c31582ef01323b147ff8efd05d6068c01340998c5600ac05c82eb1da100e6041801d008a026401c409b84b6052c0b5409984b618ac01181270abe3fcc0638feb0d623e2a01cc01d008a096c01d809900723fda04cc16b1fed020e42e8045808a025400e87e7008a025400e896f0106008c31680c70c4e01041a285f3058e00ac04c8731066a14ac288850503aa3c0204cced11e12406c0689014810718b400e819b1fed0116022802307c2007203bc077211d011600e8a7f0082400c00e8083008a00ac00b83cf00462184810901f06fe3e64086858f0a1e14340aa83c9034206f2041c045003a01040418ec51ffa0a2428b86f51f1a157c80140838076011400b801d0056020c04c855f0be6428c2f982271d9a069480b40998046407c768901b02520a9402f8467014a4052041c861003901f63a79020808b0074022807d14fe3fda03ec01d00e60104011827f211e0a0c3b18147080a01dc801802b1f32407c784806901a6089a03bc51b028e0be423b813b03560e7407c83e4808b01040118045018e3fac761805f0056047a022c01d0176008c03b804110c217cc768901f002606e4801401d803a3f3c00e80231e8201147e58517002e02640208fcd0056020c778849d0cd206742038e5d1fa2189c139804900f9020e00e80411f9a00ac0118f41008a3f2c00b809900de032403e814d00920a64129832d05ea0da404180a31cba038c2a584090ee501f600e80231e8201147e58fd308be27ac418884f003a3f640208fcd008a3f2c0bf817b15d204341ab406380fa023a022c01d1f9e010402280230132023c00e80631f99023e31680490532069c24280ef0cb60772031c01d1de2185c0118f410c5a02647e98fd902fe0aac03180cd1fa2122443d809a80c73974007808e808b00740118f41013a00747e6801d013218b401186c31ee2011407e8fd6808b007431680991cba003c0bf8fd7011e1cd47c38063150201147e8409d803a3f6203ec2990cde00ca00ec09900fa027405f804904a600740118f4b1fda064c77f401d829a008c024832d05ea0dac1b4825304220a6411e806f010602a44f7845b004606b431586671e963fb47368517003a0f741db882f0d2a410436d86de817f02fc04e807d0132008c7f68eff01ae3e3c06d900c81af008c7a5801700823fe42aa82ef108220d4313839f200902fe05f8041013a01f404c802303424154053810b0d8210140118f4b1fda009c09140c9812a415205fc041013a01f40118e6d1e963fe47f6854b106a403406b80a71231027604c8023047a18b404e8049053200cc0d3848501de196c26b81dc813b01f4803809d008218b404c8023047a033480280bf1dfe403412282a30e9e084480482bf12d20b143718592817f008c316900d01fa402a04ec07d1cda008c7a5800f0c5a026404e82ef1dfd02763618f77004601047fc8e6d1e96003c00e862d201a402c3a7900902c6029c0318a81200a01162958044810701bc2a8407d8132027405f809520aa18ac316804100da01f401180c901b6020c7f58f491ffa3bf400b82330409020e313862b0c5a0254016806d004600ac0848101093a020c08d86568107189c315862d012a17142d48ff51f16020c06e8ff2821300ac313862b0c5a025403680230202127432b81090237005c7a784931e99042624e82a30c4e18ac316809500da008c7a385c50b5236d46d88ff51f163dcc06e81f7039a3fcc2e584df08c602bc295822082033c0c77d86911db5036e4c8820c817f027404c80bf0202036a05ec0bd20a904060248273019e01047fb80b9202a400c203834281b702fc020806d0046032406d8feb1e923ff44f5845f002e400424085c305ce009c11340db817e03240118101021a042c08484050d82036c086802b00da0a9424d81b10236089c1e987ad0ce23bec0a08f8a821300ac0368023068604247f88f4f024705e42a241098056008c3a784cd0d223d42080d055063a036e13480410e9e1334782895705460d22064c04120063fdc80d845f204201b4011802b01923c2482a81a102160d9429884050bf2125424f84dd0da5032622f84930546127480a85c1133502fe05f80cd0082008c06d8ffb200212043a780ff038e032407ec10120a903260368efd12ae03242be8aa71106249a06dc0bf01fa042c0868133017e008c18a8109203a3dfc06d8f07054609e206dc10b021a002435780f50aae15b402880db03220f1c21685e50a0d04260858133017e0104011874f1efa04044ab8f05054609c2080c10b021a1abc07a85570ada01440c883c7085a14fc28340fd82664154002851b0322143c3a7852b203a3c1429f81d708b6099205fc0cd008202fc80140cd80ae0cf40ad810b19f502fe8108133203e069c3578023047a02fc004810d02163e6406687af0f1a03f478482a3093a05047c040fd81ea155c238856d08fe0b9413783370162063418584fa819b042c08680090d5e008c420885504023c2407a85570ada11fc29880db01620f1c2ef89be817f1abc00280c50a36066204ec0410132027404a8177017e18ac316806d0046)))) (q (q (ReplayFast.packedGroup 6 0x41c086802b027e3e1c0da805d01c63bc475e8fd504b60abc7e9816f0dc61b3c4ec402d82ba00ac083810d008204fc04a802d00a2015c03485f3007e096c03b8f910c8a18fc05d81f3045a39640b882af02de1b8c4ec402d820e03b401680ef001e03d41de40ef805a03b40ae802b0052041c04a800901de19f43ba80fb0d123d543a783991ea2126c2d640fb820e03d60508f5481df00b4076815d008203bc11f840d01424052077c02b012a00d4010402d81da03bc01580290ef620d40ae8e6f020e392c2b9802d1cd103be08383bd005b028473b401b80823ea402080950036074c735401b808204347c681071e923f340ae8ffb005600b400d800f16d220d4095809d1fd608b41e640ed812a074a071c09510c1034e0fd802a816b0a2402e819e8057042c015406b893603b2015c02b1ee100e62728ae88057034c7b98655002e00ac7bb866b00d602d4053815d1ef2101c2d58ee100722a1c42e854f1ef60db42d3403981a63dcc05a80a702ba3de40158f770caa005c20385ab1dc219ac03581070082126c20e84f31ca6118401c8eaa81a702540538f810e9e034a06cc2b30131034e0238f7c814f00747b5402b805602540538f808033006407a402b805602d60208f748057025405a802b1ed6074c1b640bb81a6098407781c4816b00740048f6b1ee6195400b815d0d0e0e647c04021803615dc00781f4803302b4012802100323952055c40f0c75029e0d98663016a02ea023c411008d028604e804501b2011c02280a70c5a1d3c090804120123d447399011003e003c2068775043a001c4ab879d0f7a068480e8f9521aa054c80b8f7d022a15dc1868ecd04a6028204ec62d00821d3c7ff8047008200742088fa8808f0484022862d003a010404e8fa91ff23f347a48e6b00da003c80090d502a616d47fe8f751ff61b3c00d88f1134e087444680470f7e1e74288836f061a1bc4339409d813a0484022862d003a402c7e78fab1e9639b486a81530b6a003c00f90071eee40143678171081a029c1e28007110a011c3de80aa814f029c0d08158813b011406c81210c5a007424d8013013a3f4472e8f41081a007c0078fd707e643540a9883721563f4c7b887bd10e21b3c0238171015718e428886ed0239027607d807509360094316814500da0aa406080e30d3e048422781390ffe2264075868107aa1ab435780ff05020ce43a3809d21b622bc397821105ea16241d7836902e602ac002847f050d03ee036849b024218b408d8e4b1cea39bc86a81531ce20db436781351c664154373889901f6011a08dc12100da126c34f862d003e04e4075800f01fe41547a685150dce011c36788991ea603ee28d850105ae1aa206cc01d02ba018e0098faa80af029c1ab40139f6a048479a801302163e7403680411f5218b43a78fb10936015c72d801f02ad015e009862d0216001428d851f0b0204847ce806d00823ea422684291f5e03a422d847f1d66052c14481ef1f59004e7ce806d00823ea43168f6b005203547da81210e9e3cd47d886bf001e004c72d8eb300ae03ec0318fad0d9e3eba06ac0411f523dac014806d0c5a04340838f3501aa147c28180d9029e046a06ccf6b005201b4316800f0026396c75980570aba3eb47d7809d1f6a1d3c7d8849b0dce1b3c44c8b7b0d561aa4775829d0e8e036439740d580823ea431687c90f26116c202802901aa046e7d881178e9e3ed2088c1710e7a269a04bc05d012d042600e8fa8820b00440ec4101821a164404d40fd830a065a06dc80f01b503ee002851b032241542878eeb0a5615c2023c88d110a1f243c9845b008d03be197832d0ab1035e13080a11245012e025805a81271b342eb408f85ba074a025c08f029a012407784850532012c19040818102024c0e9810481333c2403ac0d701f229fc07c81d300ea010407a809900823c5c03a801f1c8501ce08580730a1d03e60208efd00ea00a477080811e0d03d601082491dc501d603a80dd80823bf203ac0751e0d0266082858680eb035c06780dd00ea01047828eff12ae03d430f81d31de238f403680991df608242da8edb08323c0204cceff0596026207aceff019e11043108f010c5a3bec165800281bb01d406b80410cbe1d3c42e81f91e0e026c2c880c700f60b7203ac0410cc601142c6844101ba218442e809504d6109419a87310a2214ac78b8f1900ea3c3a06ec04101ba198c0228f0b08823c4478a8621008202543158425066a3c4c74a8ef50a221b3c1448467002a1baa03ac0751d31037606b8f070abe16340228663019e18840fc873101520ea42c18251049e2d4c160839b0be902a6020858d066a1cc414880a907060f241c0843681af007477540d384c208e2068c62b047208ec14b85f4807b045c01e40cd92261df404482ff0efa17d412740c9865e0ccc11c404585d20112063c441025a0ac4063825f0509031e220848b044602fe3a88651028608d40ba8a28817b042c29c8180815302a41c1850c817314e40b340a98a1a143c1c28188814b1d5c390850d0a1e0e0c0c440a38c56074a04ec8a31392436a04dc26b0e9d026624d8409003e17e2041c0650d4501ce2c4821280e300a47b5405180ca01a4773403b80e6198407d40398d86068407a80bd06ca10c40284027893a210442a86431055008e00985d2803b010401380231e82) (q (ReplayFast.packedGroup 6 0x400e8fad0006000400a80571e02404425282a900123de40088f4d101e3e440a087af01b2019c8024011802e043406c9004801300c4809400380123b24000c01100123af40088407002a00240008ecd0042000c74980c31d8d0006203802500023b3474980c300d63b1a014c01d1f61008615484888023015c0088025013100460108011001601640774021802a015c203802106e2000c7824021802a008402b8407079e003c0208029005a00dc7308e410552044201bc2df1ced00b674282df1d1900a613080d90132093414e84892011008602b801d080e3bac1b8801f80560b7c7da400388be000a00ac00f201e003c7e98009080e003c765901700ae3c0c0128065040e0aa40e884a510761f143fe879101820f5408782cf069a13a4147901b10120b7c411900701f603ca004c0290046008400a800f201e3f4c7c9901700be00b403c858f011e39c400f8008805b00541e782250072401a014c01d015a008e014828900be119c0108015004608f401683dd0dd620c43d187fd10ea022c0468195024a0fbc16484e906ba0de419f881b1032208c40685a1006e03c415686a503d900de27480250d0202dc30c8036805b0a2402f8467002a1bbc2898517059a0fbc446888f0f4a1e340468125069e0de440a81da8047008400e8fb500ba1644014802d003a3ed400a800f1f66026c0118fb0805b0084016805d803a3e0a016c01d1f6a157c7d54029804200a42ba802d002a01841d583551fb100a601480211f0d00a6041801508ce144402e80611fae0b9c0148f7080bb3f3c2af8fd8805300a4171402d805a3e3c2c68f88805b16440654021804201b40168031001e4062010c06d005a00c404083cf00ba04bc130802120263d4c20380b480bb0584036802d006239d2016c06d005a020402e8015001e3e0480d8029051a03bc4468093202900b6036808100ba0054007807100520a34077888d014e403c0168441200e197c0769016814f00542cc810701261444069900480e33dec233835f1ca604bc58c8f79053a101c27c406d814e007403880b1010200747da80150b32041c03640b1803a02b60078fae814f00740078fb5014e3eac09180d3020601d42888fc7004a0df2053c05d002a11841738fb281030204051c01d1f3902060078fd31fb2020423780d300ea144401284f68103017400a808100623f5a040c00f1ee23f4c7e7802901c501b628880d31f55012604b8850801f003c09a403182160202007c00f0265008e02f803108c200a417380a6801f008c020862b001e028c42e8b0b0232074c0368e73003e03ec4ab805700923b32051c0a3019e39dc007822b0c56008c067804b09b21882025c06d0b79003e00780cf1fed008e0678fd8801f18a40678133027216d400280c50a36147c058847d0a120a4c14b85db004602b416d8adf001d008e09981350c5204ec09c80050a3e146c2da80c5016211f407484050412054c1b68b37019e142414b82930bb6008c29581a701d62c2c0258876827710440994139819e408209ac041019e400a099c0cf025102a67d58123015104b600e8fb2825300747da410b8342042a065c58f1fcd0156305859500a9008e011870a81270a2423380cb0cea101404940ef8ef603ba093c2b7015e0e840e781b682473eac2378fb48217161c0d18080820b3ea472d81051f5d0426020810880cf1274033884110aa20ac0858446823f015c04c403180c200c2021c52b10ad003636880430019047610b82bd0bca01da06ac0d50a7e12c208dc097017904561e4808282233a1473f8e411d023a0c73c81c109110436012806701c500c6230849b084200c429585110129042e295857500ed000e24d8002801300240c340a58012029205cc009017102a600480a88137002404d4107801206a207fc00905c1009e004802681fb00240b640c58012031207dc00903c103d600482c281df00240d740ed80121afa071c0090981036600487e681ab002414840d380120cd2002c009000903460048352819300241df40c3801225ba05ec00906b502ee00482f0812f002449940958012142a041c0090a1901de004850e80e700240b340698012059202bc00920a9002e004800a80ab0024305850d0a1e14741e4404980120cea01aca8100e500ce30180bc805b198c220402b803a3eaa011c0c30e310086020831680370aa4012849b040e266c1e98082801f03640684009803a00ac00d8029020e043404a802d1e6a3e0c02a8e5b001e3e7403480091d66025c0e482ed022208ec11c85110502094c011802108b610241f58fa6801304347c181071e6a015472d8f9d00d200ac0048faf006601247d3825308120082004c02b0052041c79a80551cb6003c0868f831f3a2da441a80571f56002401a8fa6801304347c18069001203f47da40578026270202acf9d021a3e0c083802b005201dc5b4883500ae3e9c79a80950ae60f347d6840504e61b9402a878f01920bd202bc02b027e015a03bc1071e6a00ac09f80171f4e015e06a8fab006b01147da402d812a00b401a81d3020e3d040078e5c806b00b40838f41006a00b408680951f0e015c7e780d302fe3f6202bc0451fb100d6016815d00ae3f44076802b012a3f2c72e8035041d015e016815d012a3f440e9802d0056015c03b81711cb9015e086805680ef0104116815d03e6) (ReplayFast.packedGroup 6 0xc06c80090002003c020865f018d004e00a800d00120004001800703e2091c0628301060e003c00982bb0f2a08d41dd80210c3e0e9c05f801e802b00240188007060200340688001000607c412380c5060e001400780410822074c13080d9054e013c30f80bf00a90036004800706020c1c0018001001a035c1798136801b002400180010062001c1808307009203244898088800f0024000803100060d2c003800d04c6097c12e848b01120124064400d801200c40008003001e0d2c003812103d200ec020801901aa001400d824b056a0ac424b861f0c4e031c12b85951fee020c11580e6800f0024000803100060034245800501aa006c0208019049e097c12e85f50ca2050c3c0801521b60ef412b8007105a00847fb83db01b214442ca8082803f000c3cb801f00ed0086001860d03d602ec235401f80061e5c08a4015800208c433c862080270c040f885a4801b189c13184bf0bf900164978003801a068400680011156098c0108009007e0314001852b003d000e000800d056e004c58c88ab001200c401f8263018a0acc10a8005002a01fc0208257013e00841b680270b2a183400184950109009e000800d056e004c58c8009006222ac1318021000a3fdc0208257013e0db407e4005801a000445582630042002401f80c5056e1eec316800503422c1c03b80118e060042009c00d001201040098feb0b6a400c010c009024e0002009c04100123b140078ffd0002003401f8ff908ca082c14488ab079e03fc24687ff0a9e098c09281f304ae0ce4801817d16ad003600480010d3e003c020800d0e9e040407a80f90c5a01ec047801301663ff47628feb015639aa009c001001a197c220800f002600847648023201d00860098001001a1d3c31680090062003c07a810100f6023c04f8041003200f4077401380020024006865f08821d4400780f5002619fc295810100f6023c01e874f0c5a1a7c1878ec301ee39a2006c00d1fee003c80d812b00463b4200ac0151f950036010800d1fb10086007901a801b18b4104802104a60004430805b082203ac7688041001200c400c80010c5a2184003877f0f421ff44278f09051200341fc8e6c8043003c3ca829b135d002600080090c4e01f200dc1b500a23bc200ac00f1d7a008c7e94009800240843a7862d0012009c767800f2032008c7fa40098082400481082df00021d3c02b80f90012185c00d900b00820064316849d1cea03ec7fa400980364084000874f00ae03e416f862d0cbe003c066877d1322244c1dc82950042032401a8009023a14ac11a806910c6009c2e880a5002a15d480581d701061ccc22d8383030611aa010c021004f0104800402180021df40059021012e006c06683b903161b74302831300421fcc2958251053a079c02c82950e9e015c07c82df004a402c0eb8067093a116c3d784c70181008600080cd052a006c81080970772062c17982351322015c32f800f10c6159c2e880770e4e1c84010401b80ae0004810874f0c5a010413080db03be093c01983ad00360a9a010c057000203343be8295057a01cc04b80210012248c0174021852a0bcc0f38372803f0254583807680270004007804104f90026000807d001208c4127400984220004020846d060a004c31686270462006c00488ab003e138c15382190171007e2368013000208c4455862d0036189c30f832505ea0dac1088175204203e439980350aea16342958015001e01048058fd71cea404c7f581bf1ff90056323900a802701f400040118002003c4f684530d9213b40dd40098c06150405e4001802200042488015002601d4004801d001e3ebc00f804505be0082009c009002a00740088001001e11bc2488faf1f56004c7d3802300ae3aca00fc009003e0074000800f00823ec47d582a9004e004c3c68fa704f617040824015802a04a200fc01d002200042488f9c8037057c08d4011803a00540008009001e3e740148faf003609cc72d80111f4e07f4011804b003e3aca008c01d0021006e0008627002a08e4192878f05ea002400e800f1f5e3e7401482370502156c7d380231d6609d408980771f6a1634015801b023d008675980231f4d00560ae8000801300040ae81088007037c070806f0f35000600080030082027480140038002010400180091fd63fec0208fff001e3ff4367805701ba0194154812b05be3fe44ab8a6e8013000400480dd0006003c0208ffd1fd63b147ff80e51ff500260018001001e01047fe8feb1d8a3ffc7fd828908ce22f444680ff1ff211bc80140038416000600a80090042011c004802d004201d40018015000200dc25282a900ca009400780311ee63fc47f7857d0d420a240fb8ec3125e3e2a01bc0011fe9008601680090006000400790211fee18b406280050c42146c332857901d2101400790151e12008480d402d805a18b401b800f018619943104037805a00540238008805b00240018001001e015c0168ff11fde3b0c7fb828908de3fb450181ee805b017c043846f1dad005600e80011f4e00467da804500c500260008ff3000600a480f84110141000e0018fd5003a3e740238fd880073f2c000c0010012000c00e8fa2800700040048003002a004406c8fe08023015c77c845f06e204340eb8405009a005c2958b7304c2002c7a280950262014c04889228013))) (q (ReplayFast.packedGroup 3 0x3ef47e3800b1e7d00060018007003a3bac24e80250002197c0068065001e110404d8043015d0046003801d0006000400480051dd60034032800f00823efc7db8f391f82005c28b809b0aea0eaa004c01d001100160908005000604b2002c003003a003c7d7801d000600040038eeb008200147d38fa900763eac2498fad0c4e045a006c0030145002e00b810c800f0074003400580060012003c007001318b400181170001001e001800f1f5e000c02b80059f4e000c75980230211000e0018057000a00240018007060e07c412380c5001a0054009825d10c617d406c800b004200642ca801f00ee020c31680108033) (q (ReplayFast.packedGroup 1 0x600e80030002002400280a91f69001e00e800300023eac004800f1f920b7c7de8fc700463ae2000c009000a000c003801d1dd6003c7da80110002) (ReplayFast.packedGroup 0 0x1d0006010400080071f81)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37549 : (runProg 6 (evenMask 217) (s37549,get4 s37549 0) p37549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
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
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h9 h50 h57 h58 h66 h67 h82 h85 h89 h105 h115 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u59 := (R u58 (R u57 (R u49 Z2895 49) 57) 58)
  have u61 := (R u58 (R u57 (R u49 Z2898 49) 57) 58)
  have u25 := (R u58 (R u57 (R u49 Z2902 49) 57) 58)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s37549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R (R (R Z7703 u25 25) u59 59) u89 89),(R u1 Z3 1)⟩,⟨Z740,Z5055,Z740,Z740⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5793,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2472 112),Z6606,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z261,Z3794,Z261,Z261⟩,⟨Z1095,Z5186,Z1095,Z1095⟩,⟨Z1967,(R Z6028 u61 61),Z1967,Z1967⟩,⟨Z2770,Z6857,Z2770,Z2770⟩⟩,⟨⟨Z405,Z4799,Z405,Z405⟩,⟨Z1395,Z5327,Z1395,Z1395⟩,⟨(R u105 Z2113 105),(R Z6188 u85 85),(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨Z3035,(R (R Z7122 u25 25) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z600,Z4957,Z600,Z600⟩,⟨(R u32 Z1578 32),Z5551,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u105 Z2326 105),Z6434,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3322,(R (R (R Z7352 u25 25) u61 61) u89 89),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R (R (R (R Z7732 u25 25) u59 59) u61 61) u89 89),(R u1 Z99 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5071,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1852,Z5852,Z1852,Z1852⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z6674,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩⟩,⟨⟨Z293,Z3829,Z293,Z293⟩,⟨Z1159,Z5218,Z1159,Z1159⟩,⟨Z1992,(R (R Z6060 u25 25) u89 89),Z1992,Z1992⟩,⟨Z2795,(R (R Z6906 u25 25) u89 89),Z2795,Z2795⟩⟩,⟨⟨Z486,Z4898,Z486,Z486⟩,⟨(R u32 Z1431 32),Z5367,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2169 105),Z6242,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨Z3134,Z7182,Z3134,Z3134⟩⟩,⟨⟨(R Z644 u9 9),Z4981,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1627 32),Z5611,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2359 48),(R Z6474 u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3372,(R Z7569 u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z163,Z3651,Z163,Z163⟩,⟨(R (R Z959 u17 17) u51 51),Z5105,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z1893 u33 33),Z5919,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2669,Z6740,Z2669,Z2669⟩⟩,⟨⟨Z323,Z3877,Z323,Z323⟩,⟨(R Z1198 u85 85),Z5260,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2018,Z6106,Z2018,Z2018⟩,⟨Z2833,(R Z6974 u85 85),Z2833,Z2833⟩⟩,⟨⟨Z517,Z4922,Z517,Z517⟩,⟨(R (R Z1513 u85 85) u89 89),Z5416,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u105 Z2228 105),Z6280,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R Z3207 u122 122),(R (R (R Z7227 u25 25) u85 85) u89 89),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z668,Z5003,Z668,Z668⟩,⟨(R u96 Z1652 96),Z5704,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),(R (R Z6510 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3422,(R Z7603 u59 59),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3708,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z1018 82),Z5145,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1931,(R Z5984 u85 85),Z1931,Z1931⟩,⟨(R u113 Z2719 113),(R Z6821 u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4751,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1238 96),Z5283,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),Z6148,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2887,(R (R Z7057 u25 25) u89 89),Z2887,Z2887⟩⟩,⟨⟨Z550,Z4938,Z550,Z550⟩,⟨(R u96 Z1547 96),Z5478,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z6332,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3261,Z7268,Z3261,Z3261⟩⟩,⟨⟨Z702,Z5021,Z702,Z702⟩,⟨Z1750,Z5749,Z1750,Z1750⟩,⟨(R u112 Z2432 112),Z6552,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3460,(R Z7661 u85 85),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3533,(R (R Z7708 u25 25) u89 89),(R u65 Z28 65)⟩,⟨Z744,Z5059,Z744,Z744⟩,⟨Z1822,Z5809,Z1822,Z1822⟩,⟨(R u112 Z2476 112),Z6614,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z267,Z3810,Z267,Z267⟩,⟨Z1105,Z5195,Z1105,Z1105⟩,⟨Z1971,Z6035,Z1971,Z1971⟩,⟨Z2775,(R Z6872 u59 59),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z443 65),Z4807,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1406,Z5344,Z1406,Z1406⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6194,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R Z3048 u121 121),(R (R (R Z7127 u25 25) u61 61) u89 89),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z616,Z4967,Z616,Z616⟩,⟨(R u32 Z1582 32),Z5563,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u105 Z2333 105),(R Z6448 u61 61),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3326,(R (R Z7433 u61 61) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R Z7810 u59 59),(R u1 Z103 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5078,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1857,Z5862,Z1857,Z1857⟩,⟨(R u113 Z2554 113),(R Z6688 u61 61),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z298 u66 66),Z3842,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1164,Z5227,Z1164,Z1164⟩,⟨Z1999,Z6068,Z1999,Z1999⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6916 u61 61),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z492,Z4904,Z492,Z492⟩,⟨(R u96 Z1445 96),Z5375,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2188 u122 122),(R (R Z6250 u25 25) u89 89),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3151,Z7192,Z3151,Z3151⟩⟩,⟨⟨Z648,Z4986,Z648,Z648⟩,⟨(R u32 Z1633 32),Z5648,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),(R (R Z6486 u59 59) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3384,(R (R Z7579 u25 25) u89 89),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z185,Z3660,Z185,Z185⟩,⟨(R (R Z983 u67 67) u81 81),Z5116,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1899,Z5954,Z1899,Z1899⟩,⟨Z2673,(R Z6752 u85 85),Z2673,Z2673⟩⟩,⟨⟨Z330,Z3881,Z330,Z330⟩,⟨(R u32 Z1209 32),Z5264,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2022,Z6118,Z2022,Z2022⟩,⟨(R Z2838 u115 115),(R (R Z6986 u25 25) u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z522,Z4926,Z522,Z522⟩,⟨Z1519,Z5427,Z1519,Z1519⟩,⟨Z2232,(R Z6292 u61 61),Z2232,Z2232⟩,⟨(R (R Z3232 u59 59) u61 61),(R (R Z7239 u25 25) u89 89),(R (R Z3232 u59 59) u61 61),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨Z676,Z5009,Z676,Z676⟩,⟨(R u96 Z1656 96),Z5711,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),(R (R Z6518 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,(R (R Z7632 u59 59) u61 61),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3739,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1024,Z5154,Z1024,Z1024⟩,⟨Z1946,Z5994,Z1946,Z1946⟩,⟨Z2748,(R (R Z6829 u25 25) u89 89),Z2748,Z2748⟩⟩,⟨⟨Z360,Z4760,Z360,Z360⟩,⟨(R u96 Z1245 96),Z5291,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),Z6156,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2892,(R Z7095 u85 85),Z2892,Z2892⟩⟩,⟨⟨(R Z562 u67 67),Z4942,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1557 96),Z5499,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),(R Z6402 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7296 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z715,Z5031,Z715,Z715⟩,⟨(R (R Z1762 u66 66) u97 97),Z5758,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2436 112),(R Z6568 u61 61),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3501,(R (R Z7680 u59 59) u85 85),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3566,(R (R Z7719 u25 25) u89 89),(R u1 Z39 1)⟩,⟨Z771,Z5063,Z771,Z771⟩,⟨Z1843,Z5815,Z1843,Z1843⟩,⟨(R u112 Z2480 112),(R Z6626 u61 61),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z276,Z3818,Z276,Z276⟩,⟨(R u82 Z1133 82),Z5201,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1975,Z6042,Z1975,Z1975⟩,⟨Z2780,(R Z6889 u85 85),Z2780,Z2780⟩⟩,⟨⟨Z470,Z4818,Z470,Z470⟩,⟨Z1411,Z5353,Z1411,Z1411⟩,⟨Z2136,Z6202,Z2136,Z2136⟩,⟨(R u58 Z3066 58),Z7139,(R u58 Z3066 58),(R u58 Z3066 58)⟩⟩,⟨⟨Z622,Z4972,Z622,Z622⟩,⟨(R u96 Z1602 96),Z5583,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u105 Z2340 105),(R Z6454 u85 85),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3333,(R (R Z7438 u25 25) u89 89),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z152,Z3635,Z152,Z152⟩,⟨(R u82 Z924 82),Z5092,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1865,Z5869,Z1865,Z1865⟩,⟨Z2645,Z6714,Z2645,Z2645⟩⟩,⟨⟨Z306,Z3862,Z306,Z306⟩,⟨Z1181,Z5237,Z1181,Z1181⟩,⟨Z2007,Z6084,Z2007,Z2007⟩,⟨Z2816,Z6936,Z2816,Z2816⟩⟩,⟨⟨Z501,Z4908,Z501,Z501⟩,⟨(R u96 Z1452 96),Z5388,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2210 u41 41) u59 59),Z6260,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3155,Z7197,Z3155,Z3155⟩⟩,⟨⟨Z653,Z4994,Z653,Z653⟩,⟨(R u96 Z1644 96),Z5664,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),(R (R Z6493 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3392,(R (R Z7584 u25 25) u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3666,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5137,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1918 u97 97),Z5962,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2677 u115 115),Z6766,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z340,Z4733,Z340,Z340⟩,⟨(R u32 Z1216 32),Z5268,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2026,(R (R Z6126 u25 25) u89 89),Z2026,Z2026⟩,⟨Z2853,(R (R (R Z6991 u25 25) u61 61) u89 89),Z2853,Z2853⟩⟩,⟨⟨(R Z533 u9 9),Z4930,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1523 32),Z5454,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),(R (R Z6306 u25 25) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3248,(R (R Z7244 u25 25) u89 89),Z3248,Z3248⟩⟩,⟨⟨Z680,Z5013,Z680,Z680⟩,⟨Z1723,Z5721,Z1723,Z1723⟩,⟨(R u48 Z2408 48),(R (R (R Z6530 u25 25) u61 61) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,(R (R (R Z7637 u25 25) u85 85) u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3758,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u82 Z1030 82),Z5161,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1954,Z6006,Z1954,Z1954⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6834 u25 25) u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z378,Z4767,Z378,Z378⟩,⟨(R u82 Z1347 82),Z5304,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u112 Z2065 112),(R Z6168 u61 61),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u58 (R u57 Z2953 57) 58),(R (R (R Z7107 u25 25) u85 85) u89 89),(R u58 (R u57 Z2953 57) 58),(R u58 (R u57 Z2953 57) 58)⟩⟩,⟨⟨Z567,Z4946,Z567,Z567⟩,⟨(R u96 Z1561 96),Z5506,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),Z6412,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7332 u25 25) u85 85) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z721,Z5035,Z721,Z721⟩,⟨(R Z1787 u33 33),Z5767,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2458 48),Z6580,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3510,(R (R Z7692 u25 25) u89 89),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3594,(R (R (R Z7725 u25 25) u59 59) u89 89),(R u1 Z89 1)⟩,⟨Z775,Z5067,Z775,Z775⟩,⟨Z1847,Z5834,Z1847,Z1847⟩,⟨(R u112 Z2484 112),Z6660,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z283,Z3824,Z283,Z283⟩,⟨(R u82 Z1140 82),Z5212,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1988,(R Z6054 u85 85),Z1988,Z1988⟩,⟨Z2784,(R Z6899 u59 59),Z2784,Z2784⟩⟩,⟨⟨(R Z480 u9 9),Z4860,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1420 32),Z5360,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2158 u41 41),Z6216,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R Z3099 u122 122),(R Z7161 u59 59),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z634,Z4976,Z634,Z634⟩,⟨(R u96 Z1606 96),Z5597,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),(R Z6462 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3341,(R (R (R Z7443 u25 25) u61 61) u89 89),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z159,Z3644,Z159,Z159⟩,⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5097,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1869,Z5875,Z1869,Z1869⟩,⟨(R (R Z2649 u50 50) u51 51),Z6732,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z317,Z3873,Z317,Z317⟩,⟨Z1194,Z5253,Z1194,Z1194⟩,⟨Z2014,(R Z6098 u61 61),Z2014,Z2014⟩,⟨Z2823,(R Z6969 u59 59),Z2823,Z2823⟩⟩,⟨⟨(R Z509 u66 66),Z4912,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1466,Z5397,Z1466,Z1466⟩,⟨(R u105 Z2219 105),Z6272,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R u58 Z3175 58),Z7218,(R u58 Z3175 58),(R u58 Z3175 58)⟩⟩,⟨⟨Z659,Z4999,Z659,Z659⟩,⟨(R u96 Z1648 96),Z5671,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),(R (R Z6498 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3397,Z7592,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z194,Z3675,Z194,Z194⟩,⟨Z1014,Z5141,Z1014,Z1014⟩,⟨(R Z1923 u97 97),Z5970,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2708 113),(R (R Z6782 u25 25) u89 89),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z347 u67 67),Z4742,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1229 96),Z5274,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z6136,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2866,(R Z7029 u59 59),Z2866,Z2866⟩⟩,⟨⟨Z542,Z4934,Z542,Z542⟩,⟨(R u32 Z1533 32),Z5466,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z6318,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3254,Z7252,Z3254,Z3254⟩⟩,⟨⟨Z693,Z5017,Z693,Z693⟩,⟨(R (R Z1735 u33 33) u50 50),Z5743,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z6538,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3452,(R (R (R (R Z7642 u25 25) u61 61) u85 85) u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3762,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5178,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1959,Z6014,Z1959,Z1959⟩,⟨Z2763,Z6840,Z2763,Z2763⟩⟩,⟨⟨Z383,Z4774,Z383,Z383⟩,⟨Z1368,Z5308,Z1368,Z1368⟩,⟨(R u112 Z2073 112),Z6176,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u58 Z2965 58),(R Z7112 u85 85),(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨Z588,Z4950,Z588,Z588⟩,⟨(R u32 Z1574 32),Z5543,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2310,Z6420,Z2310,Z2310⟩,⟨Z3318,(R (R Z7347 u25 25) u89 89),Z3318,Z3318⟩⟩,⟨⟨Z736,Z5046,Z736,Z736⟩,⟨Z1796,Z5785,Z1796,Z1796⟩,⟨(R u48 Z2465 48),Z6588,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3517,(R (R Z7697 u25 25) u89 89),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,(R (R (R Z7704 u25 25) u61 61) u89 89),(R u1 Z4 1)⟩,⟨Z741,Z5056,Z741,Z741⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5794,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2473 112),Z6608,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z262,Z3795,Z262,Z262⟩,⟨Z1098,Z5189,Z1098,Z1098⟩,⟨Z1968,Z6030,Z1968,Z1968⟩,⟨Z2771,Z6858,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),Z4803,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z5337,Z1396,Z1396⟩,⟨(R u105 Z2116 105),(R (R Z6190 u25 25) u89 89),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3044,(R (R Z7123 u25 25) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z612,Z4958,Z612,Z612⟩,⟨(R u32 Z1579 32),Z5555,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u105 Z2327 105),Z6436,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3323,(R (R Z7412 u25 25) u89 89),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R Z7746 u59 59),(R u1 Z100 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5072,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1853,Z5857,Z1853,Z1853⟩,⟨(R u113 Z2549 113),Z6676,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u66 66),Z3830,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1160,Z5220,Z1160,Z1160⟩,⟨Z1993,Z6062,Z1993,Z1993⟩,⟨Z2796,Z6907,Z2796,Z2796⟩⟩,⟨⟨Z488,Z4900,Z488,Z488⟩,⟨(R u32 Z1432 32),Z5368,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2171 105),Z6244,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨Z3141,Z7189,Z3141,Z3141⟩⟩,⟨⟨Z645,Z4982,Z645,Z645⟩,⟨(R u32 Z1628 32),Z5612,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),(R Z6476 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3375,(R Z7572 u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z164,Z3654,Z164,Z164⟩,⟨(R (R Z960 u17 17) u51 51),Z5106,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5934,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2670,(R Z6746 u59 59),Z2670,Z2670⟩⟩,⟨⟨Z326,Z3878,Z326,Z326⟩,⟨Z1199,Z5261,Z1199,Z1199⟩,⟨Z2019,Z6108,Z2019,Z2019⟩,⟨(R Z2834 u115 115),(R (R Z6982 u25 25) u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z518,Z4923,Z518,Z518⟩,⟨(R (R Z1514 u85 85) u89 89),Z5417,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u105 Z2229 105),(R Z6286 u59 59),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3208,(R Z7228 u85 85),Z3208,Z3208⟩⟩,⟨⟨Z669,Z5004,Z669,Z669⟩,⟨(R u96 Z1653 96),Z5706,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,(R (R Z6512 u25 25) u89 89),Z2401,Z2401⟩,⟨Z3424,(R Z7621 u59 59),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3710,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u82 Z1019 82),Z5146,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1932,(R (R Z5986 u25 25) u89 89),Z1932,Z1932⟩,⟨(R u113 Z2724 113),(R Z6823 u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z353,Z4754,Z353,Z353⟩,⟨(R u96 Z1241 96),Z5287,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z6150,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2888,Z7059,Z2888,Z2888⟩⟩,⟨⟨Z557,Z4939,Z557,Z557⟩,⟨(R u96 Z1548 96),Z5479,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),Z6336,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3262,Z7279,Z3262,Z3262⟩⟩,⟨⟨Z704,Z5024,Z704,Z704⟩,⟨Z1752,Z5752,Z1752,Z1752⟩,⟨(R u112 Z2433 112),Z6556,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3465,(R Z7662 u85 85),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3534,(R (R (R Z7710 u25 25) u59 59) u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z748,Z5060,Z748,Z748⟩,⟨Z1824,Z5811,Z1824,Z1824⟩,⟨(R u112 Z2477 112),Z6616,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z270,Z3813,Z270,Z270⟩,⟨(R Z1116 u18 18),Z5196,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1972,Z6036,Z1972,Z1972⟩,⟨Z2776,(R Z6876 u59 59),Z2776,Z2776⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4812,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R Z1407 u89 89),Z5345,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6196,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R (R Z3049 u115 115) u121 121),Z7128,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z617,Z4968,Z617,Z617⟩,⟨(R u96 Z1599 96),Z5564,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2334 105),(R (R (R Z6450 u25 25) u85 85) u89 89),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3327,(R (R Z7434 u25 25) u89 89),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R (R Z7817 u59 59) u61 61),(R u1 Z104 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5080,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1858,Z5864,Z1858,Z1858⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z6696 u59 59),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨(R Z299 u66 66),Z3854,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1167,Z5230,Z1167,Z1167⟩,⟨Z2002,Z6070,Z2002,Z2002⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6921 u25 25) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z495,Z4905,Z495,Z495⟩,⟨(R u96 Z1446 96),Z5376,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,(R (R Z6252 u25 25) u89 89),Z2189,Z2189⟩,⟨(R Z3152 u121 121),Z7193,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z650,Z4988,Z650,Z650⟩,⟨(R u32 Z1635 32),Z5649,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2364 48),(R (R Z6488 u59 59) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3385,(R (R Z7580 u25 25) u89 89),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z186,Z3661,Z186,Z186⟩,⟨(R (R Z984 u81 81) u115 115),Z5127,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1900,Z5956,Z1900,Z1900⟩,⟨Z2674,(R (R Z6753 u25 25) u89 89),Z2674,Z2674⟩⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨(R u32 Z1210 32),Z5265,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2023,Z6120,Z2023,Z2023⟩,⟨(R Z2839 u115 115),(R (R Z6987 u25 25) u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z530,Z4927,Z530,Z530⟩,⟨(R u32 Z1520 32),Z5429,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2235,Z6298,Z2235,Z2235⟩,⟨(R (R Z3234 u59 59) u61 61),(R (R Z7240 u25 25) u89 89),(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z677,Z5010,Z677,Z677⟩,⟨(R u96 Z1657 96),Z5712,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),(R (R Z6520 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,(R (R (R Z7633 u25 25) u85 85) u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3741,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1025,Z5156,Z1025,Z1025⟩,⟨Z1948,Z5996,Z1948,Z1948⟩,⟨Z2749,(R (R Z6830 u25 25) u89 89),Z2749,Z2749⟩⟩,⟨⟨Z374,Z4761,Z374,Z374⟩,⟨(R u96 Z1247 96),Z5293,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R Z6162 u59 59),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u58 (R u57 Z2947 57) 58),(R (R Z7096 u25 25) u89 89),(R u58 (R u57 Z2947 57) 58),(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨(R Z563 u67 67),Z4943,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1558 96),Z5501,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),(R Z6404 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7321 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z717,Z5032,Z717,Z717⟩,⟨(R (R Z1763 u66 66) u97 97),Z5759,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2437 112),Z6570,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3503,(R (R Z7688 u25 25) u89 89),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3572,(R (R (R Z7721 u25 25) u59 59) u89 89),(R u1 Z40 1)⟩,⟨Z772,Z5064,Z772,Z772⟩,⟨Z1844,Z5816,Z1844,Z1844⟩,⟨(R u112 Z2481 112),(R Z6628 u61 61),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z277,Z3820,Z277,Z277⟩,⟨(R u82 Z1134 82),Z5203,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1976,Z6044,Z1976,Z1976⟩,⟨Z2781,(R (R Z6890 u25 25) u89 89),Z2781,Z2781⟩⟩,⟨⟨Z471,Z4848,Z471,Z471⟩,⟨Z1413,Z5356,Z1413,Z1413⟩,⟨(R u58 Z2153 58),Z6204,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u58 Z3067 58),Z7140,(R u58 Z3067 58),(R u58 Z3067 58)⟩⟩,⟨⟨Z628,Z4973,Z628,Z628⟩,⟨(R u96 Z1603 96),Z5584,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2341,(R Z6456 u85 85),Z2341,Z2341⟩,⟨Z3335,(R (R Z7439 u25 25) u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z153,Z3639,Z153,Z153⟩,⟨(R u82 Z927 82),Z5093,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1866,Z5870,Z1866,Z1866⟩,⟨Z2646,(R (R Z6720 u25 25) u89 89),Z2646,Z2646⟩⟩,⟨⟨Z308,Z3863,Z308,Z308⟩,⟨Z1191,Z5239,Z1191,Z1191⟩,⟨Z2009,Z6086,Z2009,Z2009⟩,⟨Z2817,(R (R Z6960 u25 25) u89 89),Z2817,Z2817⟩⟩,⟨⟨Z504,Z4909,Z504,Z504⟩,⟨(R u96 Z1456 96),Z5390,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2214 u59 59),Z6262,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R Z3156 u121 121),Z7198,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z656,Z4995,Z656,Z656⟩,⟨(R u96 Z1645 96),Z5665,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),(R (R Z6494 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3393,(R (R (R Z7586 u25 25) u59 59) u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3668,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z989,Z5138,Z989,Z989⟩,⟨(R Z1919 u97 97),Z5964,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2678 u115 115),(R (R Z6768 u25 25) u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z341,Z4734,Z341,Z341⟩,⟨(R u32 Z1218 32),Z5269,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2027,Z6130,Z2027,Z2027⟩,⟨Z2862,Z6993,Z2862,Z2862⟩⟩,⟨⟨(R Z534 u9 9),Z4931,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1530 32),Z5455,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2248 48),Z6310,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3249,(R (R (R Z7246 u25 25) u59 59) u89 89),Z3249,Z3249⟩⟩,⟨⟨Z681,Z5014,Z681,Z681⟩,⟨Z1725,Z5723,Z1725,Z1725⟩,⟨(R u48 Z2409 48),(R (R (R Z6532 u25 25) u61 61) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3443,(R (R (R Z7638 u25 25) u85 85) u89 89),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1031 82),Z5163,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1955,Z6008,Z1955,Z1955⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6835 u25 25) u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z379,Z4769,Z379,Z379⟩,⟨(R u82 Z1350 82),Z5305,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u112 Z2067 112),Z6170,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u58 Z2958 58),(R Z7108 u85 85),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨Z568,Z4947,Z568,Z568⟩,⟨Z1570,Z5508,Z1570,Z1570⟩,⟨(R u112 Z2287 112),Z6414,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7343 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z723,Z5036,Z723,Z723⟩,⟨(R (R Z1788 u33 33) u51 51),Z5771,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z6582,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3512,(R (R Z7693 u25 25) u89 89),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3595,(R (R (R Z7726 u25 25) u61 61) u89 89),(R u1 Z90 1)⟩,⟨Z777,Z5068,Z777,Z777⟩,⟨Z1848,Z5836,Z1848,Z1848⟩,⟨(R u112 Z2485 112),(R Z6668 u59 59),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z287,Z3825,Z287,Z287⟩,⟨(R Z1145 u85 85),Z5213,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1989,(R Z6056 u85 85),Z1989,Z1989⟩,⟨Z2785,Z6902,Z2785,Z2785⟩⟩,⟨⟨(R Z481 u9 9),Z4868,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1425 32),Z5362,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2164 105),Z6218,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R Z3101 u122 122),Z7175,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z638,Z4977,Z638,Z638⟩,⟨(R u96 Z1607 96),Z5603,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),(R Z6464 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3351,(R Z7451 u59 59),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z160,Z3645,Z160,Z160⟩,⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5100,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1870,Z5879,Z1870,Z1870⟩,⟨(R (R Z2651 u50 50) u51 51),Z6735,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z3874,Z320,Z320⟩,⟨(R Z1195 u85 85),Z5257,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2015,(R Z6100 u61 61),Z2015,Z2015⟩,⟨Z2827,(R Z6970 u61 61),Z2827,Z2827⟩⟩,⟨⟨(R Z510 u66 66),Z4913,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1480,Z5405,Z1480,Z1480⟩,⟨Z2223,Z6274,Z2223,Z2223⟩,⟨(R u58 Z3176 58),Z7221,(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨Z665,Z5000,Z665,Z665⟩,⟨(R u96 Z1649 96),Z5679,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),(R (R Z6500 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3399,Z7593,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3677,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1015 u18 18),Z5142,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨(R u113 Z2712 113),(R (R Z6807 u25 25) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4743,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1232 96),Z5277,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),Z6138,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2867,(R (R Z7042 u25 25) u89 89),Z2867,Z2867⟩⟩,⟨⟨Z544,Z4935,Z544,Z544⟩,⟨(R u32 Z1534 32),Z5473,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z6320,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3255,(R Z7255 u59 59),Z3255,Z3255⟩⟩,⟨⟨Z694,Z5018,Z694,Z694⟩,⟨(R (R Z1736 u33 33) u50 50),Z5744,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6540,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3454,(R Z7644 u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3763,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R Z1065 u17 17) u53 53),Z5183,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1960,Z6016,Z1960,Z1960⟩,⟨Z2764,(R Z6846 u59 59),Z2764,Z2764⟩⟩,⟨⟨Z391,Z4775,Z391,Z391⟩,⟨Z1377,Z5309,Z1377,Z1377⟩,⟨(R u112 Z2074 112),Z6182,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u58 (R Z2972 u50 50) 58),(R (R Z7118 u25 25) u89 89),(R u58 (R Z2972 u50 50) 58),(R u58 (R Z2972 u50 50) 58)⟩⟩,⟨⟨Z590,Z4951,Z590,Z590⟩,⟨(R u32 Z1575 32),Z5544,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2318 u41 41) u61 61),Z6428,(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨Z3319,(R (R Z7348 u25 25) u89 89),Z3319,Z3319⟩⟩,⟨⟨Z737,Z5051,Z737,Z737⟩,⟨(R (R Z1812 u97 97) u115 115),Z5787,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2466 48),(R Z6596 u59 59),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3519,(R (R Z7699 u25 25) u89 89),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,(R (R Z7706 u25 25) u89 89),(R u1 Z8 1)⟩,⟨Z742,Z5057,Z742,Z742⟩,⟨Z1818,Z5798,Z1818,Z1818⟩,⟨(R u112 Z2474 112),Z6610,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z263,Z3799,Z263,Z263⟩,⟨Z1099,Z5192,Z1099,Z1099⟩,⟨Z1969,Z6032,Z1969,Z1969⟩,⟨Z2773,Z6859,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z437 65),Z4804,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z5340,Z1403,Z1403⟩,⟨(R u105 Z2122 105),(R (R Z6191 u25 25) u89 89),(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7124 u25 25) u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z613,Z4961,Z613,Z613⟩,⟨(R u32 Z1580 32),Z5556,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2328 105),(R Z6444 u59 59),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3324,Z7418,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,(R Z7761 u59 59),(R u1 Z101 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5074,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1854,Z5859,Z1854,Z1854⟩,⟨(R u113 Z2551 113),(R Z6684 u59 59),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z295 u66 66),Z3831,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1161,Z5224,Z1161,Z1161⟩,⟨Z1996,Z6064,Z1996,Z1996⟩,⟨Z2797,Z6909,Z2797,Z2797⟩⟩,⟨⟨Z489,Z4901,Z489,Z489⟩,⟨(R u96 Z1440 96),Z5373,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2177,(R Z6246 u85 85),Z2177,Z2177⟩,⟨Z3145,(R Z7190 u85 85),Z3145,Z3145⟩⟩,⟨⟨Z646,Z4983,Z646,Z646⟩,⟨(R u32 Z1629 32),Z5628,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),(R Z6478 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3378,(R Z7573 u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z165,Z3656,Z165,Z165⟩,⟨(R (R Z962 u17 17) u51 51),Z5107,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z5946 u59 59),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2671,Z6748,Z2671,Z2671⟩⟩,⟨⟨Z328,Z3879,Z328,Z328⟩,⟨(R Z1200 u85 85),Z5262,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2020,Z6110,Z2020,Z2020⟩,⟨(R Z2835 u115 115),(R (R Z6983 u25 25) u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z519,Z4924,Z519,Z519⟩,⟨(R Z1516 u85 85),Z5422,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u105 Z2230 105),(R Z6288 u59 59),(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R Z3210 u122 122),(R Z7232 u85 85),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z670,Z5006,Z670,Z670⟩,⟨(R u96 Z1654 96),Z5707,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),(R (R Z6514 u25 25) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3427,Z7623,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3716,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1021,Z5147,Z1021,Z1021⟩,⟨Z1934,Z5990,Z1934,Z1934⟩,⟨(R Z2731 u85 85),(R Z6825 u85 85),(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z354,Z4757,Z354,Z354⟩,⟨(R u96 Z1242 96),Z5288,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z6152,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2890,(R Z7070 u85 85),Z2890,Z2890⟩⟩,⟨⟨(R Z559 u67 67),Z4940,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1549 96),Z5484,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),(R Z6344 u59 59),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3264,(R Z7285 u59 59),Z3264,Z3264⟩⟩,⟨⟨Z706,Z5029,Z706,Z706⟩,⟨(R (R Z1760 u66 66) u97 97),Z5753,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2434 112),(R Z6564 u59 59),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3498,(R (R Z7665 u59 59) u85 85),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3540,(R (R (R Z7711 u25 25) u61 61) u89 89),(R u1 Z36 1)⟩,⟨Z749,Z5061,Z749,Z749⟩,⟨Z1828,Z5812,Z1828,Z1828⟩,⟨(R u112 Z2478 112),(R Z6622 u59 59),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z272,Z3816,Z272,Z272⟩,⟨Z1119,Z5197,Z1119,Z1119⟩,⟨Z1973,Z6038,Z1973,Z1973⟩,⟨Z2777,(R Z6880 u61 61),Z2777,Z2777⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4816,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R Z1408 u89 89),Z5346,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z6198,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R (R Z3051 u115 115) u121 121),Z7133,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z618,Z4969,Z618,Z618⟩,⟨(R u96 Z1600 96),Z5581,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2338 105),(R (R (R Z6451 u25 25) u85 85) u89 89),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3328,(R (R Z7435 u25 25) u89 89),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R Z7835 u59 59),Z141⟩,⟨(R u82 Z920 82),Z5083,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1859,Z5865,Z1859,Z1859⟩,⟨(R u113 (R u82 Z2558 82) 113),(R Z6698 u61 61),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨Z1173,Z5231,Z1173,Z1173⟩,⟨Z2004,Z6078,Z2004,Z2004⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6934 u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z497,Z4906,Z497,Z497⟩,⟨(R u96 Z1450 96),Z5379,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2198,Z6256,Z2198,Z2198⟩,⟨(R Z3153 u121 121),Z7194,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z651,Z4991,Z651,Z651⟩,⟨(R u32 Z1642 32),Z5652,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2373,(R (R Z6490 u61 61) u85 85),Z2373,Z2373⟩,⟨Z3388,(R (R Z7582 u25 25) u89 89),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z187,Z3663,Z187,Z187⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5128,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1905,Z5958,Z1905,Z1905⟩,⟨(R Z2675 u115 115),Z6754,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z335,Z3885,Z335,Z335⟩,⟨(R u32 Z1212 32),Z5266,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2024,(R Z6122 u85 85),Z2024,Z2024⟩,⟨Z2840,(R (R Z6988 u25 25) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z531,Z4928,Z531,Z531⟩,⟨(R u32 Z1521 32),Z5430,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2240,(R Z6302 u85 85),Z2240,Z2240⟩,⟨(R Z3235 u61 61),(R (R Z7242 u25 25) u89 89),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z678,Z5011,Z678,Z678⟩,⟨(R u96 Z1658 96),Z5714,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z6526 u25 25) u59 59) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3436,(R (R (R Z7634 u25 25) u85 85) u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3742,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u82 Z1028 82),Z5157,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1950,Z5998,Z1950,Z1950⟩,⟨Z2750,(R (R Z6831 u25 25) u89 89),Z2750,Z2750⟩⟩,⟨⟨Z375,Z4762,Z375,Z375⟩,⟨Z1307,Z5298,Z1307,Z1307⟩,⟨(R u112 Z2061 112),(R Z6164 u59 59),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u58 (R u57 Z2950 57) 58),Z7097,(R u58 (R u57 Z2950 57) 58),(R u58 (R u57 Z2950 57) 58)⟩⟩,⟨⟨(R Z564 u67 67),Z4944,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1559 96),Z5503,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),(R (R Z6406 u25 25) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7322,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z719,Z5033,Z719,Z719⟩,⟨Z1765,Z5764,Z1765,Z1765⟩,⟨(R u48 Z2456 48),Z6572,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3505,(R (R Z7689 u25 25) u89 89),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3589,(R (R (R Z7722 u25 25) u61 61) u89 89),(R u1 Z42 1)⟩,⟨Z773,Z5065,Z773,Z773⟩,⟨Z1845,Z5832,Z1845,Z1845⟩,⟨(R u112 Z2482 112),Z6656,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z281,Z3821,Z281,Z281⟩,⟨(R u82 Z1138 82),Z5205,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1977,Z6050,Z1977,Z1977⟩,⟨Z2782,Z6892,Z2782,Z2782⟩⟩,⟨⟨Z472,Z4854,Z472,Z472⟩,⟨(R u32 Z1414 32),Z5357,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u58 Z2155 58),Z6210,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R Z3077 u59 59),Z7141,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z632,Z4974,Z632,Z632⟩,⟨(R u96 Z1604 96),Z5585,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2345,(R Z6458 u85 85),Z2345,Z2345⟩,⟨Z3337,(R (R Z7440 u25 25) u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z154,Z3641,Z154,Z154⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5094,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1867,Z5871,Z1867,Z1867⟩,⟨Z2647,Z6721,Z2647,Z2647⟩⟩,⟨⟨Z309,Z3866,Z309,Z309⟩,⟨Z1192,Z5242,Z1192,Z1192⟩,⟨Z2010,Z6088,Z2010,Z2010⟩,⟨Z2821,Z6961,Z2821,Z2821⟩⟩,⟨⟨(R Z506 u66 66),Z4910,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1457 96),Z5393,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2217 105),Z6264,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R Z3157 u121 121),(R (R Z7216 u25 25) u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z657,Z4996,Z657,Z657⟩,⟨(R u96 Z1646 96),Z5666,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),(R (R Z6495 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3394,(R (R (R Z7587 u25 25) u61 61) u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3670,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z999,Z5139,Z999,Z999⟩,⟨(R Z1920 u97 97),Z5966,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2679 u115 115),Z6770,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z342,Z4736,Z342,Z342⟩,⟨(R u32 Z1219 32),Z5270,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2028,Z6132,Z2028,Z2028⟩,⟨Z2864,(R Z6999 u59 59),Z2864,Z2864⟩⟩,⟨⟨(R Z536 u9 9),Z4932,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1531 32),Z5459,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2249 48),Z6312,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3250,(R (R (R Z7247 u25 25) u61 61) u89 89),Z3250,Z3250⟩⟩,⟨⟨Z690,Z5015,Z690,Z690⟩,⟨(R (R Z1733 u33 33) u50 50),Z5727,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z6534,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3446,(R (R (R Z7639 u25 25) u85 85) u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3760,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1040,Z5167,Z1040,Z1040⟩,⟨Z1956,Z6010,Z1956,Z1956⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z6837 u25 25) u59 59) u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z380,Z4770,Z380,Z380⟩,⟨(R (R Z1356 u89 89) u122 122),Z5306,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u112 Z2070 112),Z6174,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u58 Z2959 58),(R Z7109 u85 85),(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨Z569,Z4948,Z569,Z569⟩,⟨Z1572,Z5524,Z1572,Z1572⟩,⟨Z2295,Z6416,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7344 u25 25) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z724,Z5042,Z724,Z724⟩,⟨(R (R Z1789 u33 33) u51 51),Z5783,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z6584,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3514,(R (R (R Z7695 u25 25) u59 59) u89 89),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3613,(R (R (R Z7728 u25 25) u59 59) u89 89),(R u1 Z91 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5069,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1850,Z5837,Z1850,Z1850⟩,⟨(R u112 Z2487 112),(R Z6670 u61 61),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z288,Z3827,Z288,Z288⟩,⟨Z1148,Z5214,Z1148,Z1148⟩,⟨Z1990,(R (R Z6058 u25 25) u89 89),Z1990,Z1990⟩,⟨Z2786,Z6904,Z2786,Z2786⟩⟩,⟨⟨(R Z483 u9 9),Z4870,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1426 32),Z5363,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2166 105),(R Z6228 u59 59),(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3103,(R (R Z7177 u25 25) u89 89),Z3103,Z3103⟩⟩,⟨⟨(R Z639 u9 9),Z4978,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1608 96),Z5608,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),(R Z6470 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3352,(R (R (R Z7567 u25 25) u85 85) u89 89),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z161,Z3647,Z161,Z161⟩,⟨Z936,Z5101,Z936,Z936⟩,⟨Z1871,Z5883,Z1871,Z1871⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6737 u25 25) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z321,Z3875,Z321,Z321⟩,⟨(R Z1196 u85 85),Z5258,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2016,Z6102,Z2016,Z2016⟩,⟨Z2828,(R (R (R Z6971 u25 25) u85 85) u89 89),Z2828,Z2828⟩⟩,⟨⟨(R Z511 u66 66),Z4916,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R (R Z1488 u25 25) u61 61),Z5413,(R (R Z1488 u25 25) u61 61),(R (R Z1488 u25 25) u61 61)⟩,⟨(R u105 Z2226 105),Z6276,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R Z3182 u61 61),Z7222,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z666,Z5001,Z666,Z666⟩,⟨(R u96 Z1650 96),Z5686,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),(R (R Z6502 u25 25) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3412,(R Z7595 u59 59),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3680,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u82 Z1016 82),Z5143,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1927,Z5980,Z1927,Z1927⟩,⟨(R u113 Z2713 113),(R (R (R Z6818 u25 25) u85 85) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z349 u67 67),Z4745,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1235 96),Z5280,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z6140,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2869,Z7047,Z2869,Z2869⟩⟩,⟨⟨Z545,Z4936,Z545,Z545⟩,⟨(R u32 Z1535 32),Z5476,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z6326,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3257,(R Z7256 u61 61),Z3257,Z3257⟩⟩,⟨⟨Z695,Z5019,Z695,Z695⟩,⟨(R (R Z1737 u33 33) u50 50),Z5745,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6546,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3455,(R Z7648 u85 85),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z247,Z3764,Z247,Z247⟩,⟨(R (R Z1067 u17 17) u53 53),Z5184,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1962,(R Z6024 u59 59),Z1962,Z1962⟩,⟨Z2768,(R Z6847 u61 61),Z2768,Z2768⟩⟩,⟨⟨Z403,Z4776,Z403,Z403⟩,⟨(R (R Z1383 u25 25) u59 59),Z5310,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u112 Z2076 112),Z6184,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3031,(R (R Z7119 u25 25) u89 89),Z3031,Z3031⟩⟩,⟨⟨Z591,Z4952,Z591,Z591⟩,⟨(R u32 Z1576 32),Z5547,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2319 u61 61),Z6430,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3320,(R (R Z7349 u25 25) u89 89),Z3320,Z3320⟩⟩,⟨⟨Z738,Z5053,Z738,Z738⟩,⟨(R (R Z1813 u67 67) u97 97),Z5788,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2468 48),(R Z6598 u61 61),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3521,(R (R Z7700 u25 25) u89 89),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3531,(R (R Z7707 u25 25) u89 89),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z743,Z5058,Z743,Z743⟩,⟨Z1821,Z5807,Z1821,Z1821⟩,⟨(R u112 Z2475 112),Z6612,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z265,Z3800,Z265,Z265⟩,⟨Z1103,Z5194,Z1103,Z1103⟩,⟨Z1970,Z6034,Z1970,Z1970⟩,⟨Z2774,(R Z6861 u59 59),Z2774,Z2774⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z4805,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨Z1404,Z5342,Z1404,Z1404⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R Z6192 u25 25) u89 89),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (R Z7126 u25 25) u59 59) u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z614,Z4966,Z614,Z614⟩,⟨(R u32 Z1581 32),Z5562,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u105 Z2332 105),(R Z6446 u61 61),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3325,(R (R (R Z7423 u25 25) u85 85) u89 89),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,(R Z7806 u59 59),(R u1 Z102 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5077,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1856,Z5860,Z1856,Z1856⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z6686 u61 61),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨(R Z296 u66 66),Z3832,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1162,Z5225,Z1162,Z1162⟩,⟨Z1997,Z6066,Z1997,Z1997⟩,⟨Z2807,(R Z6915 u59 59),Z2807,Z2807⟩⟩,⟨⟨Z491,Z4903,Z491,Z491⟩,⟨(R u96 Z1444 96),Z5374,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2180,(R Z6248 u85 85),Z2180,Z2180⟩,⟨Z3147,(R (R Z7191 u25 25) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z647,Z4985,Z647,Z647⟩,⟨(R u32 Z1632 32),Z5647,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),(R Z6480 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3380,(R (R Z7578 u25 25) u89 89),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z184,Z3658,Z184,Z184⟩,⟨Z967,Z5110,Z967,Z967⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z5950 u61 61),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2672,Z6751,Z2672,Z2672⟩⟩,⟨⟨Z329,Z3880,Z329,Z329⟩,⟨(R u32 Z1203 32),Z5263,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2021,Z6112,Z2021,Z2021⟩,⟨(R Z2836 u115 115),(R (R Z6984 u25 25) u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z521,Z4925,Z521,Z521⟩,⟨(R (R Z1517 u85 85) u89 89),Z5423,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u105 Z2231 105),(R Z6290 u61 61),(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨Z3211,(R (R Z7238 u25 25) u89 89),Z3211,Z3211⟩⟩,⟨⟨Z671,Z5007,Z671,Z671⟩,⟨(R u96 Z1655 96),Z5710,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),(R (R Z6516 u25 25) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,(R Z7625 u59 59),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3733,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1023,Z5152,Z1023,Z1023⟩,⟨Z1943,Z5992,Z1943,Z1943⟩,⟨Z2734,(R (R Z6827 u59 59) u85 85),Z2734,Z2734⟩⟩,⟨⟨Z359,Z4758,Z359,Z359⟩,⟨(R u96 Z1244 96),Z5290,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z6154,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2891,(R (R Z7071 u25 25) u89 89),Z2891,Z2891⟩⟩,⟨⟨(R Z560 u67 67),Z4941,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1556 96),Z5487,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),(R Z6348 u61 61),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7294,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z714,Z5030,Z714,Z714⟩,⟨(R (R Z1761 u66 66) u97 97),Z5757,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2435 112),(R Z6566 u61 61),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3500,(R (R Z7666 u61 61) u85 85),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3564,(R (R Z7718 u25 25) u89 89),(R u1 Z37 1)⟩,⟨Z766,Z5062,Z766,Z766⟩,⟨Z1834,Z5814,Z1834,Z1834⟩,⟨(R u112 Z2479 112),(R Z6624 u59 59),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z275,Z3817,Z275,Z275⟩,⟨(R Z1121 u18 18),Z5198,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1974,Z6040,Z1974,Z1974⟩,⟨Z2778,Z6886,Z2778,Z2778⟩⟩,⟨⟨Z459,Z4817,Z459,Z459⟩,⟨(R Z1409 u89 89),Z5347,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z6200,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨Z3052,(R Z7135 u59 59),Z3052,Z3052⟩⟩,⟨⟨Z621,Z4971,Z621,Z621⟩,⟨(R u96 Z1601 96),Z5582,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2339 105),(R (R (R Z6452 u25 25) u85 85) u89 89),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3331,(R (R Z7436 u25 25) u89 89),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z146,Z3633,(R Z7838 u59 59),Z146⟩,⟨(R u82 Z922 82),Z5091,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1860,Z5868,Z1860,Z1860⟩,⟨Z2628,(R (R Z6712 u59 59) u61 61),Z2628,Z2628⟩⟩,⟨⟨Z305,Z3861,Z305,Z305⟩,⟨Z1180,Z5236,Z1180,Z1180⟩,⟨Z2006,Z6080,Z2006,Z2006⟩,⟨Z2815,(R (R Z6935 u25 25) u89 89),Z2815,Z2815⟩⟩,⟨⟨Z498,Z4907,Z498,Z498⟩,⟨(R u96 Z1451 96),Z5380,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2207,Z6258,Z2207,Z2207⟩,⟨(R Z3154 u121 121),Z7196,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z652,Z4992,Z652,Z652⟩,⟨(R u96 Z1643 96),Z5658,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),(R (R Z6492 u61 61) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3390,(R (R Z7583 u25 25) u89 89),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3665,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5133,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1911,Z5960,Z1911,Z1911⟩,⟨(R Z2676 u115 115),Z6760,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z336,Z3886,Z336,Z336⟩,⟨(R u32 Z1215 32),Z5267,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,(R Z6124 u85 85),Z2025,Z2025⟩,⟨Z2841,(R (R (R Z6990 u25 25) u59 59) u89 89),Z2841,Z2841⟩⟩,⟨⟨Z532,Z4929,Z532,Z532⟩,⟨(R u32 Z1522 32),Z5453,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,(R Z6304 u85 85),Z2242,Z2242⟩,⟨(R Z3236 u59 59),(R (R Z7243 u25 25) u89 89),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z679,Z5012,Z679,Z679⟩,⟨Z1712,Z5720,Z1712,Z1712⟩,⟨(R u48 Z2407 48),(R (R (R Z6528 u25 25) u59 59) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,(R (R (R Z7635 u25 25) u85 85) u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1029 82),Z5160,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1951,Z6000,Z1951,Z1951⟩,⟨Z2754,(R (R Z6833 u25 25) u89 89),Z2754,Z2754⟩⟩,⟨⟨Z377,Z4763,Z377,Z377⟩,⟨(R (R Z1328 u18 18) u25 25),Z5303,(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,⟨(R u112 Z2064 112),(R Z6166 u61 61),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u58 (R u57 Z2952 57) 58),Z7102,(R u58 (R u57 Z2952 57) 58),(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨Z565,Z4945,Z565,Z565⟩,⟨(R u96 Z1560 96),Z5505,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),Z6410,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7327,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z720,Z5034,Z720,Z720⟩,⟨(R (R Z1786 u33 33) u51 51),Z5765,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z6578,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3506,(R (R Z7691 u25 25) u89 89),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3591,(R (R Z7723 u25 25) u89 89),(R u1 Z44 1)⟩,⟨Z774,Z5066,Z774,Z774⟩,⟨Z1846,Z5833,Z1846,Z1846⟩,⟨(R u112 Z2483 112),Z6658,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z282,Z3823,Z282,Z282⟩,⟨(R u82 Z1139 82),Z5211,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1981,Z6052,Z1981,Z1981⟩,⟨Z2783,Z6893,Z2783,Z2783⟩⟩,⟨⟨Z475,Z4859,Z475,Z475⟩,⟨(R u32 Z1419 32),Z5358,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u58 Z2156 58),Z6212,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z3087,(R Z7143 u59 59),Z3087,Z3087⟩⟩,⟨⟨Z633,Z4975,Z633,Z633⟩,⟨(R u96 Z1605 96),Z5586,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,(R Z6460 u85 85),Z2348,Z2348⟩,⟨Z3339,(R (R (R Z7442 u25 25) u59 59) u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z158,Z3642,Z158,Z158⟩,⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5095,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1868,Z5872,Z1868,Z1868⟩,⟨Z2648,(R Z6729 u59 59),Z2648,Z2648⟩⟩,⟨⟨Z310,Z3868,Z310,Z310⟩,⟨Z1193,Z5247,Z1193,Z1193⟩,⟨Z2013,(R Z6096 u59 59),Z2013,Z2013⟩,⟨Z2822,Z6966,Z2822,Z2822⟩⟩,⟨⟨(R Z507 u66 66),Z4911,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1458 96),Z5394,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2218 105),Z6270,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3158,Z7217,Z3158,Z3158⟩⟩,⟨⟨Z658,Z4997,Z658,Z658⟩,⟨(R u96 Z1647 96),Z5667,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),(R (R Z6496 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3395,Z7588,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3672,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1010 u18 18),Z5140,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1922 u97 97),Z5968,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2680,(R Z6781 u85 85),Z2680,Z2680⟩⟩,⟨⟨Z346,Z4737,Z346,Z346⟩,⟨(R u32 Z1221 32),Z5272,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2029,Z6134,Z2029,Z2029⟩,⟨Z2865,(R Z7000 u61 61),Z2865,Z2865⟩⟩,⟨⟨(R Z538 u9 9),Z4933,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1532 32),Z5464,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z6314,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3251,Z7249,Z3251,Z3251⟩⟩,⟨⟨Z692,Z5016,Z692,Z692⟩,⟨(R Z1734 u33 33),Z5733,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2411 48),Z6536,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3451,(R (R (R (R Z7641 u25 25) u59 59) u85 85) u89 89),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3761,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1044,Z5173,Z1044,Z1044⟩,⟨Z1957,Z6012,Z1957,Z1957⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z6838 u25 25) u61 61) u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z382,Z4773,Z382,Z382⟩,⟨Z1360,Z5307,Z1360,Z1360⟩,⟨(R u112 Z2071 112),Z6175,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u58 Z2962 58),(R Z7110 u85 85),(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨Z574,Z4949,Z574,Z574⟩,⟨(R u32 Z1573 32),Z5537,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2304,Z6418,Z2304,Z2304⟩,⟨Z3317,(R (R Z7345 u25 25) u89 89),Z3317,Z3317⟩⟩,⟨⟨Z735,Z5044,Z735,Z735⟩,⟨(R (R Z1791 u33 33) u51 51),Z5784,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2463 48),Z6586,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3515,(R (R (R Z7696 u25 25) u61 61) u89 89),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3614,(R (R (R Z7729 u25 25) u61 61) u89 89),(R u1 Z92 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5070,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1851,Z5849,Z1851,Z1851⟩,⟨(R u113 Z2507 113),(R Z6672 u61 61),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z289,Z3828,Z289,Z289⟩,⟨Z1151,Z5217,Z1151,Z1151⟩,⟨Z1991,(R (R Z6059 u25 25) u89 89),Z1991,Z1991⟩,⟨Z2787,(R Z6905 u85 85),Z2787,Z2787⟩⟩,⟨⟨(R Z484 u9 9),Z4879,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1430 32),Z5366,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2167 105),(R Z6232 u61 61),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R Z3104 u122 122),Z7180,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R Z640 u9 9),Z4979,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1624,Z5610,Z1624,Z1624⟩,⟨(R u48 Z2352 48),(R Z6472 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3359,(R Z7568 u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z162,Z3649,Z162,Z162⟩,⟨(R Z957 u17 17),Z5104,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1873,Z5903,Z1873,Z1873⟩,⟨Z2668,Z6739,Z2668,Z2668⟩⟩,⟨⟨Z322,Z3876,Z322,Z322⟩,⟨(R Z1197 u85 85),Z5259,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2017,Z6104,Z2017,Z2017⟩,⟨Z2829,(R Z6972 u85 85),Z2829,Z2829⟩⟩,⟨⟨Z512,Z4921,Z512,Z512⟩,⟨(R (R Z1489 u25 25) u61 61),Z5414,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u105 Z2227 105),Z6278,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3194,(R Z7225 u59 59),Z3194,Z3194⟩⟩,⟨⟨Z667,Z5002,Z667,Z667⟩,⟨(R u96 Z1651 96),Z5692,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),(R (R Z6504 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3417,Z7600,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3684,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u82 Z1017 82),Z5144,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1930,(R Z5982 u85 85),Z1930,Z1930⟩,⟨(R u113 Z2718 113),(R Z6819 u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4746,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1236 96),Z5281,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),Z6146,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2876,Z7055,Z2876,Z2876⟩⟩,⟨⟨Z548,Z4937,Z548,Z548⟩,⟨(R u96 Z1546 96),Z5477,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),Z6328,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3260,Z7266,Z3260,Z3260⟩⟩,⟨⟨Z697,Z5020,Z697,Z697⟩,⟨Z1749,Z5746,Z1749,Z1749⟩,⟨(R u112 Z2431 112),Z6548,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3456,(R (R Z7650 u59 59) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z258,Z3793,Z258,Z258⟩,⟨(R (R Z1068 u17 17) u53 53),Z5185,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1963,(R Z6026 u61 61),Z1963,Z1963⟩,⟨Z2769,Z6848,Z2769,Z2769⟩⟩,⟨⟨Z404,Z4779,Z404,Z404⟩,⟨Z1394,Z5312,Z1394,Z1394⟩,⟨(R u105 Z2110 105),(R Z6186 u85 85),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3032,(R (R Z7120 u25 25) u89 89),Z3032,Z3032⟩⟩,⟨⟨Z593,Z4956,Z593,Z593⟩,⟨(R u32 Z1577 32),Z5550,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2320 u41 41) u61 61),Z6432,(R (R Z2320 u41 41) u61 61),(R (R Z2320 u41 41) u61 61)⟩,⟨Z3321,(R (R (R Z7351 u25 25) u59 59) u89 89),Z3321,Z3321⟩⟩,⟨⟨Z739,Z5054,Z739,Z739⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5792,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2471 48),(R Z6600 u61 61),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3524,(R (R Z7701 u25 25) u89 89),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37549 ok37549)
