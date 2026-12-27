import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s14640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1108000967859552338) (lf 57349) (lf 57349)) (lf 12685058205) (lf 69827109511223) (lf 6715425574329711493144)) (node (node (lf 99516339658901) (lf 135247849472012) (lf 99516339658901) (lf 99516339658901)) (lf 181425459019851) (lf 3211535) (lf 9372080983420424912926)) (node (node (lf 3557072901) (lf 90167201546276) (lf 3557072901) (lf 3557072901)) (lf 1108007568621101266) (lf 3227987) (lf 7896026217641687826484)) (node (node (lf 1378133375302656018) (lf 1108016358136594474) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 1826977) (lf 7600833256674315042832) (lf 17247862796))) (node (node (node (lf 319495) (lf 666607512983814152) (lf 319495) (lf 319495)) (lf 12819292335) (lf 2056315) (lf 8855337958876459368472)) (node (node (lf 10256777031044749737990) (lf 1125990074983677966) (lf 10256777031044749737990) (lf 10256777031044749737990)) (lf 130856783569094) (lf 3473695) (lf 7896026211044618059816)) (node (node (lf 101166412497032) (lf 1107975676205875236) (lf 101166412497032) (lf 101166412497032)) (lf 14564270233) (lf 3441009) (lf 7896107285733515526202)) (node (node (lf 3825655859) (lf 115462009143366) (lf 3825655859) (lf 3825655859)) (lf 16040911047) (lf 7895909108658213191704) (lf 1056782))) (node (node (node (lf 15944059559941) (lf 9127690248) (lf 15944059559941) (lf 15944059559941)) (lf 1515681) (lf 2089087) (lf 7600770212876601507868)) (node (node (lf 1794205) (lf 884750) (lf 1794205) (lf 1794205)) (lf 120410953392339) (lf 3457325) (lf 9150548923247225389096)) (node (node (lf 12617908397) (lf 9076870031144286797860) (lf 12617908397) (lf 12617908397)) (lf 6241820701) (lf 3506557) (lf 9372081028500401651824)) (node (node (lf 8120639513) (lf 135256305746036) (lf 8120639513) (lf 8120639513)) (lf 1648379043718479918) (lf 6346436649659320827928) (lf 17248190484))) (node (node (node (lf 44531361898505) (lf 891802890870751244) (lf 44531361898505) (lf 44531361898505)) (lf 118211393167559) (lf 3195139) (lf 6346436652957855711262)) (node (node (lf 1318945) (lf 1098959680723828756) (lf 1318945) (lf 1318945)) (lf 16443449557) (lf 3227975) (lf 9372026947921477763116)) (node (node (lf 3288719405) (lf 4966465578) (lf 3288719405) (lf 3288719405)) (lf 14967070935) (lf 6420169578360718196752) (lf 1157559253780561928)) (node (lf 137451705696443) (lf 16846315731) (lf 7379472332187444281368) (lf 108862456250418)))) (node (node (node (node (lf 872488965) (lf 17248927854) (lf 872488965) (lf 872488965)) (lf 16980091037) (lf 1684415537855774774) (lf 7896017195049270280216)) (node (node (lf 98966516727957) (lf 137447141359628) (lf 98966516727957) (lf 98966516727957)) (lf 14765654221) (lf 3211543) (lf 6715398561528040243240)) (node (node (lf 12080971941) (lf 90163309264932) (lf 12080971941) (lf 12080971941)) (lf 8120901719) (lf 3391829) (lf 8043681235024925491252)) (node (node (lf 64324987412517) (lf 108858899480626) (lf 64324987412517) (lf 64324987412517)) (lf 2105561) (lf 9371765723749927010320) (lf 88520618311694))) (node (node (node (lf 13745036271621) (lf 81372987424776) (lf 13745036271621) (lf 13745036271621)) (lf 17114325151) (lf 1702428837122097210) (lf 7896134288639582126104)) (node (node (lf 3825410069) (lf 344078) (lf 3825410069) (lf 3825410069)) (lf 14027448525) (lf 3260711) (lf 7379535391378320605224)) (node (node (lf 1342104577880981547) (lf 11006459940) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 67626072694859) (lf 3252619) (lf 9150539933640156676168)) (node (node (lf 7986405427) (lf 115455969345610) (lf 7986405427) (lf 7986405427)) (lf 7584194637) (lf 6420178589958019465240) (lf 141303619682318))) (node (node (node (lf 42334217707533) (lf 114700) (lf 42334217707533) (lf 42334217707533)) (lf 2105505) (lf 115457138711701987074490430) (lf 7600815248872875294748)) (node (node (lf 10478020867438799912972) (lf 738671705299648532) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 133055538430163) (lf 3277107) (lf 7600842279266732589100)) (node (node (lf 34637770743847) (lf 344102) (lf 34637770743847) (lf 34637770743847)) (lf 14832853197) (lf 5756068777307456864272) (lf 88519812939784)) (node (lf 16711622839) (lf 9372026984762366017710) (lf 6862945483724127797272) (lf 11007172644))) (node (node (node (lf 3422724115) (lf 1071946878649925644) (lf 3422724115) (lf 3422724115)) (lf 126458200129735) (lf 3293443) (lf 6862945487022662680606)) (node (node (lf 270353) (lf 1071938082557018132) (lf 270353) (lf 270353)) (lf 5973401683) (lf 3424585) (lf 7600896323561772761134)) (node (node (lf 7583703057) (lf 130849266090026) (lf 7583703057) (lf 7583703057)) (lf 14967038159) (lf 6198817656675055681552) (lf 81372517662732)) (node (lf 4094124061) (lf 66528305913909) (lf 8043555118842196099096) (lf 141303619682354)))) (node (node (node (node (lf 2483134469) (lf 141304022384748) (lf 2483134469) (lf 2483134469)) (lf 8523341883) (lf 9150697582724241866934) (lf 9371765728147973521432)) (node (node (lf 2080579603) (lf 9932275726) (lf 2080579603) (lf 2080579603)) (lf 43435743043599) (lf 3408153) (lf 7379508369780556333096)) (node (node (lf 10846928735012546469894) (lf 90167201579044) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 14564384981) (lf 3375457) (lf 8043681236124437119030)) (node (node (lf 134702591025317) (lf 135247849668658) (lf 134702591025317) (lf 134702591025317)) (lf 9445732885817342951584) (lf 5829873772398985314328) (lf 17247322126))) (node (node (node (lf 22541666230281) (lf 90169080578056) (lf 22541666230281) (lf 22541666230281)) (lf 1564857) (lf 9298289549712696230074) (lf 9150566928849641881624)) (node (node (lf 972865490711117960) (lf 409614) (lf 972865490711117960) (lf 972865490711117960)) (lf 16174948553) (lf 3522857) (lf 7822320299542938452008)) (node (node (lf 1417261) (lf 115459727441956) (lf 1417261) (lf 1417261)) (lf 138003676356819) (lf 3424633) (lf 9298086866831360507980)) (node (node (lf 12752191671) (lf 14093746258) (lf 12752191671) (lf 12752191671)) (lf 62129722466349) (lf 7379409281792660979736) (lf 1157515274120101908))) (node (node (node (lf 25840603766799) (lf 81366679191564) (lf 25840603766799) (lf 25840603766799)) (lf 1736904) (lf 1056895) (lf 7527055294175667142684)) (node (node (lf 85837127663781805736230924) (lf 7748371182666264117268) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12544200349672429731860) (lf 3424565) (lf 9371765739143089799212)) (node (node (lf 61026049810447) (lf 14093533222) (lf 61026049810447) (lf 61026049810447)) (lf 14832803997) (lf 6420151563962208682000) (lf 88519813152776)) (node (lf 12416524441) (lf 13577380161132188794928) (lf 7822176175558769311768) (lf 130852689133606))) (node (node (node (lf 5570453523) (lf 311308) (lf 5570453523) (lf 5570453523)) (lf 1477229061658451976) (lf 3416479) (lf 9150341752166807830558)) (node (node (lf 1319057) (lf 1125981278890967060) (lf 1319057) (lf 1319057)) (lf 7986667603) (lf 3195211) (lf 8855355985369596788782)) (node (node (lf 11879686313) (lf 130849266286634) (lf 11879686313) (lf 11879686313)) (lf 14966972575) (lf 6862900443329807499280) (lf 10804838412)) (node (lf 4094009373) (lf 136905641074869) (lf 7379481339386699038744) (lf 108862456561734)))) (node (node (node (node (lf 2617319431) (lf 74769340923912) (lf 2617319431) (lf 2617319431)) (lf 8523341871) (lf 13872528070710259286072) (lf 7600959361861928157208)) (node (node (lf 5838921753) (lf 90163309215758) (lf 5838921753) (lf 5838921753)) (lf 131405666967751) (lf 3440925) (lf 8043591156435308150824)) (node (node (lf 1324087980348203014) (lf 945846087204618276) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 14564368585) (lf 3244399) (lf 9372026953419035902006)) (node (node (lf 1098981675520925844) (lf 15972810802) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 958573) (lf 6715317487938654404632) (lf 17247584270))) (node (node (node (lf 110512261243017) (lf 9127116808) (lf 110512261243017) (lf 110512261243017)) (lf 1548473) (lf 139105067245789) (lf 6198817663272125448220)) (node (node (lf 1302685) (lf 606222) (lf 1302685) (lf 1302685)) (lf 12470404365078758055954) (lf 3309867) (lf 7822347321140702724136)) (node (node (lf 59926403964941) (lf 135250937036836) (lf 59926403964941) (lf 59926403964941)) (lf 6241869909) (lf 3219847) (lf 9372026969911710318676)) (node (node (lf 3825655861) (lf 16375513196) (lf 3825655861) (lf 3825655861)) (lf 69826572574799) (lf 8043492068447412797464) (lf 891801246838079508))) (node (node (node (lf 9961593105863934074886) (lf 1107966880112607244) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12027664488512367419398) (lf 2105599) (lf 7379535384781250838556)) (node (node (lf 4228112399) (lf 1098959680723795988) (lf 4228112399) (lf 4228112399)) (lf 134705007206611) (lf 3408193) (lf 9150485875051465343020)) (node (node (lf 130854635831471) (lf 16375513126) (lf 130854635831471) (lf 130854635831471)) (lf 6376087639) (lf 7600743184681767469072) (lf 945844441561317384)) (node (lf 33539064487979) (lf 16846332147) (lf 9150341748868272947224) (lf 115459526115370))) (node (node (node (lf 29138736029701) (lf 108856349179916) (lf 29138736029701) (lf 29138736029701)) (lf 972891882211819656) (lf 3547567) (lf 6715425577628246376478)) (node (node (lf 3557105701) (lf 90162772361252) (lf 3557105701) (lf 3557105701)) (lf 122609976631495) (lf 3342667) (lf 9298086850338686091310)) (node (node (lf 16174686377) (lf 1098993765584617514) (lf 16174686377) (lf 16174686377)) (lf 1827037) (lf 7895918111459421437968) (lf 10805133324)) (node (lf 12685107373) (lf 1135041812513849524) (lf 8043564126041450856472) (lf 2105418))))) (node (node (node (node (node (lf 155653) (lf 884769) (lf 155653) (lf 155653)) (lf 16980091061) (lf 66528440148023) (lf 7379508360984463310872)) (node (node (lf 117108525703317) (lf 137447141163020) (lf 117108525703317) (lf 117108525703317)) (lf 1679437) (lf 3244303) (lf 7379472340983537303592)) (node (node (lf 10773132750418941878276) (lf 1098968476816818212) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 1108007568621101254) (lf 3277139) (lf 9371765743541136310324)) (node (node (lf 1378133375436873746) (lf 108856617779250) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 1810649) (lf 9371720687753653223440) (lf 141303216979980))) (node (node (node (lf 581639) (lf 738665108095483912) (lf 581639) (lf 581639)) (lf 12819292319) (lf 69827377979483) (lf 9150485864056349065240)) (node (node (lf 10256777044238889271302) (lf 4966367246) (lf 10256777044238889271302) (lf 10256777044238889271302)) (lf 5436465225) (lf 3309861) (lf 8043600163634562908200)) (node (node (lf 101166882300040) (lf 7748524313849688014884) (lf 101166882300040) (lf 101166882300040)) (lf 16711884953) (lf 3482023) (lf 8043681238323460374586)) (node (node (lf 4228309043) (lf 13288439878) (lf 4228309043) (lf 4228309043)) (lf 16577781959) (lf 8043483061248158040088) (lf 2105358))) (node (node (node (lf 42332338626565) (lf 135249057988616) (lf 42332338626565) (lf 42332338626565)) (lf 2105529) (lf 69827243729007) (lf 7895918118056491204636)) (node (node (lf 1532063) (lf 15972810766) (lf 1532063) (lf 1532063)) (lf 1089990970954121427) (lf 3506477) (lf 9372026945722454507560)) (node (node (lf 103365905588388) (lf 9224443983734231646244) (lf 103365905588388) (lf 103365905588388)) (lf 8389369933) (lf 3359103) (lf 9372081032898448162936)) (node (node (lf 12416639157) (lf 137455329034356) (lf 12416639157) (lf 12416639157)) (lf 1648386740299874350) (lf 6420223625954293252120) (lf 141297177165844))) (node (node (node (lf 114361021759633) (lf 90164919828492) (lf 114361021759633) (lf 114361021759633)) (lf 127008023060679) (lf 3219847) (lf 6420223629252828135454)) (node (node (lf 270367) (lf 81368826920980) (lf 270367) (lf 270367)) (lf 14832803989) (lf 3260743) (lf 9372080991117006307372)) (node (node (lf 3288702993) (lf 115454224252970) (lf 3288702993) (lf 3288702993)) (lf 14967070927) (lf 7600761199080276983824) (lf 10804641804)) (node (lf 1548349) (lf 2007157) (lf 7527046284777389129752) (lf 10805133362)))) (node (node (node (node (lf 1409359877) (lf 17248977012) (lf 1409359877) (lf 1409359877)) (lf 1564735) (lf 140204444672215) (lf 8043591147639215128600)) (node (node (lf 116558702772373) (lf 884748) (lf 116558702772373) (lf 116558702772373)) (lf 1695823) (lf 3277079) (lf 7379481348182792060968)) (node (node (lf 12081004709) (lf 90164919877668) (lf 12081004709) (lf 12081004709)) (lf 8120901717) (lf 3424597) (lf 9372026952319524274228)) (node (node (lf 64324987412501) (lf 1126008766681628722) (lf 64324987412501) (lf 64324987412501)) (lf 1777825) (lf 7600977371862391160848) (lf 10804838414))) (node (node (node (lf 22541129293829) (lf 738665108498317320) (lf 22541129293829) (lf 22541129293829)) (lf 499769) (lf 140204713140443) (lf 9150512885654113337368)) (node (node (lf 5972893717) (lf 135247849406478) (lf 5972893717) (lf 5972893717)) (lf 14027448521) (lf 3309863) (lf 7822257249148155150376)) (node (node (lf 163830319906859) (lf 1098968476817113124) (lf 163830319906859) (lf 163830319906859)) (lf 12765696389844770185298) (lf 3277175) (lf 9372062992111659581512)) (node (node (lf 65425170161703) (lf 884810) (lf 65425170161703) (lf 65425170161703)) (lf 7584194605) (lf 6641539518842936737816) (lf 135250735710222))) (node (node (node (lf 42333143932933) (lf 137447140868108) (lf 42333143932933) (lf 42333143932933)) (lf 9445588753034933305504) (lf 9445881521099733975230) (lf 7379472334386467536924)) (node (node (lf 10478164982626875768844) (lf 738671705568083988) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 133055538446547) (lf 3309875) (lf 8855220876281263800364)) (node (node (lf 25841409253391) (lf 409638) (lf 25841409253391) (lf 25841409253391)) (lf 16980353243) (lf 5829855753602429288464) (lf 141296371073032)) (node (lf 12416622761) (lf 9372026984762365821102) (lf 7379454317788934766616) (lf 115459526115366))) (node (node (node (lf 5570207763) (lf 1107975676205760524) (lf 5570207763) (lf 5570207763)) (lf 126458200178887) (lf 3318163) (lf 7379454321087469649950)) (node (node (lf 1319071) (lf 1107966880112853012) (lf 1319071) (lf 1319071)) (lf 6376054867) (lf 3457353) (lf 7822320302841473335342)) (node (node (lf 11879702701) (lf 135247849472042) (lf 11879702701) (lf 11879702701)) (lf 17114587351) (lf 6346391609265000529936) (lf 141297176444940)) (node (lf 4094074925) (lf 136905641320629) (lf 6641611576436974796824) (lf 108862456283206)))) (node (node (node (node (lf 2483200005) (lf 1108016361022341230) (lf 2483200005) (lf 2483200005)) (lf 4228309039) (lf 9372063017957162926262) (lf 7379535382582227583000)) (node (node (lf 5838675987) (lf 1125981278890524686) (lf 5838675987) (lf 5838675987)) (lf 61028197556239) (lf 3490073) (lf 7600869298665473605672)) (node (node (lf 1324087980348211239) (lf 1071946878649974820) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 14564384969) (lf 3408225) (lf 9371846809433940754486)) (node (node (lf 103915996881045) (lf 14093533234) (lf 103915996881045) (lf 103915996881045)) (lf 1925351) (lf 6198808653873847435288) (lf 10804936718))) (node (node (node (lf 40133852274697) (lf 738665112927502344) (lf 40133852274697) (lf 40133852274697)) (lf 1564849) (lf 9372076526007534436538) (lf 9372026936926361485336)) (node (node (lf 972878685320454292) (lf 7248166926) (lf 972878685320454292) (lf 972878685320454292)) (lf 1728595) (lf 3195179) (lf 7896107275837910876200)) (node (node (lf 24741897609229) (lf 11006738468) (lf 24741897609229) (lf 24741897609229)) (lf 14967070931) (lf 3449251) (lf 9372026965513663807564)) (node (node (lf 135252682408119) (lf 130855977467986) (lf 135252682408119) (lf 135252682408119)) (lf 7315497005) (lf 7600770210677578252312) (lf 88520618459156))) (node (node (node (lf 43432789811215) (lf 81367216062476) (lf 43432789811215) (lf 43432789811215)) (lf 1736908) (lf 1056893) (lf 7600842270470639566876)) (node (node (lf 14832345237) (lf 9224110708565712601108) (lf 14832345237) (lf 14832345237)) (lf 12544308438262711230484) (lf 3359035) (lf 7379535393577343860780)) (node (node (lf 61026049777679) (lf 1108000964973576230) (lf 61026049777679) (lf 61026049777679)) (lf 16980353229) (lf 6715299469142098378768) (lf 88519813185544)) (node (lf 16711622825) (lf 1153054011731607728) (lf 7895963151853741735960) (lf 141303216980006))) (node (node (node (lf 1220629) (lf 135247849373708) (lf 1220629) (lf 1220629)) (lf 14027399367) (lf 3449251) (lf 7527046288075924013086)) (node (node (lf 1351717) (lf 115458653700116) (lf 1351717) (lf 1351717)) (lf 7986733143) (lf 3244363) (lf 7822347324439237607470)) (node (node (lf 11879686289) (lf 135247849668650) (lf 11879686289) (lf 11879686289)) (lf 17114587295) (lf 7379409277394614468624) (lf 10804871180)) (node (lf 8389107757) (lf 139104664330421) (lf 7600842268271616311320) (lf 1071965573770756166)))) (node (node (node (node (lf 122887) (lf 74770146230280) (lf 122887) (lf 122887)) (lf 12819325103) (lf 13872528070710125068344) (lf 7822320290746845429784)) (node (node (lf 3691241491) (lf 90164919828494) (lf 3691241491) (lf 3691241491)) (lf 122059751022790) (lf 3473693) (lf 7379517376979811090472)) (node (node (lf 1384489) (lf 11006263332) (lf 1384489) (lf 1384489)) (lf 16711885013) (lf 3285391) (lf 9372062982216054931510)) (node (node (lf 1098979476296204436) (lf 16375513138) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 892965) (lf 7379400274593406222360) (lf 115459526115342))) (node (node (node (lf 109961364504713) (lf 9127149576) (lf 109961364504713) (lf 109961364504713)) (lf 1548449) (lf 9445872513900345000124) (lf 6346391615862070296604)) (node (node (lf 12550660253) (lf 130849266286606) (lf 12550660253) (lf 12550660253)) (lf 1522263958689046546) (lf 3326251) (lf 9150512894450206359592)) (node (node (lf 90671650296583557193433100) (lf 137449960325156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 6241869901) (lf 3244411) (lf 9372026971011221946454)) (node (node (lf 8120639543) (lf 16509747308) (lf 8120639543) (lf 8120639543)) (lf 69826572574767) (lf 8855148807692109463576) (lf 88520618754068))) (node (node (node (lf 9961593105864873598982) (lf 1125981278890524684) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1468216364308684806) (lf 2105597) (lf 9150485866255372320796)) (node (node (lf 6375596047) (lf 945837291111530516) (lf 6375596047) (lf 6375596047)) (lf 121510330785941) (lf 3440961) (lf 7600977387255553949740)) (node (node (lf 130854635831471) (lf 16509747238) (lf 130854635831471) (lf 130854635831471)) (lf 6376087583) (lf 7895891089861657165840) (lf 10805641224)) (node (lf 34638576115755) (lf 16443662547) (lf 9297915701458217795608) (lf 2105386))) (node (node (node (lf 29139004465157) (lf 4966465548) (lf 29139004465157) (lf 29139004465157)) (lf 50033081294923) (lf 3383707) (lf 7896017198347805163550)) (node (node (lf 2751766533) (lf 90164919844900) (lf 2751766533) (lf 2751766533)) (lf 135804116164807) (lf 3490125) (lf 9371873826633658515502)) (node (node (lf 32439284441139) (lf 884778) (lf 32439284441139) (lf 32439284441139)) (lf 1827033) (lf 8043492064049366286352) (lf 115459526115340)) (node (lf 12685107357) (lf 1135043461982617780) (lf 9150368770466037219352) (lf 130852689133642))))) (node (node (node (node (node (lf 155655) (lf 1056876) (lf 155655) (lf 155655)) (lf 12684992669) (lf 69826975031351) (lf 7527082313574408159256)) (node (node (lf 117110136316053) (lf 1126008766681628684) (lf 117110136316053) (lf 117110136316053)) (lf 59928551710733) (lf 3293455) (lf 7600833269868454576168)) (node (node (lf 99517413531813) (lf 1107975676205776932) (lf 99517413531813) (lf 99517413531813)) (lf 1777753) (lf 3293523) (lf 7822320306140008218676)) (node (node (lf 1482805) (lf 945864778902454322) (lf 1482805) (lf 1482805)) (lf 2105565) (lf 7527055287578597376016) (lf 141303619682316))) (node (node (node (lf 4765048839) (lf 9126920200) (lf 4765048839) (lf 4765048839)) (lf 12819226783) (lf 69827377979451) (lf 9298059816646293913624)) (node (node (lf 10256777044239291924486) (lf 311310) (lf 10256777044239291924486) (lf 10256777044239291924486)) (lf 5436448841) (lf 3211559) (lf 9150404808059149271080)) (node (node (lf 828759099802157192) (lf 108862657576996) (lf 828759099802157192) (lf 828759099802157192)) (lf 1794139) (lf 3506545) (lf 9150485882748046737466)) (node (node (lf 3691405351) (lf 134153707094086) (lf 3691405351) (lf 3691405351)) (lf 16846282987) (lf 6198817661073102192664) (lf 17247862798))) (node (node (node (lf 24740957921293) (lf 81365202747404) (lf 24740957921293) (lf 24740957921293)) (lf 1450145) (lf 115457138711704186634616894) (lf 6420223628153316507676)) (node (node (lf 1794235) (lf 16375513102) (lf 1794235) (lf 1794235)) (lf 119861130461395) (lf 3195187) (lf 9372062974519473537064)) (node (node (lf 1433647) (lf 9224471005331995918372) (lf 1433647) (lf 1433647)) (lf 8389369885) (lf 3383707) (lf 10805583884)) (node (node (lf 12416639145) (lf 1108016358136594540) (lf 12416639145) (lf 12416639145)) (lf 140203773485263) (lf 6641584554839210524696) (lf 1107974028952256532))) (node (node (node (lf 936845490254913672) (lf 11006148620) (lf 936845490254913672) (lf 936845490254913672)) (lf 1035945575865450695) (lf 3227907) (lf 6641584558137745408030)) (node (node (lf 270365) (lf 945837291111596052) (lf 270365) (lf 270365)) (lf 16443416725) (lf 3293511) (lf 7600869301964008489006)) (node (node (lf 7583703085) (lf 409642) (lf 7583703085) (lf 7583703085)) (lf 17114587355) (lf 7895909104260166680592) (lf 17247092748)) (node (lf 4094124085) (lf 68727597867093) (lf 7600833261072361553944) (lf 115459526115378)))) (node (node (node (node (lf 2483101701) (lf 17248993398) (lf 2483101701) (lf 2483101701)) (lf 4228341815) (lf 9372063017957968363734) (lf 7379517368183718068248)) (node (node (lf 116560313385109) (lf 16375513100) (lf 116560313385109) (lf 116560313385109)) (lf 52232104534087) (lf 3293463) (lf 9150368779262130241576)) (node (node (lf 30239724216359) (lf 945846087204552740) (lf 30239724216359) (lf 30239724216359)) (lf 8120901705) (lf 3359067) (lf 7822320307239519846454)) (node (node (lf 93089501971846011145191444) (lf 606258) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 2105553) (lf 9372026932528314974224) (lf 17247289358))) (node (node (node (lf 40133315338245) (lf 738665109035188232) (lf 40133315338245) (lf 40133315338245)) (lf 96718788214909369626001440) (lf 9372081034555501134042) (lf 9371873814539030609944)) (node (node (lf 84628054252200188107194376) (lf 4966465550) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 14027432137) (lf 3326247) (lf 7896044225443127574568)) (node (node (lf 163831125213227) (lf 1107975676206071844) (lf 163831125213227) (lf 163831125213227)) (lf 138003542139091) (lf 3309943) (lf 9372081006510169096264)) (node (node (lf 7986470967) (lf 16375513162) (lf 7986470967) (lf 7986470967)) (lf 68727060930637) (lf 6715326495137909162008) (lf 141304022384654))) (node (node (node (lf 42334217805837) (lf 738671705165299724) (lf 42334217805837) (lf 42334217805837)) (lf 14295867593) (lf 9445881518900173848766) (lf 9371720694350722990108)) (node (node (lf 10478164998020239958036) (lf 738671706104954900) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 1744981) (lf 3326259) (lf 9297942734051098345516)) (node (node (lf 61026049810471) (lf 13288128550) (lf 61026049810471) (lf 61026049810471)) (lf 14832853149) (lf 6198790635077291409424) (lf 88519812956168)) (node (lf 12416622745) (lf 9372026984762097385646) (lf 7527028270378879615000) (lf 1318950))) (node (node (node (lf 417811) (lf 1125990074983677964) (lf 417811) (lf 417811)) (lf 1646665) (lf 3326211) (lf 7822176178857304195102)) (node (node (lf 1319069) (lf 108861583835156) (lf 1319069) (lf 1319069)) (lf 65426781003847) (lf 3490121) (lf 9150485876150976970798)) (node (node (lf 11879702697) (lf 13288128554) (lf 11879702697) (lf 11879702697)) (lf 14967038111) (lf 6420178585559972954128) (lf 90170758299660)) (node (lf 4094074909) (lf 139104933028053) (lf 6715398552731947221016) (lf 945864784204152902)))) (node (node (node (node (lf 1006706695) (lf 74767730311176) (lf 1006706695) (lf 1006706695)) (lf 8523341879) (lf 9372058511608756486326) (lf 7600896311467144855576)) (node (node (lf 3691241497) (lf 90162503909390) (lf 3691241497) (lf 3691241497)) (lf 61028197523471) (lf 3375389) (lf 7822230227550390878248)) (node (node (lf 1324083581899038726) (lf 1098968476816850980) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 16711885015) (lf 3514795) (lf 9371864823832450269238)) (node (node (lf 134702322458773) (lf 1071972167417741362) (lf 134702322458773) (lf 134702322458773)) (lf 1990887) (lf 6346382606463792283672) (lf 108862456250382))) (node (node (node (lf 79791760533807327459983364) (lf 9076536749378697986056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1564833) (lf 2072701) (lf 9372062965723380514840)) (node (node (lf 972878685320454280) (lf 137447141163022) (lf 972878685320454280) (lf 972878685320454280)) (lf 50033618231379) (lf 3244331) (lf 9150485872852442087464)) (node (node (lf 33538124898317) (lf 130852890460196) (lf 33538124898317) (lf 33538124898317)) (lf 16846119123) (lf 3473785) (lf 9372081008709192351820)) (node (node (lf 135252682408119) (lf 134154512400466) (lf 135252682408119) (lf 135252682408119)) (lf 68726792233005) (lf 7822131139562495524888) (lf 88520618491924))) (node (node (node (lf 43433863553039) (lf 81368826675212) (lf 43433863553039) (lf 43433863553039)) (lf 1630279) (lf 1056889) (lf 7379517370382741323804)) (node (node (lf 990895282853224596) (lf 81367216209940) (lf 990895282853224596) (lf 990895282853224596)) (lf 14564368595) (lf 3350935) (lf 7822320301741961707564)) (node (node (lf 12752126127) (lf 884774) (lf 12752126127) (lf 12752126127)) (lf 14832738461) (lf 6862873421732043227152) (lf 88519813251080)) (node (lf 16711622809) (lf 140753663295664) (lf 8043537104443686584344) (lf 141303619682342))) (node (node (node (lf 29139004497941) (lf 3355787276) (lf 29139004497941) (lf 29139004497941)) (lf 14564270279) (lf 3482023) (lf 7600833264370896437278)) (node (node (lf 29140078370853) (lf 130851816718356) (lf 29140078370853) (lf 29140078370853)) (lf 7986667591) (lf 3260747) (lf 8043708253324154880046)) (node (node (lf 16174686381) (lf 14093533226) (lf 16174686381) (lf 16174686381)) (lf 1056861) (lf 7526983229984559317008) (lf 17247322124)) (node (lf 8389107741) (lf 1135043461982863572) (lf 7822203197156533583896) (lf 1098987171535028294)))) (node (node (node (node (lf 2617368583) (lf 9126903816) (lf 2617368583) (lf 2617368583)) (lf 12819325087) (lf 1153058410315055288) (lf 7896107267041817853976)) (node (node (lf 5838921759) (lf 11006148622) (lf 5838921759) (lf 5838921759)) (lf 130855844044998) (lf 3490077) (lf 7600878305864728363048)) (node (node (lf 22542605918217) (lf 90167201644580) (lf 22542605918217) (lf 22542605918217)) (lf 14564368537) (lf 3309935) (lf 9372080996614564446262)) (node (node (lf 1098981675319459988) (lf 16509747250) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 958501) (lf 7526974227183351070744) (lf 270350))) (node (node (node (lf 109962438246537) (lf 74771757154312) (lf 109962438246537) (lf 109962438246537)) (lf 2105533) (lf 1153060609606779068) (lf 6715326497336932417564)) (node (node (lf 14698143901) (lf 14093533198) (lf 14698143901) (lf 14698143901)) (lf 1522266157712302098) (lf 3391789) (lf 7896161319033439420456)) (node (node (lf 90673421238059478307602444) (lf 1125990074984267812) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6241869853) (lf 3277179) (lf 9298239996915272777818)) (node (node (lf 8120639541) (lf 16778215532) (lf 8120639541) (lf 8120639541)) (lf 62129856700463) (lf 9150296712871999160344) (lf 945844442366623764))) (node (node (node (lf 9346855575561) (lf 90162772344844) (lf 9346855575561) (lf 9346855575561)) (lf 1468220762355195910) (lf 2105593) (lf 9371846795140289593372)) (node (node (lf 10551960982613844549646) (lf 9932455956) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 16443416787) (lf 3506497) (lf 8855364991469339918380)) (node (node (lf 15973466287) (lf 16778215462) (lf 15973466287) (lf 15973466287)) (lf 8523604047) (lf 8043465042451602014224) (lf 17248092168)) (node (lf 67623924949035) (lf 16846348531) (lf 9371702677753190219800) (lf 141303216980010))) (node (node (node (lf 46732801122309) (lf 115454224252940) (lf 46732801122309) (lf 46732801122309)) (lf 181424653697099) (lf 3211529) (lf 7600977379558972555294)) (node (node (lf 3557138469) (lf 945846087204519972) (lf 3557138469) (lf 3557138469)) (lf 135804653068487) (lf 3457359) (lf 9298239972726016966702)) (node (node (lf 11289668611578937106450) (lf 16375513130) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 1827025) (lf 6420241635954756255760) (lf 1318924)) (node (lf 16980091067) (lf 2023543) (lf 9297942723055982067736) (lf 17248698450))))) (node (node (node (node (node (lf 141838207991812) (lf 2105452) (lf 141838207991812) (lf 141838207991812)) (lf 16980091053) (lf 1684412239320891446) (lf 7600869289869380583448)) (node (node (lf 117110136348821) (lf 606220) (lf 117110136348821) (lf 117110136348821)) (lf 12249124504285802504204) (lf 3277077) (lf 6641611585233067819048)) (node (node (lf 11544101029) (lf 1125990074983694372) (lf 11544101029) (lf 11544101029)) (lf 5973401685) (lf 3342675) (lf 7896107282434980642868)) (node (node (lf 29140480991253) (lf 13288128562) (lf 29140480991253) (lf 29140480991253)) (lf 1810593) (lf 7896026197850478526480) (lf 141304022384652))) (node (node (node (lf 1122313) (lf 666607514997129224) (lf 1122313) (lf 1122313)) (lf 17114325167) (lf 69827243499579) (lf 9371846792941266337816)) (node (node (lf 1677893641) (lf 4966400014) (lf 1677893641) (lf 1677893641)) (lf 7583965257) (lf 3227943) (lf 9371765736944066543656)) (node (node (lf 32438747504683) (lf 945846087204814884) (lf 32438747504683) (lf 32438747504683)) (lf 52232909905995) (lf 3211639) (lf 8855419042361449857082)) (node (node (lf 65424633258023) (lf 14093533258) (lf 65424633258023) (lf 65424633258023)) (lf 8389533805) (lf 6346391613663047041048) (lf 141303216979982))) (node (node (node (lf 42333143965709) (lf 90162369511436) (lf 42333143965709) (lf 42333143965709)) (lf 2105521) (lf 115457138711704186097745982) (lf 7379454319987958022172)) (node (node (lf 119859250970780) (lf 16509747214) (lf 119859250970780) (lf 119859250970780)) (lf 133055269994707) (lf 3227955) (lf 7527055302971760164908)) (node (node (lf 26941189349415) (lf 4966400038) (lf 26941189349415) (lf 26941189349415)) (lf 14832853205) (lf 3441023) (lf 10805583886)) (node (node (lf 12416639129) (lf 9076897093423981297774) (lf 12416639129) (lf 12416639129)) (lf 140203773255855) (lf 6715371531134182948888) (lf 1125988427461771284))) (node (node (node (lf 172051) (lf 90167201529868) (lf 172051) (lf 172051)) (lf 126457663258823) (lf 3260675) (lf 6715371534432717832222)) (node (node (lf 270361) (lf 9932521492) (lf 270361) (lf 270361)) (lf 1761367) (lf 3342663) (lf 7600878309163263246382)) (node (node (lf 7583703081) (lf 7248166954) (lf 7583703081) (lf 7583703081)) (lf 14967070879) (lf 9371648630159615164432) (lf 88520618311692)) (node (lf 4094124077) (lf 68727597867061) (lf 7895981166252251250712) (lf 2105394)))) (node (node (node (node (lf 1409392645) (lf 141303216980076) (lf 1409392645) (lf 1409392645)) (lf 4228341807) (lf 9372063017957968232630) (lf 7600878297068635340824)) (node (node (lf 116560313417877) (lf 16509747212) (lf 116560313417877) (lf 116560313417877)) (lf 61028197556295) (lf 3326231) (lf 6715425583125804515368)) (node (node (lf 25841275035655) (lf 11006197796) (lf 25841275035655) (lf 25841275035655)) (lf 8120901657) (lf 3318163) (lf 7896107283534492270646)) (node (node (lf 93091568025198314593222676) (lf 130849266286642) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1712289) (lf 9372080975723843518480) (lf 10804871182))) (node (node (node (lf 40133852209157) (lf 738665110645800968) (lf 40133852209157) (lf 40133852209157)) (lf 1564861) (lf 9372081034555501134010) (lf 9150548914451132366872)) (node (node (lf 828750302635262088) (lf 115454224252942) (lf 828750302635262088) (lf 828750302635262088)) (lf 14027432081) (lf 3457321) (lf 8043618178033072422952)) (node (node (lf 163831125229611) (lf 1125990074983989284) (lf 163831125229611) (lf 163831125229611)) (lf 14832853203) (lf 3408249) (lf 8855365009061525962828)) (node (node (lf 7986405415) (lf 16509747274) (lf 7986405415) (lf 7986405415)) (lf 68727060930605) (lf 6862900447727854010392) (lf 738678859507204116))) (node (node (node (lf 9887797121270329483268) (lf 81366410756108) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1671368) (lf 2105473) (lf 7379481341585722294300)) (node (node (lf 10478164998020239958028) (lf 738671707715567636) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 64327135158293) (lf 3391797) (lf 9371729710346070769708)) (node (node (lf 34637770743823) (lf 606246) (lf 34637770743823) (lf 34637770743823)) (lf 14832804045) (lf 6346364587667236257808) (lf 725160912994074632)) (node (lf 16711622837) (lf 13577380161132323012656) (lf 7600815246673852039192) (lf 2105382))) (node (node (node (lf 679955) (lf 3355754508) (lf 679955) (lf 679955)) (lf 12101460473106039095304) (lf 3350935) (lf 7895963155152276619294)) (node (node (lf 1319065) (lf 9224263830953043476500) (lf 1319065) (lf 1319065)) (lf 5839151175) (lf 3539273) (lf 9298059828740921819182)) (node (node (lf 16174686383) (lf 606250) (lf 16174686383) (lf 16174686383)) (lf 17114587343) (lf 6715326490739862650896) (lf 141298250317836)) (node (lf 8389107765) (lf 139104933028021) (lf 6862972505321892069400) (lf 17248600134)))) (node (node (node (node (lf 73735) (lf 666607512983797768) (lf 73735) (lf 73735)) (lf 4228243487) (lf 113643749955258445950812216) (lf 9297996766251510611992)) (node (node (lf 5838725145) (lf 90162772344846) (lf 5838725145) (lf 5838725145)) (lf 100949364644900102929465358) (lf 3391773) (lf 7896017203845363302440)) (node (node (lf 1324087979945549830) (lf 90164919943204) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 14564384921) (lf 3211631) (lf 9371900852629469298742)) (node (node (lf 1098981675520925860) (lf 884786) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16242262246) (lf 6420169582758764707864) (lf 10805133326))) (node (node (node (lf 110512261177481) (lf 9224110701968642834440) (lf 110512261177481) (lf 110512261177481)) (lf 2105535) (lf 114852675792886373586534460) (lf 9372080980121890029592)) (node (node (lf 7969822190145161560200) (lf 13288128526) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1522266157846528083) (lf 3260715) (lf 9298059825442386935848)) (node (node (lf 59927477723179) (lf 134151425392676) (lf 59927477723179) (lf 59927477723179)) (lf 1126021967399051474) (lf 3506553) (lf 9372081009808703979598)) (node (node (lf 1515577) (lf 15972810860) (lf 1515577) (lf 1515577)) (lf 1957999) (lf 7895918115857467949080) (lf 88520618557460))) (node (node (node (lf 43433863667727) (lf 9932275724) (lf 43433863667727) (lf 43433863667727)) (lf 1468220762757857351) (lf 1056881) (lf 7896026204447548293148)) (node (node (lf 1302559) (lf 9932423188) (lf 1302559) (lf 1302559)) (lf 14832804051) (lf 3375425) (lf 7896107278036934131756)) (node (node (lf 15973351599) (lf 15972810790) (lf 15973351599) (lf 15973351599)) (lf 1826911) (lf 7526956208386795044880) (lf 88519813447688)) (node (lf 1531963) (lf 16577896691) (lf 8855193843688383250456) (lf 10804936746))) (node (node (node (lf 46731190542357) (lf 344076) (lf 46731190542357) (lf 46731190542357)) (lf 13490512009) (lf 3514795) (lf 7379481342685233922078)) (node (node (lf 29139809902597) (lf 134150351650836) (lf 29139809902597) (lf 29139809902597)) (lf 119311441748167) (lf 3293515) (lf 8855364992568851546158)) (node (node (lf 11879653521) (lf 115455969345578) (lf 11879653521) (lf 11879653521)) (lf 106390194915959185433296928) (lf 7600770206279531741200) (lf 108862456250380)) (node (lf 12685107381) (lf 1117027414004367540) (lf 7895990173451506008088) (lf 115459526115402)))) (node (node (node (node (lf 4764852231) (lf 1107960283042775048) (lf 4764852231) (lf 4764852231)) (lf 17114325179) (lf 1153058410180837560) (lf 8043681219631762702360)) (node (node (lf 10256632915856673882118) (lf 1071946878649925646) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 130856783577295) (lf 3359007) (lf 7822239234749645635624)) (node (node (lf 10920724719606218129416) (lf 1071946878650040356) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 16711885001) (lf 3342703) (lf 7822320309438543102010)) (node (node (lf 1499191) (lf 16778215474) (lf 1499191) (lf 1499191)) (lf 16577847527) (lf 7600761203478323494936) (lf 1318926))) (node (node (node (lf 109962438312073) (lf 9127215112) (lf 109962438312073) (lf 109962438312073)) (lf 1515697) (lf 1153060609204125884) (lf 7526983236581629083676)) (node (node (lf 1532061) (lf 1071972167417741326) (lf 1532061) (lf 1532061)) (lf 1522266157846519826) (lf 3440941) (lf 8043744278822639026216)) (node (node (lf 103365905588388) (lf 9003083054849314373668) (lf 103365905588388) (lf 103365905588388)) (lf 8389369941) (lf 3416479) (lf 9372063014101892137072)) (node (node (lf 8120639529) (lf 134156391448686) (lf 8120639529) (lf 8120639529)) (lf 69826438094895) (lf 9297870665461944008728) (lf 10805739540))) (node (node (node (lf 26939175854089) (lf 90163309215756) (lf 26939175854089) (lf 26939175854089)) (lf 1468220762757849094) (lf 2105585) (lf 9372026939125384740892)) (node (node (lf 122058542678175) (lf 81371108556820) (lf 122058542678175) (lf 122058542678175)) (lf 14295916693) (lf 3211591) (lf 9371873825534146887724)) (node (node (lf 1450033) (lf 108856349179946) (lf 1450033) (lf 1450033)) (lf 6375989279) (lf 5829873768000938803216) (lf 88519813726216)) (node (lf 11585104751533025091634) (lf 16577880275) (lf 6420241640352802766872) (lf 141304022384682))) (node (node (node (lf 83418980840614172431630340) (lf 409612) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 181425459003467) (lf 3244301) (lf 7896134291938117009438)) (node (node (lf 3020201989) (lf 11006165028) (lf 3020201989) (lf 3020201989)) (lf 999917878962176198) (lf 3195219) (lf 9372080992216517935150)) (node (node (lf 1378131176279400466) (lf 16509747242) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 2105567) (lf 7527046280379342618640) (lf 2105356)) (node (lf 12685058221) (lf 69827109511255) (lf 9371729699350954491928) (lf 1071972170840522834))))))
set_option maxRecDepth 524288 in
private def p14640 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x174c228833d05a2032c2e88495092e11ec238850d0a260ddc174830906561764210842708460fc42e485db03ee10ea061c09f01d6037c1b9836d06fe0df41bd80bb005a00a4013812508a203440618626824b0844013800d0012002c02f80290176027c07580df06fe0dcc1b8836d06ae06c430a80e9024a05b42ff859f031a28ac0f880c9092a125c24d847b08e211d42a184d90982083c09d41258496078c092815507d6214a092c19302490fae07485ff0b3e28ac064821503422512108c027001a0024005805f005200b405d809f07da03ac06f837f06e60db41b3837d06f60d5c07481b10422107c13c841d07d60e8c20a42118c3a166c30f86270c261834202833d0422109c0658445145e12521f6c0eb01be0dcc1b8836d06fe0df41bd835701d207dc125817102da28942ff859f018606340f880c9092a125c24d847b08e211d42a184d9098204ec10781b11455083e10a862f089208b40a881bb0bf506362ef80550bc9030e20f8279083a0fac1d181b10829027e07580df06e60db41b38357017600a4015806101d2002c004800d004e0634068809f0b8a164c2ec85d50ba607b406140d188a2115431a40c3867a032418481a2813f0034004800b017603ac06f837f0186009c030805f005600a40c6837306e20d9c1be837901ae03a400180010112287c3b4885110aa04c40b8824b03c6081c14483ed02aa167c06880c9033e125c04f84710912136423184b3025604b402a820f0c5606f411640d181d228ac2ff859f0372083410a80d10c2d0fb6305860704f618120c6c0eb01be0dcc1b6836706fe0de41ab80e9031a17142c985dd0baa174c0f680c908a20cf424a849705a211ec23885d10a1a144c174832b0842109c21185c90bb607f41acc3ed08750d0e22882b58c1a180c1068612831b287c05ec171024502ee075802d0056017c03080e9001600240068027017a06dc118823f039a07440e381d501be0dec1b3836d06e20dcc05882b5031a02ec041834306b2083435186a105a21a7a1acc6ad0d5e0b4435543438d321a541688696831b00ac15a805f00160024006815503190ad622884550d890866239853083cf032c0d1c377092e14fc289418d81d2079c15a81ed0192125c24c847108e61364268822d031a068c35382190d110ad632480550c89079e34380550d2502f607580af13f20c141bd838307120c741908323062e037c105821d0446089411481e7017a02041a18359056a114422a872a856b12f419c82b50e0e18b438744bd8e1218b438843598e521c1438684550c590d0e39284550e3e1c8439182d186720ad20f3c20b03ce1aa435a869b0c8e07a422a81bb0457251406441e7811e08cc105822b0c9e195432e865b0cb211440dd8125020a192c0f38127045a04ec26c853f097908ae119822f0456032424b8499093611c423984750a26142c2608125020a06541a1834105a20b4c25f83590276049c21f86ed07ca1bba1acc6d706b21b6225fc7210e4a0d6622a82e886871b5438f86eb024e04ea115c22f045607a40f8871f0e421c94369834105e604141f18196856b0d6415a420d841a18b20d6c455031e133c23884d90a5e08b40d68416856b0c1c15a837705a207ce289853f0a1104f622d845d08be16fc2de85bb067e07cc1f2830b075e0b4c09e850b0a6612fa143c343076a04f414384c30a2a13ea518c4d7145f15142a14a2d8a721222513c1ef037a0f9c5134a258be2015430c462f88021014317462d83ca06e40bd822d144a06322ffc5ff00aa18b2515c5ed00aa183a514c5eb00aa181a2cfc59700aa167a513c18f045a2896267853f09b10bce22a82d30a1211c4289852f06ee0bcc20b4a23863e1072158c2b107a928861728196943f0224085884c943b05c40ff81050ede1db4125466983da19a250dc0ef13f20e24125466982f608341bac375031918560ff8171049517be30a80550bdd16be33481d10b5d251624e822d08ee137235bc5db142a1ada49ec0eb01de169233bc677142a16a2470c945073224f246fc8df0732238250cc51b096d285e141827e93bf09f44ef812c942b03bc19080b493f303bc05a4481890214e427849f793ee1292279c4f30a01120e4fc82be85d714a424142e985d60ba41bb4a13873e0e5a508c4df08c613c413e4a0f874224d2224c451089103462298345045a034426c853f092d14ee294853a941b04ac505c6fd096528260ca810a86eb133c268847108e6136424c822d06ea0342503c0030002044404f84a90917146c24549fd93fa096a272c50f09c912ee0a5812e88df11bc25d4a058972280e003846b88d611a24ecc9d904b512b623784ac940312b412f846f09cd27fe29c848093cf279c08c49fd89ca143c25549fb84be27e626f89f78a7213fa279c52909e527d60d3818293e7143c28249f180921e024f7c51b0a0527b6012811693d7141428784ca93d300740a9811893cf129423184c5030505f60d2817d098a14e401084a5022d279628d84c893c709fc4f0c00709e614a423246fd93960452366c45f08b61bf436649df897213de28784f693bb0a3c4edc28104be27664e884f093af117422c82fb08192756098812a8dfb117c22d83b1076a1bf2366c6cd075a1b2a4e9c4b9025d274629c84de896b14a425a49cf8232273625989cb8a7212924e4c0250231) (q (ReplayFast.packedGroup 6 0x36c02985c30b9e04ec09e844f08b6117435b85d902de08742e8416f88be175c043824d0b9a0eb43e1413d827a084c2e8816d0626174c16880c10ba904ee2e2813b089e116c22e86b7144e176209dc5cb027a04ec0b683130ba602740ef85c682db174415580c902d6175416885d28277172c18c813a82d70aac076836903ed04f6155845108ae17742eb83c702de0f4a09dc5c50b960aac076835107220dbc1b485dd0ba6114404e85c7044204ec125816b0b8207ac09e85d9037a0ffc18481e6827b0d4407680d505ca107a09dc5cb03c6081410485c10d6e0a1c12685cc824327e450a83170cd61acc028809d0d16077c34d40af817203b404f802d0052017c03080e90016003401380af024216c402880d901b6014c2f8861902da04ec100817d049604f4113821b04420c1431386130c1a027430e8311062a186c31184010422030430f417d889e116c22e86250c4605f4043821d0c3505f622f862108b6189411b817d0bc20ebc3e1413d840205b4076824b0442183404e861d06d20944076835107220aa4127413b82da03b4301820f0276092c227845b08ba18945138622827707ec104862508a6077c15a4121804e0034004800b00c2017c014802d013e02e40578121027a04ec189831f063207e402880e90bee17ec2fa845505a203042fc413b83f204ea10ec30b045104ee06d805101d204ec0f285f7042617d4183821d089e116c22e85fd0bf608a61f2833f03e70ddc0f982d2843b0aac06485f905a2114c22a85fd0bf60fbc20f413d83f204f2108c4510672109c1bb8445145e144209ec0e9027604f4189831f063216dc2de85b508aa0b4406085b8827b0aac0f285b7042216f422a82130b6a0b442dc80c9046e04f450e85a6842708040768351010e0352108c2ab08ba107c1f880c907de16d42dc85bf08a60b42064c0ed019107de1298355072103261a680c883db133c0c741e7845a136c2398531083106860de845503410796155826104f10486013812302e2042c09041a183ca109c0d0408d85ca0232057c0ed015e2854041825083bf08840d840b9817208fc118809f005200ac02f800b0012079c0ef85a500a205542e141e98556090c11f845108ae17742eb83c707a5077e11f8231036e07340e381d502aa03a40f4805101b21a1c32281df0d1907a631c86650ce2199c33181ed08aa084c11541e7817208fc11881b7013e00a402f800b0012072c0e281d103a6055407480bb03ce014410985910b56077c2de41e78b52165c2f585fb01b2077e0f684550455030e02a80530b5102e604f802d005200ac03080e90016002401380b90186172c335864713f2036c182831d06461ac435a834108aa079a061c0b9013e00a4015805f00c2002c004800d004e28542d2805100a6170c2e780c30ed621343b38109020e08740ff816b018e086c125419387b20e5a061ca15011609342e6808b0112164c17182e5018608ec11e81f68187030c2e0810703e20a1c3b7843f0bb5030e0b581408173027c016802900be03a40058009001a02e406185b100a203642f881df0ed6064c11781e883bf02240c9822f046e089c10d82210685063626f825c81930d8c1c840c3831a009c014802d013e02e4064813b028a030c004800b0056214c0d881df109d04ee09d820a82fb05c410840c9818603240c2809f0056002c004800304520914123821d109e031c0eb817d10a508a63b58767049607de0fb821d018d084608281ff0421030e06480b9013e00b40148009001a009c0c980c2824b117c15840c3811604ec1058125018e0d1c1b182290186048a114c76f0eda032a092c08b03ee048c51080c3848e09141558319032a107c0d8827901760b8c13080cb06de049406181a9035e21ba112c37f0702092a111c45f07a904ee02a80530ced032601380c90172027c014805f001600240068027027607e60b68122827702243b58a1f0ece05c412581f9018e04ec10ec363019608561a3834904a504ee0d8813a84231ec43d7824a841f089c10d8221041d082e2d980510be507a6113821b04420d0c10741df834a281c029860e832705b40aa40cb8556064c1c840bb8b5a01442f640b9804e27e4190831d04a1027e014802b00be01840058009001a02ec04f80b90195068622280d1946208b2065c0eb0462037c1b9836d06ce0de41ab8243047203a406885930bba17542e98451067a0b4406585d1092a125c23d84710a1a144c1bb82e906120cac2ec842108460d642ed40d181d608c406f837306e206dc0e581c503a603440d081bb847e08c40aa41a181d217fc2cf8a29145607b410a83eb06e9027e05c809e819308cc091409f813e08a41128223043a08dc10580bb01d600b4014802b00be03a400580090422172c2c985dd0b92171c2e1845103d2015406485cf092a125c1b882ab08f611c426984d9045a06ec0d085d903be0c7c2138425072217541a585da8687166c31386130c1a11440f480c9092a125c23d847109a6136411681bb0342188c0ef8421084e109430f862507de0d2c21d4211813e0636119818c841f0d0c313419384ea0a6a0c6c027024504ee0748a2b0bde167c51481b90cd1027e05c809e824b103c1ca8412818722040d28872813f03ac06f837306da0d9c1bf837906ae02ec014802b00c203a40058009013e030c2c985dd0baa) (ReplayFast.packedGroup 6 0x8f40a08289006502b61d180be804f116422d8249004e0e241bf8243046e02d406f86370d0202540d8871c804f032c01380b104aa116c22c845d0e8600c42278247046e1cb4153830d04de13b428a85250f4603342c78169079e1f3c1db815301590336124838d048e018a065c277016102fe1ef89d68163116c22c837f071a1e8c3f787f905360a4439b40ad82b61bfa043c277049d020628a849c80eb0f5c1cb403f84ee00fa019c0b701b200ca032c277007900ce22c8247047a1e040a080330ace01342c14033808e0124326403188be11641c683850492091c11e80750cbe03540188065010200cc031807784ee00ea019c45908ba117c39f823d070a092403a865f01aa01cc0438065010218cc0738031004e113c187813b07fa0e241bf8243046e06d4181803280cb021c05f4031870a00c41c682888063116422f838d048e0924032858d010e0e1411e80750cbe03541c4824301921d8403b86c3006204fa043c23d070a092422c845f00ea197c06a845b0e82117439f83e507ce021a03bc45908be0e34123824900ca163403b823d070a01d432f80d50192116c3a0845d0e7e02b438583e70ec21e1402e87a880ef02dc22f84590dc203644f8407588b6116422f874108ba1cfc1c68249048e090c11e823700ea019450d858d0c6601dc05b80470e96029c018876b0d8603243c283e70e1602b406c8780815b091c11e80ca80ef0e341c2828880eb0e341c2807701ca116c22c845f0e820d140fa8075019e0e341248247008e018c2c64077851202da03ac45b08b2117c3a0834503ea009c03b8739016218cc22e873f061e07040568073019a0f8c03a870b048608f40cc40cd892e11c4297845908be009c03b8739016218cc22e873f061e0704227841a815b039405640b188b6116422f874103ea0d14072845d0e7e113c1c68389070a09241238243047a02cc0b2808500e61c2c0668499093a11cc23b84d10a8205ac21b80f3028605b203bc45908ba117c39f830b08b61d041f281f5068a03941c48249048601dc31980b300e605f203bc30b01ca070403b80ad815a02c4066417d819a1264239850b05a505be1c68385048e08f40a0816d8512036405b416b87ce06f40c740338e76100c01940bb88ba116c05d416787b60fd2043c739010e1c2a0b2c45b08b2117c3a0845d0e7e0f941f38739010a1c2a09fc9f90c6504f6072835b0346033a09dc1c1082e02b429b8515092504863f787f9051e202205fc7e90faa090c11b81b1017d047e2a2849e820b0b3412940e98a72149a06dc4a913ca05fa06cc45f08b6116406c80db0e81020622e845b010602041fd40db87621b8a06cc45f08b20eb41da86e081930b9412940bf834a00ca05bc45908be1ccc22d8735074e201a058c4970a7e124201bc26d04a100ce22f845d08b61164227871d0e321c6c01b8713054e0c3401986d102ca0ebc1e8852108e613a405b40338066116422e871b08b61c7405f83e70e0602c430881c108be1c6401b8713061a0a9c123823d028603cc08282710d4e13bc0b3811f08f212c205fc45908ba1c6c05886110382117c38c80370e260c34153844f083614d423a84eb016f09c4019c4590162184401b8713004e00cc05f85888163032422c845d0e3600dc389830d08b61c742278247047a02dc06c80b100e6021438181ef037a106c297814308e203cc0f640d98192116422e871b08b61c741f38703010a02c205bc45908be1c6422d80b70e39032601b8250816f1b441d78806806f116422f871908b61c74064824d08b2117438d80d90d4e06fc01b802708b61c7422783890492090c38b83e506160cfc20d852f08e2142405f85890062184405b807305a5036601b8027048e090c09140cb820a050a01bc0d9019600da06cc45908ba1c6c1c48243038203644fc8610806f1d7422c845d0e361c5c185845b0e3a0f94227841b0a6a11d4257845f0e32201c1d786d1048e08f401b814301e6202c08f83fb020a1a9a06cc1bf03821a9c01c8610806f059c0b486a7006e1622065c45908be1c6422d871d049a032638a83ad100d02fe1c68249048e019205dc3db05ba0fd205cc3cd07260f2a058c3890492090c05940af857e027e00385030a36119a030c3290579017e01680290056017c03080e900160034013809f017203b40578243016202ec2d285cb00a2036406d80530b86173c0f480bf02da0dec1c180ca817f0aac12180ed06a20c641c880c906de0da42ea85dd0ba602742e381c9038617642e283ff034202fc2e440bb837602ea061c0ed01a902ee0e280b1018602ec105812100a202742f885f706260792090c0b1038a02ec0e981cb01d216ac2de8455041a02fc2d740b1847e08e40db80ed01d207340e881c703aa04ec06d8053027a1a4434d86b5013a1acc18b80b101061ac418583e9035a07ac0908682827b07540e381d1039a090c0db80ed064202c4041813d0556032409f816b0d2e1b0435e86bf08aa0c2c1f4833903e504fe04e86a30d1e1a7c352833906160fa4179413d847e08e40db86bb0d261a7435c830b07d206b40f581210d0904ee0ea81c703a2073411f8239036e03b433586650cce19c419080b1010619b418583e9035a07ac3308121821204fa057c0b9013e00b4014802b00be0184074800b0012003401380af024216942e5805101b2))) (q (ReplayFast.packedGroup 6 0x22c21a2c2ed064105e60bc89b3054e08ce1cc89b482f308cc1434175859a0af2092c12502f205d408342338296230c15382218732231206cc2af01b107ee0fd84f8800b00141cd8233068a088444e434585060d2c129433986720ea41d983c1025611bc28f429993ca07a2108c29904f5028e03380a283fb10cc21681fd04210b4614882d084af04b40fc818084670e6c1a28257000a0f84492834b04660b24192830d84fe0a0c129423387c213c44e883350699039601289c9022e05242048407061a08cc0df80e4869b0b0c173825104da0c821a5c39905ba24da002c39b00090b46168825a868b0e6c0028a0f126a0d0e1f083a5072d0016002893085a7019c169433185860dac128831306050cb61968331072108be2188211045e08321a0c2dd04a50cfe1f082ca84430a4c0a8833882cb0e940c940d583c612e2068c09f057500160688257073608840a68005067e059406a8341096503560a6812b02720eac06a828f10c10d064e58119835e008408c4165829a059219fc00505da249219cc27d01aa13e41d581fb88de04aa002c14d05e207ec25c833913e6001400c82bb10620b3419ec27704a107ee0a681fb025509ee139826682cb0a0c1d983a9025612cc25c816513e609ec1e043398966272c08c81a71235095e1cd88fe84330a3c12b40e581ca08642a3432b8296007408c4323939e04aa190c02504b90c5e1cc8902861f09441278311069e0e42068c3b701a20a1a185c26d059a0942068c3b7056610840684309829604aa183c28304f709ec182c253059a0ada179c11b020d028e053800b002e028c24581e885d3280c265817e85c70e644cd42d38016280a110c39b1269013e00a805d00120754110804e854f0e941d08192850f252c038895504de23fc15382870a02141c25a8231056b04b40c0829d826206140854287850e25344ab8071053a07b4166825104da06a4011818303ca0972153c955050e25344ab8071053a0a9c27f850713de274451682310732256415a82e511ae06a401180a302fe01e40f442d184fa0afe13681c0856b094413682b180460972153c1d712aa255c038829d074a07b415f82cd064a0e644ac825104a60f641568431054310e4144417d82fa038a124c01f04910a1e4ab83a5050d0a761d282ed129a0a1e1d0819304f30e644ac4271846213e2137c39b12a90926148825e827b0cf409e41df8046077a072c4550835033e07280ce84671144223400789aa001a118c4d5099908b626a848e8457143c24642298a4613f2113c51b090d0886294847e843b14e423e421b89ba08b2003c46d000d038e230800681bb038c06e421388ba288a06cc0f101b1018e078806281bf03ac06f40b381de02ca108c45b087d083e22e841e841b1164226420b88ba1072104c4590895080622d843c83b3060c0fc812c81a303440ec892883ef0e6c4d441d9873626aa068c0d1037b265c1cd891a826f110419283270866111c0eb8543025a151409b80f789ae08b2068c1f7126626c40d3807101a203dc29c84a50232007446040f78966131409580fd02fd03464db8071034e0bc4068818309961324287851b08d2141425b81ed025a0b3407f8007004a006412889a304ee2102068c07105e20e9440188050292051c0d381d703b203441928021073a26e41ec843308821024296852b0a4e143c28d853908d212a426280f7022d034603882bf09fe140c28285390a36143c29384f509961024203828102fe0d7422381bd01a107e650c84c883ef0e6c0fb81f903f704e443241f7834e12cc29c84a503ee046400e889c83f307dc0954105857a0a0c08241f782962272087c021022d03de0bf810f01ee001a0fac28103e713cc15f41ef91520534452415d85420df414e415782ae08cc0ae41ed80e20aea0f5c01f13b507a6233800683cf017402c41e593a213120f1c50f0909077e17a825e83ab119400340bb8176202a0e5c51b0a79072622f845b0dee0ebc37c41c5829627520e1c45f08b600c439e84250e4d0706141824e837700944fe89c8836f278414041ad8232068e003846b095504fe012813e8343110c29485190785063e12f818d800e137c29c846082fb14e40c6416988860f0a0b2c5390a2d04fe5008118827707743f3403380661fe2073c6cb07721b22019c1690fb6116c22c8247046e05f40738159027600cc0b2818f018205cc0a8813f0df61be421186f4818311640d086de806705a41238249071a018c09d823701ce05640be87db08b6030406281650066063c0d08173027e068c0a886e88347049c21286f883430e341c2828908be1b6c36e86c9077605b20c7c38d070a0a241238169046e039c0ac87db0526063c0b6817302961b1a0c7c2930fa505f61c6837f01ce0a7a0b4c1690f3105ce3c18139101d05b63c18285101d05ae3c38285102105a60b287db048e08dc07381590f4e1e941c683850f1a0a243b2814d02720a143634165848e08f40a0415b877e0ef401841438b0a162c02b8574827f1e1c1c683850512204414280b682770e541c9845b08b210bc062842c816f02dc22f845b0e5e0ee436d83af0e61039e1c6837f01ce0e8414d40e788be1164123823702aa02e206cc17300c503561e0827d09ee1472065c9cd025102fe1568349072102d61bc837d051102c6404814d0f9d00ce1c68385048e) (q (ReplayFast.packedGroup 6 0xa861ef82fb059507ce0f9827e853f0e2c120840b04150a761c7824504450866147825104a609b41418a1104310a660e783f1041d02be03880ae851b0094003419d8526054c0ce427184d20aac13540d581aa04ba125c3490511091e13b82688487005414981b6847b0a640c1423780a21d8a116c579012a156a0c7c01f0522063a103c319062209a20fdc2ef057507d610083f8839b0c7c18d8250817f0d8405f40c386aa030a0e4c32903e902fe18980be83870a4c140419d8502120402d419b81e203ac07786290ab6014c2db4173845a139a0b7c1a500da068c08b416d862a082a0b5c31105820c020adc1d3041d0566103820082770f74509408f85b6023c04581cd13f1009e013830e8253009c19640bf804e02fa090c0270721039e013824a81bf067411c819a819b044c09440bb8236042205bc139025502c632180950b4102b631e80970b3100ce08380870245009e01980ad004e033405882a1048e08f40a08807071a0dfc11b829f02b202dc3b287a701ce04e43c840b7871a0e1414488070ff205cc05b40b1848e08f40a0838d070a0a2440387f906fe08dc142876505420a7c0ac80b702da056c366845f02b609c2013c807004e1fe41c68385048e08f43ef81410512018c0b587870f5a04e4339857f00a601440fd40ad86fe08dc06f403382de201a013c0270fb500c60d2802113cd009e21080b10066201c090828b04d60b9c17980bb0506009c12982cd051a00c43fe813b056e140425a853b038500c6058803304ce09dc3ae826b05ce11741c48243056602b416f8031101a27e414e80a7080218c205dc80708420e141bf81c901760cda0e4c7f905e609fc27c846f09ea072c0e442f3900e1fe419480bb0ff9048640387f9024209f4142877e82431fe4210838506fe13d427c81cb08de048419b87fd0652072609d81c3900e108411e8237085204b41d781e10385048640380bb873202ea058c45f08b20e341bf8247046e0a6c0aa80b9048e08dc0aa838d06fe0a6c3fc87db100e048405881c91012201c3ed8247046e1e8c0ac815105e50c7633386a1012e171a183c2df04a50bce22f845b0df207ec1d686f681cf0e341bf8247046e0a7c0ac80e680631f0416f87fc804f00c41d6802681ab035402d40c184da0bca05bc38d070a091c11e8141051203040e480b70f0605443ba40b7850a04e405b87dc82e7091c11e814105261f740b9857f00aa1b1a179c291003e0b4e4ec827c854300cc22f8459048e08dc1d2815507910a763ae80a30f810a361c2837f05820cda0a4c11b029107ee0fd827c850f054c00e811481cf117c22c80e684e30ee437840e784e2039c367427182b6117c22c86dd07761b7a12fc27504a1096e1f08335059106360c6825a84930a3c13e41f9851e0ce20f7c14d0539039600280e5035622f44588071114a07bc1a5831c83570a4c0a88338832301c40fc40e9940a04b2072c0e901ca00141fe83e1073226fc16e81910355084e00b82d283ff069c09f82e703270cd419f4125835201b40c1411382620bca074c0e5032604941d283e1072e0e840748113025604e41cc888c822712cc25c89d109ee0e641688147118903a600283e107fa0b740d580e904a60a0c0ff812b025e04c40eb81070866046c192827f09e2272c0d7811283ff0f8425c84f704fe0c941644193824a00141d283e1072e0e841fe8279129a0f840d580e903fe064c09741ff896612e44e884f7028e2292092c00507fa0e64092814b118a00141f083fd073204940a581ff05ba06460c8825104a6084c15682a107e907fe1cc83e107fa23140d5c2dd03fe0942092c145074a0f841cb83a112b20b741288253024a0a0c0ff818501d206540d580b91296235c093828b00d209f4138818083ff04241fb81d3042506ae16e825305060e941f08397074203a405c828b13be064e0eb8335086503a61f082dd03220944198821308560fd2072c0e51366064c07280e9000a06ac08d8233054e26840128115094e12a425a89e5025604c40858a09030a23cc4c9806903f106ae002819301ca03a40838131025612cc11989cb054e26844c981a71391064e4a880e581d2039400282870326046c14e899883270a344cc415f864a09fa072c0e903260a1c1cc802505da0e9400280e50236045425584a709ca13dc4f984b5068a097c095812f04da0c1c098813903ae094413f810b064a22341ec83f3086103960c982ed000a0a1c074839904aa0e940838109026207fc09584b313a2272c12489c9035605040af80e4863b0a740dfc11b037d07e60d3817e83270a1c074819307420b441d0800503f2046c4c3829d80e2069c08984a7095212d44f2812b053a05fa0fcc109032a23b44c3806b03f1064e14380e903250b461cc89a4851b01c40fcc1a7037d064e00283a503260e644cd888d00e2069c09c81bf0256046c25989cb022506fe0848107030a04c40bf81f9025505e618e80b2829306140844147803e0b42074c17901d225440a588bc81d303a414381378296230a074c287028e052c0a483a50732039645b88c505da03a425c80e481d313944f9832104da094416682e5057601ac44840e58696039446283d9004a0bb43d0879d084212ac29681170812101c42481bf050a04dc13f40e5804a0bb421084f113a2272c074832104be0a34072834b834e) (ReplayFast.packedGroup 6 0xe2404c877901de03c403b8757053e0e24014805d0ab6038c17d816b043a00dc01a409981e203b407785a30aba17a40228778805f0784159402d80ce00a407780f100ee005c00384f90132029c0518315028200a407780f100ee005c00384f90132091411a82810516055404f82fb013a00bc121802d0f15027e07880ed01de16842ad85e7033601143b1409d87020e3c122823505f60824111409981de03c403b827f0e920a143af404b805201bc04f82b880830f84161403380660102021c3370eb5010607580ef063900ce019809d013224f2019c0eb01de174c04a866e805f1f440d78812805b06bc3d540298efa00b4014804302e500b6020877d006600b401740418efa003c14f87be80671df400887c8805f003c004874f01de03c403b87b907160e0412082350f7a0bfc177802f036200ca016c38b0702090407880eb01da08d4077829f005a06cc1808040805b0a7c1c5838101e203ac07680ef009600b41d182ff008300bc0198097015a01042a9402d81de03b4044808b053200b2019c0f101da195c0208586805f03c407580ed01de02740588041045900b614f82410476091411a8315071a0c440a0803301cd00a6014875b01e203bc01d402981d603bc0178029005a16c2188c38f070e0a2212ec18b0621010e07880eb01da003c0048043049a012c12e83ab053e1edc1d487b287570eac3dc82ef0f790eae07680ef0115097607880ed01de01dc045874e8097090411a81b0808703c407580ed0096157c021863e809703c4075804b008215d20b9c3ab0012003c07880ed01de05cc03b874f011609340a0812e82e709b4001800107160e0417f829f0f6e1ee43d981a504ba05cc05243ab81e203ac07685790082190a1d4c1a50c7a01042b74047873e01240238391809a153a024c0f101da03bc1cf859500921522097c391025d0e7e07680ef0b3a03c407785e3008a155a1c8c0f101d603b41c8863f008a15d21c8c0f101d603b402680490abd005e00b801b0e9904be07880eb01da19cc31d80470ad5014e00d80f101da03bc02b8053074e0e4404883a90a9d035600d80ed01de04bc1d380d5096602444ff8059075601241cf43ab81da03bc2ca80470bc50ea60268548874f280c4e9439f808a16721c8c0f101d603bc2ba80910aad079e0f381d4871b0f74208402f81e203ac0778573005e152a1bfc76700ba1e2219bc7cd023a1f220a1c0f101d603b419b814306fe1b1c022865086ff014402a867c869b0c9413f828105160cda182c37f09750b061418304853f03b407782df01150a7603880af14060c94265834d0565059e14782d2817304ec1c3823b073e0e34100838f02820e5c0858381048a08d418a81e1056605541c8829b074e0904076823b01de0b040458167053e0a7405c43a7848208d40d8839f058e0a64208433781e203ac19b83a7075201342b580570af90ea607880eb01da158402b855e874f03ac076804900a6011c31d4337874e011c19b43a781e203b42c0804d0ac50e461cf8241046a0bec0d8835a871b0f7c1ee831487131d5c05387ba852b1d340518788841f0a543f5820f0fe50a5614882950ff50e16184837f939a0caa0a0c2450476050219bc0eb01da194c0288640862b0e0411d8387046a078419b82b2841f0a3c149879483a701b418a41cd80020c8a03fc06900fd02f60e980bc82b707340ad820f0211059e0b3819886fb15442a781270aa90d8600e8361003a280a1bdc2f105750b6616c837486f3085c06e40fd81fa0602189c10b020e061408d831e86230c441894365868e0d940904223844602e21bbc38306050dd61ed82c886e70f6c16e82c6817f094412980bf05910dc60a5815312d1079e17581e686df06540844355830a02ee05d816e86970e8c49c433f80d20cfa018c14b00610c56010834a8463069c195419189c6139c4f284ad03220c544fa40cd85da033415d84ff0a0e272c1188315032105fe0d2817f03060c560c2817b0212046c4f640cd85da0c544fa40cb819606140c084c5098e272c25a80cd0229032e084810b023604c4065811483970f5c4f281cb03020d54214436d834627a21b3c9cb13d107b60d389e8821f0bc40f681a5021d0cc601081a5066108f60ee823c866307741984351803a07741a843618956045a1aec1a50352254a087c4ff0a0e272c118810f029206421adc415078a09aa1acc19514120424098811b14190d5e0a6812b0226045210fc1af022d083610f820c82db0fe41fa81cf02d90d5621a818507f106b601081a503590ac600e82b086a3281425d434d83ae060a1a5c1a505d10cfe0c5817e8563280c1584339834a27a2198c14d13cd0cb600d800683d70a440f5432183ba04ba124c4f904910c7e06d8116856312e4184422593f60aea0fdc2ef0906089203fc18b00fd02ce01181fa807b02cc01e41fb85de27ec0fd422585de0ac2073c0e7044a0e2c17f431b823a2092107c1cf041d0c564f582ba86271c0433c80970c010c46188867b012a1822188c09d013216aa0fdc06f03f50c3e17d82c685e713e413f416f804205ba155c2a9055504ee1d2813a840b0b94128416b86c205aa061c20501850a6618d829882b70c7c0ad415986a60562059c1d101650aae155824e85b70a540a9813e856f0bd412e417582ea022a159c0eb01da031a03ac39f00e9)))) (q (q (ReplayFast.packedGroup 6 0x4e4027411f84ea0bdc1344037863200da041c24704ee0464041826682330aac13d410780da06b2067c1af019d03de03781fa81e301b419840ef803a0672076c021043d03ae1d0821081130d2404440e780da05fa066c07101990386142832913c503560c58187127d033e0d2899c818b0c944ee40c186d6083205fc3a305f6099205ec0a101730ccc01740b187be0b2a057c14b0612007450540ad834e045a055c97b0736243a054c2dd06e9029e0ca8a0906de02f41fb40a380460ada050c2cb05920be416b802e813f0e541fb402985e200a204ec2df04a1013600c804c81330c940f540978006077412b409392ee0e644bc409189ca13dc0a3408b87460bec16582c704d609c41b18347040e00ba044c363055200ba041c369004d02060ef81e5024901fe0e8812280ef04c41c2405d85be0c3a02bc2df04b501560d382e880a7278413e4051810605e2026c069030e0c7a025c2f9005d01260998011140a04aa00bc2df002d011e1b4824f0552009a022c3db05ba005e00b82c68087094c12882830181005e00b80be806f005c1b24027802e009a019c017025100be00b8120805b0ca40f9402980de04644fb82ba802f0e1c00b838f0511005e3cf802d005200bc3bb8043002e1dec03782ef031e1de200bc7770ee61d1400b8029070203c407580ed071e03bc14f829b0ef21d9c1488067006e280c0038325097213e4063827d03ae0e9c09680510ab2158c01980ab03e20a9409e4043805a00bc3bb87730e8a005c014838101e203ac07080ed071e03bc021829f02820a6c3bc87670522019c33e8675006e15dc32081d502c607c419d82eb019e016c2d98081029e02a410d4043805a00bc3bb838b070203ac1c7877b05fe0bbc14d8779052219fa017c02d005d00ce0148091012e001c2738258805f0e041c78245046a050414d8155028500b600b802901e203ac07680ef04aa01dc0168325018e075c019804300de011401783a7028204bc014875300ba011c04b8095053a1f5a017c141025e00a400b806f000e13e450184b9028a014402b8143008e025c04a829d0fae03ac0768255005a0c9406381d7025a1f8c07880ed04fa01340178564808b00a40378a03097203ac0768255005a0c9406381d70ee612ec3b8404380660954016832501d603b406381d7002e00a4021877b0ee60a7c3b38067074e052c3b8404380660954016832501d603b406381d701de03c403b80170052010c14f80450e9e1d4c03383a702961d42022c29f04aa00b41928141025e00cc07580ed018e075c00b802900ba011c04880a70f6a01141d3404781e203bc1cf8391009101160198255005a0c940a08145028603ac07680c7047608d40f0802f0325010e12a802d064a050409780eb01da031c0eb80290fb2014c06a814b0f9500ce12a802d01de03c403b87630e9a010c019879a8087005c014806f1406132c25c87470f1e03ac0768325018e075c070879702820c9c09783a7025a058410b8379026a1e4c08f80f7030206e40c1403381e203bc14f81410f12029c023401781e203bc0118016805f0984127402d805e00b4019804300de019c3f6829f0f71010e016802f00661f840178029000e00b401780330a0e012c3dc87eb09f20b9c02a804300fe1fb4167804480ff1ee412080eb047608d407782c706e60f7c3fa819903660972021c02d005e00cc02587b9005207a4113804305ce01fc15e87f506e61fb202ac02d005e00cc02587b9005207a41138043059a01fc15e87f505ba1fb2025c0ed01de0a7c0ba87ec808b1fd450b825306820b3415e87ec808700b404b8093005e00cc014877702821fac097800705060bca01bc02913c200da019c14105ce03bc0788077048203b4122823502aa048c0838043006606d41d1826b051601140a0802901e203ac0768093012e15a431c804b0cc101162c9854d0b82170c49e8045046d012e003804509f200de1408778805f03c407780178036005c03b8794805b00b407680ef005e00dc02a87950f721fb400d808b059a012a02ac02901e203bc03b801700aa005c07680ef01160b34025879b0eb21fdc07780ed01160b9404481850052090411d81970fca01b412182e90ffe06a405c880080ab1ef405787b6806f00a414f8193066a1ee43c482fb05661edc00d87c503ae01b450184cb024900be033802d00520e2c1c0802f0fd61e543f0801b000e02bc27c87ed0502064c107813b060500be039802901e203bc03b8017005e0a543c980af03521e6c3d5803585f6064a017c0ef01e201dc01787530fae028c0d28948805f03bc0788077002e050401781d7006900be0338029000e13e403980f101d600bc19a8099006e0a041d380550af502661c48098805f00a403380e3145a00bc05380a1006e1fdc05787e2806f001c27c828100ae0e9a01ac02900ce03bc0788077002e001c27c85070282091411a82b3066a00d43fb877b02aa0d3201ac029015e1f8c160827e805f00a43aa80af0eb100b60148315053e00b43f587950f72006c033800709f209fc3bb82850fe100b611d8235005e0c5414f802d0f761f1c3c480ef01e201dc3a787b50282005c3b3837f018a00d40a287b7005201b40ee83a6806b00a407880eb01de0d341be84f9065a02442b8856d024e15aa016c14101de03c403b8017062a0a7c033802d0f2e) (q (ReplayFast.packedGroup 6 0x1b403388e2802f005c01a80328027004c005800f1035004e413800910a500360098827001a2332009c013025900ce00b814f002e0f84019825b066a064c16b82d501420be4139804701820e4c13d405d8316240a02ac8c903122362026c14b0195012e0d38003000200bc1c240178116005a020c1d9005f04c41894017805e005c0b3804a802f00bc00b80550082205400588448083003c0048820805f0134020802f01a90136020804d00ba069400b8003000209dc19e8139010e0b5401d80d90625017600b805f00aa017202fc0170012002c02a8856809b013413b8083067a021c1ca82df05aa00ec15780bc80bb20a4007881c809b005c43880091071010600b804100ba06f4000804d0112250c1498153067212ac0f184f700b2067402f8283010e20da026c0130022003402681a5000603ec08080db01d9017647f80170026004400688190272215a020c017008206f4071805d01122382047c86d001220da044c03110ba063c004813910550176071812e808323fc00b801300220034020404d90b204e440f40418742020c0208816809708844604037895612e41ab40178096005c02680cf116100be1ed834105ba00bc0a2825f02da0b0c10a809e802f005c01a8017006600dc07780170096007402b805d0112280a02ec4ab133a0ce402e403386820b74017825104be0ab41318032806f012c0d78017009a00dc0368067023900de00e82551406050c255803703590226036817480bb27141cc89c680ab023c020403780aa05240564017817603bc0258017009a022401b806705420c9404d805d11d100de00e8036802f03bc05d80eb002e012a05dc04b03a6061405d804c81f30ac4089812081df038c075c04b009a033c06ac2e3132d033e1aa81d2809b012c07a804d113203ac02580f5009a227c0b18896809b013401a80eb0096013407a80ef01aa247c0678057119903560d780f500da041c0a180d481df2484099894081d7053c02640b185ba00bc1b9817b0161033e0d7806702850136067804d01130e8c17d8088809b0134075817d113103ae02680cf009603ac00bc3db133226744cf829302a6059c00b8169107e05bc47340eb819e038e1ed83a1023e03aa026c0cf01c622741ed804b118e059c00b81a7104a0c6c026889081c7012c12a80e301f2283c077819881c700bc067c1bd019e012c0d883a3072a038c507893901df24ec1498153027a07b2071c01d073a270400b80e300d223da04dc1c301de13c404d836681ab052c48940cf837a0494067804b03620694036802102860ba406a805d11e9049606783df05f60e5c092819f06b504960de804b024a06c6097889c824b01b409284ab065602aa067c0cf009504fe0978938819f033c01080ab025e246c0368107047a052c450412f87360e744dc40eb81d602f2058c2f7013d023e1ca80168083020c020404b8162012c1ca8017027d012e0588083027e010616f8307011e097c097804b0081056e1cc897c817f0e644e140b18362229201bc2fb006e0c940584037800e13e417d81b704fe0a2c14180bf04a6056c13980368363006c0d8419b899612e40cd41b1800e13e40d88959005e0d041d08283033a255a0d8c39912a9066e0ee82b4811f0e0c04740cd80e2033208cc039023105161a9814480bb0f7c02e408b87be022a01cc03906dd03d607980f4827f01b409f40d384de23fa05ec0bd065e0282047c0d3011d05ee19782d882eb019c475416f8426147209fc06711a904ce0a98106825b002c41640b384320b34059411d80ae239a07cc16f01f2074a081c06f05de0342024c019140612e4255811d02660124081812c821b0a3c0a6813e820705ec08b40498266280c17484a30092043408140f582ea06c40cd80f4836303d40088876822322f402b889081eb05d40c080ab00da052c00e8a0309560ac41d381d301ea05ec08841ad930e053c4cc41a9918604ec46341a18742020a0cec29304f9053e1d0834281c7038c4e581a7029e02b20cdc0ff01f602ba0ccc34b1249065e42e800910550646004886a831f217400788ca83070e6c44541818736265a0bfc13b133105f61cd88b282eb0e6c4604173802204cc1584121803a04820b5c39b1345059e16e833c818b0dcc06280a882c70534083416185ca0814129826d05060b4a062c2e7018903de1478225059a0862016c02d057e03da0acc28d04910556037837a805f00bc044414f81f20ba209ec1a1094d00e60ca82050072023208cc3d705ca029a013c3a304ee09a408c82fd004d03360c880cd06160d12068c0d1061605f209ac1a705d2280c0c284ab0212046c0564089827a0d0408f808904d500be17d82f905ee0b7409a812f005d050e00e836c807b0944141826d02cd00ee01e803a80a3071c028403787460f7c2068037016102e605c815302a2251a05cc8a3029a229a020c251029e0ab4126827501720b12019c0330081027e1ca809f041608e40e781f4813f0e5404f814307e9053e1a4834f058905160ac82010406042a0a1c2030401050616f82c4827b0b741ed82c282730b7c19e413587b605b41a98340825f09cc12840c183fa0304117412b87be005a094c277040900c60ee806d0061049e1cd89b0824b006c5014123834e0774182409986e602a4173809881bb0d7c06e412182961bf4071404f850a) (ReplayFast.packedGroup 6 0x1cc00a800d008e005407a800504aa00cc01f8051137612b41184015800e04ec00a88a90066230c0a681f9118100560ab80f5000a009412a815d008e00540a580330086014414880ad010a12b402d85f3012a0caa008c2e50072029a006c0f5000a044406688c6800f001c16f8251060e0ab409580170022027418382ad0019004605a837705110036183824b0281001e00380f3003a0032003c0ab000e0014008818102d6018c045807103ba00940304007815600140938021000a01040c08183108201c4003404187360012014c329033613dc4f98028803701b4020400d801a006c4de40498012022200dc9b1008e035403881dd0036230200ec01d000a0034110403b8012008a006c03900190076002803b003a013401c8048807f0e6401f404d801a01261cc82e3007f08cc16880cd13810076002801d007e04a4023403f800a0074023800d94120dbc006817100fd00f625584cb01cd00ee0028119003a056a00fc00901c1007600e814b06b202fc17181dd0296007400f80ca8057052c00e8051095a11bc08a81130611007e0388232802b042c0848131023602ba008c07d127500360ca808c800f00440244005913a0014003801f0142248a003c0d3003e24940068007002a24d2003c00d00ba008400e80c9050624d40a989290526067400384f113fe272c02c82870056021c415400781920a0c00e819d09f211bc0038071007900c600384f90a0e00ea006c3a100ba0594006890b125e245c010807100d60d42006c03f000a014c010804d001a01e4018807a809b0074003850709f20134194893a809b041413f403f80ba017c0018021007e065c04781dd024612ec1728329009a072c25b405f80ba0074064828300de001c27c80b104fd00fe054882c807b217c48e890906e202da00fc005126201740028929007a00fc148801f02c2014a01fc065127100f6002805d125200fc01e83a500ea017201fc291003e058402980971275001600b8925007a246c002813b007e23ec4858031125d00fe02f803f0296026447080910641017e4808099062d00164948081000a02ac148805f1271001647c8905000a2402040c081016602e401fc911013200fa05cc0991272048c470408191f223ec48289070522077404040b38172242a058c93b065224a2054c00910bd025e148809680cb0a4400f8064812f0bbc0e4406585da0194112408b820203fc04b807c80cf01bc0334061940603a426580fc805300a4030406b80d620ba011c023020501f61cd89bc80cf01b403388e4802b0edc01e8015002e249200ac015004201f200ac0ab1252014c00a8823010f06ac4194015913a0a4c0a880150166022c00a81510166219a03ec03d124901ee465800b105501e6043883680d700244314065859a010a02fc14b03fd014e032891900d6233201ec03d126900b6177806f065200b201ec03d1235014627384f9028d01360c88834807b243c02f828f016209540ae8023007a031406f8157009a053437281a501e21b9c054828f00d2014c03d807d00f2194c37980510be5013606f8895009a02ea054c0a90219024604884b88177054437240a985ce064c4694053851e014a01ec2df007a094a02fc0b111f60694078805f125e12a402b833513ca233c054833f125502e64978123125902ce00481e6816302c449388fd121a0a3c0a681a500be06ec255826d09ee070413e40b180e202cc01180b0816723ec17781a505b6226a058c2ef01ed02b617589ff09c213c40a3405380a60afc0c6409b851e0bbc05940878016234a041c2ed01a10196034807111a1017e0a689c8807f0e6448a403b80c20ca4014c2cd061900860148021131900a6010803f0076019404183a104ee0944166802700be2674014899880bf020c1d08277049e0a0c00b899500be22ba032c02112c900a60a680288043008401389af0042021c041803f013602b403883a100ca012c45d40ad81060e8413b8251059a009c4b98971017200a204dc017134d021e0108929007e0084043801703ee01c444381731171021e010896e80cb05340388064804300ec04183a1007e021c010802f813604dc0174065834e06fc0f7402181060e8413b8251059a009c010810f130100860388277049e0a0c12882cd004e0694010831301b2019408d8117095613dc4f9819d02aa22aa043c03b01060e8400b8027007e0d74036808700420c4c0988323070a053445f4087802e25d201dc0a1007e02ac0d08277004e094404382cd007604fc014814b029a230a050c01700c7049c498403f84ee09441278055007709dc09482e100760abc031823f02ee05e401f409f83ba0102017c1a5005d026e0d2814d005d012e00e82310096068a045c85d108e06ac4344089803a0d840a482e880830694010804080bf067400e84f7006d01764998399126d015613c8954809b01540c3805c805f01b4010802f0645011e0ad897a8037007402640178036005c45c40358012033a00dc01b006a005c0194035811602c200dc14f003500ce4d683991355006e02380570036005c02f80350066263c4c888e312c20e8c0418037042620f2019c017008e00d402b8033034a02244e681a500360c4c0e2896e80bf011c00b803512de017c4c6408993d20cac4b8405f8296012c0834047808e005c494404781ea00d600b894e8067))) (q (q (ReplayFast.packedGroup 4 0x3741af824f09420a0c0618229018e057c14b400d800600040d2831300ee22da005c0cf000e004c0058015001e003200ac8890056212a009c007001623bc00788848017000c04f4009801220fc004881d019e003c00388288013002c00480d4801b224c01588f08017001c005801700ce00244b28009001600341538019000e004c5018037133100360058017000e019c00689650032002c0068007002603e400b88b5115e00c4456400d801a001c012400d806a0052005c01d0012001c009800b008a006400f887512be259c4b18961050a020c0ac800c803f0064501803702fe00b400f8986805b21e443e80831101002e02280090016220c43c887d005a21ea005c0190012002c00fc03b1325002e4c589851312007c4c14009800e033c005800910ad0096067800b0012214200ec007008a019a00ac007019e002c04f885a80230114038806911b500364b5813b12d1001e003805701ea0014003800d00220352006c06d002a00740068021009620944248019001204d200ac00d0042005403681a51086231c024888e803b001c0088015001a00844bf81a7003a01c4049401d915220ec0248876801b001c008800d00390056003813b005e005200ec2d1134500560038011008d003600380f5000a004400680d480230f64008400d800e) (ReplayFast.packedGroup 3 0xc0074015802a243c0008948802b03cc0554007800e2532009c839114a013c4aa400d801204ec4ae4003801a01140008005073a000a008c001129d003e0008950801b011402a400b802e0392004c0710051001e00080f51249000e00080f5126d0006000802100110006001804500020352001c001000621fc003800f11cd000e00180010046264a001c98700030024010800110ee00040018007001e2372001c001000e000c034801111bd000e4b6828d115201444b740018012008406780030002002c003800d034a006c01e831303ae076c272822b09ee04c40e68385029a06a417a81df0146029413682a301ae)) (q (ReplayFast.packedGroup 2 0x400c80048003000c00a8009000a009c0088001002621c2001c007002a0014001801100020024005800d1295002e002800112ae000c002809b0021000e001800f000900260028017000e00440018015000225444ad894b001225740058954802f00140008017114a004400c800100ca256a00cc06f002f) (ReplayFast.packedGroup 0 0x301ea0002001c26f0003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14640 : (runProg 6 (evenMask 217) (s14640,get4 s14640 0) p14640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6653 := (m.poolC false [51, 53] [15] 0 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [63] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h11 h50 h52 h66 h69 h75 h77 h83 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u77 (R u69 (R u65 Z225 65) 69) 77)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u85 := (R u77 (R u69 (R u65 Z237 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have good : Claims4 f s14640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6646,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u96 Z1557 96),Z3006,Z4979⟩,⟨⟨Z497,(R (R Z6990 u70 70) u89 89),Z497,Z497⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3384,Z5312⟩,⟨⟨(R u50 Z903 50),(R (R Z7496 u83 83) u118 118),(R u50 Z903 50),(R u50 Z903 50)⟩,(R Z2238 u75 75),Z3701,Z5592⟩,⟨⟨(R (R Z1279 u17 17) u57 57),(R Z7683 u85 85),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u112 Z2476 112),Z4805,(R (R Z6084 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),(R Z6731 u71 71),(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u96 Z1603 96),Z3105,Z5017⟩,⟨⟨(R u11 Z534 11),(R Z7094 u71 71),(R u11 Z534 11),(R u11 Z534 11)⟩,(R (R Z2029 u71 71) u101 101),Z3464,Z5357⟩,⟨⟨(R (R Z1039 u83 83) u116 116),(R Z7520 u89 89),(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,(R u112 Z2286 112),Z3828,Z5711⟩,⟨⟨(R u11 Z1363 11),(R (R Z7776 u52 52) u116 116),(R u11 Z1363 11),(R u11 Z1363 11)⟩,(R u113 Z2613 113),Z4915,(R (R (R Z6147 u52 52) u71 71) u116 116)⟩⟩,⟨⟨⟨Z258,(R (R (R Z6869 u52 52) u116 116) u118 118),Z258,Z258⟩,(R u96 Z1653 96),Z3211,Z5065⟩,⟨⟨(R u77 (R u69 Z653 69) 77),(R (R (R (R Z7158 u52 52) u71 71) u116 116) u118 118),(R u77 (R u69 Z653 69) 77),(R u77 (R u69 Z653 69) 77)⟩,Z2110,Z3531,Z5405⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z7562,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,(R u48 Z2361 48),Z3878,Z5871⟩,⟨⟨(R u32 Z1432 32),(R (R Z7840 u52 52) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R (R Z2810 u51 51) u53 53),Z4937,(R (R Z6212 u52 52) u116 116)⟩⟩,⟨⟨⟨Z360,(R Z6950 u70 70),Z360,Z360⟩,Z1796,Z3319,Z5193⟩,⟨⟨Z777,(R Z7235 u85 85),Z777,Z777⟩,(R u98 Z2176 98),Z3645,Z5505⟩,⟨⟨(R u32 Z1203 32),(R (R (R Z7635 u85 85) u89 89) u101 101),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2428 112),Z4754,Z6020⟩,⟨(R (R Z1514 u85 85) u89 89),(R u113 Z2936 113),Z4956,(R Z6498 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6660 u52 52) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1561 96),(R (R Z3025 u51 51) u57 57),Z4985⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z7015 u70 70) u101 101),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R (R (R Z1974 u70 70) u101 101) u118 118),Z3424,Z5328⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7501 u85 85) u89 89),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u48 Z2248 48),Z3708,Z5612⟩,⟨⟨Z1316,(R (R Z7700 u89 89) u118 118),Z1316,Z1316⟩,(R u112 Z2482 112),Z4848,(R Z6102 u71 71)⟩⟩,⟨⟨⟨Z152,(R (R Z6758 u52 52) u116 116),Z152,Z152⟩,(R u96 Z1608 96),(R (R Z3130 u53 53) u57 57),Z5030⟩,⟨⟨(R u11 Z568 11),(R (R (R (R Z7112 u52 52) u71 71) u85 85) u116 116),(R u11 Z568 11),(R u11 Z568 11)⟩,(R u112 Z2058 112),Z3503,Z5363⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R (R Z7540 u52 52) u101 101) u116 116),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,Z2312,Z3854,Z5771⟩,⟨⟨(R u11 Z1376 11),(R (R Z7798 u101 101) u118 118),(R u11 Z1376 11),(R u11 Z1376 11)⟩,(R u50 Z2746 50),Z4923,(R Z6160 u71 71)⟩⟩,⟨⟨⟨Z263,(R (R (R (R Z6895 u52 52) u70 70) u71 71) u116 116),Z263,Z263⟩,(R u96 Z1657 96),Z3236,Z5080⟩,⟨⟨(R Z692 u13 13),(R Z7202 u83 83),(R Z692 u13 13),(R Z692 u13 13)⟩,(R (R Z2134 u73 73) u97 97),Z3559,Z5423⟩,⟨⟨Z1159,(R (R (R (R Z7572 u52 52) u83 83) u85 85) u116 116),Z1159,Z1159⟩,(R u112 Z2376 112),Z4733,(R Z5954 u70 70)⟩,⟨(R u96 Z1446 96),Z2835,Z4941,(R (R Z6378 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z6955 u70 70),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1815 u67 67) u97 97),Z3325,Z5197⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7244 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u11 Z2193 11),Z3654,Z5534⟩,⟨⟨(R u32 Z1221 32),(R (R Z7639 u85 85) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2432 112),Z4768,(R Z6035 u70 70)⟩,⟨(R u32 Z1522 32),Z2962,Z4961,(R Z6524 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6688 u118 118),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1576 32),Z3049,Z5001⟩,⟨⟨(R u11 Z513 11),(R (R (R Z7047 u52 52) u71 71) u116 116),(R u11 Z513 11),(R u11 Z513 11)⟩,Z1990,Z3433,Z5342⟩,⟨⟨(R Z957 u17 17),(R (R Z7507 u85 85) u118 118),(R Z957 u17 17),(R Z957 u17 17)⟩,(R u112 Z2269 112),Z3758,Z5667⟩,⟨⟨Z1348,(R (R Z7710 u89 89) u101 101),Z1348,Z1348⟩,(R u112 Z2487 112),Z4904,(R (R Z6124 u71 71) u85 85)⟩⟩,⟨⟨⟨Z158,(R (R Z6800 u52 52) u116 116),Z158,Z158⟩,(R u96 Z1644 96),Z3156,Z5048⟩,⟨⟨(R Z613 u75 75),(R (R (R (R Z7122 u52 52) u71 71) u89 89) u116 116),(R Z613 u75 75),(R Z613 u75 75)⟩,(R u112 Z2073 112),Z3515,Z5375⟩,⟨⟨Z1095,(R (R Z7546 u52 52) u116 116),Z1095,Z1095⟩,Z2333,Z3860,Z5794⟩,⟨⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z7818 u52 52) u116 116) u118 118),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,Z2750,Z4927,Z6180⟩⟩,⟨⟨⟨Z308,(R (R Z6905 u70 70) u85 85),Z308,Z308⟩,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R u48 (R u32 Z3274 32) 48),Z5106⟩,⟨⟨Z697,Z7208,Z697,Z697⟩,(R Z2158 u34 34),Z3566,Z5453⟩,⟨⟨Z1164,(R (R (R Z7612 u52 52) u83 83) u116 116),Z1164,Z1164⟩,(R u112 Z2387 112),Z4737,(R Z5978 u83 83)⟩,⟨(R u96 Z1456 96),(R Z2866 u52 52),Z4945,(R Z6434 u83 83)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R (R (R Z6965 u52 52) u70 70) u83 83) u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1844 u34 34) u52 52),Z3331,Z5205⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7271 u101 101),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u11 Z2205 11),Z3663,Z5555⟩,⟨⟨(R u96 Z1238 96),(R (R Z7663 u85 85) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2436 112),Z4773,(R (R Z6050 u70 70) u83 83)⟩,⟨(R u32 Z1533 32),Z2988,Z4969,(R Z6582 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z6718 u70 70) u83 83),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1581 32),(R Z3077 u52 52),Z5013⟩,⟨⟨(R u11 Z522 11),(R (R Z7084 u71 71) u89 89),(R u11 Z522 11),(R u11 Z522 11)⟩,Z2009,Z3454,Z5347⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z7515 u89 89),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,(R u112 Z2279 112),Z3821,Z5704⟩,⟨⟨(R Z1356 u89 89),(R (R (R Z7719 u52 52) u89 89) u116 116),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u50 (R u49 Z2527 49) 50),Z4909,(R (R Z6140 u71 71) u101 101)⟩⟩,⟨⟨⟨Z187,(R (R (R Z6812 u52 52) u83 83) u116 116),Z187,Z187⟩,(R u96 Z1648 96),Z3190,Z5057⟩,⟨⟨(R u77 (R u69 Z646 69) 77),(R (R (R (R Z7146 u52 52) u71 71) u101 101) u116 116),(R u77 (R u69 Z646 69) 77),(R u77 (R u69 Z646 69) 77)⟩,(R Z2105 u33 33),Z3524,Z5390⟩,⟨⟨Z1105,(R (R Z7555 u52 52) u116 116),Z1105,Z1105⟩,(R u48 Z2349 48),Z3868,Z5849⟩,⟨⟨(R u32 Z1414 32),(R (R (R Z7834 u52 52) u116 116) u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2795,Z4932,Z6198⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z6915 u70 70),(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1787 u33 33),(R u112 (R u96 Z3300 96) 112),Z5138⟩,⟨⟨(R u11 Z741 11),(R Z7224 u83 83),(R u11 Z741 11),(R u11 Z741 11)⟩,Z2168,Z3615,Z5470⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R (R (R Z7620 u52 52) u83 83) u116 116),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,(R u48 Z2402 48),Z4743,Z6002⟩,⟨Z1471,(R u113 Z2924 113),Z4949,(R Z6466 u85 85)⟩⟩,⟨⟨⟨Z473,(R (R Z6983 u70 70) u89 89),Z473,Z473⟩,(R Z1869 u116 116),Z3339,Z5235⟩,⟨⟨(R u50 Z898 50),(R (R Z7489 u83 83) u85 85),(R u50 Z898 50),(R u50 Z898 50)⟩,Z2226,Z3670,Z5564⟩,⟨⟨(R u96 Z1245 96),(R Z7670 u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2472 112),Z4778,(R (R Z6070 u70 70) u101 101)⟩,⟨(R u96 Z1547 96),(R Z2997 u114 114),Z4974,(R (R (R Z6608 u52 52) u101 101) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z6653 u52 52) u116 116) u118 118),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u96 Z1558 96),Z3009,Z4981⟩,⟨⟨Z498,(R (R Z6991 u70 70) u89 89),Z498,Z498⟩,Z1924,Z3385,Z5317⟩,⟨⟨(R Z904 u17 17),(R Z7498 u83 83),(R Z904 u17 17),(R Z904 u17 17)⟩,(R Z2240 u75 75),Z3703,Z5597⟩,⟨⟨(R (R Z1280 u17 17) u57 57),(R (R Z7697 u89 89) u101 101),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u112 Z2477 112),Z4812,(R Z6088 u70 70)⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),(R Z6734 u71 71),(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u96 Z1604 96),Z3108,Z5018⟩,⟨⟨(R u11 Z536 11),(R (R (R Z7099 u71 71) u83 83) u101 101),(R u11 Z536 11),(R u11 Z536 11)⟩,(R u48 Z2035 48),Z3495,Z5358⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z7532,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,(R u112 Z2287 112),Z3830,Z5712⟩,⟨⟨(R u11 Z1372 11),(R (R (R Z7782 u52 52) u116 116) u118 118),(R u11 Z1372 11),(R u11 Z1372 11)⟩,(R u113 Z2615 113),Z4916,(R (R (R Z6148 u52 52) u71 71) u116 116)⟩⟩,⟨⟨⟨Z260,(R (R Z6872 u52 52) u116 116),Z260,Z260⟩,(R u96 Z1654 96),Z3222,Z5067⟩,⟨⟨(R u77 (R u69 Z658 69) 77),(R (R (R Z7159 u52 52) u71 71) u116 116),(R u77 (R u69 Z658 69) 77),(R u77 (R u69 Z658 69) 77)⟩,(R Z2130 u97 97),Z3533,Z5414⟩,⟨⟨(R (R Z1147 u70 70) u118 118),Z7563,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,(R u48 Z2362 48),Z3880,Z5872⟩,⟨⟨(R u96 Z1440 96),(R (R Z7841 u52 52) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R (R Z2813 u51 51) u53 53),Z4938,(R Z6216 u118 118)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),(R (R Z6951 u70 70) u101 101),(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,Z1799,Z3320,Z5194⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7240 u89 89) u101 101),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u98 Z2180 98),Z3647,Z5508⟩,⟨⟨(R u32 Z1215 32),(R (R Z7636 u85 85) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2429 112),Z4760,(R (R Z6030 u70 70) u71 71)⟩,⟨Z1519,Z2946,Z4957,(R (R Z6502 u89 89) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6664 u52 52) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1572,Z3031,Z4986⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R (R (R Z7022 u52 52) u70 70) u116 116) u118 118),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z1977,Z3427,Z5330⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z7504 u85 85) u101 101),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u48 Z2254 48),Z3710,Z5649⟩,⟨⟨Z1317,(R Z7704 u89 89),Z1317,Z1317⟩,(R u112 Z2483 112),Z4868,(R (R Z6118 u71 71) u83 83)⟩⟩,⟨⟨⟨Z153,(R Z6794 u85 85),Z153,Z153⟩,(R u32 Z1632 32),Z3134,Z5033⟩,⟨⟨(R u11 Z569 11),(R (R Z7116 u71 71) u85 85),(R u11 Z569 11),(R u11 Z569 11)⟩,(R u112 Z2061 112),Z3505,Z5366⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7543 u101 101),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R Z2318 u13 13),Z3855,Z5787⟩,⟨⟨Z1378,(R (R (R (R Z7803 u52 52) u101 101) u116 116) u118 118),Z1378,Z1378⟩,(R u50 Z2747 50),Z4924,(R Z6162 u71 71)⟩⟩,⟨⟨⟨Z265,(R (R Z6900 u70 70) u71 71),Z265,Z265⟩,(R u96 Z1658 96),Z3260,Z5092⟩,⟨⟨(R Z693 u13 13),(R Z7203 u85 85),(R Z693 u13 13),(R Z693 u13 13)⟩,(R (R Z2135 u73 73) u97 97),Z3560,Z5427⟩,⟨⟨Z1160,(R (R (R (R Z7582 u52 52) u83 83) u89 89) u116 116),Z1160,Z1160⟩,(R u112 Z2377 112),Z4734,(R Z5956 u70 70)⟩,⟨(R u96 Z1450 96),Z2837,Z4942,(R Z6422 u83 83)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z6957 u70 70),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1817 u67 67) u97 97),Z3326,Z5198⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7246 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u11 Z2202 11),Z3656,Z5544⟩,⟨⟨(R u96 Z1229 96),(R (R Z7641 u85 85) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2433 112),Z4769,(R Z6036 u70 70)⟩,⟨(R u32 Z1530 32),Z2976,Z4966,(R Z6570 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6694,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1577 32),Z3050,Z5002⟩,⟨⟨(R u11 Z516 11),(R Z7052 u71 71),(R u11 Z516 11),(R u11 Z516 11)⟩,Z1993,Z3437,Z5344⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7508 u85 85),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R u112 Z2273 112),Z3759,Z5671⟩,⟨⟨Z1350,(R (R (R Z7712 u52 52) u89 89) u116 116),Z1350,Z1350⟩,(R u113 Z2511 113),Z4905,(R (R Z6126 u71 71) u89 89)⟩⟩,⟨⟨⟨Z159,(R Z6801 u118 118),Z159,Z159⟩,(R u96 Z1645 96),Z3157,Z5053⟩,⟨⟨(R Z614 u75 75),(R (R (R Z7123 u71 71) u89 89) u118 118),(R Z614 u75 75),(R Z614 u75 75)⟩,Z2083,Z3519,Z5376⟩,⟨⟨Z1101,(R (R (R Z7552 u52 52) u116 116) u118 118),Z1101,Z1101⟩,(R u77 Z2334 77),Z3861,Z5813⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R (R Z7819 u52 52) u116 116),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u50 Z2753 50),Z4929,(R Z6182 u83 83)⟩⟩,⟨⟨⟨Z309,(R (R Z6906 u70 70) u89 89),Z309,Z309⟩,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R u48 (R u32 Z3280 32) 48),Z5107⟩,⟨⟨(R u77 Z704 77),Z7214,(R u77 Z704 77),(R u77 Z704 77)⟩,(R Z2162 u34 34),Z3589,Z5454⟩,⟨⟨Z1167,(R Z7616 u83 83),Z1167,Z1167⟩,(R u112 Z2388 112),Z4739,(R Z5982 u85 85)⟩,⟨(R u96 Z1457 96),(R Z2891 u116 116),Z4946,(R Z6436 u83 83)⟩⟩,⟨⟨⟨Z459,(R (R Z6969 u70 70) u83 83),Z459,Z459⟩,(R u98 Z1845 98),Z3333,Z5213⟩,⟨⟨Z883,(R (R Z7272 u52 52) u116 116),Z883,Z883⟩,(R u11 Z2208 11),Z3665,Z5559⟩,⟨⟨(R u96 Z1241 96),(R (R Z7665 u85 85) u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2437 112),Z4774,(R (R Z6054 u70 70) u85 85)⟩,⟨(R u32 Z1534 32),Z2991,Z4971,Z6586⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z99 1) 11),(R (R Z6720 u70 70) u89 89),(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,(R u96 Z1600 96),(R Z3078 u52 52),Z5014⟩,⟨⟨(R u11 Z524 11),(R (R Z7087 u71 71) u101 101),(R u11 Z524 11),(R u11 Z524 11)⟩,(R (R Z2025 u71 71) u101 101),Z3455,Z5353⟩,⟨⟨Z989,(R (R (R Z7516 u52 52) u89 89) u116 116),Z989,Z989⟩,(R u112 Z2280 112),Z3823,Z5706⟩,⟨⟨(R Z1357 u89 89),(R (R (R Z7720 u52 52) u89 89) u116 116),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u50 (R u49 Z2529 49) 50),Z4911,(R Z6142 u71 71)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z6823 u52 52) u85 85) u116 116),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1650 96),Z3207,Z5058⟩,⟨⟨(R u77 Z647 77),(R (R Z7148 u71 71) u101 101),(R u77 Z647 77),(R u77 Z647 77)⟩,(R (R Z2107 u33 33) u57 57),Z3525,Z5394⟩,⟨⟨Z1116,(R (R Z7556 u52 52) u116 116),Z1116,Z1116⟩,(R u48 Z2350 48),Z3869,Z5859⟩,⟨⟨(R u32 Z1420 32),(R (R (R Z7835 u52 52) u116 116) u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2796,Z4933,(R Z6202 u101 101)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z6916 u70 70),(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1788 u33 33) u51 51),(R u112 (R u96 Z3306 96) 112),Z5154⟩,⟨⟨(R u11 Z742 11),(R Z7231 u85 85),(R u11 Z742 11),(R u11 Z742 11)⟩,Z2169,Z3616,Z5473⟩,⟨⟨(R (R Z1199 u71 71) u83 83),(R (R (R Z7621 u52 52) u83 83) u116 116),(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,(R u48 Z2405 48),Z4745,(R (R Z6006 u52 52) u116 116)⟩,⟨Z1477,(R u113 Z2927 113),Z4950,(R (R (R Z6472 u52 52) u85 85) u116 116)⟩⟩,⟨⟨⟨Z476,(R (R (R Z6984 u70 70) u89 89) u101 101),Z476,Z476⟩,Z1873,Z3341,Z5241⟩,⟨⟨(R u50 Z899 50),(R (R Z7493 u83 83) u101 101),(R u50 Z899 50),(R u50 Z899 50)⟩,Z2229,Z3677,Z5565⟩,⟨⟨Z1255,(R (R (R (R Z7673 u52 52) u85 85) u116 116) u118 118),Z1255,Z1255⟩,(R u112 Z2473 112),Z4779,(R Z6074 u70 70)⟩,⟨(R u96 Z1548 96),(R Z2998 u114 114),Z4976,(R Z6614 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z6655 u52 52) u116 116) u118 118),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u96 Z1559 96),Z3018,Z4982⟩,⟨⟨Z501,(R Z7008 u70 70),Z501,Z501⟩,Z1934,Z3388,Z5319⟩,⟨⟨Z920,(R Z7499 u83 83),Z920,Z920⟩,Z2242,Z3704,Z5610⟩,⟨⟨Z1307,(R Z7698 u89 89),Z1307,Z1307⟩,(R u112 Z2479 112),Z4817,(R Z6092 u70 70)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z6742 u52 52) u71 71) u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1606 96),Z3109,Z5019⟩,⟨⟨(R u11 Z538 11),(R (R (R (R Z7101 u52 52) u71 71) u83 83) u116 116),(R u11 Z538 11),(R u11 Z538 11)⟩,(R u48 Z2041 48),Z3500,Z5360⟩,⟨⟨(R Z1041 u116 116),(R (R Z7533 u52 52) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z2295,Z3831,Z5714⟩,⟨⟨(R u11 Z1374 11),(R (R Z7784 u52 52) u116 116),(R u11 Z1374 11),(R u11 Z1374 11)⟩,(R u113 Z2718 113),Z4921,(R (R Z6152 u71 71) u118 118)⟩⟩,⟨⟨⟨Z261,(R (R Z6884 u70 70) u71 71),Z261,Z261⟩,(R u96 Z1655 96),Z3234,Z5074⟩,⟨⟨(R u77 (R u69 Z664 69) 77),(R (R (R Z7160 u52 52) u71 71) u116 116),(R u77 (R u69 Z664 69) 77),(R u77 (R u69 Z664 69) 77)⟩,(R (R Z2131 u73 73) u97 97),Z3555,Z5416⟩,⟨⟨Z1148,Z7565,Z1148,Z1148⟩,(R u48 Z2364 48),Z3881,(R Z5879 u70 70)⟩,⟨⟨(R u96 Z1444 96),(R Z7844 u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2827,Z4939,Z6226⟩⟩,⟨⟨⟨(R Z405 u70 70),(R (R (R Z6953 u52 52) u70 70) u116 116),(R Z405 u70 70),(R Z405 u70 70)⟩,(R Z1812 u97 97),Z3321,Z5195⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7241 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u98 Z2182 98),Z3649,Z5513⟩,⟨⟨(R u32 Z1216 32),(R (R (R (R Z7637 u52 52) u85 85) u89 89) u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2430 112),Z4762,(R (R Z6032 u70 70) u71 71)⟩,⟨(R u32 Z1520 32),Z2958,Z4958,(R Z6506 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6668 u52 52) u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1573 32),Z3046,Z4992⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R (R Z7024 u52 52) u70 70) u116 116),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1988,Z3428,Z5337⟩,⟨⟨Z941,(R Z7505 u85 85),Z941,Z941⟩,(R u48 Z2259 48),Z3733,Z5665⟩,⟨⟨Z1328,(R (R (R (R Z7706 u52 52) u89 89) u101 101) u116 116),Z1328,Z1328⟩,(R u112 Z2484 112),Z4900,(R (R Z6120 u71 71) u83 83)⟩⟩,⟨⟨⟨Z154,(R Z6795 u89 89),Z154,Z154⟩,(R u32 Z1642 32),Z3152,Z5035⟩,⟨⟨Z591,(R (R (R Z7120 u71 71) u89 89) u101 101),Z591,Z591⟩,(R u112 Z2067 112),Z3506,Z5367⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7544 u101 101),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2327,Z3856,Z5788⟩,⟨⟨(R u11 Z1379 11),(R (R (R Z7805 u52 52) u101 101) u116 116),(R u11 Z1379 11),(R u11 Z1379 11)⟩,Z2748,Z4925,(R Z6168 u71 71)⟩⟩,⟨⟨⟨Z267,(R Z6903 u70 70),Z267,Z267⟩,(R u98 Z1749 98),Z3262,Z5101⟩,⟨⟨(R Z694 u13 13),(R Z7204 u89 89),(R Z694 u13 13),(R Z694 u13 13)⟩,Z2136,Z3561,Z5429⟩,⟨⟨Z1161,(R (R (R Z7599 u52 52) u83 83) u116 116),Z1161,Z1161⟩,(R u112 Z2378 112),Z4735,(R Z5958 u71 71)⟩,⟨(R u96 Z1451 96),Z2838,Z4943,(R (R (R Z6426 u52 52) u83 83) u116 116)⟩⟩,⟨⟨⟨(R u11 (R u1 Z420 1) 11),(R Z6958 u70 70),(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,Z1818,Z3327,Z5201⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7259 u52 52) u116 116),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2203,Z3658,Z5548⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7654 u52 52) u85 85) u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2434 112),Z4770,(R Z6046 u70 70)⟩,⟨(R u32 Z1531 32),Z2984,Z4967,Z6574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z6713 u70 70) u71 71),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1579 32),Z3051,Z5004⟩,⟨⟨(R u11 Z518 11),(R (R Z7082 u71 71) u83 83),(R u11 Z518 11),(R u11 Z518 11)⟩,Z1996,Z3451,Z5345⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z7509 u85 85),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,(R u112 Z2274 112),Z3763,Z5679⟩,⟨⟨Z1353,(R Z7714 u89 89),Z1353,Z1353⟩,(R u113 Z2512 113),Z4906,(R Z6134 u71 71)⟩⟩,⟨⟨⟨Z163,Z6804,Z163,Z163⟩,(R u96 Z1646 96),Z3158,Z5055⟩,⟨⟨(R Z616 u75 75),(R (R Z7127 u71 71) u89 89),(R Z616 u75 75),(R Z616 u75 75)⟩,Z2084,Z3521,Z5379⟩,⟨⟨Z1103,(R (R Z7553 u52 52) u116 116),Z1103,Z1103⟩,(R u77 Z2340 77),Z3862,Z5816⟩,⟨⟨(R (R Z1411 u75 75) u83 83),(R (R Z7820 u52 52) u116 116),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,Z2754,Z4930,(R Z6186 u85 85)⟩⟩,⟨⟨⟨Z310,(R (R Z6909 u70 70) u101 101),Z310,Z310⟩,Z1765,(R u48 (R u32 Z3283 32) 48),Z5128⟩,⟨⟨(R Z723 u70 70),(R (R Z7216 u83 83) u89 89),(R Z723 u70 70),(R Z723 u70 70)⟩,(R u98 Z2164 98),Z3613,Z5466⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R (R Z7618 u52 52) u83 83) u116 116) u118 118),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,(R u112 Z2389 112),Z4740,(R Z5986 u89 89)⟩,⟨(R u96 Z1458 96),(R (R Z2892 u116 116) u118 118),Z4947,(R Z6440 u83 83)⟩⟩,⟨⟨⟨Z471,(R (R (R Z6971 u70 70) u85 85) u89 89),Z471,Z471⟩,(R u98 Z1846 98),Z3335,Z5214⟩,⟨⟨Z894,(R (R Z7279 u52 52) u116 116),Z894,Z894⟩,(R u11 Z2209 11),Z3666,Z5561⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z7667 u52 52) u85 85) u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2463 48),Z4775,(R (R Z6056 u70 70) u85 85)⟩,⟨(R u32 Z1535 32),(R Z2993 u114 114),Z4972,Z6590⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R (R Z6725 u52 52) u70 70) u116 116),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 Z1601 96),(R Z3103 u116 116),Z5015⟩,⟨⟨(R u11 Z531 11),(R (R (R Z7089 u52 52) u71 71) u116 116),(R u11 Z531 11),(R u11 Z531 11)⟩,(R (R Z2026 u71 71) u101 101),Z3456,Z5355⟩,⟨⟨Z992,(R (R Z7517 u89 89) u118 118),Z992,Z992⟩,(R u112 Z2281 112),Z3824,Z5707⟩,⟨⟨(R Z1358 u89 89),(R (R (R Z7721 u52 52) u89 89) u116 116),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u50 (R u49 Z2531 49) 50),Z4912,(R (R (R Z6145 u52 52) u71 71) u116 116)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z6831 u89 89) u101 101),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u96 Z1651 96),(R Z3208 u118 118),Z5061⟩,⟨⟨(R u77 Z648 77),(R (R (R Z7152 u52 52) u71 71) u116 116),(R u77 Z648 77),(R u77 Z648 77)⟩,(R (R Z2108 u33 33) u57 57),Z3528,Z5397⟩,⟨⟨Z1121,(R Z7560 u118 118),Z1121,Z1121⟩,(R u48 Z2352 48),Z3870,Z5864⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z7836 u52 52) u116 116) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2797,Z4934,Z6206⟩⟩,⟨⟨⟨Z354,(R (R Z6947 u70 70) u85 85),Z354,Z354⟩,(R (R Z1789 u33 33) u51 51),(R u112 (R u96 Z3309 96) 112),Z5156⟩,⟨⟨(R Z748 u13 13),(R (R (R Z7232 u52 52) u85 85) u116 116),(R Z748 u13 13),(R Z748 u13 13)⟩,(R u98 Z2170 98),Z3618,Z5484⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z7622 u52 52) u83 83) u116 116),(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,(R u48 Z2409 48),Z4746,(R (R Z6008 u52 52) u116 116)⟩,⟨Z1484,(R u113 Z2930 113),Z4951,(R Z6480 u85 85)⟩⟩,⟨⟨⟨Z479,(R (R Z6985 u70 70) u89 89),Z479,Z479⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3352,Z5277⟩,⟨⟨(R u50 Z901 50),(R Z7494 u83 83),(R u50 Z901 50),(R u50 Z901 50)⟩,Z2232,Z3684,Z5582⟩,⟨⟨(R Z1275 u17 17),(R (R (R Z7675 u52 52) u85 85) u116 116),(R Z1275 u17 17),(R Z1275 u17 17)⟩,(R u112 Z2474 112),Z4799,(R (R (R Z6078 u52 52) u70 70) u116 116)⟩,⟨(R u96 Z1549 96),Z2999,Z4977,(R (R Z6632 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z6656 u52 52) u116 116) u118 118),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u96 Z1560 96),(R (R Z3023 u51 51) u57 57),Z4983⟩,⟨⟨Z504,(R (R (R (R Z7010 u52 52) u70 70) u101 101) u116 116),Z504,Z504⟩,(R Z1950 u34 34),Z3417,Z5327⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z7500 u83 83),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u48 Z2243 48),Z3706,Z5611⟩,⟨⟨Z1315,(R (R (R Z7699 u52 52) u89 89) u116 116),Z1315,Z1315⟩,(R u112 Z2480 112),Z4843,(R Z6100 u70 70)⟩⟩,⟨⟨⟨Z141,(R Z6753 u89 89),Z141,Z141⟩,(R u96 Z1607 96),Z3121,Z5020⟩,⟨⟨(R u11 Z567 11),(R (R (R Z7110 u71 71) u85 85) u101 101),(R u11 Z567 11),(R u11 Z567 11)⟩,(R u48 Z2047 48),Z3501,Z5362⟩,⟨⟨Z1044,(R Z7539 u101 101),Z1044,Z1044⟩,Z2306,Z3852,Z5743⟩,⟨⟨Z1375,(R (R (R Z7797 u52 52) u101 101) u116 116),Z1375,Z1375⟩,(R u50 Z2745 50),Z4922,(R Z6156 u71 71)⟩⟩,⟨⟨⟨Z262,(R (R Z6887 u70 70) u71 71),Z262,Z262⟩,(R u96 Z1656 96),Z3235,Z5078⟩,⟨⟨(R u77 (R Z667 u73 73) 77),(R (R (R Z7161 u52 52) u71 71) u116 116),(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,(R (R Z2133 u73 73) u97 97),Z3557,Z5422⟩,⟨⟨Z1149,(R (R (R Z7570 u83 83) u85 85) u101 101),Z1149,Z1149⟩,(R u112 Z2375 112),Z3883,(R Z5883 u71 71)⟩,⟨⟨(R u96 Z1445 96),Z7849,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2833,Z4940,Z6230⟩⟩,⟨⟨⟨(R u11 (R u1 Z408 1) 11),(R (R Z6954 u70 70) u118 118),(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R (R Z1814 u67 67) u97 97),Z3323,Z5196⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7242 u52 52) u89 89) u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2189,Z3651,Z5524⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7638 u85 85) u89 89) u118 118),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2431 112),Z4767,(R Z6034 u70 70)⟩,⟨(R u32 Z1521 32),Z2959,Z4960,(R (R (R Z6512 u52 52) u89 89) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6676 u118 118),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u32 Z1574 32),Z3048,Z4994⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R (R Z7025 u52 52) u70 70) u116 116),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1989,Z3430,Z5340⟩,⟨⟨Z942,(R (R (R Z7506 u52 52) u85 85) u116 116),Z942,Z942⟩,(R u48 Z2261 48),Z3756,Z5666⟩,⟨⟨Z1333,(R (R Z7708 u89 89) u101 101),Z1333,Z1333⟩,(R u112 Z2485 112),Z4903,(R (R Z6122 u71 71) u85 85)⟩⟩,⟨⟨⟨Z156,(R Z6798 u101 101),Z156,Z156⟩,(R u96 Z1643 96),Z3153,Z5044⟩,⟨⟨(R Z612 u75 75),(R (R Z7121 u71 71) u89 89),(R Z612 u75 75),(R Z612 u75 75)⟩,(R u112 Z2071 112),Z3512,Z5368⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7545 u101 101),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,(R u77 Z2328 77),Z3859,Z5792⟩,⟨⟨(R u11 Z1380 11),(R (R (R Z7806 u52 52) u101 101) u116 116),(R u11 Z1380 11),(R u11 Z1380 11)⟩,Z2749,Z4926,Z6178⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z6904 u70 70) u83 83),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z3264,Z5105⟩,⟨⟨(R Z695 u13 13),(R Z7207 u101 101),(R Z695 u13 13),(R Z695 u13 13)⟩,Z2146,Z3564,Z5430⟩,⟨⟨Z1162,(R (R (R (R Z7606 u52 52) u83 83) u101 101) u116 116),Z1162,Z1162⟩,(R u112 Z2385 112),Z4736,Z5962⟩,⟨(R u96 Z1452 96),(R Z2865 u52 52),Z4944,(R (R (R Z6428 u52 52) u83 83) u116 116)⟩⟩,⟨⟨⟨(R u11 (R u1 Z421 1) 11),(R (R (R Z6960 u70 70) u83 83) u89 89),(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,(R Z1843 u52 52),Z3328,Z5202⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7264,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u11 Z2204 11),Z3660,Z5549⟩,⟨⟨(R u96 Z1236 96),(R (R (R (R Z7661 u52 52) u85 85) u101 101) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2435 112),Z4772,(R Z6048 u70 70)⟩,⟨(R u32 Z1532 32),Z2985,Z4968,(R (R Z6580 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z90 1) 11),(R Z6714 u70 70),(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u32 Z1580 32),Z3075,Z5010⟩,⟨⟨(R u11 Z519 11),(R (R Z7083 u71 71) u85 85),(R u11 Z519 11),(R u11 Z519 11)⟩,Z2001,Z3452,Z5346⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R (R Z7514 u89 89) u101 101),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,(R u112 Z2275 112),Z3820,Z5692⟩,⟨⟨(R Z1355 u89 89),(R (R (R (R Z7718 u52 52) u89 89) u116 116) u118 118),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z4907,(R (R Z6138 u71 71) u101 101)⟩⟩,⟨⟨⟨Z186,Z6805,Z186,Z186⟩,(R u96 Z1647 96),Z3184,Z5056⟩,⟨⟨Z617,(R (R (R Z7139 u52 52) u71 71) u116 116),Z617,Z617⟩,(R (R Z2104 u33 33) u57 57),Z3522,Z5380⟩,⟨⟨Z1104,(R (R Z7554 u52 52) u116 116),Z1104,Z1104⟩,(R Z2342 u101 101),Z3863,Z5837⟩,⟨⟨Z1413,(R (R (R Z7833 u52 52) u116 116) u118 118),Z1413,Z1413⟩,Z2787,Z4931,(R Z6190 u89 89)⟩⟩,⟨⟨⟨Z320,(R (R (R Z6911 u52 52) u70 70) u116 116),Z320,Z320⟩,(R (R Z1786 u33 33) u51 51),(R u48 (R u32 Z3284 32) 48),Z5132⟩,⟨⟨Z724,(R (R (R Z7221 u52 52) u83 83) u116 116),Z724,Z724⟩,(R u98 Z2167 98),Z3614,Z5467⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z7619 u52 52) u83 83) u116 116),(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,Z2401,Z4742,(R Z5998 u101 101)⟩,⟨Z1466,(R u113 Z2921 113),Z4948,(R (R Z6450 u85 85) u89 89)⟩⟩,⟨⟨⟨Z472,(R (R (R (R Z6976 u52 52) u70 70) u85 85) u116 116),Z472,Z472⟩,(R u98 Z1848 98),Z3337,Z5225⟩,⟨⟨Z897,(R (R Z7280 u52 52) u116 116),Z897,Z897⟩,Z2217,Z3668,Z5562⟩,⟨⟨(R u96 Z1244 96),(R (R Z7668 u85 85) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2471 48),Z4776,(R Z6066 u70 70)⟩,⟨(R u96 Z1546 96),(R Z2996 u114 114),Z4973,(R Z6602 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z6729 u70 70),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z1602 96),(R Z3104 u116 116),Z5016⟩,⟨⟨(R u11 Z533 11),(R Z7091 u71 71),(R u11 Z533 11),(R u11 Z533 11)⟩,(R (R Z2027 u71 71) u101 101),Z3460,Z5356⟩,⟨⟨(R Z1015 u52 52),(R Z7518 u89 89),(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u112 Z2285 112),Z3825,Z5710⟩,⟨⟨Z1360,(R (R (R Z7722 u52 52) u89 89) u116 116),Z1360,Z1360⟩,(R u113 Z2612 113),Z4913,(R (R (R Z6146 u52 52) u71 71) u116 116)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R (R Z6833 u52 52) u89 89) u116 116),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1652 96),(R Z3210 u118 118),Z5064⟩,⟨⟨(R u77 (R u69 Z652 69) 77),(R Z7154 u71 71),(R u77 (R u69 Z652 69) 77),(R u77 (R u69 Z652 69) 77)⟩,(R (R Z2109 u33 33) u57 57),Z3530,Z5403⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z7561,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,(R u48 Z2360 48),Z3875,Z5870⟩,⟨⟨(R u32 Z1431 32),(R (R Z7837 u52 52) u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2807,Z4935,(R (R Z6210 u52 52) u116 116)⟩⟩,⟨⟨⟨Z359,(R (R Z6948 u70 70) u89 89),Z359,Z359⟩,(R (R Z1791 u33 33) u51 51),(R u112 (R u96 Z3310 96) 112),Z5189⟩,⟨⟨(R (R Z775 u71 71) u75 75),(R (R Z7233 u85 85) u118 118),(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,(R u98 Z2171 98),Z3644,Z5487⟩,⟨⟨Z1201,(R (R Z7634 u85 85) u89 89),Z1201,Z1201⟩,(R u48 Z2410 48),Z4751,(R Z6010 u118 118)⟩,⟨(R Z1489 u13 13),(R u113 Z2933 113),Z4952,(R Z6492 u85 85)⟩⟩,⟨⟨⟨Z483,(R (R (R (R Z6986 u52 52) u70 70) u89 89) u116 116),Z483,Z483⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3375,Z5286⟩,⟨⟨(R u50 Z902 50),(R (R (R Z7495 u52 52) u83 83) u116 116),(R u50 Z902 50),(R u50 Z902 50)⟩,(R Z2237 u75 75),Z3699,Z5586⟩,⟨⟨(R (R Z1278 u17 17) u57 57),(R (R (R Z7676 u52 52) u85 85) u116 116),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,(R u112 Z2475 112),Z4804,(R (R (R Z6080 u52 52) u70 70) u116 116)⟩,⟨(R u96 Z1556 96),Z3005,Z4978,Z6638⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14640 ok14640)
