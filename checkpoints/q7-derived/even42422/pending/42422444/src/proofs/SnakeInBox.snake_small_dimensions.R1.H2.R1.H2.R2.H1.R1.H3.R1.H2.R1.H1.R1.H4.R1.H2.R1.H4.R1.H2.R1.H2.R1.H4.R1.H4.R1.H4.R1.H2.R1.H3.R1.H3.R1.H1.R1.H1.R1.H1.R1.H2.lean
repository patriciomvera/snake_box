import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s34545 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3383707) (lf 9224119716864478986262) (lf 1155209)) (node (lf 130303739125925) (lf 9371783745845017919518) (lf 15839412306) (lf 130303739125925)) (node (lf 127008023109831) (lf 1157536164438687758) (lf 127008023109831) (lf 127008023109831)) (node (lf 761937) (lf 1062940780651659272) (lf 761937) (lf 761937))) (node (node (lf 44531361898509) (lf 8855337954478412857360) (lf 7453376403172240179226) (lf 44531361898509)) (node (lf 133603213631667) (lf 9298122878036193493036) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929432590) (lf 10805788698) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028053) (lf 90169349619724) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 119307280507029) (lf 9371864807339775852568) (lf 134154512793682) (lf 119307280507029)) (node (lf 8120639541) (lf 9298239977124063477814) (lf 8120639541) (lf 8120639541)) (node (lf 1098999269854716052) (lf 1125993376136511530) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1144052310303523002) (lf 801730903155294222) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 8191210140627843104910) (lf 9150422815860589019164) (lf 9076707904856236048426) (lf 8191210140627843104910)) (node (lf 12685058221) (lf 88520216551438) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 1319022) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490079) (lf 1062940781456965652) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11342585993) (lf 8043465042451602014224) (lf 891795196973989910) (lf 11342585993)) (node (lf 34637770743847) (lf 8043735266125826129950) (lf 16778215534) (lf 34637770743847)) (node (lf 114362699792520) (lf 141298251235348) (lf 114362699792520) (lf 114362699792520)) (node (lf 1777825) (lf 1062960571861254152) (lf 1777825) (lf 1777825))) (node (node (lf 7674638256168252833928) (lf 6715317487938654404632) (lf 1107970178648227866) (lf 7674638256168252833928)) (node (lf 134702322573477) (lf 7600959373956556062766) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436465225) (lf 108862658322502) (lf 5436465225) (lf 5436465225)) (node (lf 69277219209270) (lf 9224137725765430362124) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 49480036745243) (lf 6346391615862070296604) (lf 1126035157779693686) (lf 49480036745243)) (node (lf 33539064487963) (lf 9298140900131284402234) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804250415303) (lf 1157560356110778418) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872510601273245884) (lf 93468018163726) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1368103) (lf 8855392004271011168284) (lf 108863597101106) (lf 1368103)) (node (lf 8523341855) (lf 17248092168) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 1126035157578367094) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3473729) (lf 7748524305053594992660) (lf 3473729) (lf 3473729)))) (node (node (node (lf 41783321034765) (lf 7526983229984559317008) (lf 1108019658819026966) (lf 41783321034765)) (node (lf 855780697969082510) (lf 9297942731852075089960) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 44535388921869) (lf 1125981278890631188) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957301805228) (lf 7453124193896525578252) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 12147990677) (lf 7895918115857467949080) (lf 909820594223661098) (lf 12147990677)) (node (lf 30239992635415) (lf 9150548926545760272430) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948497) (lf 801732003941990438) (lf 16174948497) (lf 16174948497)) (node (lf 9372063017957968363702) (lf 135249326424076) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 51129237069837) (lf 7822176177757792567324) (lf 7748524314949199642662) (lf 51129237069837)) (node (lf 138001394393259) (lf 8043708269816829296716) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901719) (lf 1107994370789785670) (lf 8120901719) (lf 8120901719)) (node (lf 1056893) (lf 137448483930126) (lf 1056893) (lf 1056893))) (node (node (lf 26940786663433) (lf 8043537107742221467678) (lf 134152364867634) (lf 26940786663433)) (node (lf 1056817) (lf 765700456734605324) (lf 1056817) (lf 1056817)) (node (lf 16980353243) (lf 7453124191697502322696) (lf 16980353243) (lf 16980353243)) (node (lf 3391835) (lf 137448886583316) (lf 3391835) (lf 3391835)))) (node (node (node (lf 25290780835855) (lf 7527055287578597376016) (lf 1062940781859618842) (lf 25290780835855)) (node (lf 11879702673) (lf 9298086847040151207976) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898132620) (lf 141303619960854) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140753663525040) (lf 7748308127873434304524) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 118209782161559) (lf 7822203197156533583896) (lf 909835987386449990) (lf 118209782161559)) (node (lf 135801968418967) (lf 9298059833138968330294) (lf 135801968418967) (lf 135801968418967)) (node (lf 48933972369429) (lf 1125991174495322145) (lf 48933972369429) (lf 48933972369429)) (node (lf 69827377979483) (lf 7748308128972945932302) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882915343) (lf 9371729701549977747484) (lf 1108015261846257702) (lf 52228882915343)) (node (lf 9224218816401005428890) (lf 9372081009808703979598) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564270233) (lf 1157560357721391178) (lf 14564270233) (lf 14564270233)) (node (lf 3490065) (lf 738675011216424980) (lf 3490065) (lf 3490065))) (node (node (lf 3892690987) (lf 6863008537417445982238) (lf 137452242026566) (lf 3892690987)) (node (lf 2105505) (lf 1107974028415385612) (lf 2105505) (lf 2105505)) (node (lf 8523604047) (lf 738675010411118600) (lf 8523604047) (lf 8523604047)) (node (lf 3539313) (lf 801730903692165142) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1351821) (lf 3506559) (lf 1062942980614471702) (lf 1351821)) (node (lf 130304007577765) (lf 8043681222930297585694) (lf 137453047332946) (lf 130304007577765)) (node (lf 126458200129735) (lf 17248141326) (lf 126458200129735) (lf 126458200129735)) (node (lf 106390194915959185433296928) (lf 7305676339897124077576) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 44531361882121) (lf 7896134284241535614992) (lf 9224263834251578359834) (lf 44531361882121)) (node (lf 133053390700723) (lf 6863008546213539004462) (lf 133053390700723) (lf 133053390700723)) (node (lf 122609439695047) (lf 141297579835418) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135043461982863572) (lf 6272640659568023879692) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 119309428007049) (lf 9298086838244058185752) (lf 1343598) (lf 119309428007049)) (node (lf 12416639157) (lf 8043699252721969889338) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470535) (lf 909824992068845618) (lf 52232641470535) (lf 52232641470535)) (node (lf 1711438235534573628) (lf 129753379094542) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 270365) (lf 7822320292945868685340) (lf 11409408042) (lf 270365)) (node (lf 16980091053) (lf 725157614459142152) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139035) (lf 2105588) (lf 138003542139035) (lf 138003542139035)) (node (lf 3457321) (lf 93468420816916) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13490266249) (lf 6198808649475800924176) (lf 945838392502534166) (lf 13490266249)) (node (lf 61026049810447) (lf 8855401012569777553438) (lf 16376496238) (lf 61026049810447)) (node (lf 1663051) (lf 1157518572655034388) (lf 1663051) (lf 1663051)) (node (lf 1990887) (lf 15838806024) (lf 1990887) (lf 1990887))) (node (node (lf 46732801155093) (lf 7600761203478323494936) (lf 801732004143317030) (lf 46732801155093)) (node (lf 134702859460773) (lf 8043699246124900122670) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965257) (lf 115459728089170) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672215) (lf 108861046964236) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120409073885339) (lf 6862900449926877265948) (lf 93469628776486) (lf 120409073885339)) (node (lf 67624193450027) (lf 9372080998813587701818) (lf 67624193450027) (lf 67624193450027)) (node (lf 135804116164807) (lf 909835987185123398) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711704186634616894) (lf 9076599803072016171022) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3624206375) (lf 9371909845535072895004) (lf 115460666966066) (lf 3624206375)) (node (lf 17114325179) (lf 1107974028146950152) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 5534653800828964536328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490121) (lf 1098987170662236180) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13758505101) (lf 8043492064049366286352) (lf 801730903960600602) (lf 13758505101)) (node (lf 3288719405) (lf 9297978760649094119464) (lf 3288719405) (lf 3288719405)) (node (lf 6241755149) (lf 1157516373765963798) (lf 6241755149) (lf 6241755149)) (node (lf 69826572574767) (lf 1098956383799328780) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087519273109) (lf 9371657641756916432920) (lf 93469495115818) (lf 954862087519273109)) (node (lf 93696104730989123407757334) (lf 9298239972726016966702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5772050515) (lf 909818394999078950) (lf 5772050515) (lf 5772050515)) (node (lf 9372058511608756486326) (lf 738671712278839310) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 86322065875085) (lf 9371702679952213475356) (lf 1098987171870195750) (lf 86322065875085)) (node (lf 138001528610995) (lf 8043744299713359953998) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385241) (lf 945866983227408458) (lf 5973385241) (lf 5973385241)) (node (lf 2105597) (lf 1125977980356378638) (lf 2105597) (lf 2105597))) (node (node (lf 97318121824421) (lf 8043555122140730982430) (lf 7748542346939895201862) (lf 97318121824421)) (node (lf 1564849) (lf 945832893064945676) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 738671711876186120) (lf 14832803997) (lf 14832803997)) (node (lf 3408225) (lf 1108019658684809236) (lf 3408225) (lf 3408225)))) (node (node (node (lf 96217938927759) (lf 8855220860888101011472) (lf 9224119719063502241818) (lf 96217938927759)) (node (lf 16174686381) (lf 9371900844932887904296) (lf 16174686381) (lf 16174686381)) (node (lf 44535523139655) (lf 90170759266330) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 6125012663782550487052) (lf 16846332147) (lf 16846332147))) (node (node (lf 963870386419859607) (lf 7600878297068635340824) (lf 134153707487302) (lf 963870386419859607)) (node (lf 135801968320663) (lf 8855364996966898057270) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544200349672429731860) (lf 1157522972178006058) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69277555056698) (lf 1098960781980123150) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 86441664369572614550798358) (lf 7527091322972686172188) (lf 7305712387385840779306) (lf 86441664369572614550798358)) (node (lf 4094124061) (lf 9298239993616737894484) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978131) (lf 14094180434) (lf 67626206978131) (lf 67626206978131)) (node (lf 3424537) (lf 9224065672569438814228) (lf 3424537) (lf 3424537))) (node (node (lf 11678351531) (lf 7896026205547059920926) (lf 1126034060549767238) (lf 11678351531)) (node (lf 696397) (lf 725162012908371982) (lf 696397) (lf 696397)) (node (lf 14967070927) (lf 765702105733611528) (lf 14967070927) (lf 14967070927)) (node (lf 3449251) (lf 11007082518) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 22541666230281) (lf 6420151563962208682000) (lf 9224137731262988501014) (lf 22541666230281)) (node (lf 130304812884109) (lf 8043699237328807100446) (lf 1108019662845558866) (lf 130304812884109)) (node (lf 4899528713) (lf 134151224279054) (lf 4899528713) (lf 4899528713)) (node (lf 2105567) (lf 9076563770976462258184) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849055752) (lf 9371900831738748370960) (lf 15838953498) (lf 82209907429036952849055752)) (node (lf 1387141674337476658) (lf 9150404811357684154414) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 999913480378728646) (lf 1125988427864424474) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1135043461982617780) (lf 9224119711366920847372) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7969822190145161576584) (lf 9298113859841822457880) (lf 15839035502) (lf 7969822190145161576584)) (node (lf 12416622761) (lf 9298086856935755857978) (lf 12416622761) (lf 12416622761)) (node (lf 52232641372183) (lf 1157540564901183538) (lf 52232641372183) (lf 52232641372183)) (node (lf 139105067245805) (lf 1125990076326559758) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319069) (lf 7896125283639350624284) (lf 129753781485610) (lf 1319069)) (node (lf 4228341815) (lf 1157509775756574728) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356811) (lf 17249026170) (lf 138003676356811) (lf 138003676356811)) (node (lf 3359031) (lf 9224137730163476873236) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110512261243017) (lf 7379400270195359711248) (lf 10067230742) (lf 110512261243017)) (node (lf 97318524477583) (lf 9150566932148176764958) (lf 1126035154961088622) (lf 97318524477583)) (node (lf 6040436811) (lf 945844442366623764) (lf 6040436811) (lf 6040436811)) (node (lf 15503777959) (lf 137448081276936) (lf 15503777959) (lf 15503777959))) (node (node (lf 46182978224149) (lf 9371648634557661675544) (lf 11141414950) (lf 46182978224149)) (node (lf 9002857885867424759972) (lf 8043708253324154880046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448521) (lf 15839035553) (lf 14027448521) (lf 14027448521)) (node (lf 136905775308983) (lf 909804097925365772) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 981886983952629915) (lf 7895918118056491204636) (lf 9224137740059081523238) (lf 981886983952629915)) (node (lf 67623924949019) (lf 8855392028460266979400) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798002144061571270) (lf 13288128545) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578889919) (lf 111060204470286) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 127005875314855) (lf 9371927859933582409756) (lf 15839150130) (lf 127005875314855)) (node (lf 12819226783) (lf 725160913262510092) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 6567671468958578475016) (lf 6241869853) (lf 6241869853)) (node (lf 3391829) (lf 1098989369685524500) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13758734477) (lf 7379454313390888255504) (lf 11007115290) (lf 13758734477)) (node (lf 3288703017) (lf 9371783751342576058408) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629963) (lf 891801246972297238) (lf 130306960629963) (lf 130306960629963)) (node (lf 61580100878382) (lf 6567707499954620760076) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 47832447000599) (lf 7822176175558769311768) (lf 891810593760657458) (lf 47832447000599)) (node (lf 101717107859607) (lf 9371765743541136310324) (lf 101717107859607) (lf 101717107859607)) (node (lf 133605361377491) (lf 11141390374) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693423836756377656) (lf 1098959682468478990) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 8117414157133615939732) (lf 9297933718055750565916) (lf 115459861659686) (lf 8117414157133615939732)) (node (lf 102816351084699) (lf 9371909873022863589454) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384981) (lf 129755929387082) (lf 14564384981) (lf 14564384981)) (node (lf 3449251) (lf 6272568606372032331796) (lf 3449251) (lf 3449251))) (node (node (lf 101716168335497) (lf 7600842271570151194654) (lf 115462009143366) (lf 101716168335497)) (node (lf 1548465) (lf 10805673996) (lf 1548465) (lf 1548465)) (node (lf 1826911) (lf 666607519023661064) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 6125012669280108625942) (lf 3514795) (lf 3514795)))) (node (node (node (lf 95668115996815) (lf 9297978747454954586128) (lf 765696606430642202) (lf 95668115996815)) (node (lf 8855234388183685070992) (lf 9298239969427482083368) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232104534087) (lf 1157518573057687578) (lf 52232104534087) (lf 52232104534087)) (node (lf 16577880275) (lf 693631315811188748) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 9371765728147973521432) (lf 13557334090) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 7896161326730020814902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319253) (lf 945849391041364010) (lf 134704470319253) (lf 134704470319253)) (node (lf 139105067032763) (lf 7305604285601620901902) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 105014032031895) (lf 9297978754052024352796) (lf 9076599818465178959914) (lf 105014032031895)) (node (lf 8389107765) (lf 9371927891819419615318) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 134154512769106) (lf 67626341195803) (lf 67626341195803)) (node (lf 3375389) (lf 11007066132) (lf 3375389) (lf 3375389))) (node (node (lf 26941055131661) (lf 9371765731446508404766) (lf 15839346762) (lf 26941055131661)) (node (lf 47284235075655) (lf 747686058359308302) (lf 47284235075655) (lf 47284235075655)) (node (lf 17114587351) (lf 11006967816) (lf 17114587351) (lf 17114587351)) (node (lf 3375485) (lf 1107975678353915926) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 21991843299337) (lf 7526956208386795044880) (lf 1098976175680012310) (lf 21991843299337)) (node (lf 8707709976289488437388) (lf 8855364983772758523934) (lf 16510713974) (lf 8707709976289488437388)) (node (lf 114912455614601) (lf 1125988427059118094) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105565) (lf 9224173752363426136072) (lf 2105565) (lf 2105565))) (node (node (lf 6493974569610265067656) (lf 9372080975723843518480) (lf 137449289236506) (lf 6493974569610265067656)) (node (lf 134702591025331) (lf 7896044228741662457902) (lf 134702591025331) (lf 134702591025331)) (node (lf 999913480378695822) (lf 93469495533610) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 66528440148023) (lf 93467883945996) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50029859676187) (lf 9371909843336049639448) (lf 135250937036910) (lf 50029859676187)) (node (lf 16711622825) (lf 9298122885732774887482) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038389123694614) (lf 97867340300338) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664527037) (lf 91268994875406) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11611218085) (lf 9298086840443081441308) (lf 1107978974741250090) (lf 11611218085)) (node (lf 4228309023) (lf 891801246032773128) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 141303753916526) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506491) (lf 801722104914788372) (lf 3506491) (lf 3506491)))) (node (node (node (lf 42333143965709) (lf 9371648630159615164432) (lf 129752439308310) (lf 42333143965709)) (node (lf 105015105872015) (lf 9372026940224896368670) (lf 105015105872015) (lf 105015105872015)) (node (lf 13826097355) (lf 88520619048980) (lf 13826097355) (lf 13826097355)) (node (lf 132507057627309) (lf 1126034056389017608) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108525703317) (lf 7379409281792660979736) (lf 1107976778805067814) (lf 117108525703317)) (node (lf 31339772796967) (lf 7896161322331974303790) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948557) (lf 137449960644730) (lf 16174948557) (lf 16174948557)) (node (lf 140204310323383) (lf 9076743917160580661260) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15944730714125) (lf 9297870667660967264284) (lf 801732000519438374) (lf 15944730714125)) (node (lf 103916399648939) (lf 9371909869724328706120) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002144061472918) (lf 108862456578118) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153061709118423230) (lf 15838855182) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 126455515512999) (lf 9372080982320913285148) (lf 137450899849266) (lf 126455515512999)) (node (lf 516145) (lf 1157509776025010188) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 630578722004631560) (lf 8389369933) (lf 8389369933)) (node (lf 3424599) (lf 15838904340) (lf 3424599) (lf 3424599)))) (node (node (node (lf 25840603766799) (lf 9297915697060171284496) (lf 1125990077131866138) (lf 25840603766799)) (node (lf 7583703081) (lf 8855337967672552390696) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629901) (lf 1157540563022135318) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577380161132323012656) (lf 9076464693983683182604) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 47282624069655) (lf 7527046284777389129752) (lf 129754318798898) (lf 47282624069655)) (node (lf 105015642841239) (lf 7896044233139708969014) (lf 105015642841239) (lf 105015642841239)) (node (lf 133055538430163) (lf 141298385141798) (lf 133055538430163) (lf 133055538430163)) (node (lf 9445854497302812229816) (lf 6272568603073497448462) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 17044242358287) (lf 7600842270470639566876) (lf 16375922726) (lf 17044242358287)) (node (lf 7010609527555859234970) (lf 9371927887421373104206) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564368585) (lf 141300801060938) (lf 14564368585) (lf 14564368585)) (node (lf 3383707) (lf 82473304375316) (lf 3383707) (lf 3383707))) (node (node (lf 1400875) (lf 9297942726354516951070) (lf 15839313990) (lf 1400875)) (node (lf 1515681) (lf 88520082178060) (lf 1515681) (lf 1515681)) (node (lf 6376087583) (lf 7453160220494521352200) (lf 6376087583) (lf 6376087583)) (node (lf 3441009) (lf 1098962981540282390) (lf 3441009) (lf 3441009)))) (node (node (node (lf 113261375897743) (lf 9371783738148436525072) (lf 1062947378929483802) (lf 113261375897743)) (node (lf 3892740147) (lf 7527055302971760164908) (lf 3892740147) (lf 3892740147)) (node (lf 61029271330887) (lf 909815645750247450) (lf 61029271330887) (lf 61029271330887)) (node (lf 16309182643) (lf 891802895568650252) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054252200188107210760) (lf 7896107267041817853976) (lf 1107996570014367818) (lf 84628054252200188107210760)) (node (lf 3825655833) (lf 8855401025763917086774) (lf 3825655833) (lf 3825655833)) (node (lf 990910679573217428) (lf 93469293789226) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1144052860663513274) (lf 1098962981003411470) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 122606218043535) (lf 7822257242551085383708) (lf 1098987172138631210) (lf 122606218043535)) (node (lf 12685107381) (lf 9372026973210245202010) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 1157562557281550418) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490077) (lf 1125990076729212948) (lf 3490077) (lf 3490077))) (node (node (lf 97318390292621) (lf 8043618172535514284062) (lf 137452510462026) (lf 97318390292621)) (node (lf 5772001351) (lf 1157522970298957838) (lf 5772001351) (lf 5772001351)) (node (lf 17114587295) (lf 1107975677414391816) (lf 17114587295) (lf 17114587295)) (node (lf 3473789) (lf 91269531746326) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 1220745) (lf 3408255) (lf 6567806584643981230102) (lf 1220745)) (node (lf 103915460059277) (lf 7600959365160463040542) (lf 14093762642) (lf 103915460059277)) (node (lf 1035945575865450695) (lf 945844441963970574) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 729169) (lf 747672312316477448) (lf 729169) (lf 729169))) (node (node (lf 26939175854089) (lf 9298059812248247402512) (lf 7748524308352129875994) (lf 26939175854089)) (node (lf 102266796671155) (lf 9371927868729675431980) (lf 102266796671155) (lf 102266796671155)) (node (lf 114912858300615) (lf 17248239642) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028021) (lf 134151425589260) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 101715094462601) (lf 7822347312344609701912) (lf 1108000968060878930) (lf 101715094462601)) (node (lf 3825541145) (lf 9372026953419035902006) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 1157562554597195818) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 909817294212382734) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843072142) (lf 9297996768450533867548) (lf 115460130095146) (lf 8191210140627843072142)) (node (lf 12685058205) (lf 88520619204628) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439131) (lf 1056878) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522847) (lf 9224119715764967358484) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13490069641) (lf 9297843639466133225488) (lf 111060741341206) (lf 13490069641)) (node (lf 25841409253391) (lf 8855392005370522796062) (lf 16510779510) (lf 25841409253391)) (node (lf 118760746303624) (lf 747686058761961492) (lf 118760746303624) (lf 118760746303624)) (node (lf 2105553) (lf 1098989368880218120) (lf 2105553) (lf 2105553))) (node (node (lf 1220629) (lf 6862891440528599253016) (lf 1125984577426145306) (lf 1220629)) (node (lf 134702322573461) (lf 7822320302841473335342) (lf 134702322573461) (lf 134702322573461)) (node (lf 7583965263) (lf 111061681578058) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672243) (lf 97865930522636) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 49481915793435) (lf 6420178592157042720796) (lf 6567806593440074252326) (lf 49481915793435)) (node (lf 67624059232283) (lf 9371927876426256826426) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441649815) (lf 1125997774183022642) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 9224137726864941989902) (lf 2089087) (lf 2089087))) (node (node (lf 30239724216359) (lf 9371900838335818137628) (lf 9224263847445717893170) (lf 30239724216359)) (node (lf 12819325111) (lf 88519813742600) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 1157562559697469558) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3506497) (lf 108861583835156) (lf 3506497) (lf 3506497)))) (node (node (node (lf 41784394776589) (lf 7600770206279531741200) (lf 9224480004834669281302) (lf 41784394776589)) (node (lf 855780697969049742) (lf 9371729708147047514152) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5167996941) (lf 1125988427461771284) (lf 5167996941) (lf 5167996941)) (node (lf 138554371571884) (lf 7748272099076415275020) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 14295474325) (lf 8043492068447412797464) (lf 945849391242690602) (lf 14295474325)) (node (lf 65424633258023) (lf 9298122879135705120814) (lf 65424633258023) (lf 65424633258023)) (node (lf 8855378520966094717072) (lf 1157522971909570598) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9372063017957968232630) (lf 137448349712396) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 51129237020685) (lf 7895963154052764991516) (lf 108862791794726) (lf 51129237020685)) (node (lf 138001394393243) (lf 9371927886321861476428) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401625) (lf 1157560357452955718) (lf 5973401625) (lf 5973401625)) (node (lf 1056889) (lf 1108015260235644942) (lf 1056889) (lf 1056889))) (node (node (lf 31338833174537) (lf 9297915704756752678942) (lf 1107983372787761202) (lf 31338833174537)) (node (lf 96718788214909369626001440) (lf 801729253753634828) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 78074452492296) (lf 14832853149) (lf 14832853149)) (node (lf 3440987) (lf 1108015260638298132) (lf 3440987) (lf 3440987)))) (node (node (node (lf 42882966880271) (lf 7600842263873569800208) (lf 747682207921127450) (lf 42882966880271)) (node (lf 16174686383) (lf 9371873823335123632168) (lf 16174686383) (lf 16174686383)) (node (lf 1062970472097464460) (lf 1107974029086474262) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140753663295664) (lf 82472767504396) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 118209782210711) (lf 7895990173451506008088) (lf 945864784405479494) (lf 118209782210711)) (node (lf 105015642742935) (lf 9371846809433940754486) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820755) (lf 1125991177113255974) (lf 6241820755) (lf 6241820755)) (node (lf 69827377979451) (lf 82472901722126) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52231030431771) (lf 6862999529118679597084) (lf 1107976775717994534) (lf 52231030431771)) (node (lf 9224227823600260169882) (lf 8855401042256591503444) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711884953) (lf 1126010968322555978) (lf 16711884953) (lf 16711884953)) (node (lf 3522833) (lf 6567734525950431543316) (lf 3522833) (lf 3522833))) (node (node (lf 102816082665643) (lf 7379517371482252951582) (lf 1126029662503256134) (lf 102816082665643)) (node (lf 9445588753034933305504) (lf 1157560353560641548) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 84671522357256) (lf 6375989279) (lf 6375989279)) (node (lf 3375481) (lf 891802896239738902) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1351829) (lf 3539327) (lf 765694407407386646) (lf 1351829)) (node (lf 130304007577741) (lf 8855337962174994251806) (lf 134154512351314) (lf 130304007577741)) (node (lf 126458200178887) (lf 129753177767950) (lf 126458200178887) (lf 126458200178887)) (node (lf 1827037) (lf 7453250292487068925960) (lf 1827037) (lf 1827037))) (node (node (lf 44533509398537) (lf 8043708236831480463376) (lf 111061009776666) (lf 44533509398537)) (node (lf 1482805) (lf 7600878309163263246382) (lf 1482805) (lf 1482805)) (node (lf 113813078204559) (lf 134151224377370) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982863540) (lf 91268860657676) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 6789122479188201341064) (lf 9371873814539030609944) (lf 1999012) (lf 6789122479188201341064)) (node (lf 12416639145) (lf 7896134307331279798330) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003847) (lf 945853783786012705) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025499227422780) (lf 90169483837454) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270361) (lf 7896107269240841109532) (lf 16375955498) (lf 270361)) (node (lf 16980091037) (lf 1157506477221642248) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066955) (lf 16510099574) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391789) (lf 1062942980480253972) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92919001391241) (lf 6420169578360718196752) (lf 1098993767866318870) (lf 92919001391241)) (node (lf 61026049777679) (lf 9298122870339612098590) (lf 135255768875118) (lf 61026049777679)) (node (lf 50033081294923) (lf 801729254290505748) (lf 50033081294923) (lf 50033081294923)) (node (lf 1982694) (lf 9127706632) (lf 1982694) (lf 1982694))) (node (node (lf 46732801187861) (lf 7822122132363240767512) (lf 891803996690890790) (lf 46732801187861)) (node (lf 134702859460757) (lf 9371864819434403758126) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436416017) (lf 115459727827026) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672183) (lf 1098987170125365260) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120409073901723) (lf 7526983236581629083676) (lf 1062942981688213542) (lf 120409073901723)) (node (lf 67624193450011) (lf 7822347338732888768584) (lf 67624193450011) (lf 67624193450011)) (node (lf 118211661586583) (lf 1157536168196784198) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138711704186097745982) (lf 108861181181966) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3624255527) (lf 8855419025868775440412) (lf 945853785665323058) (lf 3624255527)) (node (lf 12819292335) (lf 1157560353292206088) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 5682227753418909384712) (lf 6241869909) (lf 6241869909)) (node (lf 3391821) (lf 9224263830953043476500) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112711552868493) (lf 9297870661063897497616) (lf 891802896508174362) (lf 112711552868493)) (node (lf 3288719401) (lf 9371765736944066543656) (lf 3288719401) (lf 3288719401)) (node (lf 12249052440094493458444) (lf 765700457405693974) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129856700463) (lf 5534689831825006821388) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1237015) (lf 6420223625954293252120) (lf 134151828439082) (lf 1237015)) (node (lf 101717107957927) (lf 9372026949020989390894) (lf 101717107957927) (lf 101717107957927)) (node (lf 6040485971) (lf 1157536166049300518) (lf 6040485971) (lf 6040485971)) (node (lf 2039929) (lf 6272559595874242691086) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186389) (lf 6862963500321660567580) (lf 111061815083046) (lf 103914386186389)) (node (lf 105015911211163) (lf 8855401038958056620110) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 1157540566511796298) (lf 8120901705) (lf 8120901705)) (node (lf 2105593) (lf 1126034056791670798) (lf 2105593) (lf 2105593))) (node (node (lf 101716168335525) (lf 9371720695450234617886) (lf 111063962566726) (lf 101716168335525)) (node (lf 1564833) (lf 945844441829752844) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 6567707497755597504520) (lf 16980353229) (lf 16980353229)) (node (lf 3440993) (lf 1126034057194323988) (lf 3440993) (lf 3440993)))) (node (node (node (lf 113810124972175) (lf 9371729694952907980816) (lf 7305676349792728727578) (lf 113810124972175)) (node (lf 11879653521) (lf 8855401018067335692328) (lf 11879653521) (lf 11879653521)) (node (lf 61028331806791) (lf 141298251284506) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662547) (lf 6272586616372495335436) (lf 16443662547) (lf 16443662547))) (node (node (lf 117659959230615) (lf 7822239225953552613400) (lf 1107994370991112262) (lf 117659959230615)) (node (lf 7010591510958326464662) (lf 9150512902146787754038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771155) (lf 891806195512819754) (lf 134704738771155) (lf 134704738771155)) (node (lf 68177976049722) (lf 9076473702282449567758) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 86441664369572614550798350) (lf 7822239228152575868956) (lf 97867943788586) (lf 86441664369572614550798350)) (node (lf 8389107771) (lf 9372026969911710318676) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278171) (lf 17248698450) (lf 51133398278171) (lf 51133398278171)) (node (lf 3473689) (lf 747687708029403156) (lf 3473689) (lf 3473689))) (node (node (lf 12483657899) (lf 8043600158137004769310) (lf 9224480031222948347974) (lf 12483657899)) (node (lf 5637767240) (lf 725164211931660302) (lf 5637767240) (lf 5637767240)) (node (lf 17114587355) (lf 801730902752641032) (lf 17114587355) (lf 17114587355)) (node (lf 3473785) (lf 129753379160086) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 40133852274697) (lf 6715299469142098378768) (lf 97866601611286) (lf 40133852274697)) (node (lf 6936768500368374268044) (lf 7822347315643144585246) (lf 9224480037820018114642) (lf 6936768500368374268044)) (node (lf 5436416009) (lf 141303619895310) (lf 5436416009) (lf 5436416009)) (node (lf 1826977) (lf 9224137723566407106568) (lf 1826977) (lf 1826977))) (node (node (lf 97316511015053) (lf 9298122862643030704144) (lf 10335666202) (lf 97316511015053)) (node (lf 11363464596172608782356) (lf 9297978763947629002798) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8191291231262545068174) (lf 1157562553523453978) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 6567806579146423091212) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161560200) (lf 9371900836136794882072) (lf 135255769251958) (lf 7969822190145161560200)) (node (lf 12416622745) (lf 9371873833230728282170) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 11946696754) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067245757) (lf 7305658328797149446158) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319065) (lf 8043699236229295472668) (lf 1108015262114693162) (lf 1319065)) (node (lf 4228341791) (lf 747686057956655112) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 17248911470) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424567) (lf 7453286327881157722132) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900812294652559497) (lf 7600761199080276983824) (lf 16375791638) (lf 900812294652559497)) (node (lf 105015105904807) (lf 9298140884738121613342) (lf 1126035163148402806) (lf 105015105904807)) (node (lf 120410416455883) (lf 10805739540) (lf 120410416455883) (lf 120410416455883)) (node (lf 135255433986214) (lf 129751499784200) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 46182978256917) (lf 6198817661073102192664) (lf 129753513492518) (lf 46182978256917)) (node (lf 9002857885867424759956) (lf 9150512897748741242926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174948559) (lf 17248911524) (lf 16174948559) (lf 16174948559)) (node (lf 140204310421719) (lf 1098989369148653580) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 119859250954395) (lf 8043492070646436053020) (lf 7305712385186817523750) (lf 119859250954395)) (node (lf 67623924883483) (lf 9298113886230101524552) (lf 67623924883483) (lf 67623924883483)) (node (lf 8191327264458147414166) (lf 13288874054) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153061709118619870) (lf 115458251046926) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 127005875364007) (lf 9298239962830412316700) (lf 11946278962) (lf 127005875364007)) (node (lf 17114325167) (lf 1157506477490077708) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 7453115184498247565320) (lf 6241820749) (lf 6241820749)) (node (lf 3424597) (lf 9224281845351552991252) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112711552966797) (lf 7600815242275805528080) (lf 90170289143834) (lf 112711552966797)) (node (lf 3288702993) (lf 7600959370658021179432) (lf 3288702993) (lf 3288702993)) (node (lf 121509793849485) (lf 1157533965952270358) (lf 121509793849485) (lf 121509793849485)) (node (lf 69276682272814) (lf 7453151215494289850380) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 47832447049751) (lf 7895963151853741735960) (lf 909824992270172210) (lf 47832447049751)) (node (lf 135802102669479) (lf 8043618184630142189620) (lf 135802102669479) (lf 135802102669479)) (node (lf 1089990970954121427) (lf 17248337958) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905775554777) (lf 9224038647673139658766) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8117414157133615939724) (lf 6715398554930970476572) (lf 945847188595556390) (lf 8117414157133615939724)) (node (lf 138001260109995) (lf 8855419053356566134862) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564384969) (lf 129755929124938) (lf 14564384969) (lf 14564384969)) (node (lf 3482023) (lf 7305586274501646270484) (lf 3482023) (lf 3482023))) (node (node (lf 828759099802173604) (lf 7822203200455068467230) (lf 1062964974068580422) (lf 828759099802173604)) (node (lf 1548449) (lf 17248124940) (lf 1548449) (lf 1548449)) (node (lf 6376087639) (lf 9224038644374604775432) (lf 6376087639) (lf 6376087639)) (node (lf 3539297) (lf 6272586621870053474326) (lf 3539297) (lf 3539297)))) (node (node (node (lf 113260302041231) (lf 9371765723749927010320) (lf 9076563780872066908186) (lf 113260302041231)) (node (lf 1466419) (lf 9372026945722454507560) (lf 1466419) (lf 1466419)) (node (lf 61028197556295) (lf 801729254693158938) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 9224065668171392303116) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 8043618169236979400728) (lf 129755929411658) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 9298113876334496874550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771093) (lf 11409825834) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204578660539) (lf 7453178238191565750286) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 122606218076311) (lf 9371765730346996776988) (lf 7453376411968333201450) (lf 122606218076311)) (node (lf 4094009373) (lf 9298239994716249522262) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 1108000967859552338) (lf 67626072694859) (lf 67626072694859)) (node (lf 3391773) (lf 90169886490644) (lf 3391773) (lf 3391773))) (node (node (lf 33538124898317) (lf 7527109338470707314718) (lf 13556891722) (lf 33538124898317)) (node (lf 47284235075655) (lf 1157516373229092878) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967038111) (lf 129753379045384) (lf 14967038111) (lf 14967038111)) (node (lf 3391869) (lf 1125990076863430678) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 39585103085577) (lf 7600743184681767469072) (lf 9076599807470062682134) (lf 39585103085577)) (node (lf 1433647) (lf 9298086841542593069086) (lf 16779149434) (lf 1433647)) (node (lf 119310502125705) (lf 1157562552718147598) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810593) (lf 108860778528776) (lf 1810593) (lf 1810593))) (node (node (lf 7674566190327676371080) (lf 5829873772398985314328) (lf 134156257542170) (lf 7674566190327676371080)) (node (lf 103915996995749) (lf 8043618181331607306286) (lf 103915996995749) (lf 103915996995749)) (node (lf 999912930287337614) (lf 97867541135393) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 69826975031351) (lf 765688909849247756) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738724379) (lf 9298239960631389061144) (lf 137449960325230) (lf 50031738724379)) (node (lf 16711622809) (lf 9371909862027747311674) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748167) (lf 141299190448178) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513900345131196) (lf 747675610851360782) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12148088997) (lf 9371873816738053865500) (lf 1125993373519167530) (lf 12148088997)) (node (lf 8523341879) (lf 945844441561317384) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 137449758998638) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375425) (lf 1098976175545794580) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217707533) (lf 6346391609265000529936) (lf 1108015260772515862) (lf 42334217707533)) (node (lf 7010555477762724118670) (lf 9372080983420424912926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14631403723) (lf 134151224328212) (lf 14631403723) (lf 14631403723)) (node (lf 139104127393965) (lf 5460875833932270125068) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12147957909) (lf 7526983234382605828120) (lf 1125991177314582566) (lf 12147957909)) (node (lf 65424767508531) (lf 9298113871936450363438) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027432081) (lf 141304022728826) (lf 14027432081) (lf 14027432081)) (node (lf 140204310192311) (lf 15838838796) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 33537051025429) (lf 9371657643955939688476) (lf 9076599816266155704358) (lf 33537051025429)) (node (lf 103916399648923) (lf 9298239987019668127816) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798001593970114710) (lf 141300532625478) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153061708849987774) (lf 9530359822) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 126456052383911) (lf 6715371534432717832222) (lf 129754318356530) (lf 126456052383911)) (node (lf 1056829) (lf 90170759151628) (lf 1056829) (lf 1056829)) (node (lf 8389369885) (lf 1098955284019249160) (lf 8389369885) (lf 8389369885)) (node (lf 3473751) (lf 9933013012) (lf 3473751) (lf 3473751)))) (node (node (node (lf 43432789811215) (lf 6420241635954756255760) (lf 6272640667264605274138) (lf 43432789811215)) (node (lf 7583703057) (lf 9298059825442386935848) (lf 7583703057) (lf 7583703057)) (node (lf 1062970472298815690) (lf 10805755926) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1657395039200477232) (lf 9224038646573628030988) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 47282624118807) (lf 7895981166252251250712) (lf 134152365310002) (lf 47282624118807)) (node (lf 135802505322675) (lf 8043618185729653817398) (lf 135802505322675) (lf 135802505322675)) (node (lf 133055538446547) (lf 134151559979046) (lf 133055538446547) (lf 133055538446547)) (node (lf 1153058410315055288) (lf 6567716508253387145230) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 34636696870935) (lf 7822203199355556839452) (lf 135251071254566) (lf 34636696870935)) (node (lf 9224227824150620029098) (lf 9298239990318203011150) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885013) (lf 134153975898186) (lf 16711885013) (lf 16711885013)) (node (lf 3375377) (lf 675621315348185108) (lf 3375377) (lf 3375377))) (node (node (lf 32438747504683) (lf 9371729702649489375262) (lf 13288456262) (lf 32438747504683)) (node (lf 2105529) (lf 141296640311308) (lf 2105529) (lf 2105529)) (node (lf 6376054863) (lf 82472499068936) (lf 6376054863) (lf 6376054863)) (node (lf 3457393) (lf 9224065673668950442006) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1187857) (lf 7600959357463881646096) (lf 801725403449671706) (lf 1187857)) (node (lf 3892756531) (lf 8043618180232095678508) (lf 3892756531) (lf 3892756531)) (node (lf 52232104501263) (lf 1157536165243994138) (lf 52232104501263) (lf 52232104501263)) (node (lf 9224480056519836713138) (lf 945846091097194508) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84628054252200188107194376) (lf 8855337958876459368472) (lf 1126010968523882570) (lf 84628054252200188107194376)) (node (lf 8120639543) (lf 9298122883533751631926) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406036) (lf 141298653577258) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372081034555501002938) (lf 9224065669270903930894) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 7010483411371519295630) (lf 7896044218846057807900) (lf 9224263843047671382058) (lf 7010483411371519295630)) (node (lf 12685107373) (lf 9372063014101892137072) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 1933473) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3359007) (lf 6272640663966070390804) (lf 3359007) (lf 3359007))) (node (node (lf 130304007577771) (lf 8855274911780210950174) (lf 134153975480394) (lf 130304007577771)) (node (lf 118211393167559) (lf 891801246435426318) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 1125990075923906568) (lf 778329) (lf 778329)) (node (lf 3506557) (lf 1062940781591183382) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 1351817) (lf 3441023) (lf 7748398205363540017174) (lf 1351817)) (node (lf 130304812884139) (lf 7822320294045380313118) (lf 16376283218) (lf 130304812884139)) (node (lf 117661570236615) (lf 1157540562485264398) (lf 117661570236615) (lf 117661570236615)) (node (lf 1056857) (lf 9224119709167897591816) (lf 1056857) (lf 1056857))) (node (node (lf 44531361898505) (lf 7600977371862391160848) (lf 108861986488346) (lf 44531361898505)) (node (lf 133053122248883) (lf 9372026947921477763116) (lf 133053122248883) (lf 133053122248883)) (node (lf 114912858300559) (lf 129753177866266) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641074869) (lf 1107975677682827276) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119307280507017) (lf 7896134288639582126104) (lf 1126015366570393682) (lf 119307280507017)) (node (lf 8120639529) (lf 9372062982216054931510) (lf 8120639529) (lf 8120639529)) (node (lf 48934106587207) (lf 891810593559330866) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727731888189) (lf 945846091231412238) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1318945) (lf 9371783744745506291740) (lf 1098993769208496170) (lf 1318945)) (node (lf 16980091061) (lf 111061479989322) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139083) (lf 2105454) (lf 138003542139083) (lf 138003542139083)) (node (lf 3375401) (lf 7305676346494193844244) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11342651529) (lf 9371630615761105649680) (lf 9076707893861119770646) (lf 11342651529)) (node (lf 61026049810471) (lf 9298113863140357341214) (lf 16779214970) (lf 61026049810471)) (node (lf 972891882211819656) (lf 1157516373631746068) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1712289) (lf 9224281838754483224584) (lf 1712289) (lf 1712289))) (node (node (lf 29139004497941) (lf 7379400274593406222360) (lf 1108019659087462426) (lf 29139004497941)) (node (lf 134702591025317) (lf 8855337970971087274030) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465169) (lf 141300801503306) (lf 5436465169) (lf 5436465169)) (node (lf 136905775538391) (lf 9076599801972504543244) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 49481915809819) (lf 6641539521041959993372) (lf 7305676356389798494246) (lf 49481915809819)) (node (lf 34638576115755) (lf 9372026955618059157562) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976631495) (lf 1125997772035538994) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243729007) (lf 97866064740366) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 29689901285415) (lf 8855401011470265925660) (lf 111062620389426) (lf 29689901285415)) (node (lf 12819325103) (lf 141296371875848) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 5239505895649074839560) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522881) (lf 1062958373643272212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10537279629) (lf 7822131135164449013776) (lf 747687708432056346) (lf 10537279629)) (node (lf 855780147877691534) (lf 7822239234749645635624) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132458688525) (lf 1125981279361122324) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399170220) (lf 78074720927756) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 117110136348821) (lf 8855148807692109463576) (lf 11409850410) (lf 117110136348821)) (node (lf 65424633258007) (lf 9371909855430677545006) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728595) (lf 891803996489564198) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 129751768219660) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280084) (lf 8043537106642709839900) (lf 1062958374851231782) (lf 85837127663781805736280084)) (node (lf 105015911276715) (lf 7896161339924160348238) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 1126008769299300422) (lf 5973385289) (lf 5973385289)) (node (lf 1056881) (lf 1126029658745159694) (lf 1056881) (lf 1056881))) (node (node (lf 10920724719606218145800) (lf 6862963501421172195358) (lf 1125997771565678642) (lf 10920724719606218145800)) (node (lf 1564861) (lf 891801246301208588) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1098956383530893320) (lf 14832804045) (lf 14832804045)) (node (lf 3539291) (lf 1107966880113344532) (lf 3539291) (lf 3539291)))) (node (node (node (lf 42884040622095) (lf 7822203192758487072784) (lf 1098969578878582810) (lf 42884040622095)) (node (lf 11879686313) (lf 7896161319033439420456) (lf 11879686313) (lf 11879686313)) (node (lf 1062970472298815628) (lf 1157560354231730198) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1153054011597390000) (lf 675616917301673996) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 100066162573463) (lf 8855220865286147522584) (lf 13288898630) (lf 100066162573463)) (node (lf 135802505322663) (lf 7822347328837284118582) (lf 135802505322663) (lf 135802505322663)) (node (lf 51132995624981) (lf 1157562554328760358) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727731871803) (lf 1062931984961159182) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86440483642843358226989070) (lf 8043591149838238384156) (lf 1125991174495911974) (lf 86440483642843358226989070)) (node (lf 4094124085) (lf 9298122900026426048596) (lf 4094124085) (lf 4094124085)) (node (lf 9150562459341049888920) (lf 1126010966175072330) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3375385) (lf 7305604288900155785236) (lf 3375385) (lf 3375385))) (node (node (lf 102266259734699) (lf 7600878300367170224158) (lf 134153707044934) (lf 102266259734699)) (node (lf 630857) (lf 1125988426924900364) (lf 630857) (lf 630857)) (node (lf 8523603999) (lf 9224065665972369047560) (lf 8523603999) (lf 8523603999)) (node (lf 3408249) (lf 909817294749253654) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 90169886736520) (lf 5756068777307456864272) (lf 1098971777633435670) (lf 90169886736520)) (node (lf 130304812884133) (lf 9298059819944828796958) (lf 1108000964973805650) (lf 130304812884133)) (node (lf 1646665) (lf 88520216395790) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 93467615510536) (lf 1827033) (lf 1827033))) (node (node (lf 82209907429036952849072140) (lf 9371873810140984098832) (lf 115459056353306) (lf 82209907429036952849072140)) (node (lf 31339638579221) (lf 7822239238048180518958) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609439694991) (lf 141303619993626) (lf 122609439694991) (lf 122609439694991)) (node (lf 1117027414004367540) (lf 1062940780920094732) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7969714099905612644488) (lf 7896161310237346398232) (lf 16510124150) (lf 7969714099905612644488)) (node (lf 12416639129) (lf 8043708259921224646714) (lf 12416639129) (lf 12416639129)) (node (lf 47834326425623) (lf 945853789087875122) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020102025499227422780) (lf 134151425605646) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270353) (lf 8855337961075482624028) (lf 135251339690026) (lf 270353)) (node (lf 9298010295745849426076) (lf 725162012505718792) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003676356819) (lf 17248993398) (lf 138003676356819) (lf 138003676356819)) (node (lf 3391797) (lf 765693307895758868) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110511187435657) (lf 6641530507245635469328) (lf 9224317875248083648534) (lf 110511187435657)) (node (lf 97318524510375) (lf 9371909846634584522782) (lf 1126035162611531894) (lf 97318524510375)) (node (lf 5235114059) (lf 891801246838079508) (lf 5235114059) (lf 5235114059)) (node (lf 16577781959) (lf 16375676936) (lf 16577781959) (lf 16577781959))) (node (node (lf 28589181566997) (lf 7895909108658213191704) (lf 909818395200405542) (lf 28589181566997)) (node (lf 134702322458773) (lf 7822347324439237607470) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583965201) (lf 1343649) (lf 7583965201) (lf 7583965201)) (node (lf 136905775440087) (lf 111060070252556) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 102265185861787) (lf 7600770212876601507868) (lf 765703203500408870) (lf 102265185861787)) (node (lf 32439015923739) (lf 8855365006862502707272) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116164759) (lf 945864784204152902) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711701987074490430) (lf 1062958373240619022) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 100617059377319) (lf 9150566931048665137180) (lf 1098993769745367090) (lf 100617059377319)) (node (lf 12819292319) (lf 1125988426656464904) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 6124949611188743929864) (lf 6241869901) (lf 6241869901)) (node (lf 3359055) (lf 7748542319452104507412) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11611119757) (lf 6420223621556246741008) (lf 909817295017689114) (lf 11611119757)) (node (lf 3288719377) (lf 7379535391378320605224) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323595) (lf 801729254424723478) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438094895) (lf 5682263784414951669772) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 30238650343447) (lf 6715371531134182948888) (lf 1107978977828323370) (lf 30238650343447)) (node (lf 101717107957911) (lf 9372062977818008420398) (lf 101717107957911) (lf 101717107957911)) (node (lf 6040502355) (lf 945847192018108454) (lf 6040502355) (lf 6040502355)) (node (lf 13872528070710259286072) (lf 7305577264003856629774) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 121506572230805) (lf 7895981168451274506268) (lf 909818391576526886) (lf 121506572230805)) (node (lf 138001528610987) (lf 9150548944137946316878) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 13557309514) (lf 5973286937) (lf 5973286937)) (node (lf 2105585) (lf 9224480000436622770190) (lf 2105585) (lf 2105585))) (node (node (lf 92919941079177) (lf 6862972508620426952734) (lf 1062960576022003782) (lf 92919941079177)) (node (lf 2105535) (lf 945832896219463692) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 7453151213295266594824) (lf 14832738461) (lf 14832738461)) (node (lf 3473761) (lf 9224480003735157653524) (lf 3473761) (lf 3473761)))) (node (node (node (lf 113811198713999) (lf 7822239221555506102288) (lf 93468823470106) (lf 113811198713999)) (node (lf 16174686377) (lf 9298122875837170237480) (lf 16174686377) (lf 16174686377)) (node (lf 44535523106831) (lf 747686059164614682) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662515) (lf 6567734521552385032204) (lf 16443662515) (lf 16443662515))) (node (node (lf 117659959279767) (lf 7896026202248525037592) (lf 1126008769500627014) (lf 117659959279767)) (node (lf 9076653869361651925158) (lf 9298086854736732602422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530389) (lf 1157533967294447658) (lf 119311307530389) (lf 119311307530389)) (node (lf 69277487677498) (lf 9224047654872394416142) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 86441664369572614550765582) (lf 7896026204447548293148) (lf 1062947380003225642) (lf 86441664369572614550765582)) (node (lf 4094074925) (lf 9372081013107238862932) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978075) (lf 129756466258002) (lf 67626206978075) (lf 67626206978075)) (node (lf 3490073) (lf 801730903557947412) (lf 3490073) (lf 3490073))) (node (node (lf 12483674283) (lf 8855256897381701435422) (lf 115462277578826) (lf 12483674283)) (node (lf 1630279) (lf 1157509776159227918) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 909817293809729544) (lf 14967070879) (lf 14967070879)) (node (lf 3506553) (lf 90170020708374) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 40134926016521) (lf 6862873421732043227152) (lf 1062947378661048342) (lf 40134926016521)) (node (lf 8707709976289488486564) (lf 7896134291938117009438) (lf 1933422) (lf 8707709976289488486564)) (node (lf 5973286921) (lf 1107974028549603342) (lf 5973286921) (lf 5973286921)) (node (lf 1810649) (lf 7453286321284087955464) (lf 1810649) (lf 1810649))) (node (node (lf 114908697059469) (lf 9298239956233342550032) (lf 16375824410) (lf 114908697059469)) (node (lf 1387141674337476628) (lf 9371765740242601426990) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 936862535504150670) (lf 91270471270433) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 69827109511255) (lf 7305676342096147333132) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1269787) (lf 8855401009271242670104) (lf 137454792507514) (lf 1269787)) (node (lf 16711622837) (lf 8043735281518988918842) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151126) (lf 17248436274) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067180253) (lf 7453232281387094294542) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319057) (lf 7896134290838605381660) (lf 1126029660624207914) (lf 1319057)) (node (lf 8523341883) (lf 765700456466169864) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 141303754883190) (lf 138003676356763) (lf 138003676356763)) (node (lf 3522871) (lf 7748434233061047418900) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1155085) (lf 7822122127965194256400) (lf 135249997512726) (lf 1155085)) (node (lf 96218744414351) (lf 9371927861033094037534) (lf 96218744414351) (lf 96218744414351)) (node (lf 119860593524939) (lf 17248190484) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104396091597) (lf 1107960283043577864) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10537345173) (lf 6420178589958019465240) (lf 91270471860262) (lf 10537345173)) (node (lf 9002857885867424645268) (lf 9298086850338686091310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027448465) (lf 11007172718) (lf 14027448465) (lf 14027448465)) (node (lf 135805995245751) (lf 115458116829196) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119859250970779) (lf 8855148809891132719132) (lf 97867675353126) (lf 119859250970779)) (node (lf 94905178124558541550665754) (lf 8855401035659521736776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061571222) (lf 13288611910) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153061709118619838) (lf 1098993767329447950) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 100067236446375) (lf 9372026939125384740892) (lf 16376021042) (lf 100067236446375)) (node (lf 17114325151) (lf 1157507577001721868) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 76974940848136) (lf 8389369941) (lf 8389369941)) (node (lf 3539285) (lf 115458653700116) (lf 3539285) (lf 3539285)))) (node (node (node (lf 918828892453732493) (lf 7822176171160722800656) (lf 134151425703962) (lf 918828892453732493)) (node (lf 7583703085) (lf 7822320299542938452008) (lf 7583703085) (lf 7583703085)) (node (lf 130305886871693) (lf 909815645481811990) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 7748299120674179547148) (lf 1974385) (lf 1974385))) (node (node (lf 29688827412503) (lf 9297915701458217795608) (lf 945853789289201714) (lf 29688827412503)) (node (lf 135802102669463) (lf 9372026952319524274228) (lf 135802102669463) (lf 135802102669463)) (node (lf 119861130461395) (lf 129753513467942) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905775554745) (lf 5682272792713718054926) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8117414157133615890572) (lf 6862972507520915324956) (lf 15839051814) (lf 8117414157133615890572)) (node (lf 138001260109979) (lf 9150566958536455831630) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885015) (lf 141303083515978) (lf 16711885015) (lf 16711885015)) (node (lf 3514795) (lf 7453160227091591118868) (lf 3514795) (lf 3514795))) (node (node (lf 828759099802173576) (lf 8043564129339985739806) (lf 1098993771087544390) (lf 828759099802173576)) (node (lf 2105533) (lf 129753177751564) (lf 2105533) (lf 2105533)) (node (lf 6376087631) (lf 5682272789415183171592) (lf 6376087631) (lf 6376087631)) (node (lf 3375473) (lf 6567734527049943171094) (lf 3375473) (lf 3375473)))) (node (node (node (lf 113261375783055) (lf 7379535378184181071888) (lf 7305712378589747757082) (lf 113261375783055)) (node (lf 32439284441139) (lf 9372062974519473537064) (lf 32439284441139) (lf 32439284441139)) (node (lf 43435743043599) (lf 1157522971104264218) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 765702106002046988) (lf 16846315731) (lf 16846315731))) (node (node (lf 48929945329673) (lf 7600959361861928157208) (lf 111061681160266) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 9371900852629469298742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206549) (lf 17248370730) (lf 134705007206549) (lf 134705007206549)) (node (lf 138005018534075) (lf 84671925010446) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 122606218076303) (lf 7379535384781250838556) (lf 108863060230186) (lf 122606218076303)) (node (lf 8389107757) (lf 9372026971011221946454) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 1157560358258262098) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440925) (lf 134151425654804) (lf 3440925) (lf 3440925))) (node (node (lf 1351112876781576204) (lf 7822257243650597011486) (lf 16376217674) (lf 1351112876781576204)) (node (lf 5235081287) (lf 765700456868823054) (lf 5235081287) (lf 5235081287)) (node (lf 17114587343) (lf 90169081184264) (lf 17114587343) (lf 17114587343)) (node (lf 3416479) (lf 6272640665065582018582) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 39585103151113) (lf 7822104113566684741648) (lf 9224173760060007530518) (lf 39585103151113)) (node (lf 26941189349415) (lf 9371873817837565493278) (lf 1998958) (lf 26941189349415)) (node (lf 118761216090310) (lf 725164212334313492) (lf 118761216090310) (lf 118761216090310)) (node (lf 1777873) (lf 1098987169856929800) (lf 1777873) (lf 1777873))) (node (node (lf 7674638256168252850316) (lf 6198808653873847435288) (lf 1126029659550466074) (lf 7674638256168252850316)) (node (lf 134702859460787) (lf 9297996778346138517550) (lf 134702859460787) (lf 134702859460787)) (node (lf 1712209) (lf 97867542044722) (lf 1712209) (lf 1712209)) (node (lf 69277286588470) (lf 1098971776962347020) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 50031738740763) (lf 9372026936926361485336) (lf 135256306122870) (lf 50031738740763)) (node (lf 1531963) (lf 8855419042361449857082) (lf 1531963) (lf 1531963)) (node (lf 135804250415315) (lf 134152365285426) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445872513900345000124) (lf 9224119712466432475150) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12148121765) (lf 7896161312436369653788) (lf 1108019660161204266) (lf 12148121765)) (node (lf 4228243487) (lf 10805641224) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 141304022384750) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408193) (lf 9224173758960495902740) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42334217805837) (lf 6862900443329807499280) (lf 1107967979624972310) (lf 42334217805837)) (node (lf 855780697969082534) (lf 7379481348182792060968) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14631420107) (lf 141303619944468) (lf 14631420107) (lf 14631420107)) (node (lf 138554573168844) (lf 5534662810227242549260) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 14295441557) (lf 7600770210677578252312) (lf 801734203166572586) (lf 14295441557)) (node (lf 65424767508503) (lf 9371900848231422787630) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948553) (lf 765703206922960934) (lf 16174948553) (lf 16174948553)) (node (lf 135805189939383) (lf 9396142092) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 51129237069845) (lf 7379454319987958022172) (lf 9224173768856100552742) (lf 51129237069845)) (node (lf 138001394393267) (lf 9372026963314640552008) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777753) (lf 134153706717217) (lf 1777753) (lf 1777753)) (node (lf 2105473) (lf 16375726094) (lf 2105473) (lf 2105473))) (node (node (lf 126456052433063) (lf 7822176178857304195102) (lf 1108015262651564082) (lf 126456052433063)) (node (lf 466993) (lf 141298251169804) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 9224002615577585745928) (lf 14832853205) (lf 14832853205)) (node (lf 3490135) (lf 16375775252) (lf 3490135) (lf 3490135)))) (node (node (node (lf 43433863553039) (lf 7600833256674315042832) (lf 6567788572444494970906) (lf 43433863553039)) (node (lf 11879702701) (lf 7822347321140702724136) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769868) (lf 17248206870) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507057660081) (lf 738672811656265740) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615985504407) (lf 6715398552731947221016) (lf 1107983375874834482) (lf 100615985504407)) (node (lf 100617327796375) (lf 7822320307239519846454) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 1107976778603741222) (lf 1744981) (lf 1744981)) (node (lf 1153058410180837560) (lf 7305586271203111387150) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 52228882915351) (lf 7895990175650529263644) (lf 137450094542886) (lf 52228882915351)) (node (lf 9224227824150620029082) (lf 9372026966613175435342) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368537) (lf 134153975636042) (lf 14564368537) (lf 14564368537)) (node (lf 3440913) (lf 1098960782382776340) (lf 3440913) (lf 3440913))) (node (node (lf 3087368235) (lf 6862999530218191224862) (lf 16376184902) (lf 3087368235)) (node (lf 1450145) (lf 134151224262668) (lf 1450145) (lf 1450145)) (node (lf 8523604055) (lf 675614718278418440) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 747687708163620886) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9346855575561) (lf 7822320286348798918672) (lf 1098976175948447770) (lf 9346855575561)) (node (lf 102816619602099) (lf 9371783753541599313964) (lf 102816619602099) (lf 102816619602099)) (node (lf 61028197523471) (lf 945844442769276954) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576213) (lf 11007000588) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84122774184073) (lf 9298059816646293913624) (lf 14094205010) (lf 84122774184073)) (node (lf 3825639465) (lf 9371909859828724056118) (lf 3825639465) (lf 3825639465)) (node (lf 1098997070630109332) (lf 134151828414506) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1144052860663316666) (lf 747687707626749966) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8191075032088930599054) (lf 8043618171436002656284) (lf 111062083518506) (lf 8191075032088930599054)) (node (lf 12685107357) (lf 9372081028500401651824) (lf 12685107357) (lf 12685107357)) (node (lf 104576584816600607743361050) (lf 2105580) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3408159) (lf 7305658332095684329492) (lf 3408159) (lf 3408159))) (node (node (lf 103915460059301) (lf 9150422816960100646942) (lf 1107996566927294538) (lf 103915460059301)) (node (lf 127007486189767) (lf 1157533965415399438) (lf 127007486189767) (lf 127007486189767)) (node (lf 778321) (lf 6272640657369000624136) (lf 778321) (lf 778321)) (node (lf 3539325) (lf 747680008897871894) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 1220749) (lf 3473791) (lf 93468555034646) (lf 1220749)) (node (lf 130303739125901) (lf 7896107270340352737310) (lf 135254024044626) (lf 130303739125901)) (node (lf 126457663258823) (lf 10805690382) (lf 126457663258823) (lf 126457663258823)) (node (lf 729121) (lf 6567806576947399835656) (lf 729121) (lf 729121))) (node (node (lf 26939175837705) (lf 7822347307946563190800) (lf 1098987171064889370) (lf 26939175837705)) (node (lf 133053390684339) (lf 9372080991117006307372) (lf 133053390684339) (lf 133053390684339)) (node (lf 114912858267791) (lf 88521021702170) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664330421) (lf 1125990076192342028) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119309428007063) (lf 8855364980474223640600) (lf 1933476) (lf 119309428007063)) (node (lf 8120639513) (lf 9372080996614564446262) (lf 8120639513) (lf 8120639513)) (node (lf 65426915254343) (lf 1157533967831318578) (lf 65426915254343) (lf 65426915254343)) (node (lf 1711438235534573660) (lf 11007016974) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 270367) (lf 7600959364060951412764) (lf 15839084586) (lf 270367)) (node (lf 12684992669) (lf 1157502079175065608) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 1999009) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424553) (lf 7453250299084138692628) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13490135177) (lf 5829873768000938803216) (lf 115458787917846) (lf 13490135177)) (node (lf 61027123585067) (lf 8043744273325080887326) (lf 137455463252086) (lf 61027123585067)) (node (lf 118761216090248) (lf 765700457271476244) (lf 118761216090248) (lf 118761216090248)) (node (lf 9445732885817342951584) (lf 115457848393736) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 46731190542357) (lf 7526974227183351070744) (lf 765703207124287526) (lf 46731190542357)) (node (lf 134702591025301) (lf 7600977388355065577518) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448785) (lf 115459727441953) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672231) (lf 9224173754562449391628) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 120407194837147) (lf 6715326497336932417564) (lf 7748398214159633039398) (lf 120407194837147)) (node (lf 34638576050203) (lf 9372062984415078187066) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631447) (lf 1157562555134066738) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826975227999) (lf 801718806379905038) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3087335463) (lf 9298122869240100470812) (lf 9076707909254282559538) (lf 3087335463)) (node (lf 12819325087) (lf 141303619846152) (lf 12819325087) (lf 12819325087)) (node (lf 9224362949183415074970) (lf 5460866824533992112136) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 891794097462362132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11611021453) (lf 7895918111459421437968) (lf 765702106941571098) (lf 11611021453)) (node (lf 1450033) (lf 7896026211044618059816) (lf 1450033) (lf 1450033)) (node (lf 5436448781) (lf 747686058896179222) (lf 5436448781) (lf 5436448781)) (node (lf 69826572574799) (lf 639588120282644492) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295670933) (lf 9297870665461944008728) (lf 129753781927978) (lf 14295670933)) (node (lf 65424633159703) (lf 9371927869829187059758) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033618231379) (lf 1157533967026012198) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957162926262) (lf 1126034056657453068) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 85837127663781805736230924) (lf 9297915703657241051164) (lf 891803993067012134) (lf 85837127663781805736230924)) (node (lf 105015911276699) (lf 8855392031758801862734) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901717) (lf 1157562556476244038) (lf 8120901717) (lf 8120901717)) (node (lf 2105599) (lf 1107963581578461198) (lf 2105599) (lf 2105599))) (node (node (lf 1333096279248805896) (lf 7527046288075924013086) (lf 9224480020227832070194) (lf 1333096279248805896)) (node (lf 1564857) (lf 909815644810723340) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 5534689829625983565832) (lf 16980353237) (lf 16980353237)) (node (lf 3375457) (lf 1125981278891261972) (lf 3375457) (lf 3375457)))) (node (node (node (lf 42884040736783) (lf 8043564121643404345360) (lf 9076545766473557393434) (lf 42884040736783)) (node (lf 11879686289) (lf 9298113868637915480104) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 1125988427595989014) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 738675010679554060) (lf 16577896691) (lf 16577896691))) (node (node (lf 117658348617879) (lf 7379517368183718068248) (lf 108862657904710) (lf 117658348617879)) (node (lf 135802505322647) (lf 7896134305132256542774) (lf 135802505322647) (lf 135802505322647)) (node (lf 5704933397) (lf 801734202965245994) (lf 5704933397) (lf 5704933397)) (node (lf 69827243499579) (lf 675618016813301774) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664234464075638292494) (lf 6863008536317934354460) (lf 9224480013630762303526) (lf 86441664234464075638292494)) (node (lf 4094124077) (lf 9371909876321398472788) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 1157562556744679498) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 84672327663636) (lf 3408153) (lf 3408153))) (node (node (lf 102266259734699) (lf 7822239229252087496734) (lf 1108019662040252486) (lf 102266259734699)) (node (lf 696393) (lf 725160913396727822) (lf 696393) (lf 696393)) (node (lf 14967070935) (lf 747687707224096776) (lf 14967070935) (lf 14967070935)) (node (lf 3424633) (lf 945846091768283158) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1122313) (lf 5829855753602429288464) (lf 9076563778673043652630) (lf 1122313)) (node (lf 130303739076749) (lf 7600977379558972555294) (lf 1126015363751723090) (lf 130303739076749)) (node (lf 5436416071) (lf 141296774529038) (lf 5436416071) (lf 5436416071)) (node (lf 1827025) (lf 765686710825992200) (lf 1827025) (lf 1827025))) (node (node (lf 82209907429036952849072136) (lf 8855391997673941401616) (lf 9224317877447106904090) (lf 82209907429036952849072136)) (node (lf 33538661834773) (lf 7896026214343152943150) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609439662223) (lf 1107974029354909722) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135041812513849524) (lf 747674511339733004) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7969822190145161576596) (lf 8855392002071987912728) (lf 16778559610) (lf 7969822190145161576596)) (node (lf 16711622839) (lf 8855364999165921312826) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003799) (lf 945853786940391474) (lf 65426781003799) (lf 65426781003799)) (node (lf 1711438235534327868) (lf 1107975677817045006) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1319071) (lf 9298059818845317169180) (lf 137450362978346) (lf 1319071)) (node (lf 1564735) (lf 725164211529007112) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 16778535034) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 1098971777499217940) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110512261177481) (lf 6862891436130552741904) (lf 15838920726) (lf 110512261177481)) (node (lf 97318524510351) (lf 8855419026968287068190) (lf 137455329034350) (lf 97318524510351)) (node (lf 6040420427) (lf 909815645347594260) (lf 6040420427) (lf 6040420427)) (node (lf 16577781927) (lf 135249057988616) (lf 16577781927) (lf 16577781927))) (node (node (lf 46181367611413) (lf 8043483061248158040088) (lf 945847192219435046) (lf 46181367611413)) (node (lf 6936804533563976614036) (lf 7896134300734210031662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027448525) (lf 2105508) (lf 14027448525) (lf 14027448525)) (node (lf 136905775440055) (lf 1062960572129689612) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 119857371906203) (lf 7822131141761518780444) (lf 9076563787469136674854) (lf 119857371906203)) (node (lf 67623924949035) (lf 7896161336625625464904) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804116066455) (lf 1157540566243360838) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578889951) (lf 891790798927478798) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 127005338443943) (lf 9298140883638609985564) (lf 9076743938051301589042) (lf 127005338443943)) (node (lf 17114325175) (lf 725157614727577612) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 6272523563778688778248) (lf 8389369947) (lf 8389369947)) (node (lf 3457359) (lf 1062960572666560532) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13758603405) (lf 6862945479326081286160) (lf 945846092036718618) (lf 13758603405)) (node (lf 7583703087) (lf 8043618178033072422952) (lf 7583703087) (lf 7583703087)) (node (lf 114912724082829) (lf 1157522970835828758) (lf 114912724082829) (lf 114912724082829)) (node (lf 69276749652014) (lf 6124985642184786214924) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 47830836387863) (lf 6862945483724127797272) (lf 1125993376337838122) (lf 47830836387863)) (node (lf 135802102669491) (lf 9372080992216517935150) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410953392339) (lf 1157540564095877158) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259286072) (lf 81373390077966) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 8117288054694580748428) (lf 8043555121041219354652) (lf 1098989370893484070) (lf 8117288054694580748428)) (node (lf 138001528610971) (lf 9298122896727891165262) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901657) (lf 17248632906) (lf 8120901657) (lf 8120901657)) (node (lf 3416479) (lf 738672812193136660) (lf 3416479) (lf 3416479))) (node (node (lf 97318121824393) (lf 7379481342685233922078) (lf 9224281872839343685702) (lf 97318121824393)) (node (lf 1548473) (lf 1157540562351046668) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 81372987424776) (lf 16980353181) (lf 16980353181)) (node (lf 3490145) (lf 738675011350642710) (lf 3490145) (lf 3490145)))) (node (node (node (lf 113811198828687) (lf 7896026197850478526480) (lf 1062942980882907162) (lf 113811198828687)) (node (lf 16174686353) (lf 9371909852132142661672) (lf 16174686353) (lf 16174686353)) (node (lf 61028331806735) (lf 765700457674129434) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846348531) (lf 84671790792716) (lf 16846348531) (lf 16846348531))) (node (node (lf 1253401) (lf 9297978751853001097240) (lf 945866983428735050) (lf 1253401)) (node (lf 9076653869361651925142) (lf 9371873831031705026614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206611) (lf 909820594022334506) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067229371) (lf 738675010813771790) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 87421577519247) (lf 8043600157037493141532) (lf 801734199542693930) (lf 87421577519247)) (node (lf 4094074909) (lf 9298140915524447191126) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905947) (lf 141301337931858) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522841) (lf 891802896105521172) (lf 3522841) (lf 3522841))) (node (node (lf 1417261) (lf 9297978755151535980574) (lf 9224317903835385970762) (lf 1417261)) (node (lf 47834058006599) (lf 90170759168014) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038159) (lf 945846090828759048) (lf 14967038159) (lf 14967038159)) (node (lf 3539321) (lf 134151425671190) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 40134926082057) (lf 7379382255796850196496) (lf 801723204426416150) (lf 40134926082057)) (node (lf 8707709976289488486540) (lf 8043708244528061857822) (lf 1999084) (lf 8707709976289488486540)) (node (lf 12101460473106039095304) (lf 1157560353694859278) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810641) (lf 97865662087176) (lf 1810641) (lf 1810641))) (node (node (lf 114908697059465) (lf 9372026932528314974224) (lf 135250265948186) (lf 114908697059465)) (node (lf 101716973740197) (lf 7600896323561772761134) (lf 101716973740197) (lf 101716973740197)) (node (lf 999913480378728590) (lf 91270472278054) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69827109511223) (lf 7453250294686092181516) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 32437673631771) (lf 9298122867041077215256) (lf 16375906414) (lf 32437673631771)) (node (lf 12416524441) (lf 8043744288718243676218) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038939215052822) (lf 129754318774322) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067180221) (lf 7748380186566983991310) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99517413531813) (lf 8855364982673246896156) (lf 134151827996714) (lf 99517413531813)) (node (lf 4228309039) (lf 801729253485199368) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 141304023318650) (lf 138003407855819) (lf 138003407855819)) (node (lf 3359035) (lf 97866467393556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 24740957921293) (lf 8043483056850111528976) (lf 137449020801046) (lf 24740957921293)) (node (lf 105015105904783) (lf 9298239963929923944478) (lf 105015105904783) (lf 105015105904783)) (node (lf 119860593524939) (lf 129753177817108) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104396091565) (lf 1108019657879502856) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516339658901) (lf 6862900447727854010392) (lf 134151560003622) (lf 99516339658901)) (node (lf 1499191) (lf 9371873826633658515502) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 137449960325153) (lf 14027432137) (lf 14027432137)) (node (lf 140204310323415) (lf 945832894944395276) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1286173) (lf 9150296715071022415900) (lf 1062947379734790182) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 9298122893429356281928) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076770979996205891734) (lf 17248600134) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099733975230) (lf 9224317870850037137422) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1035927981531660455) (lf 9372062967922403770396) (lf 135251876560946) (lf 1035927981531660455)) (node (lf 516153) (lf 725164211797442572) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 1062926487000285192) (lf 6241820701) (lf 6241820701)) (node (lf 3359063) (lf 945837292990906388) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1171471) (lf 7895963147455695224848) (lf 1107975678622351386) (lf 1171471)) (node (lf 3288670225) (lf 7896107275837910876200) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323533) (lf 1157536164975558678) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577380161132323012656) (lf 81373255860236) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 47281013456919) (lf 9371702677753190219800) (lf 11946721330) (lf 47281013456919)) (node (lf 105015642841255) (lf 9372080995515052818484) (lf 105015642841255) (lf 105015642841255)) (node (lf 133055269994707) (lf 91270270533670) (lf 133055269994707) (lf 133055269994707)) (node (lf 1153058410315284664) (lf 738672811790483470) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302559) (lf 7527055294175667142684) (lf 11140972582) (lf 1302559)) (node (lf 138001260044443) (lf 9298140911126400680014) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564384921) (lf 111061479833674) (lf 14564384921) (lf 14564384921)) (node (lf 3547567) (lf 7748308132271480815636) (lf 3547567) (lf 3547567))) (node (node (lf 828759099802157192) (lf 8855220868584682405918) (lf 9224317901636362715206) (lf 828759099802157192)) (node (lf 1515697) (lf 141303083008012) (lf 1515697) (lf 1515697)) (node (lf 8523604059) (lf 738672811387830280) (lf 8523604059) (lf 8523604059)) (node (lf 3408241) (lf 84672461881366) (lf 3408241) (lf 3408241)))) (node (node (node (lf 927837191354318991) (lf 8043618164838932889616) (lf 97866870046746) (lf 927837191354318991)) (node (lf 3624304691) (lf 9372080988917983051816) (lf 3624304691) (lf 3624304691)) (node (lf 61028197556239) (lf 891801247240732698) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846315699) (lf 801730903021076492) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252200188107210772) (lf 7822320290746845429784) (lf 134153975922762) (lf 84628054252200188107210772)) (node (lf 3825655849) (lf 8043744286519220420662) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269854716114) (lf 129753781903402) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144052860663513306) (lf 693632415322816526) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 105014031999119) (lf 7527109337371195686940) (lf 1062958375119667242) (lf 105014031999119)) (node (lf 8389107741) (lf 9372081014206750490710) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 1126015366369067090) (lf 67626072694811) (lf 67626072694811)) (node (lf 3473693) (lf 1107975678219698196) (lf 3473693) (lf 3473693))) (node (node (lf 97318390292645) (lf 7896044219945569435678) (lf 135253487173706) (lf 97318390292645)) (node (lf 5771952199) (lf 801729253887852558) (lf 5771952199) (lf 5771952199)) (node (lf 14966972575) (lf 134151425556488) (lf 14966972575) (lf 14966972575)) (node (lf 3441021) (lf 6567788570245471715350) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 10268844169) (lf 7895891089861657165840) (lf 108861718052886) (lf 10268844169)) (node (lf 61026184060971) (lf 7896161313535881281566) (lf 16509747310) (lf 61026184060971)) (node (lf 972891882211819656) (lf 90170759217172) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2105561) (lf 111059801817096) (lf 2105561) (lf 2105561))) (node (node (lf 7674638256168252850312) (lf 6420169582758764707864) (lf 134150754254874) (lf 7674638256168252850312)) (node (lf 99517816152213) (lf 9371783754641110941742) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465229) (lf 97867541782578) (lf 5436465229) (lf 5436465229)) (node (lf 65978684325942) (lf 9076563773175485513740) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 31887850700827) (lf 9372080980121890029592) (lf 137455329378426) (lf 31887850700827)) (node (lf 33539064487979) (lf 9150566947541339553850) (lf 33539064487979) (lf 33539064487979)) (node (lf 119311441748119) (lf 1107983375673507890) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872513899808129212) (lf 6567806580245934718990) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 98967590600869) (lf 8043735265026314502172) (lf 9224480015829785559082) (lf 98967590600869)) (node (lf 8523341871) (lf 9127862280) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675210) (lf 137455329353850) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440961) (lf 7453376399873705295892) (lf 3440961) (lf 3440961)))) (node (node (node (lf 24191134990349) (lf 7379409277394614468624) (lf 1125982378402889750) (lf 24191134990349)) (node (lf 792729753094504590) (lf 7822203205952626606120) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1679437) (lf 1107974028952256532) (lf 1679437) (lf 1679437)) (node (lf 138554573168812) (lf 7305550241306580729868) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 117110136316053) (lf 7822131139562495524888) (lf 891806195714146346) (lf 117110136316053)) (node (lf 34638307680295) (lf 8855401021365870575662) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027399313) (lf 1157518573862993958) (lf 14027399313) (lf 14027399313)) (node (lf 9372063017957968363734) (lf 16375709708) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 33537051025421) (lf 7600815248872875294748) (lf 7453376409769309945894) (lf 33537051025421)) (node (lf 103916399583387) (lf 9372081006510169096264) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401685) (lf 134153707200582) (lf 5973401685) (lf 5973401685)) (node (lf 1056895) (lf 135249460641806) (lf 1056895) (lf 1056895))) (node (node (lf 1384489) (lf 7895963155152276619294) (lf 1126029661161078834) (lf 1384489)) (node (lf 1056825) (lf 747686058225090572) (lf 1056825) (lf 1056825)) (node (lf 14832853197) (lf 738668413341253640) (lf 14832853197) (lf 14832853197)) (node (lf 3359067) (lf 135249863294996) (lf 3359067) (lf 3359067)))) (node (node (node (lf 43433863667727) (lf 7379481334988652527632) (lf 91269800181786) (lf 43433863667727)) (node (lf 11879702697) (lf 8855364989270316662824) (lf 11879702697) (lf 11879702697)) (node (lf 1062963875027697804) (lf 141297311399958) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140753663525072) (lf 6272568601973985820684) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 118208171548823) (lf 7600842268271616311320) (lf 1125997774384349234) (lf 118208171548823)) (node (lf 135801968418983) (lf 7896107283534492270646) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385299) (lf 1157560355305472038) (lf 5973385299) (lf 5973385299)) (node (lf 2056315) (lf 7453160223793056235534) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870927) (lf 9297942725255005323292) (lf 129753513050150) (lf 34636696870927)) (node (lf 9224227824150619963546) (lf 9372062995410194464846) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885001) (lf 1107996569813041226) (lf 16711885001) (lf 16711885001)) (node (lf 3457297) (lf 9224047658170929299476) (lf 3457297) (lf 3457297))) (node (node (lf 3892674603) (lf 8043591150937750011934) (lf 135253218738246) (lf 3892674603)) (node (lf 2105521) (lf 141303619878924) (lf 2105521) (lf 2105521)) (node (lf 6376054815) (lf 1098960781577469960) (lf 6376054815) (lf 6376054815)) (node (lf 3506545) (lf 765702106673135638) (lf 3506545) (lf 3506545)))) (node (node (node (lf 26939175854093) (lf 7896107262643771342864) (lf 9076599809669085937690) (lf 26939175854093)) (node (lf 133602945179827) (lf 7896161321232462676012) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929465358) (lf 1157540563290570778) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576181) (lf 129753379078156) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094462613) (lf 8043699234030272217112) (lf 115459727671378) (lf 101715094462613)) (node (lf 3825639449) (lf 9150566945342316298294) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653364884) (lf 1107978977626996778) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135045111048782010) (lf 765702106136264718) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 8191210140627843104918) (lf 8855274910680699322396) (lf 1098989371161919530) (lf 8191210140627843104918)) (node (lf 16980091067) (lf 9372081032898448162936) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439179) (lf 901153) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440927) (lf 91269397528596) (lf 3440927) (lf 3440927))) (node (node (lf 95119232770189) (lf 9297996769550045495326) (lf 1108019662308687946) (lf 95119232770189)) (node (lf 127008023060679) (lf 909815644944941070) (lf 127008023060679) (lf 127008023060679)) (node (lf 761945) (lf 91268592222216) (lf 761945) (lf 761945)) (node (lf 3359103) (lf 9076545764274534137878) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p34545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20061148cd88f2320043c853138c3e0f841ed80070002044a988c73d0fe61c3a987c3070d9a03ec3f6930d8fa21db2676ccc719da089469d530b9a6e353c2398d84a6130384088530786ee051a59cd2ed16722bf421f83ea96731d2c3a487470c46187c30884dd0006107c6c486890cce19ac2988d37174236346b584110a162ce2982c3df07b64a52981c74d0e9218fa980c77b0f8d1d7e3b487e90f951d4e3a9875e8ef720043bd52ff81f62b440a352fd858a014a976d2ed17414bee3a587490cda0a8c34552f98142225a97bc0bb0e961d2405e8690a5eb0ab40038212a5e71a645ba52ef8c121b4495687caa5db104469b4d218e9a1d1c48e8a73167a005c5d04ca59a42329466f47638eae1d8a964c74b0e92187c30c868b0d2219ac27c478ba4fe1e2a6a5c62307c20f7c01780a0960b0b0c0294afda59235f2571c5410da12b463b987f50ecd1f6e3a987da90e70f7c1ed860183a600140ea40b98c46186423240539afa1d1c3a58b050e9a2c0c3a48b070e7a187c30c86110c7e18f430080530bfe180c2a085470a9e2bf457a88f109ee13e405c80bf12e61a2c1bb86670e1e14d43f980fd0e9e4bbc3eb887304b6196a525c5791a95014e02980a30e8e1d2c582874d16061d24583873d0c460f841ef8ad112e606242dd837725d61c3c1de8305060e1fcc3fd8a4b11e21d3c3aa87d70ef2196c0a384a9095a00d4571887300620282568c05301461d343a4863d0c7e1d1c3a58b0516061cf497686d10fca1f9c3f6874f0ea21d543f987d90eda2b44478818b01f6003c977887325e3096c256865a95a31d243a38b070e7a02e405b8af515a216d41b8870ea5db0c1c18088f1016e2b42029c74d0e9218f431f87470c320f841ea92ed12e6014c0aa52ed8e8e1d2c582874d16061d24583873d0c3e0f841ed85bb06ee1c3c97587f3077a0c14183874f149623c43eb81130cb600c42548ae2a5d70ddc2dd86d10e1e1f94974c7f50fe518063a687490c7a18fc3a3874b160a2c0c583873d0c320f841ea92eb14960c1412c92ed01464bc436887e50fce1d3c3a887f30fb2196c30084ad0e1e21cc1bb804b25d14bc697680a30e8e1d2c58286230c3e0f841ed85410a96153c57e8ae311e2043c295841ca5df188c1f083df25e14bb639e87490e8e2c1c3a58b05098a4bac525830525de4bb2978c04b01414bbe2a385b50da213a43d887e4a5db1d1c57a8c3509e23622975c74d0e9218fc3a58d890cd61a2c0cb8cae8edf1d5c3b752e982aa25ca973c19703a54b9612c865aa5c71d343a486230c320f7c1ea821308ba1912970c6e519254b7e1a88282a5bb0f541e68bd706b94b6e33b835505114b666a384731b39493e336924ea5af0d5409652d582de04ba969c6230c3e109a968c6230c3e000421352cf8c320f841ea84d9025e01140618154a59b0b040d552cb8ae6132a964c74d0e9218f24a8c7470bea189a4a5c94b06d60d9c4a8494b92960dd44c152c78c221262962c3cd0c220602961c6090e521ffc3e352c184be06b40ea52bf83220df41d183e2a57b017402d88b4a57719a431552b984ba085a95bc66f05dd30862e2845c8ccb1d343324c1f9842307c1f152b5917a016446f52a78f3a0f0a550c0d311d1280e26a84d70cea16924e7ca0300ba016c4e74a039406016455046c7a54e0f0a361c6c30c521b1a959c673050d4ac6197827aa55f1d5c3e952ad8ea21f9a955c7f50f154aa60c885cd00a6054a3d8c7f50f611f3e3aa87cf0c114a9e3cd87ff90021ffa952c4330b414a8e882857521f51e363fa878ca5430a541e1878d0fea1e7294fc55f0db54a761a482d7253719dc1444bbd977a2eec1f1529984ca0e040cb8212997732e465d83e2a52f064c088861f07c54a560cb81d68f1f1fa43c752938cde18aa948c6310c554a3e1c0826507c5042e0c9810a82f7063c0bd528d8ab212dc2134c25984630941f1528b997a32fc1f14c2987460d62613cc2718520f8a088c19302214a260c783a702f54a1e1bb92828f2f20043cb528586a607b2396c73f0e594a0e3a085bb0786051c3ce87f50ee54a061e187db0fba1e8293fc7f50fad49f6339862a8f6f20043db47ad8faa20043d6527b8c460f841ef804b013949e615b80eca4ef088c0f0527582ae0492939c005042549c60ac8124a4df14ac076526d8aea10c2935c50b1ad549a60df81a8a4cf055c076525b8a160fe25ebc7490e8e2f5c92d86f6a4cb0b0c13d525f8cee18aa92ec74d0e92497a5ebcbd70ace4974931d2631ad52ba6326864915d1498e314874b0e92132c26e86891b11498628584cca4bf080431f525d8c56496e3348d88a4b308940ee4d93845606aa5ebc6750b2e1d243a38bd70df130f60548c3c97af364c2b38bd69aab04e40594ca5858231925ebc74d0e922f5c6aa863f040232925ebc74d0e9210bc21f863d196600242218bd6a4af1d2c3a483db07aa1a2c92882aea4ab04e409152518e961d2427886889b27159c3a6874924a2495431e8d92a4ab3564929c43f085d494618e923919e92b3634d8acc96bf1a645af524f8e961d24150868aa49b11cc218524b865a09ea924c40b248f119c2185245844a490e15b81aaa48314ac2054c89991235642ba8d6ea47f2d643248b52a47b1afc1708532a47714ac26d5239844a078291bc225035548d616f862f0d81) (ReplayFast.packedGroup 6 0x1d345be83770b76062405181450ef21d543fd80de8d9f4c6c311861908ca10ea06fc7490e8e1d3406f46b5810e045401580cb026e18441f083d5079a0d6c21e843b0d6a13ec097818309160e5e0018b3885f70bec1cb83c289f700ac065931b0e9a1d1c30f83e107b6043c5d984fb12391ad601580cb26361d343a386230c3e18641f083db07aa028c087891d014a2b54157925d08c9022e2b38087022a10a401580cb0e921d1c3a68b7d06ee16ec0c4861f0c220f841ed83cd0dbe0d542bd86f70f7e19bc33a875905de14d43b8805316ea051406880a3021e2472043c4290056032c98d874d0e921d1c30883e107b60f340bf8a39010e2de408c85d91772022c48e80cd00a613ec0528ad50d6a324c37e86f704fa4ada35ac7490e8e1d345be83d5079a1b7c3728b2504fa0d7227dc7470e961d345bd83070a9e1d245be83770b76062498d873d0c460f841ef81450ee61d3c3b387c901f61824007808925f1022e3a3874d079a184401580cb07c205fc51c85d902321d245be83770b76062430f83db07aa043c0518145191a1dc43ac87bf0af61b7c3728b2525f60d72043c02b01961d243a3874d16fa0ddc2dd81890e7a187c1f083db010e022c48e810f0603028c088c14501bb1de43aa87fb0e1d022e01587470e9a0f3430880cb07c205fc51c80cf0e962dec2a780870ace1d245be83770b76062406e8b6b014e05143ba8751099a1ecc27440878e8e1d341e686110056032c1f0817f14720f540ae8117164a0c045b58111123a029c04586df010e0d7a088c02b01960f8430f83db0222000c08743018e8e1d3401580cb07c2187c1ed80dd123a043c3a3874d01ba02f448e40dd8e8e1d341e686110056032c1f0817f1472187c06780cd16ea014c26785350d7a0c02045c7490e8e1d345be83770b76062498d874b16f61cf431183e107be151c38587f30e9e1d9c3e4860915fa10cc5ae84a50942225c59e80a11a9600b40078a73123a0c1407d40878e8e1d341e686110056032c1f0817f1472045c592815d02b606243a4874b16f61cf430f83db01ba13ec5b585470116043c043891d001e0334053930f187a014c349869104fa0bba045c7470e961d345bd85470056032c3a48b7d06ee16ec0c4931b0e7a188c1f083df07b60f541e680a30006028494b8167112e24743a783070ece1e743e480fb0786022c30444fb8e8e1d341e6861101960f840bf8a390e961d2430f861909f602f4063891d019e2dd426785a30a6a13dc337868a89f71d1c3a683cd0c22032c1f0817f14721d2c3a4861f0c320f6c1ea810f123a033c5ba84cf0b4614d427d866f06a60abc34540dd8056032c3a687470c3e18641f083db00160014087891d019e2dd40438b6b099e13e2043c7470e961d345bd83e107b600ac065861f021e2474183862307be4c6c05088970e922df41bb81890e7a059c06e874f17662e2c3ce808707850ee694b931486031ad431541658a5a0b84361402b8e9a1d1c015874f02c9059e3a3874d02cb1fcc3a480df96fa0ddc2dd873d0e1d03763a687470c3e0f841ed80a3014e044c48e402b8e8e1d340c4931b0e962dec311861f07c20f7c3b3802b123a153c18380f9001e028444b80818026109c59e402b8e8e1d341808ad50fca1d2c5bd87490c3e0f841ed83cd0056043c05f8c6116d60a8c2a3808105f6014c17786670d1102061f083db0c3e043c63083cd0e8e1d2c3a68b7b0e7a1b3434982ef00a64bcc335925080571f9498d87470e961d345bd873d0c460f841ef80df16ea15040408897014203f40158a73060a2f4c61a86cf0272059a040c7470e961d345bd80df16ea15043e4877d0e922df42dd818926361cf41dc83b7060a0bec539805302ca037407e8a390bbe18240b6808501022e1a1dcc7470e9a037c5ba87470e9a1cf43f2874b15c62dea0b2c3e107b6187c070c0250225037e3a3874d06022b543ce874916fa0ddc0c4931b0e962dec39e862307c20f7c06f80e11472014c17d83990786059407e80a1112e095c1298a73260a2a120b2c7470e9a1df40c4931b0c46187c1f083df07b6044c1dc8897013a015c61a8bd3027205921dcc74d0e8e095c0128a7286031e743be87670e921d1c3a68b7d06ee062498d874b16f61cf431183e107be0c04992891d264e17ec2a085470a962dd45b58b3d2652037c0708a3900a60e641e1816d00ae027444b83b917694ca630f83e107b602f408743b98e9a1d1c30f83db0772095c03f8a7302da00c451c80df02212ed63a3874d0e962dec993854b167a15045ba85fb0ece4c9448e83010f3a1df43a48b7d06ee062498d873d176a037c0708a3900a60e641e1816d04ae020c5398031170d059e3e4877d0e921d1c3a68b7d0b76062498d874b16f61cf431183e107be1a6402980dd1472177c304816700ae020404e8896a64f1d1c3a5874d16f60c0439e87e50da14c9618081890a9e029407b52e182324b82991c74b0e8e18bc16f86730d811e263ee8788a5ff062c97f532186ee4c42979c7470e961d345bd861f0c22319429a92f2a63f1fa43b4531b80124c6a61ec7470e9a187c30c83db07aa30f298dc3df07b600040eb800126264c6a98ec79f07854c6e9688d20987b140415a8b6b187a2b5298cc18b01f6024498bc7690fd21d7298ac6230c3e0f7c1ed81d5084a34823cac7570f29)) (q (ReplayFast.packedGroup 6 0x109c48f8b3f0a822e82018c0010a961d243a3874b16fe00c42a78307001e26e40c4873d0da21fb43e8876d01f2032c3f387e90f96049c17d866b186a0ee456b86230c3e18441ed83d500d62f4c20e8d3702862cfc20786090a2221cc5bb81cd0a7248d4157454b8e921d1c3a58b7f00620c1c2a7873d0da21f9c3f487d90056188c30f8a7704b20004035841d1a6e2cfc207865a8063003c3a4874713720624093874b16fe00ac39e83e10c46187c1ed891f021e152c20e802d006201ac44c8a77006a096c256830501220bec3b0852b0fa22ddc3f68ae28a971d1c3a4874b16fe00ac39e8b3f0952152c37d8a7704b20c1436887e70fd21f6432d46fb8e8e1d24012891e85f71d243a3861f0c3213e417d8b6c8a83005c53b819b03ad0ee6145812725910bee61a84e71ad5049e00181270e921d1c311861f084a4bb459f4127800e01aa06ec5bb01ba4c1a05cc52b01cd01ae37d83df07aa01ac045c21300160bea035c06b022a188c30c83e107be02e40518afd024e000c050845d0116032c97b83b900561d2c3a487470e7a062c3a7811116fe150444c474f80561d2c3a3873d136e20e42a0c3070a824bc2088c5bb06ee04422a0c18b0e961d243a387d70fb21d3c3a8876901ee17fc2a78b7f264226da1dcc02b0e921d1c39e88251162247c256825b0b760ddc32d927f2621022e30f8611077210f42cc8541011614d41ff86b58cce18aa2a0c6230c3e11862138404877318441f083cd091610cc0c1812e85f7067496440b980d60bec57e820101710bee1ea861907c205541ed83b90c6218ac33682fa87730f7c1ed83cd065619b41a8862b025a0a240f6862d05e605bc121432b87b60f5417dc2af259101ae3a587490e8e18641f083df07b60f541e6815300d60cac1af835d249e19b431586310d164bec0e9827d00a60ee40f182fb19a61d6c0d1896085f700ac3a587490e8e1cf453a894914ee290c0c485bb06ee093c17d870f25d21e721dcd3031af90cae3348bd70c5618c4669406b8c320f541f081530e921d1c0358757065607ac57e84610602324c6358201077226e44d886e513090c0618089b1130a047449d44618c4618641f086b487731d5c1958afd0e8e188c30c83e108c21b3c9628c8306030c04500811916450cae03586190c2216942d1866b03d607b43ac843307aa0f840a9802b0e961d243a3873d0c46187c1ef83db0d12494431584cf08ca18c4202820103a6109c01385410ee626dc4dc899b129222c41b584a304b2062c6418d9106560ee23b9c7750ee631aa3bac3df07b60f541e68bbc8ee70f7c1ed83d5079a04e460f475b97a6320c09c8c348a831d2c3a487470e7a2ca45938985163629442a0830525d51d661ef83cd0872122c31584fb8c62090a035c6190e961d24308806b0eae168c33584fb0d16067437d47578e921d1c33486f88eab008c05046fb95fa188c30c930308c913ee1ea83df0df501ae1ea83df09f601ac92786fb84264c0c65946b5a58a1b3c22e44fb8e921d1c33486fa80d718641ea83e102a61d1c31183df0d6a151c591806b013a4b1443c8a0102322ee45f6803700fa13ec9398b9080d701ac367c48b087917f6335923a8a8f151c2fe8331066633a235ac7490e8e26e44d889850dca151c2fecd03065a349a2bec7570f05151e6388c93065e31d227dc7490e8e2a1c4e58a8325c229f21dcc305072f4a0432d43018236045c51a41678666077a06fccd31b1a0b0c68a402b8e9a1d1c30c83e107aa4c6c01589b502aa000c98d816701be2f7a0b3d31b0e8e1d3401589b507aa18641f08155024f1d2c3a480c101861a4206fcafd0e8e1d3431183df07c24c6c05088970c320f5401589b502a6187c5d3807d1826037c48e8013167a117420f848b087a049c03940dfa6361d1c3a6802b136a021e1ea861907c2020605a8154805700ac98d806b8c46186422e8afc805700ac06587490e8e1d345be83770b761d2c5bd861f07c20f6c04381150102003c0358b6b02ce247406f810e82cf151c0c48307014e03ec568814480d7021c3a6874700d62de42cc81150e922df41bb85bb03121cf430f8619060213e2040c74d0e8e021c0408b6b07be0f341ea83db0056032c94b806b16f2166430f861925a634840eb800b09f102063a3874b0e9a2dec1ef83cd07aa0f6c01580cb252e2474183854f0c460f8498d80a1112e062430f80a702ce1d3c3b3808101f5022e30f86110a6a14cc316840680d700ac06587470e9a187c30883e107be0f6c1ea83cd011617ec2fe85d50bb2174c5ae8a3916ea060c02b806b00de122c44b8acb0a720934349839726460ee401580cb03121d1c3a5874d16f61cf430f83e107b6003c001808f021e1d7448e8751060e1f9c36643978e9a1d1c04585d316ea00ac065861f0c2217545ae83cd07c2176451c8183091614cc262874916fa16ec0438115085217f402b806b112e01bc565824d09f61d643df857d0dbe14e4338856709b204dc099861907aa0d6c0f486cf0402495c1cb850089f700ac06587490e8e1d345be83770b7606241ef83db07aa0f343ad8771011e051400780f1252e2472045c567010e04dc0998567010e045401580cb26361d343a387490c3e18641f083df07b60f5404586b506a2037c08784fb123a029c5b586cf0a02493c109863e81bf021c08a87490e8e) (ReplayFast.packedGroup 6 0x2b1c3aa47578e9a1d5a4ebc74d0e8e28d4557475783562ba40294511843606aa040c0810eae18bc28847578102275c3ab4a9195ce1a5c5a649d793ae2a446c64acd9a5e143c6294ac78a16144c62c4a918c621d1c31487490dee159c5664a8585ba03b24ebc7470c521d2431886f70ace165c4dbcd4f261610c244cc50d07f11d5e28880808d33108c6c6451197ae334a17dcac7189232941628cc2810333d404082fb0c6218bc28882b705ba364434c8d848eab35d42868c648d3334dc6c68c5d0e4a144c350451185f618bc34c808113ae18a41448285063a14443aa8d911b0a1d5c2b38d8d0fe71c94376475787c218641ea843d087601bc097804f0ead1d5631482850c5e18c43a587490c3e186430883df07b60f543aa81b50a72066c54881d7000613e434482b48a230bec31786310d32275c3a386230c3e18441ef83cd1836303c1208c1709322ff4392843d0b323014298850b084600ac5a842fb81021a644eb83df079a08f417d8c090c5a122c44c843c85f70f7c1e6823d0d3202044eb82fb181226dc17086bd152214446c2874d0e8e34dc62e8d6b0a1a2b1455f86470fe526de1ef83cd047a1d2c3a3861f0c221b0c3aa85030a66166421e84670fe70fe469b42fb87be0f3411e869913ae18a41f086230c3e18441ed82fb05e61fcc0b78071136e14c456b80e6936f166496747f38e8e188c30f86111836303c5f98c1709322ff41128725087a166460285310a162b1217dc3df079a08f434c808113ae1d343a3861f0c221fcc17d87550a722a144db84231a8631945488d750a1a2b1455f864707f12a46314859909b526de4db8ced005608945718c48950b184430f85390e9234ec66c8d9918be144c163805315f61b8457b8599099a35ba17dc6230c3e18446078bf3182e1264112842305f610f23f9c61f0c22306c5428da3084614e43aac16f152201c2040c69913ae0f84311861f0c220f7c1ed83cd010218c4316823d05da1fcc528848b087a10e450c80750b3214d43aa4a51879a0f6c1768c0f17e6305c5fc89b18e4a2c123f9c62d0c62187c3088c1b150a368c2458423087a28642cc853481030f541e6835b0d32275c3a383db162218bc6c887f303660bbc0408c0f182e2fe456c8725065e2a7a040c61f0c2226c429880808fe7275c34c83d5079a0d6c5888d910c5e187c3088a5116522c9c1ef83cd04821fcc60b4b2993ae1a641ea83cd06b62c446c88a510c5e187c3088ad9164f26c42988b251487290c6c64ad98c46184424c8bf9065e2b62528c62f0c3e18446078a51136214c4592c16f01d902061f0861907aa0202588c9d70d320f541e6835b07be08f46c88b0f8e921d1c68a8511065e2a7c54e86e11536166493147f38c3e1844392842305f61fca57ec16f026926c62cc89b0810305bc096807101ce01140404a519b32187c308853914a12b8e28983f895b300ac3a68747161e19245894755880a01243aa469987aa0f341af87470c3e184457186310c5e36446c28c831b1a34dc392833315fa1a6456c82dd0a7231742898b1a8d33320c1998d150d322c3615b827a95fb0ccc01581e08d331d1c3a58d8d1b0a1c945938d3700a61a641fc4ae39b22320c2888ad095b318a41444ad7a6262b5600f80a095a30ccc0f04acd9a6e49846b54ac184362b02563cca505860b1c6274ac199a6037c0d548978c520f8430c83d5112e0a1a548c62907c2187c1ed828501ca02ec00f8112951f358469587470c3e184450c8c570a72144c5624a878dc210c2542cd9d044a3392541c7250ca529f628982c515cd108e3a58747084529d62898c5c94a334ec62f8d1b0a260cbc1628ad89487361462e8d150e4a4bf251acb510c922d2a211c423146a1a5c34a8a8e946b1d1c3a5842300a61a645624a1982de01e2500c31d03c1275e3a687490c4618646be863d0c7e2756028845c93970f6c1e682ed01be014a4dbcd99044a337a44cc079025622624dac2c31a2126c6314861f0c22136c09a816f0a71266e5b786e316e1226631483e10c320f6c1ea83cd050e0a24179816f00e6225e09680450ead21e628183f88dcb18f421f842c80631b9c372803090e7159c218486990c22d643718b5690cf014410948618e921d1c5868b130dc22c42412c00904291fce3a38031158e1b9454f47e78c8e21a402d89d680571934325802a8fb32184442805f10811f5e3eb884900be219a3ebc05b00ba27523dfc74d0e8e287450c864913a11e764e7887a8f07056403347798312029c18180fa8cfb19f4315477581860e1c0aa47738e8a4b923b6c5eb0e75108e5488acd15811086210861d08451da60008003029d1d8625b85bf0c4d19663a286588caf093c32b475f8d0e171c38e4155832205523adc1e325711d6613382168eaf03040aa47518ce6136a386c3770e191d3e0c3849f00be1cf6304930102d9051e0c48373006e051a37dc66b09e213622a5c6090ebe03da2a0c557021d00c60188d888a2336141128cd2877308d40f64305860a071a17dc5990a61049e3e88760811b096c256808c8063049c3a4874707c2187c30c83db07aa00c40aa82fb0226247c1dc8b3f1742004c022889887730f8409383d50c3200c4968815485f70f54093861907c200c40008154828731742868d6a80631d1c3a483b915ae049c1f086230c3e0f7c1ed80310226))) (q (q (ReplayFast.packedGroup 6 0x26c456383cd07b60bb431184910846349c6d182c30ead108e30c86110b3e068456383cd07b60bb45888aff0846014c01589b514692bee69b874d0e922bec30886190d320d442d180810c560a040f18b3d087a119c5a4cabf07f12cf630886190b46187c298862309222ca4588842326162d4a587c07d00c92bae3338d88952f0b0c0d549b58a1626d2521c2fb035526de2bb84ca911b119c1fc4847810218aa400c6790c551efe339923d0d811a663a487470cee2e8234acb910355151e50e8059111905963a5874702ca2d7c02941658d2a1a6c575408182ca18c431487490e8e020437b8a430ace26da040c16507be2cf41e6808100ae090431886110c46126431787470a8e36145a68d8d1b221c9455b4547967a020467a82291b09059659e88470102015c1ef83db079a08ec0b287bf0a8e18b45b7880105da1a623dfc8470c521d243a383d5079a1be437b859b06b1151e04088010c22188c02b849907be0f3411d88470e921d1c2a38aaf16f61efc55b454787aa0f341ad808110021844311805709320f7c11d8547169a2a5a0b2cb3d07be0f34040805704760594316880119a636345eb9243161d059659e88470102015c31186110932059455786110c46020402b84990e8e0f7c1e6823b10022dec55b87490f7f2ad43df8cd282cb020459e805707be0f3411d8164967f0adc18e8288950f159c2188d4e8f7f02045bd8bd71b222a1c6a741658c22188c040805709320f8496288470e961d1c3198d85169a320c3df815902ca3172587c847084614ac6c28b491b212b9e3458500955f166421e4a43908e18a43a487471113165c37b486b817a039a423c081108e18c4444880110d6140c02b83cd07be090c3168cd31b1a490c21148978006109a444c08100ae211c31883cd07be090c0f6886b0a0618b4314874b0e920f6c6c28cd30456363421182ed04fa2cfa435c081108e18c4444880100ae0f341ef82430c5a18a43a487470c3e18643088a43080214d46698d851b1a33d455784771a9e10f457386f91b22168c3928b0f0512038c44b886a95cf33d456cc31d24ed2abe3168d8d1b0a18c4669808100ae0f341ef82430e8e2aba521c08100ae18c41e683df048618b43a38ac519a636145218d8c9113222423380811b0a11dc6a78d6b087a2b362b384cc9113020402b88470c620f341ef82430c5a1d1c4448d8519a636341158aaf956e290e3928bd71b21222604080570c620f341ef82430c5a1d1c1ed840119a636146c6822b08462b141768725174e3642423cad90c5e2afc0408ad90c22015c30f862f0a620f7c1e6884704821844311808100ae12645a689d71b09211e30f861115b218bc298808100ae18a43a4874707c2186452186f90dee0d5c2d092c5157e211a435c86b00b6276a423c6110c46020402b8499087218bc3a68749108e06cc0f1863f169a2b9a423c08100ae07a4557927b108e285402c888894872b643178abf15b2290c30f86110c5e14c4311808100ae12645668b4d9b0a11f469b4acd8e921d1c5858b51159a2d3a548ca9116a1290e56c862f157e2d541ea83cd06ba187c3088ad90c5e14c4311808100ae12643a6874916b206cc0f1863f15ce2dec21e812b01da290a573c74b0e8e2d445a68ae70d2e36525accb5507aa0f341ae861f0c222b6431785310c46020402b849903d228d45bd8439087a49ec0958aaf108f017402f8846946b1d243a38b51169e275c6b78a351b392d5656c862916ea2e9c30f861115b218bc29886230102015c24c874d0e9218641a885a3087a2dec5a98b5503c618fc55f8bed1b2d2d5630f86110a621d243a38bb9156e2ad455886e1170d2d4e30886190b46187c298874d0e961d1c10d8bb9170e292c5aa8b5316b21a543248d989773275c5f68d9c95b31d1c3a5863317fa140c36182b717722b625fec0811a6e36145fcc47d07f12ee66698bf901012e1e6a38b871b452ed65dc8cde967313346674abf967234da557c74d0e8e2abc55f8ac50c8e36125bdcbb516f634ea5fcc22b1b092fce1a8828897db1d243a386190c222d445a78b190dc6168c1a88b0a90032004111822b19f520064008cbe97bf088c0d54bd383de067a5dcccc70a16333a5dac47708fa34aa5d9c19d050d2e9e31487490e8e2e861a986f897230b1c92d8c5897170b1c0d54b878a1635e25bfcd3b0a1635ba5bdc4751ab12de66cc8d3b24c235ba56ac2ef02de039c56a807096eb07b40d9828896df18b41e683db05da14ac521ca431b212d7617d875695ff1c9466c8d1b1ade35641618afe96af039c043812c969736345a4c72500a6334c1638c5c967f1a2c6c44a4b967e292c63f4b3f8aee15cc63d4a5194a2306a57fc0530e9615cc57f8695099902060408b3d9afa2c6e92e8cae96331d243a38b4f16a21b845a4499b8e921d1c4cd803116361b8458c4b118e9a1d1c6cc8d611aea11cc2b98b1096532ca496c8d66967349ac6c64b299b46496c6bc4b278af210c2588d23f1561266e3a4874713362c5a582c1e315f718fc6be4ad5a6260f8431183df15a9021e989808695ef15dc2664ad795ae2ba618e827a95b306ac6694ad78a2207b2566c6e31b212b1e1e683db05da1d246ce8cd91b32346c6b782c30a16014c57d8a358dc213324d8c3cd07b60bb469d8d471a86331c4d88d068eab1d545668d428eab) (ReplayFast.packedGroup 6 0xc4494746d18e861b420a2c18902891ca639f87288e571cfc39546cd8e861b32384c7410e1102460c680908cb71d1432d40fb831603ea07bc18b01ed03e60c580f88e171d04385470f8e821c3a383c7410e0d1ebe3e887bc8f531f443d447818fa21e023d5c7dd0f5d1e9e3f487b88f4b1fa43d947938fd21e4a3d1c7f50f811e863fa87aa8c131f4c304479f8f9a18223cdc7cb0c111e5e3e486088f0f1f1c30443c38f460f0a3bac7a1078505a60c3816882d7061c0b5408f831a023a0b6c18702d91db625487728ed306443b4404d809a1dd23a3c7470ed91d7e3a4875e8e971d2c94f4541832615023adc37b0eb502360c6808c8eab1d14978473b896e3082050c1950141026e0ca809a8133065404c409f832a027a0a8c19102a102760ca809c829f06440a741538322054a0c1c18f030505fe0c7817e8cc71d3433146618e9a198232fc74d0cbd044e0c98112821b064c086410f8326043a390c7490e411b763a586dc8e731d1c39d46db8e961b6a36cc74b0db11b5e3a586d682fb063c0be4181831e060239bc7470e711cd63a387368e671d1c39a471f8e8e1cca38ec7490e3d1c6e3a4871c8d331d2438d4695870e4aa20e2c1c509370f0c3cf87e90f0d12561e18609255e1e9219ac3c3066a1e5c3cd43e18f360f0a1edc3c30f4e1e92122c16f00e508fe24d860f0929059611f83c90489050e335862a805700ac69b4031846a01e2015c081005600c4029c6710c5500c6015805301021d2c3a487470c3e1844018866f0dee1b0435f85670a0614cc1748b38806300c46c281430a062fe460441439b0a1a54308862300621264015874b0e8e1b0c1748d910286302423e83db136100c6015803101020f82063c43d025601e2018c0810e961d1c30f86110f7d00ae3a487470062031c0158675111100ae0158d90818f00c434c843d0ace031c5bc8d8d1ad63024070c47d24b5031e0188699087a187c3088531018e00ac029808102ca1a5407086f50c5505960b28ce48d33184406380810c4612641f0c695046a1d5c0f682b7063a09ec68a4165846a07b41ea83cd0eaa0d72063c02b0d323642018c02b010200c40438d9080630594029802b0062031c4da8b4887b71d343a48b0513ad031e3118611092202041f083df046a01d40dc80c703d10596029802b006202046ce80871b321a645bf8165181e2dec1fc41658c461844248899b19122de2018c6230c221244040861f07b60f3466c8cdf19963394239869905da00c429880878cea18aa018c1650e961d1c548402b8e8e188c30883d5079a1b7c0158d8500621a54043886906ba07b411a84991a2a36346418c090e4a0cc423e8b12810f00ac0408800806318440438623092236140298cd301c226d45438030810f021c0298d850c4618442488cd30dbe0f541e6835d133626d443c8d8500a600ac31186110922334c04386df07aa0f341ae899b136a353c43984db0cd63622043c0530056361431186110922334c36f861f0cf2021c14482dd0a7203844da89b114ea36324e5c20703d526d65bd8473180126c63a48747169e2c2c3718b5090d30204311861107be0f6c1e68aaf093208d43ab875503d206e417780e3033221a24cdc08107b60f343ab886105dd21a60eb802100e1038604083e10c460f7c11a807503ca06e4063c04700420282043c67901020f8430f86190c220f6c1e683510b4a136426d853905ba1d5c0dd82850302031c07080e480572afc0438d850d2a00ac30f86110a62188c4cd81ed046a1264434874716a211f4604499b8c3e184429886df0c460f541e6831d06ba1d5424c843d0ace1bb4434c72517f2305a3aac08107b60f3411a8ad50ead00ae6c280870c3e184429886df00a6188c30c84910b3e1d5455f802a90c308d450c402b8c46184424886df07aa0f3458c899b16f600ac239835d1802358411a8725151d1d5630c86110dbe167c30f8531176a332c2398b18810f02043158d850d2a021c30f86110a621b7c040862310c207b40f58235093221a43aa82dd01d606ec1418025260921a636f8c0908fa2fb2430c0810c46186430883510502168c21e84990eaf08d40de40878c3e184429886df01020f8431186190922167c3ab875505ba06f407680eb046a4b141a8808702651d5e30c86110dbe167c3a38b19133611cc1a88d6114961c945b8469580a6334a211c2350c560a040de405380a60204575862a8063218401887490e8e21a2029cbd71b22014c040862b0cf236146c681a10e4a272a029c0530846068456081ec88471a542118d368d2b1a64029861f0c2214c40d083df07b60f340f682430eae0bcc34a8d908eaf05bc5ab46958c22068402981ed079a0f7c121861f0a622c945a58d84884706841e683df00a61a640f682430436184430c85a30c3e14c4211843d08ce01bc3ab8da30d2a49e40d5475780a61a6430886190b46187c17dc53105f5108e30886190b46187c2988b2905f72afc4cd40538c3e184429881a107be0f6c1e68afb05da4b74029821b04862c94521405383424b741ab861f0c2214c44d88ac7079a0f6c176842300a610f409582fb08fa29445928b5c85f706844d8861f0c2214c45638053079a0f6c1768a3501da1d52029c1a1079a0f6c176861f0c2214c43a68623258e2c9417d87551486014c3248af88847068430f86110a62)) (q (ReplayFast.packedGroup 6 0x3224385529f83d607a41d2825f06c54a5e2e68154a51f17240aa52878aa214e2941c07d00354a0621c863f089a198a93fc4bd0cc549ee20891a088c707f40f5445f88c6185c22f52798aaa1b72935c5f50e6d498e29486c8a4bb17d439c5257862e0392928c1d10369493e31881bca47f03c400e523d8ae610c291ac5971609368e0f6837b03d136762a987609b3308141a081ea9b2f16fc22e4d95840e272c02a837d0252001c0a84d918c6207b40dc81e907460c2c6bc4d8d83da35e40f44d89875a038c2f981829b0b0eb42fb823f092e060c31884b101c610226bec47708610a463c682909af309941bd83629aeb15e43764d6f836a35ae1d181ec984731b409c8c2287ab063c0c983d49acf063c0c88351025935860ca818f1a9d35661a985a29a9f08d40384cc38c5a330a6a5c1bf081a00ca6a3c35b0259350e33c84d69a7718fc32083850b961c6a69bc4b304c6198a697c631080d34ae3218d278c7e348625c86629a37154468ac5ef07c5344637982889a0f0fdc00e81a90a06340e07782b701d533ee33b828699eb0e9c2f6812b02fd33b633b828499d30b040d44ce5814209840f44c1b8aaa1b6a303c5ff0c0a181c37183951835337e296867109ad336618c86dc99a70e2431d871c999f158c18d8112999709bc0504cc78ac6043a661c52f081532fe2b186dc9967165c21d4caf83d20e940f54c178b7e171426c4c0f80ce26d406d4bed85a606ea015c02b17d92c460158b108b9f00ac2e7476180561d823d9c02b0f65189e01592be87c700ac313436380560f8a1b0c361078a0d8a32fc6630cbe098c5f1c1fb03d12f6e01581e9037206f40fd830b07c52eae2b38ba588ce10f25afc2c11b252d663088a32963704644c14a9d953a2a7c3708a9a954f17941d092c2939317941d08494938b24c406688ac9143249c06788a0908f166c09747779242272408d89c48e9b0d5c0f547498ea61dda372c21b16b100ae0158d7c8c4711dc553461f858209da30cc52f05d918465908117135d0f7e05e80ea87ab0b7407243cd8aea132a195d2ad0f350bee2cc843a81030f94216406b8ae610ba015c081163600ac17d846700d6101a015c2fb00564c2a17dc02b1a9e1d343a486e481bf0d5c4e5408b8cf20a22035c02b16bd008e0118072805732bc6c4874d0e920f7c1ea93030c7a1154035802b011501ae17d87490e9a18f422a88470cce19ac36f80810c3e18440358407081614d41958bdb17561c9406f432b8c46186430883df087a168c0b78c8d00e5037e423866d0e921d3431e843f260607bc06f83df079a0904607925d11122e941954bab908e199c33687490e9a18f421f930303de037c1ef83cd0482305c92e888917560caa17dc7490e9a18f422a843f108e199c336930303de0bec015925d09160cac0358bdb17c61c9460b88891757000c5d54be3981e22245d2c00317492f6e5ed872517c50bee06f83df079a0bec245824085f71d243a6863d08661b7c1ea83cd108e19b41ad86670cd6187c30882fa995f36246c880812575329611581a69927081c0f440df81be211a5afd2d10c46187c5af92e2991b008c0504c89a5d21e5a641c12d008a01c23eac35703d91cae219859e81bf037c6c4470586a207b206fc6670cda19a40408705056e06f406f47059a2a364465792b124ba33d232bc04b08b9093e12786570faa1f7c3f087ff07b61f3c382872a98ff1f6c4034c7b88aa10e263ac30f0db50ef60c6879f0f361d4c98f808f077a03ea0a9c37d02a531c62de85a498d701bc630429f8cee0a7a632c1650482097c0dd4c618762060262fc6750b36136262ec07900e6316613080a093af086c4eb4c57884e183c29a4c5388e610b2627cc5d18b60f8a624c50f152130f63348b6e986b0394610c5570225306e3858c13a5d24a9a14fc29f050d30262cd8b04980b0b1413d4c0184ca085a5fec17f00f12fb61c0825d07c52f3e5e78bcb07c52f5e63f8c7d07c51eb624087ad0cb12ee61618276976b14c40734a758cee0a6c53a4ba784d219925d0c0e50aae14c25c8d2ad0da12e1e0df8b7f856e06a25bdc15701b52de62088de296eb142c1fb4b718966101a363c6c70e552dbe150828496bf00142134b5d8a1e2d5a5accb0d03792d5e1628a9096ab102c28186a096a7075c0da4b4d88e62b8a5a5c3ab04812d2637f86f9075e1d1a59ec7010dee0dfc39042f5861e1b62178c2f5078e0bc259cc32d24c92ca62b3925296330c743804b138ace140c5824b118b0216343134b0b8dfe1c841e28738960b19d426d4aff845207721f8c47307e12bee3c083c295f3159c57e47998f021e62575c7ab0f3d2b5618e8afc958f0c740964ac18446077255fc47508592a4607880d8951f002475e4a8782de01c253ac33d050d294618582ee8b9f0d0c1a783e28717173c1c58154949707240dc4a4385461f7251ac50b0a1e3f8a4ebc2b7037926d62818467081526c6127931c9337086c0ee488980fa010a434c67705ba0a22400c2dd25b51fd60df821b03711d3e1ce874e8fd31f3c40447e785421f7633b8355050d1f4e2ba84cc8fa311d41fc47cd8cb21f2e3ed879e8f931a8426687230ace1c023e3c64d0fcd03760c480dc8f831d0497547bf83124a0a088c18902211ef695e92b48f73062494347798a921de232bc7450cad1c363a0870c8f67) (q (ReplayFast.packedGroup 6 0x45c504818f06d20714310818507b61ff435189df257228c466c8683118628ce3858a32a5730c8408b818514120da436646a3830a0c8408b8a0906d24c7498f87e9014a1a8c07d4b8381f62c6e09c80909413063c3a289ad8eea28ba351c321031e045c3f481951092004c504800f0c42189421343218fd206540c7818503220f4c30d8193126620dc1c986a3135e1c8419086830d022594064899f06ca0bfc0548b830eea26ac12d92a0928b004412b933b01f50c8630d83d303221a8c4d7871d0e4219a40c789330726065441b87e90c4a0f744d683070a9e19944d5825b095a2c6c1b383650642253c4b2862b2572251400886d11a261fac1508753043200d404852b987b20f4c1ee8197042a074c0d781ec963706440ca883704b6153c18387ef8e8606143664751a5721c72366c3db0fde1b42351c18f032224cc1c987e906d61a8c4d68703060e153c3a886fd0e8206440ca88370c26061431283dd079619944d5825b07b61fbc36686930e711d460e28d8e8d7719cc14486bb0ea11a8e38181c50d4625be37e8d8e8d47184c1e587390e06063c0c889330fd207140c986a30d561aa44b780e9019a1bfc63341c58c260f2c36f8737038914563cd87a70a2927f60ca818f107a096c4fd4981831e06444fe8119130122de0c781911635228e0c781910326228c08c88b6a71f023409c80f6953b26b408b8a309187045c2dd8a328fd3063c0c881931186045c457432b8e860c1c2a7832b0d99071630d83d30dbe1c740ca818f032218941ee8301271a1b8443b81c50fd2096c57d47e9832225f430d83d30dbe1c7459085bb06ee063c4fc85e507421cfc0c2862507ba1fa41ed880b0e5a1a4c54e8afb8cca2c7254ec185032623cc0ca88770c420f6425684950a9e1b6c58f47e9831e27e42f283a1032623cc0ca88770e7e18841ec818505f20c1c17f8adb163e2b4c3ba8b1d095a1b6c9bc86930d622c543968b170a7e1fa23bac62507ba19920e2c61b07a61b7c38e818f03220c049c686e112fa2c841bb89f90bca0e840ca88770e7e18941ee8665163a192412d84ad153a07140c988f3032a21dc0c789f9030a0f741e5823d0482015c57d8adb035a293c0088303011e1d4c3ba41c58c360f4c36f871d271a1b8431283dd0cca2c740ca887704b61924392818f13f206444be8b2106ee17941d0819311e61cfc0c283cb271e090c0d081c5149e06b456d80cd05f20f843c882c8838b096c008830303894e3e0ca88770c4a0f743328b1d04b606444be8377032623cc0c789f9030a015c11a8afb0356335257dc0cd05f22bec0b6538d831e064437386e316b11b860c781910dc22c6e58d89fea71719cc144538986120bca9c3d30b07c54e161d982430c5e1ce27a7c25d04313b267648f4e9eeb139c7ba538386760a1a975d37525d54e060c4818d007d02fe18980bf26ff1574089537d846a06e29bdc2290ca1038e07185f302fd4de618a86850db94dde13380a0a6eb1024258840aa6e70e2412e8212a6e310ec257843ca6df113417d536d8cd21c4437f536b8e360dfc9b4c29b050d4d9e2598662a6cb0d440f553638bf21cd29b0c2a10cda1a3a9afc237045e0d8a9aec28706120a22230c60d0c1e118268dc4af0cea305c33a8b051a3613629adc4e709952096276851f09a91e6633487110dfe1be41d98746866f0f141a692bf257905ae1c983370f3205aa22dc19503220f4c312861b07ba116c412535986ae04b2468c23d00e1215642a801311a118661ec818f0796064c072861901cd4d269a48032a6af0c7413c4825904a01529aac50f09994d4e28180e6a6a3063c0c982e901c94d3e10081e8a67f4cfc696534d87b20f749a5d347269300140e953478c4206543128193083a00ca9a2c195031e01ca9a1c195031e4d062458072a67f166463b533d9782002464c40b9831e064c05c4771832a063c0384145828a05a43bd8770a6774c7c98e4c1f87a60f641ee83cb183d4ce65e89337801232b299ac27d01c94cce31086130c5e18c429c53318cda0a12997c05917dd4cb62338072a6570f641e983dd07962ef2994c4dd05160322993c30d03754b2625a92c8821307440848032a64b0c4418481baa6470d8c19d82eea64308d411c8358a63705bc57e9317825a3d862e181549d933b240ac8f6098ab33241638c54a62b03b407285570a6219e4989c28506f20a22988c3070a9e03e429dd317011d14de29d860d0a6d4c3e02c839d02d916ce25385b30f354b0618592c0a5130c1c3664d898cf236241449289074e0604293930e9b1319e41d68d8903024c3e2f684daa61715642a884088d831b2436085210db94c1e3058617092d4c16106820906c54c0e1d785f10d761ce23afc3850ebd4c06245843896e349fc5b88662a5fb18c4697840b0aa6109a97dc2631a6e49fc69752f98c5e4a4a97bc50d09914bce0df801aa5e317a424c52ed83fe07aa975c42708114b961da85f903014b8e2e0871ca5c312d4050419b833606e296ec71d0d1d4b660f581ed03fa07dc969c23306c54b462598d3703d207dc1008664a59f080432052c984c201b404e52c783fe080423252c58c161192961c5eb0de61cd295fc3b3075207b26b5c3ab1ad54af637e92b98e0219a439052b7887210f4203840b1b3b179c6ce52b589760282957c2010c854ab62f98c60a553) (ReplayFast.packedGroup 6 0x1aa43a2813b26da06540c8883704b6363c0c78191038a04ec9b68665060224cc1c987e9030a0c8c9c683310d021a0c4cf896505fe02a4149d2a70f1a0a4a354c18f032226ac08b8a2e8d4b11cc1fa467d9b0e4cec333867d0c551a8e31283dd0cc519f60c988f3031e27e435686af162e03a40678c5a8ccb184c1e587368c2307143088b1e8cb307140c7819116b1079e10081e68c23063c0c88a9c8c0f063c0c980e68c0b18bc31545ff8dfe1bf4337925c8bf7086c0f64371840207aa195c195031e285c445805915610c86338852909b50c1612d865885eb096c25687cc838b063c0c881311901057e39286a082bb115421d415b8e9202420a0c195031e04fe10d8070827b11dc216413b8276063c0c88131190904ee0c78191027604f408e811b0326226c30983cb027e050439c86b70d7203a4498892701a2316a0a0c1c507a6186c95e8d8e827f04fc0c8813b027a04740ca818f0236209c3ba8935095a096c3a281931136071431083d907a6186c0a08721127216bc1b5815b06020e540ae85430a9e24c449b86d90d4a18aa0aec18f0326064444d8621030a1e1c24a87ff05f20c1c3948927126e1a4c17a415b8c360f4c39092b8828304fc0c8813b027a04740ca818f0236209c3ba8935095a096c3a28193113607140c28141127216bc1b5870b0ff61f3c2a485430a9e24bc49889370d0a1a8c492830105fe181a0a0c61b07a64aec38e413f827604f408e8191031e046c30983cb0ba6175c498815d060104f60ca818f0c4a0f7409e883d02b604ec451813f1302153c0c2818f032204f449485b10282057c18085d70f9e1fb418386d082bf04ec451813f1302063c0c8813d125216c430981850796057c39c86930655058e3b787631705057e09d818f027a174c4fb86130796057639c86b70d6618aa09fc141031e04f409d819102ba057c09f85d30bae27dc35183008283063c09e862507ba1d140a0415f831e04f40c889290276228c31083d90a92150c4fa89f70d460c043ba89fd02be1b6c36e93790d621a044ee89e1116e0dc405282ff07361efa0afc18f032a20f40c889290c4a186c01a803908ca27ca0aec18f032a20f431283dd02b712b40a0413f8276063c0c8813d125216c40c287cf0ff604fa0a0c66513f504fe09d818f032204f449485b1114607140c7819112520f4c30d81930e1a27fc39086810d0627d406480a7186d04f61e9861b027a1d4409e81c512dd04f60c8813b023218941ee813d0cca25fa09ec13b0232064409e8955032a20bc2ec88a30c260f2c39c81410d2626042a7815b027e4a2435b86b90fc625ec4b3877b01a64c3a09ec13d0276176408c88a30c2606441ee83cb0e721a4c0a089810a9e056c09f92890d6e4e1435c87e312f6015c4b3877b01a605b20adc13b114606540c88119105e12b42ec8185065505061e581910232228c1ec818f07a60f740c986ab0d46259c07480cd189d04fe0c883d30c3616bc2d5898312f219f4390413d832204ec08c818f07420e64180931d12cd04ee182862507ba2bec0c9830511e60c8458f854f060e17ec0c8897d032a21dc0c789f907b206141ee825b095a04f4046836f06e604ec09f8ad314f64c640078011252a293a09ec19311e6065443b818f13f2057c0ad839d07324c4454d8adb001e00449608a4e811b0574256825b092a0f0c09e8141024e4c34046815901ed057612d816302c205741e18127261a4e3a190c5fb060a064c4798191032a21dc0c789f9038a1884302832106060be417f8a4f15b62b4c3ba86ab163a0c0425685e519b2064c479819112fa063c4fc81850d0a1a0c58a86110b6e152495445fb860a18941ee874515f50c8618286a90c0a0c840c988f3032225f40ca8877031e27e40e2862107b206141e192a7261a4ba42ff8a4f00221de458a85fb0db917fe18286a90c0a0c840ca8877038a1dd42ff84ad16391aa60c789f903220e841cc83010d562b6a302c191060a25f40c789f907a6186c1b7837715a64e4430845ff832623cc0c8897d031e27e4310818507864a9c98692e919b217ec58a85b70a92029c24a815d01ed17ee34086110b761c2a190c19510ee096c3ba8b1c860b07140ca818f030a06443f48321022e0da442483050bf618142ff85490a86153c5108a2714620edc35183010d521dac4d683da8ed718840c7830305fe27044ef868519b11aa631083d9031e202c3fe87290d261b643408a328d4718841ec86a90db50ede0c7819107220e544f586ab06010c160c78321022e065442483690fd206140c883b71382004412b83030d460c043ba8a2f0e8a12b44a2839113d61aac518830501222e443ae43058606095c008813901f61dac3c48304928b0c0c12b8011078625140938b1a8d471fa41818195031e045c424825700220da40c2862507ba1cfc1ca8945078604e40938091095a199451743b7831e0c8408b819510921fa40e2818503220f4c30d8a090d460edc17c830705fe27ac51889df0eea28bc25686ab06024cec34986b1144e177439488090f9e230c9c8c6830e414cee31083d90db51aae31083d90d561b6a351c321022e063c0c886a307220e544f58301263b4c7495cc61307964ae298ec61307a6186c1e5871d0e421ce435c92baa5731ce439b866f0dfd1a8e1908117032a063c42486a3135b096c4d646a38642))))) (q (q (q (ReplayFast.packedGroup 6 0x7aa22cc45907c525ee2f48c7092f3140c3404977881a119c697496f8a561022386c70d07c6120c21c496789121c324b2c5510a01258e21c85e90b45255630b8498929f0e041bc81ea8dbb061c36e494b875600aa4a2c7470df123ce09488f2926f0e8c1b1470d889e1c3249ac4890a4a1182499c41107ed24a60de8a5103711b863708f34924b0e8c1d2924e91e70df40a848c38c2e4c1c97e48b78de20dfc38d48af865a09e2451c43d26e2345243bc2d124ae06ea424c60b0c1a1402417c6170c3a14023f7c1d103751fb62f6817c8fd73bcc77b84731de11fa676d8ed9065a3b523f1c4d70fc6136a3f2c3b10305027e130809e8fc716f428047cd87661cda3e5c12d0b491f0624985e90bde1a8a108c21104160d8a3dfc4111b851ed616e82848f630b7c14247a1866648e23c7c31d0b711e262de85c508751dde16282768eeb03bc00e476b8a3e135a3b1c3f9175613323aac3530b711d462cb8cb31a3610f23a4c575085d1d0e1a8828689ff14bc20444fd89fe185427e45fb863a17ea386c45307c51c2e2d180888e130cc413c46ef9b3a10f2370c4e71da11b7639f89c885eb063417a46d187464c8a360c62d0d811b360c38aa68d6f19e49b540dd86ee0372359c2331add1aae9bb8ce48d53364492741118e820442182c4ad06091a8e33c84da8d0b16ec386411b8752046a071c3ad01c51a0e2ad93788d0318c4205467d876a4d8a332c6310811196618d8cbe8c6f130466546358636331a308c3a9258518262e58cd28b7319e4143404d8b9201322d9c5670a06136a2d4c66d16dd169e100819f000a07a496082848a9f06ec0de81cb03924b4a253c3890897171c38e43b78552067a1cbc33926bd0e4e2d4860b0b4d0dbe28983f686d318bc17481bc864719cc1708284860f19b434643018b821c6a149c37f0dde1c6a0e2c18b05fe4a9a0b1cf2b1e7611cc798413b834603e416487910ec9046e37985eb0e6d029600984ab02c61822046c5bb0e1d022609d8d87014a046c149808906e60dbc1bb8a7b15a62c84343863b162a0fa45844089814a063c14989f90322071409d8d8726da199418083a1011218440c988f3060e153c0ca88770e8606140468a7b04a61b32046c0a5052606140e2818f13f2065443b811b032623cc04486110e860c1c0c8813b1b0e4db433283010742153c0468b1d0bca18dc31c8659161216ec38784a719110a4e08d8089014a184409d8d8726da07140ca818f030a064431283dd0fd2045c1b483071092199418083950526198c35442938e86096c25683968237022405286110e8604ec6c3936d038a06540c781850322064c4be8837115e24cc2a783070cca0c042f2811b06ce0dac1b2894f135e259431d86871326267c5c885b282370a4c0c78191014a24cc0e2813b1b0e4db433283010bca25f41c980890c22064c45783070a9e065441b8743030a1fbc129825b0236253c35486590c721c244c992e9094e16e43cb4293831e06440e2813b1b0e4db40528665060225f44998393011218440c988af060e153c3a1818506464e34366811b8322065441b897d038a04ec129825b129e18dc35440a58276361c9b681c50c26063c0c883cb014a046c37387370601046e09d8d8726da363a052c089027607140ca8191114626042a78307014a20bc08d829312ee1b443f287eb25d21f6c3aa897f0c6a22dc2d787068527063c0c889290bb2065441788a3060e153c3a18185094e16b4977411b831e064405289290bb2065441781c5114602244c083070a9e1d0c0c2856d023625dc25392ee823707142b6818f0322029449485d9032a20bc45180891302153c3a1813b030a046c3f287ed25d21f3c256897f0c6a18e445b894b0e1d046e0e288a301122604183854f0da102960e288a301122604183854f0e8604ec0ca818f030a04642d8883d014a22dc08d85790ae20a4c4f9863513f612b43e587548527129c01c87970f42112a08dc18f032a20f409d8d8726da07140c886d10fd61f6c3aa89fb0c6a18dc02a89f30eee00ec5f240a5838a228c0448981060e153c3e040898276361c9b681c507b2063c0c883d307ba0f2c0c982930236228c1db81190b6219941808089116e1b841bb87070fee1e3c05289f5014e310c06482ad197502960c7868513ba029417f82948113063c0c881c502764db408d83b70232199418085d70e7e065441e85b1114606140c986810d0603244fa89dd0a92029c17f8088876f071408d88a302764db40ca818f030a06440c9882f125219942ec83010e7e0edc3408683019225e44b185ab0a920bfc0548089988615e42bb8c2f09d205743da87b117621dbc3cb808901f50ede0c7819112520e842ec862107b222dc37085af0cfa1c1a08dc13b26da071431083d9031e064408d811d0cca0c0437385d7072a0edc49c836b0e1219f63f887ff0e521a4c36d43b7831e064c0c8889b0d021a0c064892f124a02a462142938c420f6436d81c50cfa1a8c35487450fd204ec6c3936d032a063c0c281910d56045c1b48849076e096c33283010d664e3419886810d0628844ef80a705fe0a4a359c18f0322071409d936d022e199418083b706d21a4c3f481850d661964461870f0fe21ff43ff83db0e520be42ee89eb0d62289a359c18f0322064c3408683019228840538c428d57361c0e2867d0d46) (ReplayFast.packedGroup 6 0x7bc0df819e89bf4d8c26f930f23b5137e9b18429282a143ca058ce9259a187c987931905fa08846c18d7f065e0c7c95084dea82b5054316930f243d505656992cd261e088c79d5413a6e217342325363a82645d49b182c1162a08048ec5413a6c62a74a098ad300165034a058f88a8272a7416091891b263c829edd2e30d1d4d8e9e59363261e44229b1d0e527b6139c9d09363282318b488653db858235bca08934315a6122c9808629087a16fc8288f71218a442c88385930b3a2c54226860907c613cc9ed5411a8222a745af90c8a8232a7477f540f809e030494b540d8c5a4632a05c4e727415026286876296b319d45ac474f8bc61d3a17ac74505e91b3639f86cc81bb1d0406e53d18c5e4f424c1c62f13052bee3168afaa80f19c43d844ff8c5a13fa127c741049d02960c680a4a80b11546ca815ca543070c0e092a0a6771d1439f864e92cf4cec2c989668ecf140c206840289bf0b046b784cd01b2132406d84e309be17642bd876701f5500e18e940182ae04d29ccc56702694cee4b385870e1935be9e58d6e94a31d5c9be83b913820e8c5284f8f84464b326b7cf8f26764e646b793ff8c622c6a9e3c669252135be9e38d6f22fa334c8fb53c7a73218c435a91f49adf4e649e393fe9ac335846b753ffa3ee353428782c5251235bc79853c7a7324be49cc8631022a09cc8fc9257278e3cc29fbc00521614e669fa93f7273247da9fec60d0b414fe61bd8358a7ef18b4949914b23f23cd61608f34a7e31c4437b533b9f1e4fd48e54f8f9f1e4fdc9f8863127f2495c9cc933aa7f31bbc3188f3f1e7a143c57b92bb1e814fde7c7862f27e24fdc92b9293279248929fbc6ef0c5e1ad479e53f1a1ca002c00280091f46386c75484e701e204e405749c18c5e08d46b089c127e13e3e7c793f727f14fee0028dfea7f34e648ad53f79f1e4e6c9cc8a9d23193e3e9fc93f70c5a4a4c7c78f1924ae45727c7c62d022a13149f78f8f0a062bdc85d53f9a7ee18b49498a9d27f13e3e316848b27de101c29080051f1d4fe69cd93190662463a9fbd14327362a748ba4f8f9f1e109a9fac3cd07d21d2254ec2c1153a4c629f9c32d24ed0476160850d099a047498c53f1a6fa08d49e88d8ca7df122c20553ed8e22190a9f5c2c317bd4fa610093e78e2218fa9d4c66927514f962b3935aa7c711cc92d53798cd24de29f0d051040242429efc2010e994f761638bde823b047406d53db8d1e4f661458276a7af002475453d5843a12529e9c189031602ba9e8c2e5047206f2752c0091d494f3e39f87410dd14f362398898a7974bdc1f3897e9d3f002474f4cd984f2336437553c98cce18129e3c2351b460ee43ab83a306b94f162879288a78711cc93651cf8aee473a9e0c7110c794ef628793bc840b081419f81eaa77f17c438f53bd858e057a9ddc50309994ee6336862aa76f18a49dac71126da1be469593b387921d1a9d8c4bf084d4ebe0f781dea75b07a41178d2aa7570dfc31f53a98e224ae29d3c4550c854e9610389cb02ba11543788642a7470c7493253a18a1e13229cfc32f24c94e761da8738a7370cb498c52b98d1e1a2c3c492b8a733143c16284cd01b604746025397840e115432053958cd244729c9c7190d214e461148ad0a71f19049c6c6550ca136763888d9d26d94e1620d8404a6f31c44347536b8586364a9b1d35b0992159c281843b081210fc20683eaa677488c95d9226981f0564607532388863a3298ec67f0c7d13de2d080888563188430d84f705614c66160827aa32b0cc48ca53118906122496983e2a61f0b0491b46bf8c5a1afa977c32f24ed1c2e1e5861b07a60d7438552d388a2161c21d52c38ae635f295ec7030c7d4ae62ad84f8a55331d43465295866649da944c15901b5497638186eaa4af15dc1989270a493138c26f84949b5b00246d64f8f8c2e183c25b85a3086d316e2978c5a9e6b0cc413d472d8e5a05b477bc57d10153bce18e81ec9de315e42174edb8d1a129e253868a9dab0d8c9af834b03c93b4625b92fc95374c9401546bf8d8a1afc54d840a9b3b1bdc6c8c3a90e71363e2e584649adf08d43544d1b8d1e1a2468ac315183533663818cd899cb0cb419890ce99b30a2c3474cd3865a3012665c47716dd331e3169292997f0ecc9354c5ba5ca1b225d8c22b00cd2e462888c9297070adc927445988ae11625b7c2290f052d661f18b1109de134a590c94f264a0aba58fc48f090e0f8a58ec59d02b92c6e2ba87d30a06492209bc13701652c5e2ce843a8563064c1e9819107b20ac40644b158a2207a2584c32d2471259e21e896708752bee2908adb88361022377d3430ddd2b4e2459343256d2ac621e8a7b08712a9e198917a953b17ec0d54a9b875e49aa53dc4331a5e36743404a4f858a057a377d301091634bc377868094670e9c0bf4a3188ea10c2517c32f03c1289e069812494431e942744a178bee05fa504c46710f127fe2e6814e93bb277436449fd870e07aa4fdc4e71f1d27e62738fbc8edf1dbc3fe49f78a260b1406d49f58436119c3c149f3845207824f5c59d0879278627584d293bf142c26449dd8e46194a3b3c7a30ecd272619681de93830b4c0de49af846a0da24d6c41107e926ae17481ba933f0d4c0f549938c16185c248498385be1d5a4c0c3b102fd25fe28683f692fb154427c41f983f2)) (q (ReplayFast.packedGroup 6 0x31440ee8c4a98a307bc62881dd19fd3146289948e951707746754a7d8c42184c3128493195a00142128a8b14fa51f43ce4a7d8c42184c29c862509260f2c1ec82ef17fe2fa45fb8c15181a522c53e4a8b8c26189424983cb07b20bbc6828bfb1a8233ac6288d39157e0b141148a8aa90b1884312842528fa5212a47cc070fa235326abc2c1058e347a633c2e101c9229631083d9032a064431283dd032607542128b9910622294008893c98ab088c67c4abf957e34a4a458d38957f11d423e8d5690c7063c0c8812c8d2f063c0c8895900b224b222dc697195a184c1ec819507a618941ee83cb092208f49a2845b041e2afc6778cf925162fd45e0948b0456218c03e800517292afe656845b041e184c312869709224d141ee83cb047a07bc0ca819118aa2afc6338d3919ae30345ec84750446523a633cabf07ba0f2c11e81950322522c6338bf1175e0894a47c9590072218a633c7d703b92afe55f8bfb027a34e262accc915822ffa36cc61307a6186c1e586d89567119c91e445b87a60f7422d82168d2f1a5c0f78ab319f22b0466b4c3d8c260f4c30d83cb06b6167c0444ab38d2e06540c783dd079608f40388c0c89ef184c1e9861b079613da54ac18f03220f4c1e588471a8d1b661af85a501111a5e0f7869707ba0f2c11e8195031e01c45fa925917e11a5e34b862d24fa1b624e8c12d0b411f2e1e58613031e06441e9861b0b3e0224097835e8db31f1c66386978c4a0f7436c86630d2d1f1e309818f03220f4c30d83cb06b61f2c04446d98c26189402b849707ba0f2c11e818f032602e40728619056e1b643e389d106562a541aa8d93199233342b98ce2952b1f5c0d58cc9199a15d463649d18c26186c2d083550b3d1f1e309861b011233ec2cf46d9833a32b234bc3cb0c261ce43eb862500ae125c1ee823d195a18841ec818f03260bcc3e388df13a22adc54580cd18c6311c34b872505862acc6338c4d187a1b623ebc3d907a60f741e587d68f8f0f641e582f3032a063c23b87c71abe315454a548d8c42189421247d7845208ac945432b832a063c3eb832aa91711cc23b8bfaa9130c740ef54818c26063c0c8861b025e04b41ab859e96a70f641ee8b5289ef0d6427b52c79462341295cc195031e353c30986252522126210ac2150c4a186c9638caca4e7081c6584bad86a62eb210ac613031e06441e986250c360f741e58215042e084c22e863b24e610cc044812f06be0d640ce8ced24be19dc37b86b90e7149ce93983d307ba085410b863b0c36189422e8213087e184c0c781910796361c21e92b90cd619b4334835b28fd4ae60ce800b07b218ac34792b90d161374a40946ca90f005c40e5485980e1e760ca818f0f39520e316927ca90318b4a3e83eaa8ff04b42d15273842a0f741e99272a8fb2e742088d32842b08541078d7a8f3b273c3ce89d590be017c41f479d832a063c3ce421593aa0f4c1ee821508aa328a4eac6250c3610a44ea547b8c2606540c78625092201ca9a8c567063a022255fcabf18a6303237ac6f50c42184c0c7819107a60f2c0c9929107aa0d644239351176951e60e58297101551de2f78534a8eb18a40d88284a8e751ac0de83b106c551c61508306a86719e41d394328e431a8ca2285510bde14e234cc6990e4216042e39444a8df14e43f152798cf251b4a038683054249e46a1546d8db6306c2ad84d6a8d706ec12f81bca8d31a6497194550e391d1e39c87470be21a8aa33c5570aba135a405c80b03751ec633987b09e2b09ac0504f139e2a3c6c2398f12a8cb0ccc1979048a8c715442e383e2a3af0eac1d283c7078a0ad4157866d051105f61d680eb02f9473e1c2871aa10703ac0bf433d867a33ea840d0832102473c8e45083a8c6475c2bc9082a8c715d42b990888f4710ac2d687970f4615ea240c3ef0901518625c845ca8bf12ec22e545d84ce084aa2dc3a305e54acea2c92b3050e0bcc31481b8a8b30bac177862f0371031613e9445018a04caa2bc38302a94a3e1c1928ea8ab13bca145309861a4c2249bc309126d514e11281a6a8a318bc525c2311495252e184899f12964a12a27c66d050d5136982875aa84b1ed416e862903754c262ab9308a54719e454882b7050a0a2ca124d859b0a416482785732099361695185790aee43ba630c23f1b0a17dc630924ea8970b5c16e817ea4a30b2c9284a35946a1434875442388460ee29c3d387093151261a2823303d9511e16b81b4a88b19e426c541d8f125072a21c5bf08661692a20c297059e50c2a1fc2a1033d50ee29682e101d950dea1b8392974f0b2c43b943b101518e631c8ba6a87b19cc16f862f0d914e2604593890b7127f64fe812ca8770b3418980e4a87314dc29a8553080d50de2d185bf087150d62dc8cfb072550ce1d68288942f01c450b8074a86319e4142542f8982198a405c62905091e563ca880a82a30b740da40b7816e0542a16c34506a61cd2a15c1f7045a07a2a14c66b09b1509e334868f0d12157c18a86daa84b03c405854238a46508608980e4a83f18a421d84d909b61714a0ec5511145506e2de85510bce0f8aa0cc443085d505e25e863ca82b4dc44a8843ca8170c24187868a8637158c18d86daa6c705240975153844608a48a952a18aee49c28b7c223045645ba6c1c62d0d6935fe24589ea89bf4f2c26f41a5834a) (ReplayFast.packedGroup 6 0xf2c1e9808906ba0c741ec818f032630ac92a85751a1a30545824185a672061404483d3079631441ac83d5107a325c0c781930a2220f45f7854710ba0f741e583d50476186c312803508ba116c309849709ed20f60c28089031e06441e983cb12ae0f5441e4957800a063c0c88185025e151c22d83d907ba255c0ea819e92af0f4c0c2808907960d640c781932669232e61681391789213651e884d0026232a468ca4114c2017c4e148758fae31522a3c1850112063c42e843d0326039414080e70a8e184c3128499080218aa42ec1850112063c0c883d3079620f609783588a8f06140448195031e06441e983dd079601c411e83d5025e4c820c2c195031e0f741e5854707aa234460388750a8e20f439a83d5030a131405c859710ba255c33c859907960f4c2cb835f05120adc0ca818f03260fdc1fc81ab03522f7c02f805d172a005c4074957907a1cd42a3887507aa061426280b90b2e19e42cc83cb07a60d7c14482b710ba06540c981a91a960fda41ec7350a8e21d41ea8185098a02e42cb859907960f4c1af885d17e232f46368ce306662b440ca818f12ae20f402f83f892af01741fc485d99d64cfc5fd8d450666217243ac18f03264d4c2a383d510ea255c2b384cd19e1255e0c7819301ca0adc5668bdf180521d62b384cd199913de0ca818f032213dc3ec87c114f200dc4ab47c180b2017450741858a8e184c0c781910c3606142d092d70b3d06166a680b9031e064c0c28ceb0f822fd49a987d08f830f2c1ec83d30a8e0f541ee928b0ee3063c0c9851181ca0adc238c195031e11062888070830b151c1ea818507ba0f2c11e8770830b02e42a3845b07aa18941ee83cb0f8208ec0c280b90ace06540c88441085e10fc27b8055178911062b38a30830b21d405c845b0a8e159c065818517f62e045f58471175e11042224471832a06449298054888b2f9c0058bee8883159c09c842f086249540908445088211c418e832702da50d43bd828b0f0e35542a480ac90eb151c43a8be9056e151c22d818f17d20644096827d07aa2fc40d481bf033e2fba43ac18f07aa159c0c8812d063a02e4518885da4ee33122a3c54710ea16642ce885c952b0ac405c92c690eb0ac42a387c790ea186c312845d08b6063c0c8812d0f8e1bc43218d1690eb002464e47358a06181a2a3c2b10a8e343437ac567031e064c9dd80e68a8f0f4c1e583590562339c2b380b91a0a4cdc5e185471a1228c4a3d8bf68a8f0ac405c8d0518e618840ca81910c4a165c691833307e22e5c20f841110ea25d401b816687e30ac40028c9c85630fc415880b9031e064c61e80e505d20adc54a82b70dea31dc02b8d41098a184c0ca818f0c4a0f2c628933f0b36124c6a287351a722afc392854715051bd613d8057063a0cc40448d450ace165c37a8d28952b09cc0ca818f17f6353c6758a95249631da1f8c2b1197606540c781930c0e30f407284d107e201c41f9c1b30c550fc60c781930562039415b8cbb0c0e140c05c83f10b320fcca3e83f687e700145da43f18562181c28180b907e651f41f843f3800a2b7c5f743f187e62ffc1f88c0c9a5b116c02a4cbb85620f2c1e98273011231441ae8675017218840ca818f0c4a064c20e8cbb01ca216c01981b10c5532ee15880b928fa0f2c1e98273011231441ae8b0518cf140c1fb43f3957e0fca628c18f032204ba61ec2b104e60f640c783cb0326181c60ac0e50a5a0bb25dac27b063a02242cb83d907a60f741e58cbb066231a256fcabf07f10ac61588d71031e064c07380e50a060adc4e8c4cd0ace2ba4044485b87b206541ee819326910ac615883ed176a199c0c7819301ca039c35e862a8563063c0c980e515be0ac442d8273031e064c5da80e70a061af44e84bb58c42184c0c7819317692fa60c7819301c92b7e158885b04e6063c0c9861901ce140c318827313a3063c0c889d1159a04ba158c273056230cc42d818f0326039c2818a8b89ce132253ec567025d216e0c781931a5a216c15b80e4905b06540c8807d027220b242dcd7110b618c4139818f032209ec18e812d13a34aec38542b180160ac242ec70b031e06441e983cb1a8d1c2e309870a90b709cc30c479d8c26063c0c8861b13a2022234bc18f0326319a27bc195031e13dc34b879d007a20ec02f885a8f3b06540c781911056017c4134697831e064401d805b0072248227bc4f700721a5a27bc1950322217401e883288b713dc3ce8a7d0c0a116a53ec6710cde30f23cec45b09ee18bc65682df151513de0ca818f03221e7427b86d900e604bc23385670862063c0c8879d09ee1b64096831d032a01c410d81e119dd202e0c781930f96239c45c80d311f11f2e3e58adf019e278a3e5c0d1019a281a27bc4f70cea202c22d44f788b61e7465683d907961f2ca3d84f70c620bbc54547cb88b61f2c33b880ba52251ec3cec45b0f3a18c41ee83cb101609040dc480b833232b23ceccad14fa116c309862509260f5400580050c4218941ee83cb0332067420f880b056e0904a3e879d17f62fa460a851317132fa45c48a9117cd29f6656845b000a184c0c7862503261f1c53e84f7017219d424980e50c5606cca4246f597f635f469c44f788b61f1c0c7819109ee04b437a812e94fb32b422d83d907960bbc53e8c4b8c622a2e0cc81ba94fb07bc53e821b1516))) (q (q (ReplayFast.packedGroup 6 0xb041628bbf17c218bc35a8bdc8d4306540c88055001200040f18b528d3f13ec303c4430c0d1a5e2b3842e8c0f10bc0c7819114f913ee1e583d306ba14d4309861b011216940f6821b0872119c08b8195031e064c27d8c730f062fdc6a79343198234141fa81a7081a10440df8033172d13ee1e583d306ba14d4309861b011216940f681eb08721c2c303866b0436184c31283dd07961a5c31584fb09311a5e08b8195031e353c9668cd50402325a303c3cb07a60d7429a86130c3602242d28439022e0f2c1e9835d03da086c2338195031e322c6cf87830662304498c8d4f19b514d61e983cb06b6063c0c8812d0a6a4ce2300d3af00a914d61e983cb06b602242b385351a46339c639833324aa151c61545358db202242b38117032a063c29a8d0118de0cc49388bf5268633ac039846704f6289c1fc45358112159c29a86011922497401a83d30c4a0f7430382170cc618f2303c6431909180629a803501120f4c1ee86070d2e07bc109800b02ce180234bc5350112159c32187030dd632e400586008c0f02242b38cb124aa002c61b46018a6a159c6489255188514d6196832f192111062d1843a87f7086c0d343f18b3231421eac66f0d890ac60ce82ae850302e41ee83cb250a13ec92f416b85021994318803f0c42184c949816a850302e41ee83cb04864a1408b8d8119a2344c5af8c06830b0f641ee860081730f640ca818f07ba064c6a780b9268a061414083fd269106160438195031e353c0c2828126860ac4038821b007e0f641e983dd07964b3462742b1807e311c6668d6f290231b2140c0b9032a063c6a7934c830b02e40ca818f1a9e0f641ee934b26861e741a98d1282d7021c29a40b9832a063c6a780b900e201cc2338cad022e334410d83d91b0206ac5c58653056e0b046c587231a2619bc2d486c0822f00fc1ec83d307ba0f2c62740b9807e0f641e983dd0796313ca3e80b90cde52346998195031e353c01f83d90796319c40582eb06a6267c5d98cac817302e46998195031e353c01f86210c2614e40c2811702d6355c66082c519b905ae0ca818f1a9e0f641e5803f05e608ea08bc185032a063c6a783d9079600fc17986df047606540c78d4f07b20f2c01f82f300ae07640c88281063a07b410d81ab1982337466b85130d4209dc4f4896d0e4e0d9408b816a85030f641e5803f05e60a0413d8d1e850306540c98513180a21bc4768cc1002206a20c2c195031e353c01f8c63188e06140d5821b250a07b49d18c4c830b00fc0ca818f1a9e0f641e582f3030a08ee33b83530511061601f8c63188e0b0c626411986a6022a05cc195031e353c5c9811906a602e42384119807e2e340ca818f1a9e2e4c5cb82c1088102e601f8b8d056e0b1c1608ba927162e5a01fc23b007e10341ea885b173a02e411d83d519a103d600980ae81730ac414080b901ea00fc0c2823b1ace184c0ca818f0322186c0c98015002e20344078119022e20846ac8814850300fc0ca819103260a0400a8017101a0fc465080090016232a1f8c411007d0a06007823b07aa0f641ee81d5050232b40ca8191105200fc004800b0822232a140c03f031e06440c98013113a22cc14080090016069c3b88059175e04e45f34281834e1dc499740f5831e064c07a403f807e002c1f88ca1050200fc0058193031e08ec07385030172061465484cd0ace15dc044835319710a0611d803f001606146b38c6881eb2dfc072403f847606146b3818f03261cd405c80e70a0600fc07a8c0317d6133457b856718320d4c04440f58c0e1cd201fc18f032608ec39a80e5056e039c2818697017206146b3803f18fa323c266856709921a7c04484dd0d960a0413e868d191500fe0c2823b0326063c39a80e70a0602e401f8c31099a159c2bb808906a6310a01fd337030a08ec0c781930e6a039415b80e70a0602e41ea83d907a60f741e5803f179e2efc26681ab0aee086c9428be4807f1bd40c78193047603940738697017206146b38613032a064430d807d0272209c406883101e603d41fd8833003600fc020849f04a210fc21c85a1011220dca16827d0b5a20e4416836d0db91cd699b83f1047606146b38bc518ee30b409c823b07aa1bd400783f111491bd637a800117391bd61f886f517320fc40028ca08deb08ec0c28d670c260f640c783d30c360f740c980b90d2e039c28186f50006001439a808903d6168c0f6821919f61e6415a4735847606141a98ca9030a08ec6b38c6915ee32e237ac23b030a359c5c78b9b099a159c2bb8bad0111181e0c781930476039407380b9268a10049a1879d050218aa1f8c73507ed0ac60c2823b1ace320211dc607056208ec68283f1172e18662088c6684770ac40c9818f01ce14bc68f823b01ca0adc20085031a32057c69192bb1a3908ee15880b91a1a08ec37a843c8a8f002c64e423ba67206141588195031e08ec5fb8d4f0c3251ea11dc23b0ace0ac468481850a8e31cc54a94808a8f08ec2b382b11a12184c30d8115152a168211dc2b11a12063c0c98c5118e6039c281823b01721f4c686451188ee49b211dc193031e0ac411d8cc101ce140c0ca81851a9e2fdc68487d11a0908ee1588c5118e63424309862503421864682947b17ee124c23a851100fa2e5c001823a8a2306540c781911066210c08c888a84770ac40d08c5118e6) (ReplayFast.packedGroup 6 0x4ccc23844fb8886045c0c7819102b20cac49581410272080461b4445822e30bc5ff81390883056408f93510a8d0fce5f78117031e06440ac892b0272307a10cc0a5027e00e410c8d86865706540c78191065624ac01b8840865706540c78191007a00ec41342198dea19a401a862107b20f4c1ee832b0016086438883f309e2021c26b86890d5a1b6a1f9c0b9022e0454309861b0b42022418e8353195235bc2ba927117ed0cae9f6832a827f029401c845b1b0e4fb409f832b801632c209fc45b19ee354408a803f032a063c1e983cb0886506421685670aea119c044831d06b232c46b681e10d4616a410d8503056e13dc03b8005171102961ec819503220f4c1ee83cb027e0cac22d80a500aa2f1c5de81950322015408a80390c420f4c30d83cb07e62ebc30085670aea02245e58359288a2f5400593ed0a010fce08b8ccb17b10cae1f9800917a104fe01c819503220c7409f80a501720cac36e8bae865706540c8844106564cac220c0890ace00245e38d7d17b10fce0ca819126560cae9398054827f0c7404480390c26186c08a85a107b206540c883d307ba0f2c0ec832d08b601545e185b9027e2ef433a803f0c42002c150862b26661f8a09fc31d011616e433a803f0c420f2c9c48bbb00160a8431586bd0fc500e609f803917a104fe09f80390dd64cf2052c195032234b45e04039888a320422084450db213ec1f980a5032a063c6a786130c36169401c832b032a063c996842c865713ec1f98441088a1b64309861b0b4a02940ca818f1a9e00e46b185350656352229ac117031e064c2bb84cd1422033c47f4039822e06540c984431ac60cac6a48577099a048c0928039019e2082195c03f07b20f2c33c84db288a13741958c2f1aaa0a2c315828508e31af417940a58c26186c2d28117014a110c63c8bff02b211c408f8139185e0cae37d8d5a814b0f641e983dd079602941958c79192201ac5eb432b865611c608b85351a9211c46bb4535822e49c495085751ac50cae5ff874918050296309861b0b4a045c0ca818f032619e426d94450a0613741958b851ac631e45ff815924e24a2408f88bb108215c42b682f900fe0fac2a680a48657184c30d85a50cf20cac26d44718af249c2195c6130c36169408b818f0c4a0f2c39b8497065630646cd8c9108ee0564507432b807e0f741e5832b04864ccc315432b86562fac606857916862d043268aa8865706540c7832b0fb215e43e08623190d11166288567027e110427d8d670a69110609f84fb0882359c6794441827e13ec2229343268a119c2208471022e06540c783d30796353c1af8ceb01160fe416f851319fd1106309861b088111c6222934508ce0fcc64093430876159c0918471184633141fa841100062e4a238c445268a119c2228471022e11149a1803507e610ec2b38123024a034c1fc88cb00163282222c4fb0c26186c1e5844517d610ec2d186790e6a1cdc643879918da364c08b82b7058e323c31692628e6b184c31284990871181e2b39270888b045c1f9843b0ace49c492a84448c0306540c781e1043610c42338076828306540c78191138e248401c883a827f0fcc0ca818f0c02050439a8607027e2ffa3b8c21b03c1181e0ec86070db11cd60a081d908b618041f981e1043613dc2338d4d0e4f110c21646f58016328a0a0c3f303c210e410d81410c0200fc31086130c4a126437a8229044a2fc4318924f056e2fbc00580051712140c97546f5843630341118cd70c6206e40df86f51746001465a46f5822e01f400c80f11872002c65a414187e6050209fc13f03c118061f986f50c022ebc0a0c14103c118060ca81910c011bd61f98195032218040f0822917b114d6a0c8cee87e70c740c78191025a0fcc0058535193232e41998c688a6b13ec00586130c3602240c781910a6a04b42d2808b056e10e40f6821b0dea06ac64b46f58a6a19e495c43f38c26186c18e8089031e064427d8535025a169433c83d907ba1bd40f581ed07e61c9c5d981d3268e4cdc006472787ba0f2c9a1824287e707b4045867907e51bd699b831d09f614d4045818f032204b437a872705be16e439a87710f3319e49484771807e19e431086130a721f8c1508c688e6b0c7429a808b05be063c0c8812d0c26186c04485a50b720a2c2b38117032a1cd41998da118862f9409c854718324d0c0398d4508ce2b8a39ac11707b20f4c1ee83cb184e2f0409c87352686151c5fa4735807e188430985391a8613746aa4727997a31b41998ce28deb4cdc08b831d0112063c0c88535025a00fc1e581a12712022c15b85b90516159c37a8c9118862f9409c8d55024202b426e8159019e350c60c8529268a22346a246f5834206540c783dd079608f403886f506662fac6c98c868deb2fd46c98cf88d3f04e42a3c159024114d60448613031e064430d947e89f7063c0c884fb158e13ec34f853507e2045c6849319199230146af93c91ab514d629a84fb18a2159c35086f50a8e4d6c61546f5a9021bd4385c1910326132c99482788deb045c9aa84df07b20f4c1ee83cb26b6309461f862f0d6a30ea350c1171a1a4c646668c051ae618bc35a8d708d3f14d434f86a10dd609ec5e146eb832a064436ec0550d83002493946a18a6a13ec4318117032a064415b86c100aa081c3508d1705823352360c1171786)) (q (ReplayFast.packedGroup 6 0x152e0c585b7014e152a1b2c73f06ca1b9c36345e58bca017c326872c8f5b128c3d6493786921c041d7828892570e642f1816c924318742aa8665093123fe1e283d1048123662f4849690170d741b083a503d11e7e735880b1ce514ee31e93730c810f0616181a8877f0dfc14043bd877a0efc1e080fb8a7603ea3aec75d0ea64c7c3cf83bf01f1233633584f109ad02361bb808c919706242dd8c890d0922ee136927e8b6306242d887ce883f107c2478460916714ac26a48a78bda0602126c059049a023a452c187094a016c451c5e30e7922761eb83cf0142185c0aa4897874e060a446c5c5096e0baa10ac4bb04291a6e34d87288e1f1c3c44688d301a62332446c0cd019e291a387c9bf116603444dd44818bb61202371c745136105162ef80d30289191e3a283950c8e1b8c2f086c68b5f16bc387488b8a4a17f42f680e690eb3c5c8a9912690df0de41d2828090c727ac2ce83570bfd2176a158281069611c242dc4b51e29211e0bb816f00de07b46d1835c90871af49b8852b0916122426a87890c4121060b780e4907b133c347483b86620cb47094837a4f6385a416c3250bca0cb419781691dee1ca20bec17d030120867ba91009033110c3a4447f893e10ac23f481590163a9c1968e7290170ccc1978e6c81230054048479b8ba6131c29f8a210f351e8e2ea849f0f450ace1e883d705651f66189810a8faf166c96d80c50fb90f7e174852d07be337a3e6c5e908c11f1e318868126ea17a4175418581ce03b42ae81848f8305bc07347b3a87614b410c812b0d451e76097837d06b51d862f685f30d451d4619f89fc8e6b18b433281bd037600a4975860d0abe0f543e686c28e1b03f407341d1839e0744140470b89ae25ec26d46f5882225fa375c56709a900e601c8a9a8dbb00e4a3146d980725072368c03928291b0601c88a28d7b00e4a0f46a98072252a350c0392835189601c944c8c4700e449b462180724e1a30dc03928e5184e01c896688b300e422c460180724c422fdc0391da9173e01c8a7a8adb00e4558454f80722d622a6c039163d14d601c875089f700e438642118072084227bc0390a9d0e5e01c839689a700e4368447180724b6222dc0392609111601c935e888300e46c643fd80724a7a1f9c0391af10fc601c92b687c700e435443dd80722f6a015c03900550f6601c8b1087a700e42e743cb80721d821b1c03912a10cae01c87b285d700e41f1428180720d8a10cc2e1271508560259376832b05d462e419388ea0fd20c8c16f164a063e0738185861a044a0b5c3ab00ed050618e8c04817327144b640a58cea134a02ac473164d00fe2948680807318840a080b907b218b436d8055014a18a41e5803f0c620bcc142818f03224b5c1ee8039042a186c312933708ca34ac3af86631a7651c46564141814a4ee46c340a5814a344c0a0816b0ace4d6c61940a5831e06440528055025a0c741f886a082d7314402a4141831e064402a812d063a04bc2b3870a80ab320405280391af6115405c934317a2301c02a81391866002c65641178cda4a4205ccd33017205041fb40b9822e1894310841d0a0614342898d691b1602e40a0d47d000a32b205cc039087e045c01f83d907960fac4058d8709ba4f246a182ea814b00e430d8625266e1172044c00708b901562208116807300e408b83d307ba0f2c02a8b17267200d405280b902d605640a08213043206141ac80890ace151c09c800b022e30ac6b78c30830b015405280b9267205ac01c843924be19dc08b815900ae184c31284670f06018c03e8499032a064c94883fd030a21d43eb80331c050866659803882d7029401c8055162e31bc0b5859701120c7458b821882d7029401c8055162e31bc05c816b267108669d7844482d7045c21c843b08ce159c0b58c8704522bfc032806703de00ec067821882d70f2c1e983d907ba13345eb40b98072015458b811707b20f4c1ee83cb01722fac9a19345196631dc233889917ad02e601c8055196635a402a8039022e02946b780b926862fd45fb8c0d0cee04fc9488bf0827f48e4112831d24860a2205cc055022e35bc01c843b19664ce4052803f0c42184c29980b90a1e14346a08ceb1a0a34e409f8cc524b2089419580d3035504fe337943d05be344205cc055159a10ea052c03900aa2c5c08b86130c4a10ec21c80b90ace165c23380a518062fac6b78bf705021262052c11707b20f4c1ee83cb014a2f5c09f889918ed04fe1e583d307b20f745eb86210c4a05ac9ad88971839029693885fb0f0501560ca8191014a04fc1f98bb700aa1b0422d43f380720fcc09f8039032a064422d805517aa4fb45ee413f814a00e409f844318f235441f9845b27da356a1f9c18f0322211ca40413f814a00e408b813f0172116c10c8141019e03341f9844599164fb464243f38172063c0c8884725ae0fcc4e887c7025d0fce9a28467085a35220a0c32b028108660c881930432229a09fc039014a04fc1f9845b08e24fb467e84451ab511c66a8845b19ee1116216842f08ce159c27b8089043628021f9c039014a32040c7819126b104fe0c7819117d64d6422d813e843306540c988d9006e206209fcc1127da302a052c039022e00fc1ec818f03220f2c0c980a5027e02e410c844508860fcc27d8be7027224ac4538c11019e033495d899112d2) (q (ReplayFast.packedGroup 6 0x18fc25c810e81234fb4388863f097219a434480910b7e17ac17586d30c2218aa048d3ed0e2218fc25c866901222f02044c669011218aa048c60d119d022638886690d12022437f86f90d4e1842044c09126f20a8c1bc86690e221a2431f93ed062a02240a38b98811312e40444091a6f20de433487110d1218fc048850327da12e418a86df095216fc37988f30556350c13e835506a60d24140826d04c609bc43a815301d2224c03b8373204e140c38788ad01a6034436d88b5279213a21b9c50302a6350c2b386690e221a249bc83150dbe1e9445088ad05d61b6c2e885910c5a0dcc45c88c911d6204c47488ef0e7e129429f88ca9173029c52648ad8a7a157c3a948938b7e17a495248758ac618d407685ed05d51e966a1815300ee03a47708f572052401411488dd151a029c4a942aba7da4de433487110d1218fc2548379062a0aac15747538ea6034c06888bd1172226c1ac88c68ea722841cf85df019e232447388e911de1cfc25088ca873f27944f189ef06b3176c250874111950aae2df84b90012043e22e859d06b102469f687110c7e12e4334868926f20c5415584a90ace16fc0488a9507b20bac2ca85eb0bda179c2c886f906f223cc95d86db0d264f24331872d0c5a1abc123826304de0d6403b86df06a603b4087883506e61d4c05389a912ba26544b68931073e27142f2475391c623b446984e9834621d21b9cfb71f4249347d64091a6f219a43888689055612a431586690e221a2436985550abe158c29e93ed0b7e18fc25c86df0c221be44798663048e09b4131826f106a197c0488b371502245c5368893134e0c0c00b803706e6029c97f40918e821c1c3fb87f90ffa1e943a984e9012222b44a6894312ba062c1ba830307b60e7c4d44091814e23e446d881f11a600dc2558090906b2d9441a8b6714fe299455c890d133a1d041ba8303073e304c34244a9862a19a45cc862b028f1a9c36d860d1b3902de18a8b371502245c3a58425016e00b400789a7028e224a155d37905460aac2548bc28d8f0bdc3634bc3a6f20a8c15593ed0e2218fc25c86690d122f0c2df82eb0da618ac30886f9011302241ac465f8b6e16d44d343598cc60f2432f8358811316fc2ce80888c2318449db4bc38e2219a43448b9917834db41d48739173b1a9c31544a9a7da1c4431f84b90cd21a2430684a9119e2e62254c60b27da1c4431f84b90cd216542f585910df2117433183c904c6324c1ac425584aa12a432d44038c5a14a4201468385c214b43414b95a80e0b7c3178b948d0750c43518d430d062e72354c5e70a7218542d2411982321aa43aa495186a21c144a881ea85cb0b740b78ba701ca0b9419d8347050229f4118826b00e10cee05d828285cb052c19d812c85a70b94169828097130a6414e82808d77166c62f87dd06aa4b6c34386fd075e1aec3a341538bda420a064c2a3289e233427886fb0192001c5c485c302a518e625c8638977f19c426d46a588221a925dec34d05012eee12f83ab035a08f2056c0f10159080e1e7820313752ede31881b89303001c00482ae91e301cc4c08074919323c406988c8976b3d74273902a8e57183430a872a949b033c06889e6906b06340c48834919f1cbc36d83d70cc521b61ce85e48d8f1cfc363481d903a521c43e481d802a004447b40cd9122211440e886d073e03342f2484f844a08ac76c42b3833e002c1594013949a233c009884e93f727ec8c240f7814e03da5d7c6f125c50e861d08728975b0e0ca074ba98cf20b745ca82848a67183c30e85329747156c3418c7505092e76045811b0d852e6e2f485ed00f12e6633493f0953719c454d4b97a8622e565c6808a9727162c4b44b8f8b5231d4a384b8da8d606f4992886e9713133c09480c884a714ac0c28d42828f094c0a34457841e115c9f6483d8cd61bc441e4b8585be4b6a5c0c6290d1912c625884bf00e51096337862b0c5a10925bfc48508712de62049477080d1f962fb806f0fc92d6628f810501d503f607e80e486fb4b5457e837d02a91b160758ccf0d8901b625a806c96a70a8c9984ad995b20a1a5a1c2a315b2513a5a0c9fd056e492a58fc3a3075a04b20dbc62f03960b4c0db4b1189761902504ca1914122c9256fc2f303920a0256dc3c905ae0752566c47d16dd2afe165947880c701f40314a7b8cee29ea558c1571553140c0764a9b8c5a14a41e1c4db06db135c20593750bd216f498582ea85f309441b683c281ef0be406880f68c470de43114a958bd212bc1754a7d846206d253dc35314430a1c510828894f3324c9cb8d3718f5291e33884d909ae15fc28e82ea948317dc557409f826a04bc1be929680db01b404f4a3d896a0baa513c4770e4d288618481ed03d635ac0154a1184fa09fc5a44a0f85b20d1414149fd8c6206ea4f4c4090e1a039c080842682b71904321871902b5274629382ea90b701c442d8078938f2de48424897825e225c099404d98be166c3a68357009a04ca4ddc1eb03d20d2c19f89ba937f148c56d49bb845a0a024d8c6d909b1267e2f48587090a0baa4c8c173025d25ee2cb84d892d31a8c36c94448f671ecc6c4943a92cf0a0c19581ea92af0b749274951850e4d74015494b8cee4b6c35487428d37177434d415b84da0c2c1404147828e00dc0ad472d84da198a164c2f703460b22126c4ab0499) (ReplayFast.packedGroup 6 0x61c3a0808d04b20bdc1bb8c1281bb037417b81290e52268c55e8b6d16d60ddc164879303121b8a094c803100a4ba43c982c912b61a1455d40dd95ea279c546886d15c9012e1c0831505020e3c065863501460ab41098035009604a44b580dd15e504a606982f7108a24bc5128a2304b61ee207bc0f714ca29144de80d3027503de07b87291006202497487810b6a29b452489c311a22984069892a81ef29bc53b8a6314e6252429f8741019b128c4654091a6f219a4388868901120e0418a863d0da6016c06882810e622e6437c834f0bce174430793c925ce1a542df8a95074e21bc311838f0d261b7c04880cd027603dc3948a6f11ae29dc5318a730a86062c09440f790062014974931f0b6a29b40a988d501ee292209dca69137a28fc4368a5c819b1a4c36f8247031604ec00780170022109410a887f10f6220c44081d3019904ee181824b049e03e43b287ff0e5227c409d89da849f150c2a48a1e84970c0c125824f0742201498f80f90a8615245a2424f86062d4455b8aef0a8604ea125c3030496093c02f816d0efe4c7c3c980f90592150c2a48af0849f25845678abd15961d042a484a30a95092e1d0886d100a4c7c07c85430a922ae2123c2471136227c454886d1161091e125824711c2244c43688be848f06242db8247055e093c29f891910da238a125c1891212242c46f88e9120e0ddc324824b0d8d0abe251891d10da2392127c41d0d9a247a123c247118102469bc86690e221a240448381062a18f4369805b01a20a043988b990b1a1be41a785e7075218b430785bf27921a4c32b8090848f231c46288bd03a7128c088412989461072048c08926f20e0433487110d120c5414086f9074e188c5cc85bf152a21bc1a6831d00ee091c254819d03a61c3c04880330f96005c0944247a6f219a43888689062a1be4437808907020a041d3834f0d2a2e642b38623069a4bd405cc07701d20c740f784a500b2077c765405b889a114417585910e5e2e6202cc07701720dcc25484e900b2029c123805a817301dc05c82af049e1fac09c8e471c82493471f42af855e241455088bc855f22e40538b4480b312a427480a7125a20cc02c895880b7248c02d882a849f12a405384e8848f12a4274805f00ba029c41341299c1a38ac4f98dc281a319a4388868901a22e7437c41118a7e1072068c6690c56091c068808904ca0974104820b0cd21c4434486d30d2618f49bc8381062a1b7c353862d0d5e1ab45cc809109c216240948a95022a0d5422e82af093a028c0888b65166e2ddc32f85450d9904460c381111286262c4ca896d133a26944ae89a905ee15142f183990c96093a123c0d10112082c33487110d121b4c31e86df25761a9c31686ad173202442708589025604a454a845d145228544988a2d140e28ac50f849d0e8a17842a288ca81a319a438886890c7a140c2708b9d01a105162d5879a81a34de404483810cd21c44344831504120d5415780a318be0454133826504ba091c36986930c7a1b7c5cc80d10b12165409482eb152a0f2c24e8145073f1abc31541458c0614fc0a285df07760e7c1cd869b1006201c97487ab0b6a28344ec8a1b1096017432684808bbf14fc0c385df01a610745708aed15262c044388b0707de193402c87ac828b14fc0a2839f030e177c20e8aed152621b4583439f873e249a0a2c14507760e6c34d85dd0a7e200c40292e90f4e145c2da8a0d07de286a2dac5b50e0d0eee51d81111275051629f81870bbe0e6420e816902a61dec2db814507761e1a301c6030bbe1844069839902d21dfc3c0879310121a6c53482c9157918464b5811115e5180e4978111144910763a085b50839138604481fb04160f2433487110d124fe46a1927d09c21a9c5cc45e58c2a187422e43a9862a19a4140862307522e6436486db0c2a4ff22b1c6ff0df217ac2d086170b7e18f4272c2690cc5024604884b7282d13862df85a10c1e1172252c381041e08441a482ae883b1e5c974870681ef14fc07b4147876600aa087c7110cd209a41e982810df21cc4331861d0db5034638886690df22e642df85ed0256168205bc5bf0bce0baa048c55f083902269f68091173216fc2b393790e2219a437c8379011218fc25c8689062a1b7c95d81470db62a5417586930cc61cb431686af0d5a17442ca85ed0b22091c131826f00ee043c151936111e621d407680b701a20dcc25484e90316138427280a702a61d0438387f10fee1fec3ff931f0f9e129441383a11071129604284a501f20c0c49f44e9819a13a45098059155913a602d805d13a5033644380cd10c912a63de881b101e017c40843739dbe3b9c9268edc81a312a427084e50172029c1b98919122e241440f873f01a10dce464873f06e6034c3668813094a23a21b9c80f118e22f4068c4a5119502e605c88a101a6034444d40b780ee1b7c15584a9016e02e42868f650a8e3b3205bc4b90dbe16dc1b986030a7e15142a480b711b6207c01b80dc895320d452688bf01a623aa1b9c41d08ba1d4c01a80dd1d9228aa155cf5b1ea649347aa4153933226e449c895f12e20e6c2f241478cd21c44344855f0ac618349f68091173216fc37c8089098a18fc9bc810f05464d841aa83490b422e2422a826d04de00cc006410f8cd21c44344809117324de437c8379062a26049f685bf0e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa02246c503246912065c4840288ff19dc14493030df90cf634c8385067911ee1aa87dd162e16745d6813288db140c5924459a4ee2cfc5ef41cf839e29f2062d445011616e409980c5251d109628587628313061c0c48120883f159c92a414f829e170ca2a42f585ea0a1213ec37904fa30a21dfc3a5077d044e1c4863b1e9d02ee18980bb02251076185831128610e761e4839c882f1c5c31f4403867a33b41dec2cb05010eee9b8843b08a20baa1dac1391cf90ea623e83f48743123417540d782b203c406b439d84d6285a1cdc317264d0e662338652871f0f1c0eb438184c61982017c8f1005e4ec21bbcb8325610dce15b89dc86d708cc140436385a613da1acd2bf0e6d0d3621e803119ea0ee2182c80b03d50c0e2bf82ea85fb137400889fa85f31a2c347855b18e90bde3d882df05eb2e3414442c9a84603b2156c8150f3e3a4c1988ea0824f0ab409342b185d203b2157c5bd26161f1a156c60f083d0aae1b586468317062c3ae426f8abe2482132c2fd05f1096e1858ade832b183c0ca4259819628d2127c3c715b5092e33b8936848f2afc93c420b874a1892094c72b0251074e33a897a831b0e6c34d41538bd2510a0a3c33908c504ee1bf8bae825316fc54a41278ab22232088c5c1116d043e2fc939c81f719a46ce40f9845a2f8a07bd2fb176d03a616e80ea81bb14cc35040d382ca0984657824281a30ec41d580e4819f02fc34540cd865a078205cc4c11621029e2a984bf05d5027616182c51ff9023e2ea808e812309bca17408f88fe16b45754089a0320b0c820405f844608a48ab401181120044134936700bd02361d983a50df1017e044801126f20e0433487110d120c541348281021e18ac33186170c1e187436d87310d5a1be45cc8349069a0ac41c082ad09ae084c63d85a080bb17b41d3812b0301016e2f88d9080b31bfc2f586f88097128c32d4033895e2a541b18b98802728445a483a305d90046388863d26f202241c086690d120c5436f804b0db60c6c68a94270c3a183429e8059028e016c066809108aa48d44f5869500be004402e803301ba02346ce939d0e721bcc03b83c9257e0ebc10980e90e1e0ab40478013109a1fa41148f511cbe04e47e9408f9baa36a409c8dc680bb0cac95f929880231a540df80330022023c0c580170172027406880a70bb6128420e805d1129029e4cb80cf16b501760c585db083a26cc56485b7014e01741de40d1934a2dcc067c7790ede1a1204ec88f13422da45b18b4709561d0404e40b9802e0c0c3b68e271bc6385c3ef8d6f261a03e2047c1bf006602e4255808f1156243c488890d12061d1404ec5db1195023e255818d011e246c48a80d1120d023e00a84ab04ae06343a2876d1c5e389c3ef84e3024e1ea43e7808f082e11ec92d40118d2a004405c88f711fa23e447d88f5031a034a02fc267013a0a041da80788023062c34a80f7273a0044598887d165e2cac5998aa3140a1d142dd805e802316dc053801111022cd459d8b2d154a282c3a0805f873a033c45240118e8a004442f887b107e128c1ce805f10fe062c2ed80cf0e79004612c83030022273c25680fa81ef20c44c689871316263c0698988819b4de433487110d120c5402c804b0db618346c880cc81a712b4068c5db02210336388863d01124de433493610d12012c68a831500b2051c36d860d0c3a18541c086ff01a611540f693b30425023606e808d10a2296c52b8a5914a616ec066408d81ee03442558741011a232c3fc87db060a29ac2ed8a5e81ef215c429835910b1037649f893d105225044a189470bb612840c6841c81a7350c2d092db075e084422e40d194ce29b45308a710b6e03362ed82f48173207c406881b102e0d64411405b8e22012c9bc86690d12345418a86db0c7a022402d86ff086602446a1856316924b6a048d37901120e0433487110d120c544c085e480b7016433487110d124de418a804b0db618346c840598cd24de43888689062a022431e804b1a2a1b6c30a860d0df22e64a13809100b20c6c02d83c9041207ec132826727f200cc151800c80b719a49bc87110d120c54044863d0096345436d86150c1a1be45cc809100b20e04140834d00b502465cc87110cd21be49bc80890d120c542ce83d30416179202dc19d0425016622a84d70b41012e388863d26f202241c086690d120c5434993c90da6016c06882810e621be45cc831d069e0d34311886f074e159c2df8a950d2a4b9c02585a1079611641758cdf0806084c31584bb055a1ab431a803300b202e415584a924e2271c3e5404ba6f219a43888689062a02249e4863d0da6016c06892e707020a0439886f9069e1a545cc85bf152a0e9c4378623069a0e3c34986df0ba2179c04880f7009604a406680d301960372069c53f02a606242db80d3027628ec5678b7d00be1d1425188a282771cfc394880510121e9c3c087cf0a2e11b4251816d146d034e5768b61156a1ca43ca82c8819b14fc2da87f10ffe1dec3c887b70e5204ec066818701a605b420e8517059211b455b40cd8e8224ec51c80cd143904ee3a08aef12e60334581412987020c54140838f0252032c09d85b50fe21ffc3bd872916a228b4562805f02d904ee5618a2b16ee21b45a741298702037631a82ad10cd012e1c0831505020e3c06e804b143e2d945b18af1133a) (ReplayFast.packedGroup 6 0x4d23fcd38d27cd1ce69b68b2927d90166388866906ae1f5402c86f9011a1ce202dd36d00b62e62046c6690e2202323f8cc090b361aec3ee92db06aa1f5c23f8309056a1c5c19e479388e61e4a3efc675247614ac2c684d702fa06149bf83c7114d1f1e0c284d68f0b140c1e1466f88b2401a328c52b0e1916de15b8ab088f711648c444539b0647da1e5c01109ba0f320fcc4e71f61044e1a98cfa802b14d487e8113002a2c5c58e859d03f211ec12a90d909be3faa19bc4df1fbd07e6089801513d6119c2ce8b1d03f216dc78441f9822600540d081f9163a431a12ac04f25a907e658b84530b3a2c741ab87d5066e07e41214113879619bc0898015162e16744f586df090a119c1fa83f90a1a095423285cd25aa3fa212ac50308ce114412a8fed082205bc1be870d1be9095611292590ca619440d5818d18fe0952089c113002919be1e5801502262c5c4f584af08ce16741f684990bee04d42db831d24723c2a089c11321890f2e33783cb002a27ac2ce847b0916434487384df044a3f8c5008afc8cdf0f2c00a8f0713d6119c2ce85b784460784a0180fe87970f2c00a89eb0226122c85f4015802a41421e5c0150b6e19bc0898eff217a43246c982c307964332337c0150b6e411c82484ab0796415a2dbca7b08f6411a089c59d162e0d5c3ea874d0226218c1d986fc81ff088c03340158fbe03fc00a85b70cde4e94883466f8f8e431c63d811d88ce26b200ac7df002a431407fcb09221100563ef866f023a3fa43378785002a1f7c3b18ad70a060adc07680eb02ee03fc8838d99050211145f14785801a19bc3ef811d1fd219bc3ef80031cfa1d8c56b8503056e03ac0778f710272139c057466f8fbe16dc59c8b090ff116de00a87df0b6e19bc56987eb09564312337d0bf095643aa2dbc693079719bc3f8425788360f2a00ac5b70fbe3c1c36f87632212364c15c8ca508fa08ac1fa8065002a095c0e387850ffe063432945b78fbe16dc78587fb27e643223fdc4ab0ff31fc433791188b6f1f7c58487df1ade04542db87df09561fde3f8866f27291fc631587eba82243922dbceff217e3f7c6c982b705864334337862d0b6d1f7e3ef90d68fd3137400888208fbf29ec33b87cfa18a04fc88447cba6b63dc23e3c0011bd11ef619692548f73499c03347b797be46223d8c1bf034d1eb67078e1126d6381a37bcf211e7e2ce479246498e220ad22c4d2350b12149428d85328a9f18a42cb8649087a4dc420084890a9d192628d89e08b13074c91a86750b2e0c8429285888b6f316c32445898b6e171c37f85890ded1eae16682848f5313c400847a58886314a3abd37d0eae0c2c6b582ee8f3f0e6c0eb479da6fa29443ab823505a20b8c220479b86d20ba466186490bee31aa1eec2350eae368c6b583dc8ef310c43bc84cc8f2f140c5df4795865e4ac44eb81e08f270fe458984308d3719dc16e869a8f231c641af4095812a23c23c7c225145d1b2e208923e8d3b1c8c365869c86db14ac1b6478785161e3a3b6c76d08111e0607292ad01d51dd607581bf0ee91dfe55f845b287d120694e848085ef19cc17b477988ce25e23b7c50b126512765c4944e872f0e5c1a2849c8de319e415085a90b720be41d1813b0de21c642d3835e82370b7c08d808a817f02fc075436d8cd60db42fe476d8de6101a3b2c54d08091d76295836d24751d4e4248c708e8b080458a424f854219b42d482f9049e0b7412d837f050d1d0627586348e7f1604a2a473d88764dc46c74737886226d4266472f899e25f20b1c1630e5e47cc23a91da8e5f11f423b91ca8e5b0cbc13c472b9b6e110c71047298f3a04d2387c37906b51c1e0788f828de7146c2a646e3865a0cbc84c46cd8bea1c7a2a4c5ef05d5124e2f7854909251b1e4d884da82fb05f407346ad8ce2136436c8bbe8d431a84356919520dd1ab6197832d21391a868b691bf066641e234dc7b5171a4a6a34ccb990bea03ea34ac3a504791a3e20c82ea8d0b519c086465f89ca190a32bc38925c610ea325c4b30871192629780ec8c8f0f4412146358ce2291c2c584d888970dfc22543a1890a0e82312c679055d188e2ac85531a85063e0c780ec826f04dc099461182aa04ca301c4090c52236491d43158c5217ac36d83cf062a4b722f5c629170217ac34445f9a86605fa2f8c679144117862f09169154e41aa2f0c5f10bc20ccc8d145f1a0ea0cbc84445eb870a1c722f1c4db09aa19ac42445e186620cb48bd45df86060bac60b843687e719e41f98a208bab0bac3c48a4687fb23c4053840687e7107419c834507e60ff22e8d449050116ee37f805b0ded16de59e805b161516d61128b8a8b5b23c40508c5907922ff22d5c533077616ac21c40b7816e180421c40b788a2113405b86c08b57120c18145a1865e27ca2c4c52900b5158e50c807304c232322a5d3010b7e1b3a2a4c52305d50f6633a82eb07b2149c26d4383a47614ac314840a867705bc0728afd025a0a0c19d83831ec10abe31884d7055e136a2a2c5990d7914fe19992a08607162c181453388a2113417544e9858e4a22271c1c903960a02270c37f0d1d1306151944e895b19a4389868a89570b0c56b44a9804e158421344a5a1a641348778d6f1fc900ae1178237005621bc0f544a38ec228ca250c22d06720a0208dc4cf023650f224ec33917c6)) (q (ReplayFast.packedGroup 6 0x242dc8e3d0746110c39982f307ae1074a058243287e080431d884f1555022632887eb034211fc23d81a5011111fe02880891e7e01443f586511e4a3d0479d82c30e8a1e3c790447b80a23b8c0f2ca9b00a2079432887eb01120cf60d080cb1e7a16a415085b9063a0e8c179841d287e07bc10081df1e4108ee33c85a9054216e41d182f3079e51a4a0541e59536194402887eb011207947948f27058e06ac10d8225269e3c7a0f2d2cd04364d3c790930f1e75022679c80519536022402886750fd619440d081e5067a069411d866e867b0224028833d03ca19d43f586510c3e046423d847e8c3f362433a852b2476039c6a1800b0b021bc4297d4670a0111fe33a811908b2402a23dc13f2011079604480510cea1fac32881a101960794433823b08f611fc23b822b0f0604fc839447f88b2466223dc65103421fac02880890196079411d8675058e364c23d423b8eaa08ec1a9829705e60eac0f341e58112014433a86510232079432880510112046433a847e83cb464c09f81e488ff21fc0f2c4592321069633a852b247630242c6817d28ce002c3f186750e220e5423f40898112194402887eb0cea06940f287ac834b02243288051034a1fac33a81a10a5e187c388839508fe40f423b822b0ff207bc1008ac1201d187e90f888d208114be16092cd1b26086c111934f23310e5600982f8811314bc1ca865100a206943f5861f056e0224388901308ff19d423f4089a382221c044452f8ca206943f582c31b261d143db43958ca206943f582c70c3e0b1c9668d930e8a088c8c441a58ca206941ca852e8f5b470c446901a8a5f48ac443903a872b1fac328922b16be07920d2c0510ca21fac0d283950a5e14ac60488cd000a1f7a297d01526d640c21cac7eb0ca20b1c6c9887d19d24b343bb8c0527ba06fc10d828b063a0014004819f03da3a6c0f7852f0f5906960d2865111260b0c1ca888723750e561619014834b1944163889280a32a6c02887eb0ca2002c0d282a1000a16e41ca889b8cf248ec02e8252872b16a415085b907460adc0d0867905e60f3c20e940b287e51a41008ad9200e0e546c99198872b21fc8c441a58ca21fac028800b085206941b9c6790a56350c3f1882f0ab20e5420241a5a066488c1638d932439014632881a500a218b4338875d0a520dcc81848879b26223c15b815724dd014644d87eb00a217f42b38d7d28322a3a028c89b0a56014431484db110e4872028c89f113619440d0842900a1227e44d92170bfa159c21884772429226e0d286511136406c80e901708ee08ac541489b834a1fac328889b113e1d141619034913f227c81e90430f1e403a44fd36b27d6402a44dd03926d640ea44ac00b1f79069654d86510fd606940f2c1e50c3e0b1c8e18a271d49187e0d5821b269e45ba0f2c87d058e46f20d2c6510fd6187c14582c11b2607943a281a52311079630f828b26320c741608d93245606945c59191000a002410d81e51c663b140f7852e9127364c91441a584460694560437388ee08ac1b98d92911f11dc5d8488da476221e23b88728fd72a6c78387eb0cf21944886888d0ace48ec443488d9afa4422443cfe9058e220e6c991089103360c88547eb8fd6435a43fc2c71b251fae783865107da21fc884936b0fd521fe885865106da44245af8fe88e373fa4884930f21890146295937512de490446c8497260e22cc2fb926f01ce0c3417683c507921c6c5b8863d0c7e014439d487d9b2646ea201c2cb05ae100c1408385142121d67de8e2d152240ca438d42b05020a6c19c85b890db4da414048678cf2166c604835525b61fc69818700867b0cf43f8486589e2233428d867916a60a8c95448638542169a42fc56102f921660058f7e9087002475d46519086194442bc631010d194632888430c62050c79e48458c1a125a149d42b0c6208043158b710c7e19042e5829308c61c6a328c8430c6219440a1884490a719ac948485180123b0a422c0091d7e289c90e46eb89ba1baa421cf192162455c513865780123a2a23fc52b247649bc60492e500ba1be219ecc090fce166c1aa833d08fd180e2218ef0872b14ac301408f893e023a1b2c39506c918263048656873b097c1ce438390860e0a2e0c60b0b81128611984a088074a7420141278ab2049a137c60d04dd1f362f387cc8e5f16f439740dd899e037217bc62f05ed175e31789aa80270c2400943658bae0d92328c845085214ac85886310d024dd432888d9092e31844f485e2908b211485890d710a214a488785031fd24434527910890a318c4214868126ea125c30692eb11b2000c2f1484d8cd6432a425cbf312a20eac38248458f3242c241fc8bb01ed17062e086dd288920e681a8fbf152238ba41ad0311c562a447dd46518a564dd446c84970c1a05cc2f1865125d520ce3188795221d20c68ae805f145d20ae2c194548a5f110c44444a98c5a14bc27f87c126ea12a2414c011222d209e53d90c29047143c160861f01b202a4264401981e2006240fcbc9179a4a9a40dc07b00ed203e2cd8c5f0b93203c2e448178cee04fa20cc4190809158e2b19438902b1374265481383de0c7439c47d38a1e1f4a408c10f0df1203e06192d48b934b542e4837c8ac705bc2b1480d8a5e2c92403c59502ea04ba402c31d15f1200e2e284f88fff055c9cc47fba62e) (ReplayFast.packedGroup 6 0x1fe03184e91e7900fe03184fb1dea018c7928857007e018c03f8ee300c6032e19880bb980a3cfa03fc8571e81018e02880bd00c6021c03f852b02c202ea03fc07f00c6021c06582af27c20bfa065c07f00c6021c05e863109f6050c149909a80ff01440318a9b010e02f408a807f0a5602ee1c18005001624d42bf866f02fa18a43188ccf28ce135c17f80bb0b56129c280407f80c602f4043811501960bfc100807f0556405481d833124ca3fea155c2ab237a46ec43f913685570cc4328931922c101fe06582f100c6021c15591c5207e01fc91842ff83d207ac1d2864710150aae06582f100c6021c155901d238e21fc89e42ab810e0aac8b38b5f20850aae043807f0956400203fc4ab058a056408a808700a202f4670836d04361e0c602877708ce0c7421e843903d64bb403080d50b161fb431c82010c123a4417f835913de27b403f82ab13e10db60a081ec831b10142c5825681970144031863107c615b40a1821b08ce1e0c81940639536032c20c8063010e01440c6816120ee01440b0836d09a2425c16192ef1b26428a268d07326d641c21b6d06920b61684831418d855e3f6c7ea8fd325de3f420b0c5990705032e20c8063010e04541b0818d0c5a19c43ae80cb1fee400c80b87a12039032e31686710eba045429480cb02ca13140b093f31ff10586316869307da3fd4805901104560cc40d58a99139a0adc0b086c90a321c8c3dd87db194a194c327846f0ee506360438419031a45ac268916f15a2063404391b8831b15642958087022a0d8420c816500c613141f6836d065a16248ad822304f62a6415b926f0cfa2a7c2ee85190f5e2024977818c8b132ce48ae939122ad0db62ac8589233a50341b64589810e10642c4926522511626198913126d6466a2acc087022a0d8420c806305e2404c0b285590b123ffc97790428b132ce47fc45599fea403c8059011058608ac1988a888833018c0288631083219bc1578fd6883318c40318051017a04542ac84192025156608a863100c6014405e8419200e0cb44f99030883314ac0bdd375248225bc00284270912217a031ca9b00c5032e972817b075a1b2201fc6710a5218b405e803f0cca1afc9ba800504de109a031c0cb055e018c20c855920ce4284839930f20fd15660438063083215648e1917122761e848e345598ab23cd45af92308ab3458c30f912e8833021c03180cb055e10642ac905d10fe41ea2acc559259a08ac11190708ab341a42a0905a8833018c04384190ab245bc5c54559a246134689c9391227910661628651180a0cb442291308813001405e42af88320142031c0630c62050c9114063817a032c002858900a2021c31884fb0012134420492eb0d020abc41f855908ce19ac26a85670b9e018c84d85478c8218f4106830080c705649388547055a018c09c883b1b95134628184d1019613ec31880bd000a16240a1907d01960b1443a44d18a0602f400280510c6211fc2338d2f25fa12dc94884d10869162600580bc89f718ec028408780a213a40438597246a1624200843489d301442a792ba864319e4342405180a21eda0d2cc090b36016a028c1a500a22a6c8fb41a580a202f40d28679064247d443191f08643014419081a50cf202f48fa82a115b245f20d2c051234a06940288321017a0b0c27441a580a20c840d291a522fa4bbc8fc41a586421a4c02884fb034a046481193dd22f906960d280bc89f701448d284fb064201443aa84ab0ea51d5659c908b181214ac811475380a245f227dc051234a0c8416380bd00a23e3c8be84e98e8a47c21bbc32f03c2086c1bb432180a2452c0288631028647d2044c63101121a0205ecf070ea602f4274859906424432274c4fb0ea61d5405e84e9109e221c7f8887d0fd64332443c4fb0f663fa243ed29520ad213e43e884f20a64a54864487d8be22a6c4b4831d0c0e415a427c679290604fc86644e9817a1d4c3aa80151536448205ec75309f61fe427d87530eaa13a405e8fe889d321fc82984e902b2140c351856717164f74092821b1de64322426c6791b1250cc52085992476060a3aac755216121166c9919a8ff316644b447eb89f619e43a9884b01791d563cc84fa817b19bc31480bc89f713ec86b463b8a8a1faa2e6c6310c760fc227dc7551536014487a911909f63fb433786290a8a02f605e86bc89f7014487a85352236032c32890530833166417d85450b9a0fc205ec58b0afe14ac0be84d728ce02f418184fb001a120c20c47eb8b320bec2b685cda6e212242e647558eaa3c1a3dbc0511e611d5654d87550ea61edc3efd36b22191ede85886310cde3fa23aacb5f0ea62a6c3aa90b90c6218ac3d6c66b22391d5629a910f0ca21d548228545028642da3aac535221e1c942d086310eaa0f8c1f8821b07311d5642692908ea70144878466f8a564dd44b7924109120e0c2cc885f060518862a281428b9b225c2e6862105d6146c26a46518662301231dc9f507c5187e19689f28a830b14958447fa512275c3c1438fa8d627f41c78c6488f70e6c2a04373850a4c4c15a83c706bd079635187531a8502269ba884525d5014602886710c5a1d7423d40518fd60224028847b034b14ac604861e80a31fac214800b00a20dcc1508005113616e2028c0510ca21fac0f28ee71dd63bb4392867903423b9477485a90542))) (q (q (ReplayFast.packedGroup 6 0x7921c1c623248e10121c0c02f007e219c53d82a10b521cfc2dc83a301c61bcc179807907ae08f21b6cabf05ae21c219ec631157e0bd452584d305ae21b2190ca75157e4a74140863114950bc6002806282fb0ccc92a4063805e05f40248063004700fc53d86790d46350c2de884b0e161694202876100461f32031c02f02fa0abc01f8a7b0092414403180950c2e1704883820727590aae14c8284809300fc33c848b087210f406c85f11096162c25188f100f2012425d82ab18b10abe33c884a82fb05f401786790f9d05f685880cb8f3200ba04ac03f0a361494379809505d500be06591b7007e00bc0be80cb1ac244d48d8820103d2086c5c59012855700fc24593010d9e152c2c58aaf08ca025c478417d8196435a0a0c5031071032e0a080cb005e2a7481a417b85822c520a0c0cb007e00bc6b0915a819700bc06582c3028205ec3a2902e82f73fa40a0c0cb153a00ba03fc17b00fd032e01f802f01963fe4017817d055605041b840d9807e122c55780d8855700fc6b090b082fb00fc0178d6122a9032e318875680970f6c3f0804a80bf4efc366840a805f017c809805f2366017c017916b0b6a46da017c02f00be44d204ec5670d9d017e02f903100be40d404e805f019605f48068fe9205e002c149939f206d0a4e33a8c090b36317c4b287150b7505f6803902f034a1e3c81b40cb80be00bc7fc409d80be40d40178ff9200e2ce47eb405f805e017c90e91890526487c04e80cb25624882065c1151812166c0be805b01950a4e90f918922ae2ce4849405f80be00bc149930f22b10a4e02f918a81b310e43678c7b089a162c18185ad0a364e12053c03f0916165c21e405f805e017c14980d9014e4c3c155417b905619ac01f85450b320bec0bd876d251a50a2155c2c52562457206cc1151812166c0be805b014e0b14065407f80fe0362149c29322b62c2484b4293a61e334c82f40a7a61e456a02fc02f00be20ac3358293014e1514a06912922fa0b148c7871b00123a640af84430a061a5c26d40a7807e0f0c3b685250de6029c03a821b259a44a2149cc090b36016c8c3417d8cd620ac0bd8545007e0004604859b0a36149420083ff00b60bac22f809700ea0e04261407f807e122c367854b0872153c2c588f109760c0c28d84eb080a106c2af85ad18f617aa02fc07f005e503402f82c50cd6461c388912926322ee418e828b0df21a743454161800a431206cc66b007e122c9f7852507fa15fc27784370b96346a03fd2bb231a017e03f906c805f18c401f8ad300be46cc02f921f00be40c4017805f243a0b1401f86310cd620ac1e186f30eda058428192fd16f612c2065c0d9220d00be02f9031007e017c42b9189019647f4850923116822c9c23386811a5e146c292802e8197017c8c48cd32125017e02f901300be215c06586310f2a40da065d00700bf05f442b805f052600240058005236e032c8d2803f0c62385c8dc8f971d4646d439280f1088619ac41583c30de61db49df847b25fa12dc4804293a1ae05f642b863102fa002c00282ab05261e5491342938c620b142a08fc11c6248941498a908557463431882c5231e462c0af82938cd61e120bec857218a44342a0910e82f705841e1405f80be41dc02f8857212e42642a0906c82c3149428d803f0d1e1db206cd0911812002c2818e2915223ee202fc0cb10ae017c8039013065a00fc8119037164e3fa4002846703c21a04697821b02c1032e3188ad3007d02f62bc925480bf00fc42b805f017a032c06c91a7238e15e40028ad10862086c23386811a5e058603a851b276103661bb9226819702f466980cb234a1c941998d748197215c05e8cd3237102f602f8857017a467c8c0857928323a7a05ec85722d601fe328918e80bf443486b8cd300bd018e878910f0c0639f202fd0cd217a215c6728c0480a30b1406c403f817a014401f8679109a2a6c02f852b02c2018a02fc05f00fe0abc065909e80ff017c15780cb1fb23be403f8a9b00be0abc065906510fe4292065ca9b007e014405e86f112d101fe02f803f017a18c43128b9709f6140c15b800b000a3f5c7b38a911bc5017e54d8051007e213433c80bd022a017c2958063a476039c6a1800b0de215fc297405f807e2a6c031805f017a01fc78d8ee7067a3ce202fc0bd007e2a6c005806300a2017c2f88969063a159c00492711cca021e92a8f5a80bf021c54d807f00c6017c7fe903f252a402a02fc0871536018c03f80cb00be4622065d23122ca4f748cd405f80be2b4203fca9b00c600fc05e86310c4a2e5c28182b70016001441a406380a200fc05e806312d204543788f3c80c702f401f800b00a2018c2f88969063a00242b392711eb249547314063810e00fc031867900fe401c9c8813f200101fe028806302ca021c01f80bd0016213433c8409064201fc9c891291b260b1c8c6407f82b201fc114813f116a1c1c702407fa26221fc8cf40638f3200fe0288063007e058477a803f01962a6c02880bd0a5648d40b0807f05fe00141c1800b0402182449a866f033a15fc0be86290636135ca338ae680ff018c01f8a9b00fe032e02881610a5602f4318817a807f2a6c01f8063055e3bd201fc0631e4a018c01f8f471dce021c3288f48807f018c01f80cb1dc501fe37b8f18807f018c01f807f1e3a3d3458484ab1e45) (ReplayFast.packedGroup 6 0x3a12204c67906e6022a200c35113950ffe2bb9254859f4484199905685570b3c15540c9819223345a9800326110f0e2f88969063a107a1c1c567024908ee878823b216200541c190d720a24394884910f07861e8486243c3802a443c8288577221619b4510831d07860ff600080031cfa49547b843c38aee442c6f8841112fe3fa41e180070f950f0e0068b5324c20b848864383a162435c19e90c507030c84425433da21204fc190c66d22150c3615b8b5285e711f44d642c798b2091211dd0f1047643f43fc90d6847743c487e90b121ae0b1c884867920a23c1c11d8fe90f660bc211dc67904750bc6319862a858f19e488582c7220d0bb62bf858b0c66094c30e8740858f25a4315857f0b1618cc129851d09d6350a129c3a10a6610e211dc23b027e431211dc5f112d20c74303418d8ae61cda0b5cfbd1f8200447dc414b858a143c0af414187a60a040a5812c824f0cfc0aa812e81b34f1c904402d82de216a014c00521ae00148788005005200b406c844300d6443a06cc0011cf900b601680d9005200048288e7d024e3c1c0018f71220e442c33492bb020618b4161882304f63fa418e816f26364ed41c3812c824f110c2168477221104162b9941882070fb43fb40d981b24fda02cc3570faa1d3402c8f4f0ea21c4c40840d9805200140018f7109ce442c9e392cb221d032e2738f7680c715cc3bc404980460914205807302ea50e201fc4e7136d00b6002802d21e100be8608b0921e900b600280290002206473e4029800a009e87e8023807e00bc29580291a86008c2459301020a049c2024023805e14ac0148d43007e008c06c8023005e00a42958d430d46012411d4023805e00a429586a31a8616f4312867900c6012401f8001004e008c3858c71080a05e439d926f01ce001416c802d00ee08f4131853b23e100a6017852b007e00a4065848b27de4c042028629024e135a065c0630052032c8fa40298052018c08291f48053041401f802f0a562a6c014814102050416017852b007e122c367818d2601018e024802f0a5610a40b586a31a86018c082823b8f9a31c2082c063005e14ac0b58d4301b200fa031c063005e14ac0b586a31a8616f421480491536009c828800b0785009e017852b007e1f0408280270ec9018e017816b0a56350c35184290cf2018c0d08049007e04543858c71004610140bc87cd24de039c000800505b200b439d8077047a098c29d910682d705ac11d8429019646d211dc42902d6032c03181a104764254214816b01962a6c9118253085205ac06580630586485c59c87452315094e214816b0196442a0b5c16b000a442a11dc03f005e2a6c295816f0f822c9418682ed07920eac1d1807900e2320c24380a082d700fc017852b1536018c0d081410852040e024866b0bfa135c3858c71080a05e4445926f020600b40b582ec828305bc3e08b250206007c17683ab00e103660b7886b04a5018e21480d90196018c8ac40d9800a42c4031c42900c600a6017852b0cca1a0401f8029004e2edc03780e681970124017852b007e19ac2fe88cd09ae1f34638816f0309029e3e08b25012b0c346b582ec80ff0adc5924063805e14ac01f86310d021994975848f0c2a4c2c2b087c114050126053804923ea0124017852b160a159c031800928323afa031d10b009300fc017852b0cea135c5828581014e13ac1ec854d080a12f425b93c123e200bc295803f0092002458285810cea135c27583d90a9a101425e84b72782159c21784431d75012601f802f0a562c1433a858109ae13ac2a683d9080a12dc25e93c1220d00be54d802f0092488a017c02f0cf2219403f82f100c6008c065800d055e025430b84ef0b82346a065c02f00c629ec42983fc80c70bc40178865009200fc0318009054216a42dc82b70746214c11d82f310560c3ca3884eb0a9a06540a083fe8093018c06c802f0196068453d83fd2066032c01780d914f601240118063001606841fe8503000a0b1a06cc0d9067a0c848fa8321206600bc33c806305e2002c1908383058f032c1638fbd152238b2190c02f00c600fc06c882b00120bc42d480cb03420a842dc83a305e60c3ca3884eb0a9a06541ff850307ae08f403c81570cf24e0c12d943f03de0c7415b80db03be401a06cc0cb034200bc03180090476002c1c080d908f647d40d0823b06410e0603180cb034208ec05391f500c6032c0d0823b206600bc03182f10016032c0d0823b0cf20e041c1c5030d461f8c2b3838287030b1c0178679231604fc41a423b805e0e0411d432180123afc22190951de24892065c02f00c60c840658a7b07fa4562056c13901590cf6200803e8643018c01f8321005e19e419e9159007e00bc03183210cf20cf415085a90b724e0c1d1831d04b650fc0f781df22510c86017806300120bc4190800b0832102411d80d9229e11ee292851b0cf200fc24585df11e212ec21c4409805e18942818408883300bc031832100160bc421483c30a06102411d9158881300bc031800b0cf218c417a82b7028621d2190c03f005e018c1909159070300fc01783210de20e04351440189162aba06cc03f0d46350c0f2857f260220bc06c8464847719e4150823b0b5216e417c83a30f210ffe6a186a3007e0a8427585b90a9a0bac67a84b108090ff633c82a10b4e08ea1e1c6a30de2)) (q (ReplayFast.packedGroup 6 0x10fc21c4375805e071c06e87f904e60fb41ba8b9504750dd629a837512d2159c1c190571bf22b4420883f50436119c27443838e4a414419986ec86eb19e47f98dfb082204fc1fb90bb0a262e54890424b887e119c21b40dd805e14d40e3824b06c2037400080030706437c8248e771eda0dd4a32813924aa078408f85670436055c35e8071004206e21c1c0dd070614a47f88fcf161214947ee43838d26000400185350769037629a80dd1bd63f8486f90490822519491c8ad107ee0fd4854821b0a06144c23390dd00f22efc9e8858b02fd037629a838328ca037428386712219141e29a838301ba141c2b3851b0a534c3c88690b10a4b18bc2a5451b9bae3f3c20880cd07ea1934376450789b6140c28340dd8e4a1bb42b380dd08790e0e7f98dfb20b21044066832d07ea0fdc10d84670a06144c03c912102ae0e0c5df424b838e00bc2cc83ed04961ab43d685198b32136426d85510a7217bc55744ed980a0b14289831d2802036a268c71b2161092e55780dd88ce2b8c7f440c389b2136c06184ed01b9074e2e484d8838f43c428d802f038e0aec28c8d8903a6149412584fb0a51092e2688f0683a71a0c33c83ed0b2e074c91a824b0b76149c16e87b5174e1a1c98a80fd05691496788852509a30b74268808a8a3300bc00182bb0a32102428ed46513e63c1a28cc6750b2e074c91a84bd0a0616ec2e389650e222fe47844409a1be416430f8f10839f073c4f943a1a1ba168478742bb8a8a152a0e7c32f0a99071e28d802f07da071c139823b0cf20004001852b0a6a2ea416e87b50d7a022c5ac81cf08120a645c4857f074221bca198078838f000401780030a5614d41b0854f06ea071c15d4375a1be41243d090a88577147428c8725065e07841128227043e4f3c37686e903be09ec64a83750b5e0aec609454f8a9e14b417485d7004b0094075454f800600042958535076a435a2a6c14321b50ed6887832f0a961af42bf858b0ed21c7c1da872522190ed68288f71076a26122a5c143221514ee88586ed0cd6159c363452f8db2136a295c59902de027c17d451b8a3643c2294d04527223bf2125c679002a165c1258efd0e8e2c644f9452589f642ea28dc51b005d147685d8b0920b1146e28d8df108220fd423382188a3700342838503119a442a283c3f7082237c226ac5990b924b5441284d5029a1b0227dc679027d09562cc825505f5128e26e8828805f442401790fc824b16dc092402f84ca00bc13983ed01ce0da224dcb89266100be01790c484a313243f49106805f00bc87883ed000609447b684e713be437486d93c9047509461b481c7801e11e48588015044a496491b9453267607841b383910572094419781c7196e126a23cc62f0d6a442a1b4d10d0677142c5ba83e7099103a658b859d013d00be88490c501d200ba132c473009d03a63528df0809f02041fa402f809e00bc07490ef094637b2074c33b1bde3f9c827841107520fdc1fa8f050a26119c88183690c5e0bdc86a80cd043601d40dc807b25e500be02780e921de37b4828841107ee140c28590f9056243dc8568667005e04fc86940e981d209946f782f31e0909961328df1082214741fa83f708fa142c77e8f0f08d719cc09f426584ca37ac6df861f1bc1099620883f507ee11f4281850b1e1e0ac428d40e989f637bc827841107ee140c13290d501d20da685780150f424412074c2dd150a03a40bb80ef003a06fca128a7d03760c4c3149313050109961fa846b08f2119c1fb8ca719560cb40668b091392086c11390af06d201d403c910300f6055c28382790036047c09285b104c913ee6f884fb04e60fb411d851d85ee24cc285910c89f737c427d851b8a36412485480150f42437a28dd0b1002a0894584905928ca078228cd0b91612415a27dc9330a16140c208910d05630ba43ba85d6809f013c8778ded08220ea478182b109471bd47f242b1809e43bc15889331bd90ac60b7850305622c9492290ac8563140c28582b121f1013e02790fd06770cec9e58dd6867710444bf8fe8843331ec88340e785ee08ea027c04f0676039c10c844f935a37c210cc46708fa31ec78440e79e0e11f44f983f507f2039c18e84110a1608646fc433b809e09cc1f684a3047505ce0b78ba1164904060b78079048a098411e834707560cea073cdef1cf63c1403e847d0452019205ac85b0371013e08083ed016a039c2338173162e1674227804f132212620b9c9ad1bf636fc2d08dea81cf31ec784847d07ea10446f940b587da003427d89eb162e1674257849902e617bc09780b501cd13ee27d8deb05e63c0227dcf0708fa1684236c3f5082237ea080c4fb0202011487e84670202001c4d68dc91bce139c11281ab09920adc236404582de01e4122804501261a54096450198422c9227dc10102de13ec23383f507f2140c15884111bde142c6fc44fb82de01e4122821b008a2b1c0f04101801a12ec23383f90a061f0405a8101133e4b5225dc16f00f2091462c84bb16fd13a65cd85f900f1129e2b384bc87bf0f7c25344d1863a27ca25ec52d177d037606e85390be604ba25bc671096310c42d983f8894f18bc33882e90a5a1b12251c2e505ba05bc5928ba71869121e1d0843c87ff0cc41ff447b88fa22621b9c3730511107e0b7866d050a2c940728299184110667bb905724aa) (q (ReplayFast.packedGroup 6 0x3db400682d526b505760ae81d383a643120aed1051ef200349ad856702ba44520e9c5a11e0d03460e990f102f2122c12e801f09a2435a00fca19048a098400f80d1047909760bc848b04ba003463d90d884bb05e4245800d008a09748618337214d097612e8fe7261e42ba12ec48b18f63fac26f90b283a743c437781798186439206ec2c71431030e8848047804200bc53d804701860374010802f055e025206ec05520a1011e010827307da011c11d405d878e0372023c04721e20254010802f12d20fcc2f885990ace017418e817905ee41440e987f31e1e49c47f841d39e2249c47f9417982a22e9c2504047804200bc02390f08043442404a80210f26008404a853521e1025e073859902b9020610d938e8043025c010847301023c1a04bd0d70042025c887817921e209740e980952216050c35e856720a20cc41fe41d383a6025212ec0211e0d05e60bc844e83a715140e78143216e4dac88e4097a21e43c404b8094814f0814557859905f64dbc94b812f1482126204bc2bb20a20cc429d910b0e4a4f248864021a1ae0084239802f012a025c05381d3096e3fc454e90b882f73fc40bd90b883a711cc571825c814f008404b80c3012a11cc05388730979029e0178473164e414443c80a6818711cc23680010f4a3a1a04bc02f220e00842398429012a0fb411a83dd1382324c314910f00aa414404b8003054e21cc0614097805e02541f6800d012e3fa4571910c812f21840b781d30bd2353c04b8490854f11cc170816f164e4142010c02f012a008488383a121e2442c00186fb02862334278857f0b16094c30e855517020a9c01581ed192607a467a937700e100861d09107004243c404a83ed2216050c17686bc804300bc04a823507720f746498da3001a43c435e854519ea0d746a780210d650e868858095220e052487842e18062353c25a86aa859b1f442d9843084bb12ac7ee41cf8b321ab20a4c66b02861af42bf858b039e094a073c599155e0bec9b884990c1629042f7812f08ca05242f14095a212025487e40dd87ae0b3424d4095812a00bc53d80dd01ce0254017825d05c241441d0889924da3f921d0c273005e0fb423984ed130608ea170c673109600ba12ec3df0a1a13542a893e30a9643da06ec0e7012a00bc1f6825d0ce60b845f9905127860bdc06e425d84ba0e842768419084641441a889cb081109761f3825d20a2108e92d926d21f1097653d835102de2bf409685c30b3e17a412e90f727c644721f3ca7b08ce11cc87d90f90a1643dc12e8af720a109763368bf30e86091450c82d904c22e22073c09508460974214827307da039a12ec25d08fa496c9e58ff084bb11f402b802f14f60f9c1a8936510961c14336825d0a9a149412183c70762283c09682b50292000c28e44239e0e00bc04a842904e60fb4023823a87cf0cec1fa83e7224226dc82b4047a892108c11a834d03d21c146d18a17090a099c02380a124a20a0204ac09521f9106620c850b06d343e45138e8485ab159c0ae90d8812b025416a84ed1e0e43c4040c08103250b5604a82d508f63c1a16ac09506d23fa40bc90b105aa3c1a1b4c47906d10b9e30685ef0bee063a069c15d040e115464980d31b290b561158d930ec60adc28187b883f710ec21e9371258a12620bcc47d1e0d025687e809502f24f348784179805e05e44e08fe9084a11cc9369051005e05bc3a884732162441c0fd8879164907ee15b82d505ce2c540fd8280884b02548784179812a05e2204d11327c643ca0bcd10d27c643c204ad40921ae00bc2128fe9012a05ce00a90b0812b02540b9811502f210241988af70a062c34076440980ae14ac3b18aa9056e2b5a0b9c09520a205bc3a887630a062c946b582d5050211140f4826700e102560b990b9012a1d8c2818ad7056e03b40bcc179108e50dc21e409582de1d8c28180ed012a1f020b9c3ed0a1612ac85d8409208a1a4c0af82b7216605bc592817325a603942ab85930d81109601789c1084a4432211d449084608d416e862903d2054419582848aa33614266454f885208ea2a6d44905ba212c382936525be18a401c454b8cda212a295cff3217626bc7884529a8d61e7c3c04525878a0f441218da28a3b3c3485b8e831bee08ac587451b8bd225542d14507999e03aa276c47308fa3c0a26ad3cd21f110665fc83f908e63c0a1d0c3a11e1d10262bb83310fe50f7e7f38ff127c63f921d0d3e31e050a4e0d2829282fb159c0be402fa21200bc862425584aa135429540258a5a0ba42eb802507bd0dd633581cf89d61daa017c265005d071e09f90b08237089454b405b8cea2c1426c805b0b76171c4b2402f805e43c206ec273047500be0e3802f01ba073c33c811b0b2e48d41d08f068237037401781c7039e1fe413983ed1e0e11f41ba8b6f17f2140c28986a31a86415c08d823a86eb0dd41dad3911f9d073e0e7851d081248d42818bf91e0d073e2a285990a6a0ed4783847d0832073c43c8bbe8833437c2768bf90f2e44821dac5351fe63f842d08ed6874327cc18e87f101150dd682c8f11159a3fca0e7c3750742073c2a08f0086eb073c76b40dd838e00bc1f680dd04e61fe41ba8b9301ce0004001853507da0ed421b856720a20ccc3f98418886f511494386a2876b3fcc82c8e871ef2448409c8ae308ce23c403d80410707) (ReplayFast.packedGroup 6 0x34bc34090fb0aa602da19ac2af144e43ea195c18d223504de2b38136864319ac2979428855f18c41574125866215dc57b812504f50abe1f182af07e10c7e9838492834b4be40d2417b82f6439218cc00704050c362218e7e85db167458b94130265029626e80a485cb00347b940538c5e014a12cc0030019086601191748283003487340b58ace1fca040c16f02590086037802300424392037c179004e02040bc863124be020497c808102f235849e390cb010205e43188ad3278e00a487b93ff20a2080c00380b5043608e41188141043201bc0f08737063a4e620a0c16f10ee05020fcc4dd002207e212bc01109e613d41298591090d025600690fe8113003488d40818642095c6b08257012a41449ff809504ae0bb404490510c6209640408377063d020682882592192020485e4089811243d212cd3ff21f5025687e831905ee080c00182e5000e025410c84670dde001c12c923d21e10966743872721f5025687e820306320b9417b809521ce43b47f190eb04b243a40afc30d02bd0c6618c8321804e05e218cc2571ac2095c176831921be18c418fc18d21a50c6612b82ed0406001c88783771cea041486042ed8dde095a149c0c323b502d6149816f01690aee4c982ba85c317a40ca4293837a24a41d680b484db0c6418781b484af0254872423d9ac205e206ac0f101a9080e006910883af134c24e41c78822387a0b2c45b0c8104be09a8627025d032e1ad87fa808f182c30a8531031d007e18881d706560ad413693e6801b0034011804721c9003687e800d003e29ec00f816502f2003482881c70cda288418e910f0aee26dc3f980cb0c5a4ee20e3cf75136e447a00fd0c5003e071c40b800c838f42c40bc800d003e19dc94840db8a1e036c3ff935482cb00341c0801e820318a4425405f86a228843148ad2808b011431883e328924d941f8822d00721f9496f8751077901161a882dd12ae27f41198966803f43f4862800d0406007c0b2804521620034235822502f2003409f81e10c5219b441084fd09961b9c02f8abc808b42ec09f866d223d007e00f8203218a42c488787a120a1007e862804502f2080c00f800d020218b4339818d027e42ea080c1010ae6071c9de910c838f4d5485c4101a17616d4890401fa21e3fa40bc8203008a040421481c71566007a0e3c225140205bc57e812d0f9a0a9a080c00d247a119c85b82451432007c20f826105b208f2022d0c504060114080800d0ce6071a080d0b10b6a4432022cfe902f2080c00690f1091601140804251a5863fca10cc6310d020654a1c42079fe60ed476b4203801a05e4190929082e718c416e895718ca24948eb828281bf18c416e838f12ad022617b86ef21f6430487c90511b0a021619987f281070e143244063a5f20a4a006c0a702f200340148063002a05ec858400da1ae037c0bc8063010605cc0138f0708ee49b400690508107037c0bc806302e6021404480831be1022677f90a71b260b0c08140839e0e11dc11489f315fe0194587831f010502160bc81730852037c03180890a0609440134083810a020c23b937b03ea1e2c32d40f78c6203dc1368b7082e7018c101817281bf05e41038063004e08640069051220e1fa41e6400da20e037c00642199ac205ca103d0d70432081c0bc8063004e095c82390a7002a43041e684dd219600448c3425780c605e410c8027040e05cc8288b1b0c5a443459c90b082e705cc878421982f218c45698027040e41449ff90f0840f018c36f81150406081c64f8c9b1bd642f4854822503c2514c0d592590382070c1c883670669081e03181790406431401391070fd242c4112930f03c20c74265856715fa3fa2101c17900c605ee9e3910a829701bc04f40a78186034a04bc023012e029c07340638186018c069c02321c901b672e879b1d09018e031806d21aa3db486f803f209101b687e910f01a63dc4198857700da26da091cf0f1ade1e6c76b41099bf21e6c6eb40d380c64142068c4e7079902ae24586cf0f9a50da040d0511b0a0e4c1b0808127fe1292040d051066218c43cd805f16461c949ff90f880db048c055870880c7435c068806302f20204014806d2162442c6c187df1e0d01b68838a7900d90206014848b26021b3c2b3859304ae101428184cd21f901b610283e30ada03e411992c90c020a0420d810880c7435c0bc806d01a2009c0068063221e15cc6be80811dfa3c247868b911b060b0c787408180da05e401380d1001a018c88791071396081c18e80811102034c932817a8103081c25490b1162a0b0c8864063801a009c0318d611e2211dc88a842d1926081c21f808081a73f740a590b880db05e487880d100da080c00686130c2a034c883420389160864006406d8c620f8c2b68b2100da00342b683e3197e08b46b086310c26080c30a826f2616501438e869105aa19ec94842d585a6148436142c78c620e6c29182d101d50aee2f4859e824f049c09a42af843609762338b0e81a30abc12e80d1057643547b6815d21bd0aee013910f218a4b2c3c784e71ed50abe86b825d10664312153c5c30b3d097606880c31ede43b4871815d89ce4b2a068c0d104ba057486b90c5221e3c1c97790b084bb43048698f030b4243ea0aec0c321ca057486b90c50c62443c883856d0c022bec4df910d0a823fa20aec15d21aa))))) (q (q (q (ReplayFast.packedGroup 6 0x8760a282331bc600fc7184145801608740a28294843b002c26f8dcf043a393472d81251c950876208800b038a3f0206ec30d01ba002c10e829509ce0c9c6d992cb1b790c9e27392f70992140c1938e250886013e02783ef07d50c9e97792cb2562370403f8dd8852b37346e981051b4d08760a284e7043a3b0c9658eac843b104427384c90a12141408a8137135a0a3c146935b07d64f4c2218447063235943d141458016051472980f91cb50516208800b135a0fdc0e28fb3188a31042218469085e05141f541c5865e4ac49e7827903c2077c15f82b9043a068c0f98295003a1e340e240dd861a002c06e8dcf09ce04dc264828f051a1414284935b27a6159c21e846707ea103c7188319865e4ac42b481e1279e0afc9ea43119bbe0df46e240dd81ba08ce27393e505e903767dc841109be045419d89ad08ce10e421e843f089a159c1f584dd01ba3f0419792ef2562078466c82b70436199c11940dd976a3f2c06e92ef0dc10c368c18e9900163e24273830d0622384c9658e0a862310441f5844322f90c360058f8909ce4d6c2b38e0d05eb10444d6824b84960faa172c44d01b90b8617082cf23510b861708f9709ce02cc83b8139136e3a9a170c6e304f10b3e13c832f24110af60058fb4826f139c13c831d026e4d6a155ce3b25de396a142c97f200d0a0e011902084df198411f84c284b334ec3318d210c2e473c95741cd888a07b40e681e884a31044706414d95fa05bc040814d0b3e179c38682e0849f008c8ee42339e7e40d45049096845706fc9414207843628220e9c28528b60a1a0e6c1f706960a02055c0230155057e0e6824e82b3008c5bc413d804610da08bc0230e4103f6061814081bf199c15540db800a009a04ac06f215d0086010802680df01bc01340598cd24ed2022cf07014e43f402c80448113088c0f088131581016606190e50406022400a910b012a442402c90510a2243c202cc669000e360c02c409581b6025400a80df2182434c9f5810281bf08ac23b851120a210c42b38653111e04f4391815717324d8c1864095802a432487a822303c22b0418e81ef0e724442044d10b01be0224440809521ad03e62b9842f07d24b2a044c66d01f200340448f73109600fc82940f996a60adc44140dfa216037c88790c525de435a06fc66d01b6003422c90c881b72d0c86240d788ee088c4f9930f27d603fc416865281830054878409589564432030c0230a9d0116858802781f2029c01340399fce008c7f140279e0e442412c80c30072438c87590e702820114825802701860504873809506a20182022c0270a2243840228095a17e08a40f0831d00c313048744045804e29ec0e982331fc500e60228039012a43fc8778007144e39ea01cc04500c218c40138039223243d419588011fda444428784a3099100e6022800d000e0da40138061008a00e406080df01ae09447f240d7801a143c26483e9027a43ec0af90f68183003433b880125b60d5415b84c11fd208b488e4039801a0d4401c84c1242d01160138061008a035c06081172201035e06f80268183030408b91168183011400680c1219a27cc18e84c1223903060228fe9001a4d542b390c50452078418e80db02660adc060828280c318c4013806120a2035c87f90ef01fa3f9c34d8d851af903f623b8b271996209c88240d78c62009c06b82dd12ae14a44fe40d780c2414401380d71fda44643e990f481af4144318815901fa0adc17a86771b0a4d5406b41598a2243e207ed3c501af14447f24061804e018413780fc80c3009c03090531bea3fb488c90ff0a1e4a2406b9117056e2d4c1724061804e00340038311218a08a4103904f1fce39ec6f7815900fa0182103c0270c620af492f8206857b08a4006800703c22bfc18e84c124be0b3c9aa933b1d0607c482a93a115fe0d9c1148b6f0a7e303c193856f08de32dc15e924886234a443368fe90b9a415216ac60f08c90b3601191de855f008c8e5422d8a1e1f220e9c54d05ba074c3148a210f6a08b4157831103690abe2a682dd289208b422081b483a7153416e81bd03761e041cd944903a509be16e89fd12ae18c4a24854d12ce1e041cd84a08467143c94484cd09920adc2bb84e7046647a45a98faa846718c423f846707e108b616e84a106261e020b9c5ed030503e617b8026807318c41a882050e0a07ac07c823300720a0416592de81fb18c401380df12ae0b743f788ff02e6186c07e41d38942259a013c0c3004d0636286850b204905ee23a82cc82474db49f68109863a4eba070c59d13d64be434c40b7891a0fda033c47d045227cc07088990ca620b4033406d882238c2013c17921ae0c641018003016e009c0e983772191009e05b863100da0634013406d82f601b4878863107c60fc4119926b02123c1c1578e7c82130f8c11682330c620fc40118def1be608143008109050209bc18e82c705aa375c6fc82c501b504261f1822d046618c41f882050c020a0413782c705aa375c6028df880db02dc03680271e06414492b81251fc901b6318802307c60fc410d8467021201b47828f0b1dde2a0c091406d8c620fc423383e30436008c1578e811cf6399c2bb833124e22a0c0364109804637bc6df8df51bc215dc19892711506042205bc17b1e223a1c6fd911b066a433c30f822920b22c3c2338477222a) (ReplayFast.packedGroup 6 0x4147c9403da372008c8d484e72596469200bc087002e002c01e8fc71f6608949878b0901ae50640f08f5f1ed22014769403d80160cbc06e8120802f008c01e808f09ce005c1129220811f47bc9079419044a4c3c58480d70ace0784816908f15aa3cda01ec023026e05a200bc1e1034e06ac0ee8275016202cc00b803d07d5021e005808723c20cbc047926523a203348ef40b7816e46840058f972372008c07f81451a1e342c8d5804b235d051607f84e726b64f4c2b386cf028a089499d804b236d05167938223174a2c3a07fc0230c5a03fc11281e1023a1ad48d6411d89ce4d6c26485030dce0e6420540ff8d6a4702025c22528a6496439281e1150607040e181f30c9e0ca402540b7816e047401180ff02d20514909811b241d05169ad85670d9e489c16193eb028a06aa0b4c32f011e07849328225241903fe01181372412137c273935b0992159c367903701fe078493b8145844a3d2207fc32d064a159c36785d30d2610a466184ff08ce10341f584490af61f143e1857d0f4e05a428b80ff0a7a3d143008efa826f008c197821d011e4c640f0840d044a13fc814411d80160474090832f1f8e046c7e6412183c249941128fc4823b002c7e080dd80160cbc0e2931903c2103411284ff1eb502de05b80dd023a47ac8f48b3902861514844411d865e49948ef40dda3c20336005832f25624c6413c81df03c20adc14581ef044a067c141852d19be03ac18b937e816f4744005808723c2023e9ad84e70992174c9e9832f256208742b4827903be4f3c15f82b90826105414781f10929021e7d5832f03c208947d3404f9d32007410c804f2306002c04384e722fa4b2c8c740879f2204147c3404f803a002c10c916b009e460c8c7918d1f12462426f83ff24ca4d6c9b5900720da0c742b38afd1e41013e8ba862d0d6a462a01dc48b0579007601d8db50076007402780870a6a385c005808f016e2c243c9908a816f37446f1832d273604e44e480cd04f249dc92a811f03e607c4110828d030e17640b6877b173e0f82047cc090a0638ac987879317f237644078dc0810f383401dc01d009e00ec29a8ead0d4a3af201dc01d009e00ec04385350822023c8d240a5837e0a2c0cf40878a6a1044005808f07ee140c604908b065a4e6c0668b0904f6068c5828d070ace021a01dc01d009e104401d917d011f110c1fb850328320fac2b380a48077104405b401d809e007401d808f1b5e36c46de878f1b71023e7068e17011e387c2218e311de2378a047c08f04ca50642b38e31065e4c649328ddd097a38d2047ce25065e4bbc958931903c2370415b82071bb100ee00e803b1d5a099475e403b811e007402780dd08220fdc281803b2349037620883f70a0600ec06e821d23f1037600580dd1f65023e00e804f08220fdc281917d0077110ca0c86eb07d50076027808f003a00ec6d88dbd25de369408e8dab019a08946dc411d84aa36a49878db88077023c00e804f1c2e002c01d8de3065a2ce46e792550ace0c843568e36807716640e783211c724e7c71b401d811e013c01d8ea30822002c08e82ad1cae39bc06689ad04f2119c13d8439034610fc0a2801c823b0474557403b8016013c047803b082226b41fb84670a062abc7cb9077027204dc28991b50cd6136c26b856724aa04841998157030a407209bd1b50cd604e44d685db0a06104426284db09ae159c26e925503120fac0578333088e112407885431a4a145201dc411001604dc19689c927360334584827904f6068c00e8d07003600ec7ad414581520faa09bc9ad08ce10445578137043a426209bc00b01ba3da2047ce0d009e10444d683f708ce140c8c5866b02d6135a027c1451c4e002c0a282cf011e04dc6da800b1b9e139c264935b0ace013c0c583eb07de10b470f418b887e110c0918e22809f3884395804e826f385c6da84df1b9e139c26485050a124d6c2b381f9081e0f941f78e29026e378c19680cd027215ac0578041023e062c1264137a6b6159c26f8b1701d2114409b8157051603fc9d4831083f3092c1fa4145811e051475a841103f20b8414a83ea85c3110c8f6429589ba4804008920483f310444d6846724024814008816b89ba0e0c1f541458016023c167816b052a05142088e511f26110c1fb81f907d50a56208829509ce0b844d6935b07d6159c21f842b1d5e048c75942e18822139c264850512fe1b7c4d6935b07d64f4c2b3843f0856112417087a3065a033409c874f023d0b866a981231ab90a5620889ad07ee07e426583eb0ace10fc2158faf02463ec20fcc4c707d210bc0fc8fae82d7002c1198411135a119c0b584dd052a132a0b5c6df02d50b3e8c1808f1c1a002c74c8411059e0b8427389ad26b60fac215917c85c33e1c7c5844305fa0faa167c4111f12139c4d6935b08ce0a561f58567087e10d2047c08f052a46a215ec2e508710a56047830d057a0a54713421d865e087413c42959d6a10441679209043b0cbc95881e103be068c00e801b007702a401d83ea81bb10440e2408f811e002c7cb80dd028a4d6c70c85731c2905162738411135a4d6c1f5842b234903761198e16811f0374186800b05c20514273828f051a08749ad93d3011e0a5496589b721150a566f293f51c49023e26485090a0a10444d683eb0856127c8458319065a48e46b29277011d)) (q (ReplayFast.packedGroup 6 0x21c0258041023a047c27384c90a0648bc112813f0c52102c7638e3904ba3d2a08fc09d26b50476020804b243a089409f81e10c520472025c8950082012c0908673023d048609f922e823f47a419d923280970104043811f02423aac8f291e71a7a387469f804a82430cec1198e36823f19cc08c4041808216a415b9237005a480a043c08722fa021c0058f89023e021c0ae918e823f021c06bc02d2305021e04380cd8542513c18e85a9056e077c0f780d6810f002404391f4818b15dc8454087808248940828ebe80834814016c67900120104043884b0059021e1aa859b018900b60438023019a45d4020824f054216e41a380050cf202bc004802315b2047c02e845b050250fc12f802d027e3cba08fc2a10cf201042dc8347063a02bc2d4811f04b64ebca1f411f80820a842dc83470b520adca208122819b19e402080af28d2485c2d482a102420be2043c0870ff20102043c679004606841788009019a19e402080af2882021c08f85a905420adc090812388b6035a08fd17f1d3a110c629919682130424a1f40cd819a047a090d469073e1a2a08fc679023304fc90e40af85364e0a020c0af008219e484a82a10b4e4242057c0410232002c01180af00823e8c08f812107860aba090c02308863bc48f0411f8012046e0118ea881ff098c43740af8082046400280410cf202bc44a85a905420adc2dc85a7028e0d14a34940b01eb0a040fb80d7a4d250fa057c0090cf2035c2d482a10b72169c0a3831d068a51a4a05868b05f20a0434186b103ee1a8ca1f8567073a495405740d7817a03ec2088e2c817b002475f40af9c8a49c47314041800a035c83680d7015e0024005802301fe3a547c28e09027245e415080bd0a6a16e441e9173288a110c26e804101ea0faa07fc0d7015e002400580ff0822046c07d8f8d0f4a14d47c340fb81f60fda08dce9b0a6a1e4c74b40ff9c1e14d43c98e0a81f7140c05e40d781ae033484a40d781ae19e4011813f23b503ce5d1868a81af002c06b841101e613ec7dd40f380120fdc0668503017a3afa06bc0cd1c5902f609c8d430d4613742b380b30f0e4952057c0af231616a415082b70b7206a41d1835f037e0dec1db40af8046068405e80af01f6421a057c0bd00464784011800b0342035c05780fb1f5102be199827303c2077c110822303de03fc09c925503e6047c2b385710d46511428184dd254602bc059816d01e60a443be40ff8012008c75585a9170e50fa06bc02301f6387205ec0bd09f6068407d909e817b02f406b40fb8b520a842dc83a306be0f441e7837b01bb07541db40d7801603347de40bd8012002c06680d7244a19e419980bd1266140c35187c70ace49d206bc679027e00240668459245e0ccc568821b017a26b449984670a061a8c2b384e924aa392205ec3331b7602f492a8e230ace25a2066c5a905420adc2dc81a9063a06fc5e981de810f19e416d8086817f02dc01186a903c902dea2288490279023e011946e8113058c1fc4087868e0a2203fc005002d016601e93ec80771c040878130803b19a43888011007a4fb49e0819d0d16156c27c861709c9005e00b8e170076005c00e8e1b1c1a01646638e2f16724fac6f18d7f1b85016602c8023001638b470f8e290112004438883cb1c56370c01e86430c7a378c98782090c6e376c9b3824480b3008c713403b802e385c00b8e0d003a005c70d80590016373c0118e2709be376c7188e29007e4bbc6f1803b1b85016600e80171c3636d40118e271c62013e0828e1e802f013c8b5804f002e0074005917500fe016426f8cc7004606848c5918723124634803866900221c4416183951b263c8436793a90e5e02fa03fce990016331c02c917d1f12462c8c3844309ce1324265842d0a06159c233846101f501660119182809f005c00e804f2342331c8da91b300b246c2027c017009e01fc66380230016021c1618bb903560a2c112921527524872043d21f2432488c02cc22524b207840f7831d00b101fe03f8cc71d7a046c760407f80fe002c66380870c52023c59c82c327d62ee41e0926503560a2c0df831d044a067c116921521263cec106931b2061023e8fb921f2432488ca0c8089261e2c2400885671e7e40d42e49096810f331c005808705862ee41e09265035607040e181db044a4e0404792bb23f5023e2219419085a0d942338b54810f4aec8ff8fc9088610b427384c908ce1d9c1f5407f804601fc31692030236481a03fc023252601fc16181ab044a4aec905407f80464aec908404f803a3aa400b801d009e002c03f91dd23b23e8c8ed935b044a159c047407f8a6a4742027c00b00fe13140438f9f1f4a50642b3804f1f51021e03f935b0ace13140058086811f28049b64087a3ba4764027c04f002101fe005807f23b6472c9878b090886407c842842d101e058a03fd1c923a64754a0c80110ace013e091803d8bca200a00bc01d009e005c751800b1d52008c01e807f1caa396c15584df065e122c7258cc324ca396203fcec3010e137c27392ef065e078426482250a064ac44db8e711c8e01fc7324087a5de0cbc0118e431d6e122c9878e6124ca330c75c403d8016395c7618023065e00f491c8eb0807b0cbc958827903be078415f82b9051e09240fa92ab02ba207a00bc04f003a02dc00b91a10046002c01e8f951f3a) (q (ReplayFast.packedGroup 6 0x9960138bb70756090410482b284c3370c79986f51dc5097e7688d2e84bb072c992819e84b73cac97c8f331e7e036c3b78dc284a7139c4ef41f184a63c6479e802703e20db42d44253802e3c1a0f8c27303e2091c78c813f1e41091e3358027049216a4150824705ae513c345830706be1c64225424d8a262d5a125cf251dea008c795802300163b3c125800f0842093419887bf1e7207c400580171e3200240a78e45043a04e41b08974849b07c47a0424b800a370a124c66b0b520a849c182df05ae035c0af877e81f7104407d41f183e2008c79542458012009a0f8c1f1004e001429a802302c61efc1fa41f19e32005c02241e783f208040f381cb03d6067c18e828b054a09e48da41e7a85607c4a1581e708c60daa121c3a504be090a11ec0171fda137c87f4237846a07a208fc00903f1039607280ed18420c4c08f40ffa582216a025c2410f020f1c1d8804a81bf19dc06f80ff08b5076e16881da845b207442a8a54844728649708a86831711940c54221a856051c55f85d0843b50ac10081e903d6081c1df81cb033e0a9412c42078402349c957409d833e50fc04e42059f72424492a8eba80bf017c055402b872e07b4015828683f308f401341f5a85607d200ac017002907de00690b483eb11c40f8c3411779079633a81e5105e13620f2c67509b22c1442486dc83b70b8c22d41cf8046001403741cd80de429a0e2c1c10387049c00b84ab0205070600b90c48353002485841a7a216068e00b9158831710ec9788438830f258c21d414b8c6a13ac2ea413f802e435c098c0170679049e00b90e48233005c06140cda6260a240768b2502ee0d7a062c57301890106129857f077500b68d491a11c2e1bd480940178012005c0208131040207ac0a580cd03d204fc0d083a5005a002c06e81890316090c12f819f0516046203fc0dd03120804002807f057a05bc96992d1024e10cc967413f819a04c402081a1040207a40f583a5027e068c0df83b7033e0a940c38280834704c4020820107f607a209fc00b019a005c0988041034200b406e8189040207a40f583a5027e090c12f819f0516052c09881190081052e005802d1f2e068401680cd002e04c402080dd001606240a58d83040207a40f583a50e6600140c5824304be0984131819f0c7e1a1c8d484e7236646dc75191b91c2e3c94392807d1121062e100800503d61b3c980807f0256113435593408297002c0668017026201040d0802d01ba052c0c4c20103d607a49f493a904c60a94437414b834203340988041029608040f4821b03d6069c0df819f054a21bc0c3c63304c6061698e862a829704c40d0802d019a005c0208005001604fc8d08f2523660bcc70b413f8cce0374100800503d201fc11792d3040a17ec15286d50d1a067c27c897d061618341ac86c281bb080400281eb0a6a188440583d101b9029600887110b2e029427786d1173104c60058fb9008204fc0a58130827f04fc6c180cc827f476400b813f0a6a480427384cb0ace0bd40b4c0051c5105160ce8eda827f0104098814b002e0334020814502d204fc9009091007e486a0b4c1fb0ace4d6c90041459d76005c0208131039e424490d8331153a4954253902e827f199c09f81e903d608dc117833f05020a9436a868b25c61cf209fc66703fa05140e640a58cce1b4c275868880ff07a4182822f01b9005e00480170082029403f4017802e00b40058f9680ff005c0058fb8802f005c09f807f02d20b0c3a24169805a05a48d2413f82d204fc22980cc802f002400b416d8c9e1ba432a92bc802f04fc0168029002d05a6004816882d740dc197900682d301fc016813f0052008c066800b002e360c00e81690956481c0ae922682d346a40ae91b880ff0024098813f005a033403f8d83029712ac90c413f801204fc8e580cd005a002c0a5816900b201fa0b4c13f23b1052e0a5813f1d5201048ec91e102d205748e841698e8a0b041619419203e129c8ef414b827e00b48d040dd879e037209fc13f029600b403f80a523e1052e01691a5027f00b409f814b014a01fa0a5c02d02961e948d9414b805a3a8a02cc2010022016410093e90e7e51849f64145854a1b5476d413f9d7604f62218c53242904de23984b0826300b48d8412383d207ac1d2824304be0aca066d217019a00b405291b482430d5c4f5859d0faa1cf40fd82370bfd047e18b819e812f08040f581e90a6a025c08f830525a24eaa04bc0970b320bec0a58aae823f10f410081e903d60bfc088822f2501029610081eb03d20c7410d81a7014a09e208cc20126ae07aa066c009008301fc016c00b005a0104066811d02320d4c1b8411d85424ea4004801c8233462c0208677023103fe14b87aa819b010453d9187019a485a07ad4891765037e1a482d92535021e2d382a10cda16a4a2780d70d5e51c4225868a8083021c33680410542169c2d4944f056e0d1419c80d701be03d206bc2a1289e16a433682f908961c7430a8b8e810f010490b820103d207ac10d8087013b0a5c07f8d3a810f1ec40cf404b984203b2020c005009619b40208087005a002c31580d7230616a408e82b7034218cc7c484e72312364c265809d1e410476316917481af012c02080d70542002c128811d06460a1208ecf8909ce277c8c640d78082035a025d18b008300240668005112a) (ReplayFast.packedGroup 6 0x9e48d8416d83d207ac121831d0436048c6c1819f051609e489c913d22761c940b69136830f002402240ff81fe03920c0c06f215505de42e833f08e1055601191a0826b008c8a1412980464762087d42b0c5e0d8a083c23902ee216a081c2a9095903be2fb85f30d0103a67df923f1c5d03861bc84e081bf080411b809e8163088405881e70162037c9e3921681bf02c429a81f500160f1c97c8009000a015c0fd85850b22229c0c5861d0a62063c90091d9281240ba058c0570012087406f81cb08e202c401181fb027615fc0c5861d01c24f240a1866b0db606bc345819703d1038610e92168163037c0e58471043a00240028057016218c42b683e309061224492875b035a060400580e501c2185414793c9242d0386232818681bf087402b8009000a0884a1580df03fa182407086b3050203a40588631252227f416982d1061e19ec147930b0d2103a6004821d0046015c0fd85670016088406f921b27c246c4198820481c308840ce80df860a253c0cf40b9939e275443d40b183f6146c21c94370b7e0b52054c6af0d1501463af83012889011e00991592576014483180a900260fb49e58fd10556004c1f684c5008e416c83186690e220044058800b27da171427c897d0aba156c075868b04fa0b62058c4c50026037c82e80671e32095c0ce93a88153004c73487a5229501468ac8e8b00a220648a5405187da0aac00584c5023a004426e91351efe4bdc7fc8789275225f414580b0808f0aac019c00b0311004e0198051008e004c1f681c502060b0c91b91088027004c86b8051802e011e01983ed017100ce02880330a6a04a4019804d002e00bc093403380a200cc093914280670464028812913d62c5c2268451163a16740238011173200cc8a884dd09e617d497b80e9093205bc7fc405180a203840234051802600840048047034a09c40f24047a216005c8ac92f92216002c8858017002602e48ac8051032a0fb402380ef1e7a02a408385670b3a28c48fa4107a216005c8ac8013032a02e41f68051008e04ca054d10b002e4564009819501720fb4028804700120e2c05486fd021e04d2054c38b0b3a02a47b040ef80122bf40b7859d0102002c3fd838b0153083401d4063a8ae082c0cf404780124f7c1e9834f0686002c16881cb00c606d41208005164a21040b78107008e14c40aa880680a302a400991b52216005c05c8051056e06a457480ee8353159c2ce91f5249a4872077d0332216005c00991b50172456497c9223026a055c4fb40a9a216005c05c83ed22b24be429b800b00c501468858017017240cc8ac80a901de196402892230c5e0f52028c51300a1065610481948153442c00b80b9206630248ac800b25f23ef427e92230a260b1457888ed01521dda0cac1c9056504a60d481cf216202e4094801d22b104a66048503000a0fdc2088dfe817302e4663812882b3008c0248195080e102c25f8562825302e40948159039f002c8584159817204a485880b902b2008c0e7801d13d6167434c41cf817204a48ac4159817206a4094c285004601bc09483d1041a1c5c6934129804601bc6638009053e073c12f863102524f1c009929702b216745698601091204cc1328897058e07241e9415984be12bc31885e51b2e109c0ac92eb25aa0c7a14fc023001601ba142c02300de002c14280f70c810a1666381cf278e083c14282b7053e3ef215ac42d08863afa14fc023240a38b48198c4924450a160118c4b00dd083e011806f041a073c31881db13fa072c14240b9a2860a7c05c91dd01c2083a05cc0b901c24772138c00b041f004c01081a5041e007205cc0b9006a09c414fc01300160082138c06300de47740f2c01127da002c01e40b99d52004c004802081070f141d6861a8027004c3eb8355053e01bc521894b04e642c409f90ca8077190c31f84b91b2d004e96d83550cee1f74184803b01061be41d781e500de004c1aa87dd25b60c240f2803b00de19dc05c8281070a0b6493e40b986120f4415a871105b21ad201dc0090fce005c16d81e50fce13f453a87dd25b60c2433b835505be0b8494e840325222d2436b800508b6138c29b871507161f64210803b0aca18ac2ca82eb0366197405c827085c31f9c0d142df8fce005c400915885b72e148ac41e58cee0d5435d859b03ca1bfa16cc0130d721be2167c6170c3a13e2160d4210a7104ae80991b7169a4692063c13f226501ce063843d045e04ac95a8072857f01bc85842b98016429a059c4e7016502c613b8d03016105ce099817302590ab6156913f08ee451a156c47d08ea4532155c0c321550a4604f8f38851f4bac62b815884b7306c3a58664813f027c06d8f3d004e07c4125862104b6370c795841102c60fd2105c20d08b6055458f81b50762082c3fd425b8046027a05dc8c30c624bf424b860d0a924baa04fcf3304b63d04013800b1d9e009c79e82971e4a0a4401382ab1e7a00fc2738ef502523c8404f832f1dc61ad405d4129840209744dd409f855a03dc013800b04b63cf4004828f25963cc4948856d0c8218fc094809f0cfe1c640b884e3033d0ab61488f2a855718c4795425b9e7a4f1c12d429785ee0a52148cf331e7a4f2414842958b52057c16b877e85230cec79f428f804e08240cc8bb7169627f2132c26513f90a1630d82c88507072c271845b082d)))) (q (q (ReplayFast.packedGroup 6 0x4784043862f016a0cbc60282cc810f02d404380bb002e015c01190bf02460a4a05dc087002e0372043d0b1017602d409a80d122aa021c3109158810f037c076832f13e63c6413c915905160c8404380f98b160102076d063139222bc0f7828b000a002c0cf8e031efe06fc36540d181da034409a40ed8046034409340e780ae0702068c0d1034e0464335813722ad034608980c2816b03448118057200e14d481b80e7065e01fc818862f0d7a02d481a40e79ff2005c7f440df8a6a4572068c0df000a40c406886a51bb5037e06880dd80ae00ba068c023203d031602b8218816320ac335837514322a1c0588a3c8177015c89440b18a4e163c26d409d8ec2149c3e34089802e450a03fc6e503c101ee02b8023018e45a2039d187027e42ca02cc76102fd015e00c80170186006400b80d2809b006400b8202806714b4076403185ae0a22014c2d105c60a0200cc0b1003219ac02b8029006207d403f942b02da4f24a36814503d20efc437868a806301fc00c80230052015c002800900e650ac01983cf021e02740ce80b10cd6050c0438031046a06cc02c804d00f60f641758edb0a4e141a03dc66b28aa1cfc27793da809b008c0948089205e144c90c40318032015c04e819d0162021c3358029004601fc1e7810f000a10840e5807b001200cc0da81ed056e0b44187940b1db604ec02684db0a0614e4071860f0bde1aac018824b0172022480f9289138d02c603f9216811f183c30e808e813b00a402b807f0133072c0cf82a5242d01fe00c802900ae01cca158201040e07a40f583bf06fe072c087819f054a044402d807e803301ec014805728560064100820703d207ac1df81cb033e0a940f3807f80ae0804014942b04b101ee014822100ad006600c816900ad006603f8019240200a497c84e72432485c95d89df0c62476200cc0290132358404c807f2402139c0148057046a0014004942b00664d6c00c89af0446420406289df245900660148057000a0024039942b013a01ec05086170c3a13e400c81bf26fa18bc0d4401980360064208901e813b00a402b8235000a108403980331a9e01d42fb84910c3a0b3c086822d033208da04cc02900ae0014004942b0066026404e80b1047e117c0b18ebb017601f4442844323e102ee1308f2c816301fc0148057000a00cc31880bb26ea140c5459200813b01fc0148057000a01cc019920126b6139c2648503013a02c406891cd0ae6478a068c41113be0bcc0c982b123f902c6796841113be0ac47a1409d8c62102c9ba82e7092d01fe7dc80738016015a02cc45f01321084137405783f200a602b802907da0aaa02bc07300b2015a039c059005200cc8a586a5000a01ca02cc059005200cc8a5807f22ba004c2218c5322bd01fe019914b020a01fa02cc0b100664564858809d22ba002402c9060816301fc019914b2162002400580d0813b01fc01980f9229500ae336802b078e0f5c14c849b061e2054346409786a204040ac8afd0102123c1534029a28600a403fd1510046450c8ab91590cd600cc09b914a80af0024747403380fe015c8aa807f00ae00cc85840878cd613ac346855509ad00ce03f80570012002c0198087013a037404b409d840207ac0f483f30139021e03f805722a100ce03f80570a6a00cc8ac405783f2015c10e80df002602c202bc1f9023e088490080571e721e742a2808680af07e402b80e70161021e0fc80052856065a03fc07f034a1314037814702ee0f3c1e38087023e002c090821d03f6161c7b0818b0c3a13e40d781b702e6078c12e810f035106de0a384c500de002c08f8087024208740d281fb0b0e062c30e84f902ee072c2eb82d1035206ea0d7c4c500de051c043811f024208740d281fb0b0e062c30e800b02ee131403781b70396131427c81b903530c5490b41a5898a01bc0a381770442015c3ce8237046a09b406f819d0c521f5476d9216828f1314037942b023e00140a38197846e08d40cc81fd0d6606d414082d1069a285c0cac4850141051e262814700dd021e262806f0dde021c08a814781620a42043c6ef098a01bc0a3819502ee021a0cac631079e0b4427b4147898a01bc004800b07c615b437786310fca021c0bb87510ff6078c12e40878162027c848407fa16201fc53d814722b219b49dc82a1010d01fe89a807f0052450a03fc19504e606a40cb81a51bfe45648aa800b00fe1bd47fc41a9800a06520d2cf191bfe0bcc8ab41978012065601482aa80b3002c02c414d800e0532090c0130241063e63d82bc81cf008c0734189855a3c4a0c3c11903850476005811c82db11c40fc4083878e020a0aec01720a1048e987813e8227005c8a540d7801603240374073802e36b2014c02901ae42c400280090016044c8a581e903d6122c3679301045e01cc3e692b5015623c48ac8a7b00fe4552089c0091d16110c035915d0e9a110c3a4905e81af42c41009154805301140918029040207f48ac82a11b06044c06b402983fe3c640f782010052002c0028f191c023a34444843f08764f947c04029a29600a49918e0111123a2a091c0451e32061c091800b229603440b6874d02ba110c035915c82bb393c0ae8e9081a315d4a0c80d11c9d05b68a58e69144e418a091c1e903d6090c091943f22b1048e0f481eb04860c74011816d0246067c00581890516) (ReplayFast.packedGroup 6 0x39c01082b921623dec0048e8901f61e9482d8039229500be01380c300422e5402b82952315009e01780170046015c0108131217d00060008007004e00845ca8679003e015c0298373016e0b2c16b857f04224e9c010801f239e04442dc4027804e008433c801f00ae0b740208372805f00bc0048030808300845ca8679003e015c01187b505ba0274066837500ba0a7404582c128660d7a018c02301a200be09a802f0852010401880d3004219e43da8b9500160a5402940318042008c018829b21c900c609a8021172a008c018829501ae0502018c04100422e5400f805700a2012c94c8031004e51741098231079209a40a880590c7a01dc0a981168063015c94c80210cf22afc22d8031074a511a025c02f0852012a029c021003e02fa025c01f0042014433c8d2b1a76190c32e8c1708b90106017842901a600ee01086790082007c55f80af0492116c27182810076067c0a8805104c618fa020c347006100ee00f8021049219e4057800b157e2e5422d84e3033e014401d80b6805f00bc15780398ff20082017c02f00464212017c2af018a008433c8023007201146c48abf0016014c002802f05ba0274542851f058100be0118021008a002c00f8057048e0a4405b8567005e3ef434f8ea88073008400f8023172a25a42b3802521da43ac0428292804b00844b480f9004a18742bf858b172a007c14a80050d6e16b4219865f0a8d00be01084c500720a5481940258042016c4b44021804200940118089004a034a010c02100ae008c0129175005e00940aa402f804a007c01191e10046009402090850046009401791cb0046009400f804100ae17842bc8b0d24ea002c0028087275e0392020c005010e002c020804b013e09ec03182b703920664072817109c627cc69587192439018e13d82b70ee206d2025c00b010e002400f805702de012c04781db05a20b8c0cf87290e1e160c0318080811f05bc00581b501ca08e410680ca8097002c0cc80fe80830094011801f008100be011801f004a00bc2a2807f00830cbc8f0402f804a007c02b80230bc200bc011808700fe1af48ee83750b1614cc18186210016015c06d843909661904104819903b6012c0da402f810e05241278025805e021c0618057004a0104002808f0292462a047c057231245f43528e0c8083009402080c3013e015c8c482f300f700147064025805e0104061807b010e0014047809f00120cbc012827903be0a2c0f7819f0392041c69584e30e061c64374921d0e4a488a047c32f0b421cb40ef8e2b00120a2c0f78ebd08220236115819e80f7001403d8087003e488471886a523f20524912407b800a007c04f922105e638c2020c02f00ae010402280171e3244a400b801f1061016e1ba808c805f00bc8d94033827225d2017c057005e016c0048033003e002c8da8621064246e47518f9702fa41da02dd1a500ae00bc00487a51d4500ce02b916a803f004c33a8023003e18ac019800b016a01ec97c8295157e4a74004805b0842116c2cb858d01220444434929b011e01640d984910b5a0a4404d80b9014b38b420891dc80f700cc33a801f0c56005c03d91590e220a8405485a88123002401d407b803e00cc00b8675015900ce05a85350066008c8fa8e2d243a1a948ee40338cea007c31580170026015c388809125f20294004807b097a00ec10680cf0df230a49fc83a7006501ee043807a819f1c4439886a708b60a9434540918122033c0438155010e04ac8d9407ba29644e43c9807a819f004427587110e7e1ea433a801f0c56008c1ec84570122016c267803b0c66076c075831b019d02d6002801e815b45640088711054203ca00fc01f0046024e0618126803f007c85840918f52165c02d401f80424a7401380ad016a0f4404880dd28ea074400f82a32215024629a86750122099c0498641182e517a06ec01300424a7401380b50462054450b40b58042120488540ada4be0082046d10b0ace162c07c808d0a3e095429a8057034646d433c8a8528960332046c24f00ae0954017800b0012015c7de918b1d7e1ef484a40418082008c319811902864562020c119011a021c0128057015a452c04384bd0b1600948aa804106ea4562056c6a527f600ba046c087023200948ab4087811a030c0048087015a03748f8813d0119021e056808d016a0374061802301da021c1628c0506de4ac41968005138e004c036408781da023404391f70886314c90f4087810e0234061862f252600143ca8e3123f21a9491040ed811a015c8be844318a64622056c0ed010e02b4314866b0cea03a63ca9224815b021c04680c300a6037407680fd016a008c28c8101065a272460281ef1c5e104405681bf001603a2056c19f00160a2c0568fbe8203271c1b7909681fb023400280c281db03b43388605010d03b602b80b5011a4634061836f000a094206fc057230d037606e80571d31037605a808d010e037406f841106de3b0c97c8ec081bf023406180051b69037604380b5065e078410d92b1056e30140de862f1d81023606e808d02350376004808d004639e4068c00701f9023604382730042023412740bb846208e4140408d825202ec0438675006a09cc02b92f900261ea4388805b0b2e00ec0cc819d05f206d404693f9128902ee02b8219010e034405d879481a3008c8f040bb8046)) (q (ReplayFast.packedGroup 6 0x85c04c40159336003a008c59f026500361bb800e800f000c00b800722aa005c8a58017001a110c32b400d80024544035874922ba004c82f40078006001c00b915910b200040078009002e00346c191511d16455c8ad84e7136e417c0028dff00763c64367803f0ace4d547fc400d800200c400b9151000a08cc6ff40078002000c00b915d000e00240068031008e4542006c003002e45648ae800700720034051801122ae44d400a8f19000a4c0424586cf251a1cbc2024015801e004c00b861f20bd003600b8858800f005c8aa400380020afc00090fd001e04fc0228015003a137c0158003018600c48848feb001a001c01f402b8006003c00e813f09be011400a81790916063c7f4401d803a43c200ac15d0002003c09f802b002a00bc584823c8007000c101402f801e04fc1969239024a446a015c00f027e0cb400e923921e90076884800f085204fc00e832d02ba0cbc18e80c30062048c006802f0026003c0918225027e06ac15b82c3005500be0008045029a3fca015c0451fd62034889401d801e00741129108803b0784007401983b2003e00e800f005e00cc00c400f803a003c01a804b0062006400b802b030e013400380531b060142029ce83020a447a028c019002e01442558e8480a300640c38035002e50642558573224100ae00c80170056435a007c01d0032005c060801d009600c400c8017008a00ac01a800f00a201340558007007e435c26f8fe880a3007400c801721e100ae029802b0a96000402580310032005c022805114f600d40079217223e447488b8401277a025c7f7402b8002014400c8a7b006a005c0ae8d8527ea006400b804521ee00ac87940538096520c0184051803229ec0258031001e005c02f8044806b000401a80188097046400c401d803a002c862401d8382000402581cd000a00248948e0d1d32461c8c5805122fa0074221806b231d01460258f8909ce4f248c6935b0992277c9d085670a0600c480386cf0cca18c407b820f1e4210340c2808c809700048c140418c6203bc0418182807f122c25d40318002049c0c093d7009600c48e591d9007e004c8ee83cb210900fe08291e08073000400b9159023a4572018c03122ea00e48ee80890082468201dc22926b62eac5874039a3b200fc01c8013210900e68f0832f002e00e401d404b80024742020c2a1289e19b42d4800905ee0a5c17c813b0e7900fe8ee803f0082468414b91d8807f0004020804b002e450406391490542451400593a91efa00fc8ae404b806245a400b8031224a45dc14b9178808300c48ba801700720cb401dcf2b13e6476a01cc0390002060201cd1dd001200e4000914323c247446988d351d524f2419791df0016476c0f081df04f23e8c3928227043e07cc146935b0dd20f6c3fe85ae807300048ec801323ba095c9d4828b115e4212018c1270031009e013800502f1009e01880271c3638ac71793e31c3d00c600080311c4e00040028094806b005c87e4031802e024a017c0030099009e013802f00020684037801900f500be01780310067005c6f840318852001411d402f803244a2013c001027e009c8a1915b06764542013c00100de001470d8e2f0676389a012c07d0cca1a04206846725061fd4032402393fa06fc927821b161e25dc941402180260bb200fc16b2025000600f80010251007e053801f0002210a00fc001220e008400091b1003e000484880010046219c12492168047000408c91548043030c012801f0002486c84880231812140c0104025810e007c00080570046461c8489217065e00144f9800b06ea38a479c86190321008e00092148043021c01a800117f23ce490d880f2121007e00f80210a6a000409e91f08043000490d401f804a007c0108273004606840174025803e008409880238002008c16e91070b52485a011c2730002015c012402180420ccc08a80570dbe0d8401a80010046030c90b80050016053c71484211f721044019401f803e021c00091b0803f007c0438027005f000402b8073002e44aa013c0870002015c098802580e6002c7c0800501f6380200fc01f01862e54000800b000a009420880fb06de3f0a012c0011c51008600080de803f40cc5ca8057000240240b380c303de057ca1f40018002009400f802700422e5414a80c2804b00040648020803f00840188039005e00840988025229600040138679000a16a41508009287e16e401d809d003e05ec0f8401f8746015c0008021177619e400f80b110b60d7c07180e118e21a8a01dc021000216a402b8025007250fc5dd841d000a00bc098802303aa09ac01d846700ea062201dc03900420004a1f841d0cf20a840e98025004e00bc09884b7229500e601780210cf207bc07a802f004204c40fb4025804a07bc01780210cf209cc0ef8061063a2eca012c025089a192c3204025804209cc030803b00ae007c01086790072009400082a103a62e4c0a5403b800200841ba83030d4651544e84031805e04c48584025878e0f3c1af935c800300c4012803b1d7e00e4004800080770084017813122b10096010802f0262456401a8031007200bc00f910b004a489484a921d2722027a018d1f5006202f48854031804200bc0988027003e00d488591590076489484a8055243900be017805702c100be0738057005e37f4896802700ae) (q (ReplayFast.packedGroup 6 0x5400b829100020adc00c8031032600148d4800f00024ac413d8039063a47b4904908d00120082002c00f00620adc19d8005256200e49e49219212e004c9134005800a46dc00082e9005900660008031000a104471380050062104441b800f00ce38aa00bc02905d20004911833b2409005600b82f70029005e00782f70542057c084944e8017000c003800d0022000400592010002002c00b82972409005e0058027001e0004318879501b24812005c291000218c4002801700320bdc16e829700120a3c30e92fd08ce002c15a91f48017005c00c82d705ba010455f845b052e18c4005862b24be03dc13f8165033e173c0e4812f13f2132c84a85772449006600b8631056e001400c80130012007400d801f001e008c9588e308047003c3ca922100763b0a00fc00f0036005c00c801d09ce002400986310992140c34084670f2a47e43938ec28037005c00c801d000a006a00ec01300163e5c00786310f2a3f0200cc00b003200740078fbb0c3e3d9a00ec00f1ec63e6c9e38f9d27223e6200cc0050032006e00484e70c62132470b8ea30a06009200cc00f09ce18c4004807f09920cb42818de3004a39ba00bc009001600147148ebb0c62009428184c909ce3ee2008c00d0006001c0028011002e091479c8e2900463aea00bc01700223ce40df8031000a38a420892831085005e00892170b523ce44fe8031000a006c90a4011800a004455f81cb13fa00c404f801d002d004600280110b5200644fe801d8062027c00d8001006238ac901876f2792487a00cc0110b520014005801d00624f1c00780190002493c10d8631013e31941d883b30592042c01581e1005e007c70b8f97235246e4078935b09ce1b9c46484c8805f003c2d08e3100462142015c00f23661e54910401d837e00442d4809f000a006c715841125062a3a00dc001001e0fb41d482f3106e019c71340179c5a0bcc90e4011802206fc04f8005001238b475f92830046029200ac00b005500464fe800b037618bc015400d800e000c00b8001002a002c002800d1c4e373c27380110e6a140c264401180020054002800d1c4e00246da8011249e02ec11c80f713fa18c412d80351c622b4c027400d801e004400a924f017608e410d80f713fa0024019825b001a00d475f8ec30b5228bc751400d802a0044019825b005e493c05d823901ee27f431880090016001401a801b1f823ef42d4800d1f2d006e569801d088601ac3a4801a806b0a0c08192168037489491390990b52006c8dc8b5d206d007600091f523e20aa422d801c8067003c17b8631198e1ad4019402f800218c401786b5240900be0009205001e000400a801104b6493c05d86310b52040c8d487952411007638c9393007a191200bc001001e001c00180150012004400580050062005c01585a9003a389c90391a924063ad47da87a5049a47b44d6902708ce006c21e802f2119007600180070016001400b8031003a38bc1298dce805f159c3de401d8676487c7df86a5135a4d6c5d591f68037140442040178c5e00c400b86b5002a18bc0de821b037606fc17b80090016001471684111d7e003c000802f003607848da8fbd240a00dc13a80b2802f000400a8031000a108400593c909fa38b4208801715b9005600582b7002a0a2c00e82a1055200d401f945105a500fe018803f04ee009a01fc2771f2e094c8db40358022005400e82a9017618c40cd401d802a004400e82d705ba0a6c05d84e3176e00c4014c001240a4f2c819401d803a46d2013c0012351007600a82b727b1005e00089f92409005600a80170362067a00bc01d149600a400b82e305ba005415b80090016009c1db8035236200e4848403580321c6495d8361071a27fc0ad4027802e007416e82b7236a00e484a4017803a0054004800502de005a00ec015056e00240088005001600740ab83ad033e07240d68027006a0bdc0eb803e806b00741d68015006a067a01fce2d206603547de4035801e004417781b10d6a4be4019c0e92369009e0bf8a170c1e3c5200ec0150012001400bc19f035a216a00ac0090022001400a845b03b608e49e883ad003a009c00b8030804f000475a8db50ede3b0200ec00500120824008845b0472009c9e881ef003a00c401984430e4e119c40d8042806700040e383f7031a47b2013c079032a01c200ec01108b608e400bc199176d005600b8389003a005416e82e9242e006415b82f90cd246c4350827a802b07bc00a801706f60f1400881992565007600b837b070e04b40b7801d078a0044019821b0332516200ec0010022002c002801706f60e1c096816f02160f441e2827305ee075c14384fd0c5206640dc87e500d20124902842113f208b401340178032004405d80090eb2300403a8467002202ec5db8031000a26b471440118012072c00b801d0612067c16882b7157e002c002803504362edc01f8011008900fe1eb83c7142e028430784b517f9004600c8031079e0f1c009835b002200fc233800f256201b41fa4045800200b201fc075042a10e2008c001079e1fec0ba83d7007e01d4050889d0c2e004201fc00113260aec3084035803a072c18480348073492c007401d8396007400581b513fa086c01582a5006b067c019c1ef005f0774007402b800200c4902922313f2277a00ec62f17d9005e00c83d7079e) (ReplayFast.packedGroup 0 0x3000e0034008800b0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34545 : (runProg 6 (evenMask 217) (s34545,get4 s34545 0) p34545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6531 := (m.poolC false [24, 60] [63] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h52 h66 h98 h116 h117 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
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
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u183 := (R Z3820 u196 196)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s34545 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3881,Z7331,(R u66 (R u65 Z62 65) 66)⟩,⟨Z1128,Z5267,(R (R (R Z7818 u52 52) u54 54) u116 116),Z1128⟩,⟨Z1808,Z6140,Z1808,Z1808⟩,⟨(R u48 Z2462 48),(R Z6813 u54 54),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z357,Z4864,Z7453,Z357⟩,⟨Z1293,Z5497,Z1293,Z1293⟩,⟨Z2002,(R (R Z6326 u52 52) u116 116),Z2002,Z2002⟩,⟨Z2984,(R (R Z6955 u18 18) u119 119),Z2984,Z2984⟩⟩,⟨⟨Z595,Z5028,(R (R Z7549 u18 18) u58 58),Z595⟩,⟨(R u32 Z1426 32),Z5703,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2188 u98 98),Z6490,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z3157 u117 117),(R Z7084 u18 18),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z774,Z5145,Z7665,Z774⟩,⟨(R u96 Z1556 96),Z5883,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,(R (R (R Z6658 u52 52) u116 116) u119 119),Z2327,Z2327⟩,⟨Z3465,(R Z7222 u54 54),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4746,(R Z7366 u119 119),(R u66 Z179 66)⟩,⟨Z1159,Z5293,(R (R (R Z7839 u52 52) u116 116) u119 119),Z1159⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z6180 u18 18),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 Z2483 112),(R Z6858 u54 54),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z405,Z4909,(R Z7484 u119 119),Z405⟩,⟨Z1342,Z5543,Z1342,Z1342⟩,⟨(R u48 Z2035 48),(R Z6366 u18 18),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z6981,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5058,(R Z7566 u18 18),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1472,Z5745,Z1472,Z1472⟩,⟨Z2223,Z6528,Z2223,Z2223⟩,⟨Z3210,(R (R Z7112 u52 52) u116 116),Z3210,Z3210⟩⟩,⟨⟨Z936,Z5174,(R (R Z7699 u52 52) u116 116),Z936⟩,⟨(R u32 Z1582 32),(R (R Z6008 u52 52) u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,Z6710,Z2343,Z2343⟩,⟨Z3617,Z7258,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4775,(R Z7395 u58 58),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R Z1198 u119 119),Z5338,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1928,Z6229,Z1928,Z1928⟩,⟨(R (R Z2783 u114 114) u117 117),Z6893,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R u66 Z502 66),Z4931,(R Z7504 u18 18),(R u66 Z502 66)⟩,⟨Z1374,Z5574,Z1374,Z1374⟩,⟨(R u112 Z2076 112),Z6406,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3047,(R (R Z7025 u52 52) u116 116),Z3047,Z3047⟩⟩,⟨⟨Z680,Z5081,Z7598,Z680⟩,⟨Z1501,Z5791,Z1501,Z1501⟩,⟨(R u48 Z2248 48),Z6594,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7162 u52 52) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z995,Z5203,(R (R Z7727 u58 58) u119 119),Z995⟩,⟨(R u32 Z1640 32),Z6054,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2377 112),Z6740,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3735,(R (R Z7282 u52 52) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4817,(R Z7418 u54 54),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1235 96),Z5395,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1974,(R Z6284 u58 58),Z1974,Z1974⟩,⟨(R (R Z2888 u116 116) u119 119),Z6925,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z548,Z4972,(R Z7531 u18 18),Z548⟩,⟨Z1402,Z5670,Z1402,Z1402⟩,⟨Z2140,Z6445,Z2140,Z2140⟩,⟨Z3108,Z7061,Z3108,Z3108⟩⟩,⟨⟨Z739,Z5114,(R Z7625 u54 54),Z739⟩,⟨Z1517,Z5837,Z1517,Z1517⟩,⟨(R u112 Z2286 112),Z6624,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3397,(R Z7188 u18 18),Z3397,Z3397⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5247,(R (R Z7786 u52 52) u116 116),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1657 96),Z6094,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2409 48),(R Z6779 u18 18),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3832,(R Z7309 u18 18),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3885,(R Z7338 u54 54),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1134,Z5272,(R (R Z7822 u52 52) u116 116),Z1134⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z6148 u52 52) u116 116),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u48 Z2471 48),Z6820,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z366,Z4877,Z7460,Z366⟩,⟨(R (R Z1306 u73 73) u81 81),Z5521,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2014,(R Z6336 u119 119),Z2014,Z2014⟩,⟨(R Z2993 u114 114),Z6959,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z611,Z5034,(R (R (R (R Z7553 u18 18) u52 52) u116 116) u119 119),Z611⟩,⟨(R u96 Z1440 96),Z5720,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2200,Z6502,Z2200,Z2200⟩,⟨(R (R Z3180 u54 54) u58 58),(R (R Z7090 u18 18) u54 54),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5150,(R (R (R Z7674 u52 52) u116 116) u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1560 96),Z5958,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2331,(R (R (R Z6664 u52 52) u58 58) u116 116),Z2331,Z2331⟩,⟨Z3512,(R (R Z7232 u52 52) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4752,(R Z7379 u119 119),(R u66 Z183 66)⟩,⟨Z1164,Z5299,(R (R (R Z7843 u54 54) u58 58) u119 119),Z1164⟩,⟨Z1871,Z6188,Z1871,Z1871⟩,⟨(R u113 Z2512 113),(R (R (R Z6869 u52 52) u54 54) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z475,Z4913,(R Z7490 u18 18),Z475⟩,⟨Z1351,Z5554,Z1351,Z1351⟩,⟨(R u48 Z2047 48),(R Z6374 u18 18),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3031,(R (R Z7003 u52 52) u116 116),Z3031,Z3031⟩⟩,⟨⟨Z654,Z5062,(R (R Z7572 u52 52) u116 116),Z654⟩,⟨Z1481,Z5752,Z1481,Z1481⟩,⟨Z2229,Z6570,Z2229,Z2229⟩,⟨Z3234,Z7126,Z3234,Z3234⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5182,(R (R Z7712 u52 52) u116 116),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1602 96),Z6022,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2347,Z6715,Z2347,Z2347⟩,⟨Z3658,(R Z7262 u58 58),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4779,(R Z7400 u18 18),(R u66 Z286 66)⟩,⟨(R u32 Z1203 32),Z5361,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u34 Z1942 34),Z6244,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2796,(R Z6898 u58 58),Z2796,Z2796⟩⟩,⟨⟨(R Z508 u73 73),Z4936,(R (R Z7508 u18 18) u119 119),(R Z508 u73 73)⟩,⟨Z1385,Z5582,Z1385,Z1385⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6418,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3051,(R Z7039 u18 18),Z3051,Z3051⟩⟩,⟨⟨Z702,Z5087,(R Z7602 u58 58),Z702⟩,⟨Z1505,Z5823,Z1505,Z1505⟩,⟨(R u48 Z2255 48),Z6602,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7169 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1016,Z5217,Z7769,Z1016⟩,⟨(R u96 Z1645 96),Z6073,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),(R Z6750 u18 18),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3759,(R Z7290 u58 58),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z334,Z4822,Z7422,Z334⟩,⟨(R u96 Z1242 96),Z5402,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1978,(R Z6294 u18 18),Z1978,Z1978⟩,⟨(R u113 Z2924 113),Z6933,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z561 u73 73),Z4994,(R (R Z7536 u18 18) u58 58),(R Z561 u73 73)⟩,⟨Z1406,Z5683,Z1406,Z1406⟩,⟨(R Z2159 u58 58),Z6452,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7065 u58 58),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z747,Z5129,Z7634,Z747⟩,⟨(R u32 Z1522 32),Z5848,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2301,(R (R Z6630 u52 52) u116 116),Z2301,Z2301⟩,⟨Z3434,Z7201,Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5252,(R Z7795 u58 58),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z6106,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2429 112),(R Z6794 u18 18),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3861,(R (R (R Z7314 u18 18) u52 52) u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4737,Z7342,Z158⟩,⟨Z1141,Z5280,(R Z7830 u58 58),Z1141⟩,⟨(R u34 Z1822 34),(R Z6158 u58 58),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 Z2475 112),Z6827,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z379,Z4888,(R (R (R Z7474 u52 52) u54 54) u116 116),Z379⟩,⟨(R (R Z1329 u18 18) u58 58),Z5529,(R (R Z1329 u18 18) u58 58),(R (R Z1329 u18 18) u58 58)⟩,⟨(R Z2024 u119 119),Z6346,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2998 u114 114),Z6970,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z616,Z5040,(R (R (R Z7557 u18 18) u54 54) u119 119),Z616⟩,⟨(R u96 Z1450 96),Z5730,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2207,Z6508,Z2207,Z2207⟩,⟨Z3189,(R Z7094 u18 18),Z3189,Z3189⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5159,(R (R Z7678 u54 54) u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1573 32),Z5972,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2335,(R (R Z6672 u52 52) u116 116),Z2335,Z2335⟩,⟨Z3572,Z7237,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z187,Z4758,(R (R (R Z7384 u52 52) u116 116) u119 119),Z187⟩,⟨Z1180,Z5304,(R Z7851 u119 119),Z1180⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6206,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2617 113),(R (R Z6873 u52 52) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4920,(R (R (R Z7495 u18 18) u52 52) u116 116),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1355,Z5561,Z1355,Z1355⟩,⟨(R u112 Z2061 112),(R (R Z6382 u18 18) u54 54),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3035,(R Z7012 u119 119),Z3035,Z3035⟩⟩,⟨⟨(R Z668 u69 69),Z5067,Z7577,(R Z668 u69 69)⟩,⟨Z1485,Z5770,Z1485,Z1485⟩,⟨Z2236,(R (R Z6577 u52 52) u116 116),Z2236,Z2236⟩,⟨Z3250,(R (R Z7146 u52 52) u116 116),Z3250,Z3250⟩⟩,⟨⟨Z971,Z5186,(R (R (R Z7718 u52 52) u54 54) u116 116),Z971⟩,⟨(R u96 Z1606 96),Z6034,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),Z6720,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3708,(R Z7269 u58 58),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4789,(R (R (R Z7405 u18 18) u52 52) u116 116),(R u66 Z292 66)⟩,⟨(R u32 Z1212 32),Z5372,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1958,Z6258,Z1958,Z1958⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z6906,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z522,Z4945,(R Z7513 u18 18),Z522⟩,⟨Z1394,Z5597,Z1394,Z1394⟩,⟨Z2121,(R (R Z6426 u52 52) u116 116),Z2121,Z2121⟩,⟨(R (R Z3078 u52 52) u58 58),(R Z7050 u58 58),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z720,Z5100,(R (R Z7612 u52 52) u116 116),Z720⟩,⟨Z1509,Z5827,Z1509,Z1509⟩,⟨(R u112 Z2269 112),(R Z6610 u54 54),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3333,Z7176,Z3333,Z3333⟩⟩,⟨⟨Z1023,Z5227,(R (R Z7776 u52 52) u116 116),Z1023⟩,⟨(R u96 Z1649 96),(R (R Z6078 u52 52) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,(R Z6760 u119 119),Z2401,Z2401⟩,⟨Z3763,Z7294,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4847,(R Z7430 u119 119),(R (R Z347 u67 67) u69 69)⟩,⟨Z1250,Z5413,Z1250,Z1250⟩,⟨Z1988,Z6304,Z1988,Z1988⟩,⟨(R u113 Z2933 113),(R Z6942 u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z567,Z5001,(R (R (R Z7540 u18 18) u52 52) u116 116),Z567⟩,⟨Z1410,Z5687,Z1410,Z1410⟩,⟨Z2172,Z6466,Z2172,Z2172⟩,⟨Z3141,Z7073,Z3141,Z3141⟩⟩,⟨⟨Z762,Z5136,Z7641,Z762⟩,⟨(R u32 Z1532 32),Z5856,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,(R Z6642 u58 58),Z2311,Z2311⟩,⟨Z3451,(R (R (R Z7209 u18 18) u52 52) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z1098,Z5257,(R (R (R Z7803 u52 52) u54 54) u116 116),Z1098⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6118,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2433 112),(R (R (R Z6800 u18 18) u52 52) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3873,(R Z7318 u18 18),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4742,(R Z7350 u58 58),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1147,Z5288,(R (R (R Z7835 u52 52) u54 54) u116 116),Z1147⟩,⟨Z1851,Z6166,Z1851,Z1851⟩,⟨(R u112 Z2479 112),Z6838,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z400,Z4903,(R (R Z7478 u52 52) u116 116),Z400⟩,⟨Z1337,Z5536,Z1337,Z1337⟩,⟨(R Z2028 u119 119),(R Z6354 u18 18),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3009,(R (R Z6976 u52 52) u116 116),Z3009,Z3009⟩⟩,⟨⟨Z622,Z5046,(R (R Z7562 u18 18) u119 119),Z622⟩,⟨(R u96 Z1457 96),Z5741,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2215,(R Z6518 u119 119),Z2215,Z2215⟩,⟨Z3202,(R (R Z7101 u52 52) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u66 Z921 66),Z5170,(R Z7683 u119 119),(R u66 Z921 66)⟩,⟨(R u32 Z1578 32),Z5994,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,(R Z6696 u119 119),Z2339,Z2339⟩,⟨Z3595,(R Z7244 u119 119),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z262,Z4767,(R (R Z7388 u54 54) u119 119),Z262⟩,⟨Z1191,Z5309,Z1191,Z1191⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6218 u119 119),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2776,(R Z6882 u58 58),Z2776,Z2776⟩⟩,⟨⟨Z498,Z4927,(R Z7499 u18 18),Z498⟩,⟨Z1362,Z5566,Z1362,Z1362⟩,⟨(R u112 Z2070 112),(R Z6398 u18 18),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3043,Z7020,Z3043,Z3043⟩⟩,⟨⟨Z676,Z5071,(R Z7584 u119 119),Z676⟩,⟨Z1497,Z5778,Z1497,Z1497⟩,⟨Z2240,(R Z6586 u119 119),Z2240,Z2240⟩,⟨(R Z3261 u119 119),(R (R (R Z7158 u52 52) u54 54) u116 116),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5192,(R (R Z7722 u52 52) u116 116),(R (R Z985 u67 67) u81 81)⟩,⟨(R u32 Z1629 32),Z6044,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),(R Z6727 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3719,(R (R (R Z7278 u52 52) u54 54) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z308,Z4797,(R Z7410 u18 18),Z308⟩,⟨(R u32 Z1219 32),Z5378,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1970,Z6268,Z1970,Z1970⟩,⟨(R Z2865 u52 52),Z6915,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4957,(R (R Z7517 u18 18) u54 54),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1398,Z5657,Z1398,Z1398⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6436 u119 119),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3101,Z7056,Z3101,Z3101⟩⟩,⟨⟨Z735,Z5107,(R (R (R Z7620 u52 52) u58 58) u116 116),Z735⟩,⟨Z1513,Z5831,Z1513,Z1513⟩,⟨(R u112 Z2279 112),(R Z6616 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3341,(R (R Z7182 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z1042,Z5233,(R (R (R Z7782 u52 52) u54 54) u116 116),Z1042⟩,⟨(R u96 Z1653 96),(R Z6086 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2405 48),Z6771,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3828,(R Z7304 u58 58),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4858,(R Z7439 u54 54),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5422,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1994,Z6318,Z1994,Z1994⟩,⟨(R u113 Z2939 113),(R Z6950 u18 18),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z590,Z5015,(R Z7544 u18 18),Z590⟩,⟨(R u32 Z1419 32),Z5694,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2184 u98 98),(R Z6478 u119 119),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z3153 u117 117),(R Z7079 u58 58),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z768,Z5141,(R Z7657 u58 58),Z768⟩,⟨(R u96 Z1546 96),Z5865,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z6652,Z2315,Z2315⟩,⟨Z3456,(R Z7214 u18 18),Z3456,Z3456⟩⟩,⟨⟨Z1124,Z5263,(R (R Z7807 u52 52) u116 116),Z1124⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6128,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2437 112),(R Z6804 u18 18),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3877,(R (R Z7326 u52 52) u116 116),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3882,Z7332,(R u66 (R u65 Z63 65) 66)⟩,⟨Z1129,Z5269,(R (R (R Z7819 u52 52) u116 116) u119 119),Z1129⟩,⟨(R Z1812 u97 97),Z6142,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2465 48),(R Z6814 u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z359,Z4866,Z7454,Z359⟩,⟨(R (R Z1301 u73 73) u81 81),Z5502,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2004,(R (R Z6328 u52 52) u116 116),Z2004,Z2004⟩,⟨Z2985,(R (R Z6956 u18 18) u58 58),Z2985,Z2985⟩⟩,⟨⟨Z599,Z5029,(R Z7550 u18 18),Z599⟩,⟨(R u32 Z1430 32),Z5704,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z6492,Z2189,Z2189⟩,⟨Z3158,(R Z7087 u18 18),Z3158,Z3158⟩⟩,⟨⟨Z775,Z5146,(R (R Z7667 u52 52) u116 116),Z775⟩,⟨(R u96 Z1557 96),Z5887,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2328,(R (R (R Z6659 u52 52) u116 116) u119 119),Z2328,Z2328⟩,⟨Z3467,Z7226,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4749,(R (R Z7371 u52 52) u116 116),(R u66 Z180 66)⟩,⟨Z1160,Z5294,(R (R (R Z7840 u52 52) u58 58) u116 116),Z1160⟩,⟨(R (R Z1868 u98 98) u116 116),Z6182,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u112 Z2484 112),(R Z6860 u58 58),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z459,Z4910,(R Z7485 u119 119),Z459⟩,⟨Z1343,Z5544,Z1343,Z1343⟩,⟨(R u48 Z2038 48),(R Z6370 u18 18),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3026,(R (R Z6986 u52 52) u116 116),Z3026,Z3026⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5059,Z7567,(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1476,Z5746,Z1476,Z1476⟩,⟨Z2224,Z6530,Z2224,Z2224⟩,⟨Z3211,Z7117,Z3211,Z3211⟩⟩,⟨⟨Z941,Z5177,Z7704,Z941⟩,⟨(R u96 Z1599 96),(R Z6014 u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2344,Z6712,Z2344,Z2344⟩,⟨Z3618,(R (R Z7259 u52 52) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4776,Z7397,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R Z1199 u119 119),Z5339,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u34 Z1931 34),Z6230,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R Z2785 u114 114) u117 117),Z6894,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R u66 Z503 66),Z4932,(R Z7505 u18 18),(R u66 Z503 66)⟩,⟨Z1375,Z5575,Z1375,Z1375⟩,⟨Z2079,Z6408,Z2079,Z2079⟩,⟨Z3048,(R (R Z7026 u52 52) u116 116),Z3048,Z3048⟩⟩,⟨⟨Z689,Z5082,(R (R Z7599 u52 52) u116 116),Z689⟩,⟨Z1502,Z5810,Z1502,Z1502⟩,⟨(R u48 Z2249 48),Z6596,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7165 u54 54),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z997,Z5206,(R Z7728 u119 119),Z997⟩,⟨(R u32 Z1642 32),Z6058,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),(R (R Z6742 u52 52) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3737,(R Z7285 u54 54),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4818,(R Z7419 u119 119),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1236 96),Z5396,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1975 u98 98),Z6286,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2891 u116 116) u119 119),(R (R Z6926 u52 52) u116 116),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z557,Z4973,(R Z7532 u18 18),Z557⟩,⟨Z1403,Z5671,Z1403,Z1403⟩,⟨(R u34 Z2141 34),Z6446,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3109,(R (R Z7062 u52 52) u116 116),Z3109,Z3109⟩⟩,⟨⟨Z740,Z5116,(R Z7628 u119 119),Z740⟩,⟨Z1518,Z5839,Z1518,Z1518⟩,⟨(R u112 Z2287 112),Z6626,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3399,Z7191,Z3399,Z3399⟩⟩,⟨⟨Z1070,Z5248,(R Z7790 u54 54),Z1070⟩,⟨(R u96 Z1658 96),Z6096,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),(R (R Z6787 u52 52) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3858,(R Z7311 u18 18),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3886,(R Z7339 u119 119),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1137,Z5273,(R (R Z7827 u58 58) u119 119),Z1137⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6150 u54 54),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2472 112),Z6821,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z372,Z4878,(R (R Z7462 u52 52) u116 116),Z372⟩,⟨Z1307,Z5524,Z1307,Z1307⟩,⟨Z2016,(R Z6338 u58 58),Z2016,Z2016⟩,⟨(R Z2994 u114 114),(R (R Z6965 u52 52) u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z612,Z5035,(R (R (R (R Z7554 u18 18) u52 52) u58 58) u116 116),Z612⟩,⟨(R u96 Z1444 96),Z5726,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2203,Z6505,Z2203,Z2203⟩,⟨(R Z3181 u58 58),(R (R Z7091 u18 18) u119 119),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5151,(R (R (R Z7675 u52 52) u58 58) u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1561 96),Z5964,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2332,(R (R Z6666 u52 52) u116 116),Z2332,Z2332⟩,⟨Z3528,(R Z7233 u54 54),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z184,Z4754,(R Z7380 u58 58),Z184⟩,⟨Z1167,Z5301,(R (R Z7844 u54 54) u119 119),Z1167⟩,⟨Z1873,Z6190,Z1873,Z1873⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R Z6870 u52 52) u116 116) u119 119),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩⟩,⟨⟨Z478,Z4914,(R Z7492 u18 18),Z478⟩,⟨Z1352,Z5558,Z1352,Z1352⟩,⟨(R u48 Z2048 48),(R Z6375 u18 18),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3032,(R Z7006 u58 58),Z3032,Z3032⟩⟩,⟨⟨Z660,Z5064,(R Z7573 u54 54),Z660⟩,⟨Z1482,Z5761,Z1482,Z1482⟩,⟨Z2230,Z6572,Z2230,Z2230⟩,⟨Z3235,(R (R Z7139 u52 52) u116 116),Z3235,Z3235⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5183,(R Z7714 u119 119),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1603 96),Z6024,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),Z6716,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3672,Z7264,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z289,Z4782,(R Z7402 u18 18),Z289⟩,⟨(R u32 Z1206 32),Z5362,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1948 u54 54),Z6246,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2797,Z6901,Z2797,Z2797⟩⟩,⟨⟨Z512,Z4938,(R (R Z7509 u18 18) u58 58),Z512⟩,⟨Z1388,Z5583,Z1388,Z1388⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6420,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3052,Z7041,Z3052,Z3052⟩⟩,⟨⟨Z703,Z5091,(R (R Z7606 u52 52) u116 116),Z703⟩,⟨Z1506,Z5824,Z1506,Z1506⟩,⟨(R u48 Z2259 48),Z6604,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7171 u58 58),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1017,Z5221,(R (R Z7770 u52 52) u116 116),Z1017⟩,⟨(R u96 Z1646 96),Z6074,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),Z6753,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3760,(R Z7291 u58 58),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z335,Z4825,Z7425,Z335⟩,⟨(R u96 Z1244 96),Z5404,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1983,(R Z6296 u18 18),Z1983,Z1983⟩,⟨(R u113 Z2927 113),Z6934,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4995,(R Z7537 u18 18),(R (R Z562 u67 67) u73 73)⟩,⟨Z1407,Z5684,Z1407,Z1407⟩,⟨Z2165,Z6458,Z2165,Z2165⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7066,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z748,Z5131,(R (R Z7637 u52 52) u116 116),Z748⟩,⟨(R u32 Z1523 32),Z5849,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2302,(R (R Z6632 u52 52) u116 116),Z2302,Z2302⟩,⟨Z3436,(R Z7202 u18 18),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5253,Z7796,(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162),Z6110,(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162)⟩,⟨(R u112 Z2430 112),(R Z6795 u18 18),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3862,(R (R Z7315 u18 18) u54 54),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4739,(R (R Z7347 u52 52) u116 116),Z159⟩,⟨Z1142,Z5285,Z7832,Z1142⟩,⟨(R u34 Z1831 34),(R Z6160 u58 58),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u112 Z2476 112),Z6828,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z382,Z4892,(R (R (R Z7475 u52 52) u116 116) u119 119),Z382⟩,⟨(R Z1330 u58 58),Z5530,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2025,Z6348,Z2025,Z2025⟩,⟨Z2999,Z6971,Z2999,Z2999⟩⟩,⟨⟨Z617,Z5041,(R (R Z7559 u18 18) u54 54),Z617⟩,⟨(R u96 Z1451 96),Z5731,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2209,(R (R Z6510 u52 52) u116 116),Z2209,Z2209⟩,⟨Z3191,Z7098,Z3191,Z3191⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5160,(R Z7680 u54 54),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1575 32),Z5978,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,(R (R Z6676 u54 54) u119 119),Z2336,Z2336⟩,⟨Z3575,Z7240,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4760,(R (R (R Z7385 u52 52) u58 58) u116 116),(R Z192 u67 67)⟩,⟨Z1185,Z5305,(R Z7852 u58 58),Z1185⟩,⟨Z1899,(R (R Z6210 u52 52) u116 116),Z1899,Z1899⟩,⟨(R (R Z2626 u116 116) u119 119),(R (R Z6874 u54 54) u119 119),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4921,(R (R Z7496 u18 18) u54 54),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1356,Z5563,Z1356,Z1356⟩,⟨(R u112 Z2064 112),(R (R Z6384 u18 18) u54 54),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3037,(R Z7013 u58 58),Z3037,Z3037⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5068,Z7579,(R (R Z669 u69 69) u73 73)⟩,⟨Z1486,Z5772,Z1486,Z1486⟩,⟨Z2237,(R (R Z6578 u52 52) u116 116),Z2237,Z2237⟩,⟨(R Z3258 u119 119),(R (R Z7152 u52 52) u116 116),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z980,Z5188,(R (R (R Z7719 u52 52) u116 116) u119 119),Z980⟩,⟨(R u96 Z1607 96),Z6036,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),Z6723,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3710,Z7271,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z293,Z4791,(R (R Z7407 u18 18) u119 119),Z293⟩,⟨(R u32 Z1215 32),Z5374,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1959,Z6260,Z1959,Z1959⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z6909,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z531,Z4946,(R Z7514 u18 18),Z531⟩,⟨Z1395,Z5603,Z1395,Z1395⟩,⟨(R Z2130 u97 97),(R (R Z6428 u52 52) u116 116),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3081,Z7052,Z3081,Z3081⟩⟩,⟨⟨Z721,Z5103,(R Z7614 u119 119),Z721⟩,⟨Z1510,Z5828,Z1510,Z1510⟩,⟨(R u112 Z2273 112),(R Z6611 u54 54),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3335,Z7179,Z3335,Z3335⟩⟩,⟨⟨(R Z1037 u116 116),Z5228,(R Z7777 u54 54),(R Z1037 u116 116)⟩,⟨(R u96 Z1650 96),(R (R Z6080 u52 52) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2402 48),Z6763,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3764,Z7295,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4848,Z7432,(R (R Z348 u67 67) u69 69)⟩,⟨Z1254,Z5414,Z1254,Z1254⟩,⟨Z1989,Z6306,Z1989,Z1989⟩,⟨(R u113 Z2934 113),Z6945,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z579,Z5007,(R (R Z7541 u18 18) u54 54),Z579⟩,⟨Z1411,Z5691,Z1411,Z1411⟩,⟨Z2178,(R (R Z6470 u52 52) u116 116),Z2178,Z2178⟩,⟨Z3147,Z7074,Z3147,Z3147⟩⟩,⟨⟨Z763,Z5137,Z7652,Z763⟩,⟨(R u32 Z1533 32),Z5858,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,Z6646,Z2312,Z2312⟩,⟨Z3452,(R (R Z7211 u18 18) u119 119),Z3452,Z3452⟩⟩,⟨⟨Z1103,Z5259,(R (R (R Z7804 u52 52) u116 116) u119 119),Z1103⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6120,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2434 112),(R (R Z6801 u18 18) u54 54),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3874,(R Z7319 u18 18),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4743,Z7351,(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1148,Z5290,(R (R (R Z7836 u52 52) u54 54) u116 116),Z1148⟩,⟨Z1853,Z6168,Z1853,Z1853⟩,⟨(R u112 Z2480 112),(R (R Z6850 u52 52) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z401,Z4904,(R (R Z7480 u54 54) u58 58),Z401⟩,⟨Z1338,Z5537,Z1338,Z1338⟩,⟨(R Z2029 u119 119),(R Z6357 u18 18),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3018,(R Z6978 u119 119),Z3018,Z3018⟩⟩,⟨⟨Z628,Z5052,(R (R Z7563 u18 18) u119 119),Z628⟩,⟨(R u96 Z1458 96),Z5742,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2217,(R Z6520 u119 119),Z2217,Z2217⟩,⟨Z3206,(R Z7103 u119 119),Z3206,Z3206⟩⟩,⟨⟨(R u66 Z923 66),Z5171,(R Z7684 u119 119),(R u66 Z923 66)⟩,⟨(R u32 Z1579 32),Z6002,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,(R Z6698 u119 119),Z2340,Z2340⟩,⟨Z3614,(R Z7245 u58 58),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z263,Z4769,(R Z7390 u54 54),Z263⟩,⟨Z1195,Z5312,Z1195,Z1195⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6222 u58 58),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2780,Z6884,Z2780,Z2780⟩⟩,⟨⟨(R u66 Z499 66),Z4928,(R Z7500 u18 18),(R u66 Z499 66)⟩,⟨Z1364,Z5570,Z1364,Z1364⟩,⟨(R u112 Z2071 112),(R Z6400 u18 18),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3044,(R (R (R Z7022 u52 52) u54 54) u116 116),Z3044,Z3044⟩⟩,⟨⟨Z677,Z5072,Z7586,Z677⟩,⟨Z1498,Z5784,Z1498,Z1498⟩,⟨Z2241,(R Z6588 u119 119),Z2241,Z2241⟩,⟨(R Z3262 u119 119),(R (R (R Z7159 u52 52) u116 116) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5196,(R (R Z7723 u54 54) u119 119),(R (R Z986 u67 67) u81 81)⟩,⟨(R u32 Z1635 32),(R Z6046 u18 18),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2364 48),(R Z6728 u58 58),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3721,(R (R (R Z7279 u52 52) u116 116) u119 119),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z309,Z4799,Z7411,Z309⟩,⟨(R u32 Z1221 32),Z5380,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1971 u98 98),(R (R Z6270 u52 52) u116 116),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2866 u52 52) u54 54),Z6916,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4960,(R (R Z7519 u18 18) u58 58),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1399,Z5658,Z1399,Z1399⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6438 u58 58),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z3103 u116 116),Z7057,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z736,Z5108,(R (R Z7621 u52 52) u116 116),Z736⟩,⟨Z1514,Z5833,Z1514,Z1514⟩,⟨(R u112 Z2280 112),(R Z6618 u58 58),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3392,(R Z7184 u119 119),Z3392,Z3392⟩⟩,⟨⟨Z1044,Z5234,(R (R (R Z7783 u52 52) u116 116) u119 119),Z1044⟩,⟨(R u96 Z1654 96),(R Z6088 u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2406 48),(R (R Z6773 u52 52) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3829,Z7306,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z353,Z4860,(R Z7440 u119 119),Z353⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5459,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1995,Z6320,Z1995,Z1995⟩,⟨Z2942,(R Z6952 u18 18),Z2942,Z2942⟩⟩,⟨⟨Z591,Z5017,(R Z7545 u18 18),Z591⟩,⟨(R u32 Z1420 32),Z5696,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2185,(R Z6480 u119 119),Z2185,Z2185⟩,⟨Z3154,Z7081,Z3154,Z3154⟩⟩,⟨⟨Z771,Z5142,Z7659,Z771⟩,⟨(R u96 Z1547 96),Z5870,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2319,(R (R (R Z6654 u52 52) u54 54) u116 116),Z2319,Z2319⟩,⟨Z3460,Z7215,Z3460,Z3460⟩⟩,⟨⟨Z1125,Z5264,(R (R Z7812 u58 58) u119 119),Z1125⟩,⟨Z1796,Z6134,Z1796,Z1796⟩,⟨(R u48 Z2457 48),(R Z6805 u18 18),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3878,(R Z7327 u54 54),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3883,Z7336,(R u66 (R u65 Z64 65) 66)⟩,⟨Z1130,Z5270,(R (R (R Z7820 u52 52) u58 58) u116 116),Z1130⟩,⟨(R (R Z1813 u67 67) u97 97),Z6144,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2466 48),Z6817,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z360,Z4868,(R (R Z7455 u52 52) u116 116),Z360⟩,⟨(R (R Z1304 u73 73) u81 81),Z5505,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2007,(R Z6330 u54 54),Z2007,Z2007⟩,⟨Z2988,(R Z6957 u18 18),Z2988,Z2988⟩⟩,⟨⟨Z600,Z5030,(R Z7551 u18 18),Z600⟩,⟨(R u32 Z1431 32),Z5706,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2191,Z6498,Z2191,Z2191⟩,⟨Z3168,(R Z7088 u18 18),Z3168,Z3168⟩⟩,⟨⟨Z777,Z5147,(R Z7670 u58 58),Z777⟩,⟨(R u96 Z1558 96),Z5923,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2329,(R (R (R Z6660 u52 52) u116 116) u119 119),Z2329,Z2329⟩,⟨Z3508,Z7229,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4750,Z7375,(R u66 Z181 66)⟩,⟨Z1161,Z5296,(R (R (R Z7841 u52 52) u58 58) u116 116),Z1161⟩,⟨(R Z1869 u116 116),Z6184,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2485 112),Z6862,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z471,Z4911,(R Z7486 u58 58),Z471⟩,⟨Z1348,Z5547,Z1348,Z1348⟩,⟨(R u48 Z2039 48),(R Z6372 u18 18),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3028,Z6990,Z3028,Z3028⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5060,Z7569,(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1477,Z5749,Z1477,Z1477⟩,⟨Z2226,Z6531,Z2226,Z2226⟩,⟨Z3222,(R (R Z7122 u52 52) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5179,(R (R Z7706 u52 52) u116 116),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1600 96),(R Z6016 u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2345,Z6713,Z2345,Z2345⟩,⟨Z3619,(R Z7260 u54 54),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4777,(R Z7398 u18 18),(R u66 Z284 66)⟩,⟨(R Z1200 u119 119),Z5356,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1933,Z6231,Z1933,Z1933⟩,⟨(R Z2786 u114 114),(R (R Z6895 u52 52) u116 116),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z504,Z4933,(R (R (R Z7506 u18 18) u52 52) u116 116),Z504⟩,⟨Z1376,Z5576,Z1376,Z1376⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,⟨Z3049,(R (R Z7027 u54 54) u119 119),Z3049,Z3049⟩⟩,⟨⟨Z694,Z5083,(R Z7600 u54 54),Z694⟩,⟨Z1503,Z5817,Z1503,Z1503⟩,⟨(R u48 Z2253 48),Z6598,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7166 u54 54),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1014 u52 52),Z5211,(R Z7729 u119 119),(R Z1014 u52 52)⟩,⟨(R u96 Z1643 96),Z6066,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),(R Z6745 u58 58),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3741,(R Z7288 u119 119),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4819,(R Z7420 u58 58),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1238 96),Z5397,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1976 u98 98),Z6288,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2892 u116 116),(R Z6928 u119 119),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4975,(R (R (R Z7533 u18 18) u52 52) u116 116),(R (R Z559 u67 67) u73 73)⟩,⟨Z1404,Z5680,Z1404,Z1404⟩,⟨Z2143,Z6448,Z2143,Z2143⟩,⟨Z3115,(R Z7063 u54 54),Z3115,Z3115⟩⟩,⟨⟨Z745,Z5122,(R Z7629 u119 119),Z745⟩,⟨(R u32 Z1520 32),Z5841,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2292,Z6627,Z2292,Z2292⟩,⟨Z3432,Z7193,Z3432,Z3432⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5250,(R (R Z7791 u58 58) u119 119),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z6098,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u48 Z2411 48),Z6792,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3859,(R Z7312 u18 18),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z4733,(R Z7340 u58 58),(R (R u66 Z87 66) u98 98)⟩,⟨Z1139,Z5275,(R Z7828 u119 119),Z1139⟩,⟨Z1818,(R Z6154 u119 119),Z1818,Z1818⟩,⟨(R u112 Z2473 112),(R (R Z6823 u52 52) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z377,Z4882,(R (R Z7468 u52 52) u116 116),Z377⟩,⟨Z1310,Z5525,Z1310,Z1310⟩,⟨Z2018,(R Z6340 u58 58),Z2018,Z2018⟩,⟨(R Z2996 u114 114),(R Z6966 u54 54),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z613,Z5036,(R (R (R Z7555 u18 18) u52 52) u116 116),Z613⟩,⟨(R u96 Z1445 96),Z5727,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2204,Z6506,Z2204,Z2204⟩,⟨(R Z3182 u54 54),(R (R Z7092 u18 18) u58 58),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5153,(R (R Z7676 u52 52) u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1570,Z5966,Z1570,Z1570⟩,⟨Z2333,(R (R Z6668 u52 52) u116 116),Z2333,Z2333⟩,⟨Z3564,(R Z7234 u119 119),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z185,Z4755,Z7382,Z185⟩,⟨Z1175,Z5302,(R Z7848 u54 54),Z1175⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6198,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2615 113),(R (R (R Z6871 u52 52) u58 58) u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4915,(R Z7493 u18 18),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1353,Z5559,Z1353,Z1353⟩,⟨(R u48 Z2050 48),(R (R (R Z6378 u18 18) u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3033,(R (R Z7010 u52 52) u116 116),Z3033,Z3033⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5065,(R Z7574 u119 119),(R (R Z665 u69 69) u73 73)⟩,⟨Z1483,Z5764,Z1483,Z1483⟩,⟨Z2231,Z6574,Z2231,Z2231⟩,⟨Z3236,(R Z7140 u54 54),Z3236,Z3236⟩⟩,⟨⟨Z967,Z5184,(R Z7715 u58 58),Z967⟩,⟨(R u96 Z1604 96),Z6026,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z6718,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3680,Z7265,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4785,(R Z7403 u18 18),(R u66 Z290 66)⟩,⟨(R u32 Z1209 32),Z5363,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1953,Z6250,Z1953,Z1953⟩,⟨Z2807,Z6902,Z2807,Z2807⟩⟩,⟨⟨Z518,Z4940,(R Z7510 u18 18),Z518⟩,⟨Z1389,Z5585,Z1389,Z1389⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6422,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z3075 u58 58),Z7044,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z704,Z5096,(R Z7608 u119 119),Z704⟩,⟨Z1507,Z5825,Z1507,Z1507⟩,⟨(R u48 Z2260 48),(R (R Z6606 u52 52) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7172,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1018,Z5224,(R Z7771 u54 54),Z1018⟩,⟨(R u96 Z1647 96),Z6075,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),Z6756,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3761,Z7292,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z336,Z4842,(R (R Z7428 u52 52) u116 116),Z336⟩,⟨(R u96 Z1245 96),Z5406,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1984,Z6298,Z1984,Z1984⟩,⟨(R u113 Z2928 113),Z6935,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4996,(R Z7538 u18 18),(R (R Z564 u67 67) u73 73)⟩,⟨Z1408,Z5685,Z1408,Z1408⟩,⟨Z2166,Z6460,Z2166,Z2166⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7067,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z749,Z5132,(R Z7638 u54 54),Z749⟩,⟨(R u32 Z1530 32),Z5852,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2305,(R Z6634 u54 54),Z2305,Z2305⟩,⟨Z3437,(R Z7204 u18 18),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5254,(R (R Z7797 u52 52) u116 116),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1765,Z6112,Z1765,Z1765⟩,⟨(R u112 Z2431 112),(R Z6798 u18 18),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3863,(R (R Z7316 u18 18) u119 119),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4740,(R Z7348 u54 54),Z160⟩,⟨Z1143,Z5286,(R (R (R (R Z7833 u52 52) u54 54) u116 116) u119 119),Z1143⟩,⟨(R u34 Z1833 34),Z6162,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u112 Z2477 112),Z6831,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z383,Z4899,(R (R (R Z7476 u52 52) u58 58) u116 116),Z383⟩,⟨(R (R Z1333 u18 18) u58 58),Z5531,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R Z2026 u119 119),(R Z6349 u18 18),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3005,Z6973,Z3005,Z3005⟩⟩,⟨⟨Z618,Z5043,(R (R Z7560 u18 18) u54 54),Z618⟩,⟨(R u96 Z1452 96),Z5733,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2212,(R (R Z6512 u52 52) u116 116),Z2212,Z2212⟩,⟨Z3192,Z7099,Z3192,Z3192⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5166,(R Z7681 u54 54),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1576 32),Z5982,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,(R Z6684 u54 54),Z2337,Z2337⟩,⟨Z3579,Z7241,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z247,Z4761,(R (R Z7386 u52 52) u116 116),Z247⟩,⟨Z1186,Z5306,Z1186,Z1186⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6212 u52 52) u116 116),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2774,(R Z6879 u119 119),Z2774,Z2774⟩⟩,⟨⟨(R u66 Z496 66),Z4923,(R (R Z7497 u18 18) u119 119),(R u66 Z496 66)⟩,⟨Z1359,Z5564,Z1359,Z1359⟩,⟨(R u112 Z2065 112),(R (R Z6386 u18 18) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3041,(R (R Z7016 u52 52) u116 116),Z3041,Z3041⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5069,(R (R Z7582 u52 52) u116 116),(R (R Z670 u69 69) u73 73)⟩,⟨Z1489,Z5775,Z1489,Z1489⟩,⟨Z2238,(R (R Z6579 u52 52) u116 116),Z2238,Z2238⟩,⟨(R Z3259 u119 119),(R Z7155 u58 58),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5189,(R (R (R Z7720 u52 52) u58 58) u116 116),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1608 96),Z6040,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),(R (R Z6725 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3715,(R (R Z7272 u52 52) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4792,(R (R Z7408 u18 18) u58 58),(R Z297 u69 69)⟩,⟨(R u32 Z1216 32),Z5375,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1960,Z6262,Z1960,Z1960⟩,⟨Z2840,Z6910,Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4950,(R Z7515 u18 18),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1396,Z5649,Z1396,Z1396⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6430 u54 54),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3082,Z7053,Z3082,Z3082⟩⟩,⟨⟨Z723,Z5104,(R (R (R Z7618 u52 52) u54 54) u116 116),Z723⟩,⟨Z1511,Z5829,Z1511,Z1511⟩,⟨(R u112 Z2274 112),(R Z6612 u54 54),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3337,Z7180,Z3337,Z3337⟩⟩,⟨⟨(R Z1040 u116 116),Z5230,(R Z7779 u58 58),(R Z1040 u116 116)⟩,⟨(R u96 Z1651 96),(R Z6082 u54 54),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2403 48),Z6764,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3826,Z7296,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4849,Z7435,(R (R Z349 u67 67) u69 69)⟩,⟨Z1255,Z5416,Z1255,Z1255⟩,⟨Z1990,Z6308,Z1990,Z1990⟩,⟨(R u113 Z2936 113),(R Z6947 u18 18),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z580,Z5013,(R (R Z7542 u18 18) u119 119),Z580⟩,⟨Z1412,Z5692,Z1412,Z1412⟩,⟨Z2181,(R (R Z6472 u52 52) u116 116),Z2181,Z2181⟩,⟨Z3150,(R (R Z7076 u52 52) u116 116),Z3150,Z3150⟩⟩,⟨⟨Z765,Z5138,(R (R Z7654 u52 52) u116 116),Z765⟩,⟨(R u32 Z1534 32),Z5859,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z6648,Z2313,Z2313⟩,⟨Z3454,(R (R Z7212 u18 18) u58 58),Z3454,Z3454⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5261,(R (R (R Z7805 u52 52) u58 58) u116 116),(R (R Z1121 u18 18) u54 54)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6122,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2435 112),(R (R Z6802 u18 18) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3875,Z7320,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4744,Z7352,(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1149,Z5291,(R (R (R (R Z7837 u52 52) u58 58) u116 116) u119 119),Z1149⟩,⟨(R (R Z1865 u98 98) u116 116),Z6174,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2481 112),(R Z6853 u58 58),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z403,Z4905,(R Z7482 u54 54),Z403⟩,⟨Z1340,Z5540,Z1340,Z1340⟩,⟨Z2030,(R Z6358 u18 18),Z2030,Z2030⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z6979 u58 58),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z634,Z5053,(R (R Z7564 u18 18) u58 58),Z634⟩,⟨Z1466,Z5743,Z1466,Z1466⟩,⟨Z2218,(R Z6522 u58 58),Z2218,Z2218⟩,⟨Z3207,Z7106,Z3207,Z3207⟩⟩,⟨⟨(R u66 Z926 66),Z5172,(R Z7685 u58 58),(R u66 Z926 66)⟩,⟨(R u32 Z1580 32),(R (R Z6006 u52 52) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,(R Z6700 u119 119),Z2341,Z2341⟩,⟨Z3615,Z7247,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z267,Z4773,(R Z7393 u119 119),Z267⟩,⟨(R Z1196 u119 119),Z5330,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6224 u58 58),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2781 u114 114) u117 117),Z6885,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u66 Z500 66),Z4929,(R Z7501 u18 18),(R u66 Z500 66)⟩,⟨Z1370,Z5571,Z1370,Z1370⟩,⟨(R u112 Z2073 112),Z6402,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3045,(R (R (R Z7023 u52 52) u116 116) u119 119),Z3045,Z3045⟩⟩,⟨⟨Z678,Z5078,Z7587,Z678⟩,⟨Z1499,Z5785,Z1499,Z1499⟩,⟨Z2242,(R Z6589 u58 58),Z2242,Z2242⟩,⟨Z3264,(R (R (R Z7160 u52 52) u58 58) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5201,(R Z7725 u54 54),(R (R Z988 u67 67) u81 81)⟩,⟨(R u32 Z1636 32),(R Z6048 u18 18),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),Z6730,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3722,(R (R (R Z7280 u52 52) u58 58) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z310,Z4805,Z7412,Z310⟩,⟨(R u96 Z1229 96),Z5390,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1972 u98 98),(R (R Z6272 u52 52) u116 116),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2882,(R Z6918 u18 18),Z2882,Z2882⟩⟩,⟨⟨Z544,Z4967,(R Z7520 u18 18),Z544⟩,⟨Z1400,Z5665,Z1400,Z1400⟩,⟨Z2136,Z6442,Z2136,Z2136⟩,⟨(R Z3104 u116 116),Z7059,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z737,Z5109,(R (R Z7622 u52 52) u116 116),Z737⟩,⟨Z1515,Z5834,Z1515,Z1515⟩,⟨(R u112 Z2281 112),(R Z6619 u58 58),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3394,(R Z7185 u58 58),Z3394,Z3394⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5236,(R (R (R Z7784 u52 52) u58 58) u116 116),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1655 96),(R Z6090 u58 58),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2407 48),(R Z6775 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3830,(R Z7307 u18 18),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z354,Z4861,(R Z7441 u58 58),Z354⟩,⟨Z1281,Z5463,Z1281,Z1281⟩,⟨Z1996,Z6322,Z1996,Z1996⟩,⟨Z2978,(R (R (R Z6953 u18 18) u52 52) u116 116),Z2978,Z2978⟩⟩,⟨⟨Z593,Z5019,(R (R (R Z7546 u18 18) u52 52) u116 116),Z593⟩,⟨(R u32 Z1424 32),Z5697,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2186 u98 98),(R Z6482 u58 58),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z3155 u117 117),(R Z7082 u18 18),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z772,Z5143,(R (R Z7661 u52 52) u116 116),Z772⟩,⟨(R u96 Z1548 96),Z5871,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2320,(R (R (R Z6656 u52 52) u54 54) u116 116),Z2320,Z2320⟩,⟨Z3462,Z7218,Z3462,Z3462⟩⟩,⟨⟨Z1126,Z5265,(R Z7813 u119 119),Z1126⟩,⟨Z1797,Z6136,Z1797,Z1797⟩,⟨(R u48 Z2458 48),Z6806,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3879,(R Z7328 u119 119),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3884,(R (R Z7337 u52 52) u116 116),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1131,Z5271,(R (R Z7821 u52 52) u116 116),Z1131⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z6146 u52 52) u116 116),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u48 Z2467 48),Z6818,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z365,Z4876,(R Z7458 u58 58),Z365⟩,⟨(R (R Z1305 u73 73) u81 81),Z5508,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2010,(R Z6334 u119 119),Z2010,Z2010⟩,⟨Z2991,(R Z6958 u18 18),Z2991,Z2991⟩⟩,⟨⟨Z601,Z5032,(R (R (R (R Z7552 u18 18) u52 52) u54 54) u116 116),Z601⟩,⟨(R u32 Z1432 32),Z5707,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2197,Z6500,Z2197,Z2197⟩,⟨(R (R Z3179 u54 54) u58 58),(R (R (R Z7089 u18 18) u52 52) u116 116),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5149,(R (R (R Z7673 u52 52) u54 54) u116 116),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1559 96),Z5956,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2330,(R (R (R Z6662 u52 52) u58 58) u116 116),Z2330,Z2330⟩,⟨Z3510,Z7230,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4751,(R (R Z7377 u52 52) u116 116),(R u66 Z182 66)⟩,⟨Z1163,Z5298,(R (R Z7842 u52 52) u116 116),Z1163⟩,⟨(R (R Z1870 u98 98) u116 116),Z6186,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u112 Z2487 112),(R (R Z6863 u52 52) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z472,Z4912,(R Z7489 u18 18),Z472⟩,⟨Z1349,Z5551,Z1349,Z1349⟩,⟨(R u48 Z2045 48),(R Z6373 u18 18),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3030,Z6991,Z3030,Z3030⟩⟩,⟨⟨Z648,Z5061,Z7571,Z648⟩,⟨Z1480,Z5751,Z1480,Z1480⟩,⟨Z2228,Z6532,Z2228,Z2228⟩,⟨Z3228,(R Z7124 u119 119),Z3228,Z3228⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5181,Z7710,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1601 96),(R Z6020 u58 58),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2346,Z6714,Z2346,Z2346⟩,⟨Z3620,(R Z7261 u119 119),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4778,(R Z7399 u18 18),(R u66 Z285 66)⟩,⟨Z1201,Z5357,Z1201,Z1201⟩,⟨(R u34 Z1937 34),Z6242,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2795,(R Z6897 u119 119),Z2795,Z2795⟩⟩,⟨⟨(R u66 Z505 66),Z4935,(R (R Z7507 u18 18) u54 54),(R u66 Z505 66)⟩,⟨Z1380,Z5580,Z1380,Z1380⟩,⟨Z2084,Z6416,Z2084,Z2084⟩,⟨Z3050,(R Z7035 u58 58),Z3050,Z3050⟩⟩,⟨⟨Z697,Z5086,(R Z7601 u119 119),Z697⟩,⟨Z1504,Z5819,Z1504,Z1504⟩,⟨(R u48 Z2254 48),Z6600,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7168 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5213,Z7732,(R (R Z1015 u18 18) u52 52)⟩,⟨(R u96 Z1644 96),Z6070,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),Z6748,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3758,(R Z7289 u119 119),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4821,Z7421,(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1241 96),Z5401,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1977,Z6290,Z1977,Z1977⟩,⟨(R u113 Z2921 113),(R Z6932 u18 18),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4992,(R (R Z7535 u18 18) u119 119),(R (R Z560 u67 67) u73 73)⟩,⟨Z1405,Z5681,Z1405,Z1405⟩,⟨(R u34 Z2145 34),Z6450,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3121,(R Z7064 u119 119),Z3121,Z3121⟩⟩,⟨⟨Z746,Z5127,Z7632,Z746⟩,⟨(R u32 Z1521 32),Z5842,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,Z6628,Z2295,Z2295⟩,⟨Z3433,(R (R Z7196 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5251,(R Z7794 u58 58),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z6102,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u112 Z2428 112),(R Z6793 u18 18),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3860,(R Z7313 u18 18),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4734,Z7341,Z141⟩,⟨Z1140,Z5277,(R Z7829 u119 119),Z1140⟩,⟨(R u34 Z1819 34),(R Z6156 u119 119),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2474 112),(R Z6825 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z378,Z4885,Z7473,Z378⟩,⟨Z1313,Z5526,Z1313,Z1313⟩,⟨Z2021,Z6342,Z2021,Z2021⟩,⟨(R Z2997 u114 114),(R Z6967 u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z614,Z5038,(R (R (R Z7556 u18 18) u52 52) u116 116),Z614⟩,⟨(R u96 Z1446 96),Z5728,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2205,Z6507,Z2205,Z2205⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z7093 u18 18),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5155,(R (R Z7677 u52 52) u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1572,Z5970,Z1572,Z1572⟩,⟨Z2334,(R (R Z6670 u52 52) u116 116),Z2334,Z2334⟩,⟨Z3566,(R Z7235 u58 58),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z186,Z4757,(R (R (R Z7383 u52 52) u54 54) u116 116),Z186⟩,⟨Z1177,Z5303,(R (R Z7850 u58 58) u119 119),Z1177⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6202,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2616 113),(R (R Z6872 u52 52) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4916,(R Z7494 u18 18),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1354,Z5560,Z1354,Z1354⟩,⟨(R u112 Z2058 112),(R (R (R Z6380 u18 18) u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3034,(R Z7011 u54 54),Z3034,Z3034⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5066,Z7576,(R (R Z666 u69 69) u73 73)⟩,⟨Z1484,Z5768,Z1484,Z1484⟩,⟨Z2235,Z6576,Z2235,Z2235⟩,⟨Z3249,(R Z7141 u119 119),Z3249,Z3249⟩⟩,⟨⟨Z969,Z5185,Z7716,Z969⟩,⟨(R u96 Z1605 96),Z6030,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),Z6719,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3684,(R Z7267 u54 54),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4788,(R Z7404 u18 18),(R u66 Z291 66)⟩,⟨(R u32 Z1210 32),Z5368,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1954,Z6252,Z1954,Z1954⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z6904,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z519,Z4941,(R Z7511 u18 18),Z519⟩,⟨Z1390,Z5586,Z1390,Z1390⟩,⟨Z2110,Z6424,Z2110,Z2110⟩,⟨(R Z3077 u52 52),(R (R Z7047 u52 52) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z719,Z5097,(R Z7609 u58 58),Z719⟩,⟨Z1508,Z5826,Z1508,Z1508⟩,⟨(R u48 Z2261 48),(R (R Z6608 u52 52) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3331,(R Z7174 u18 18),Z3331,Z3331⟩⟩,⟨⟨Z1021,Z5225,Z7775,Z1021⟩,⟨(R u96 Z1648 96),Z6076,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),(R (R Z6758 u52 52) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3762,(R Z7293 u18 18),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z346,Z4843,(R Z7429 u54 54),Z346⟩,⟨(R u96 Z1247 96),Z5407,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1987,Z6302,Z1987,Z1987⟩,⟨(R u113 Z2930 113),(R (R Z6940 u52 52) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z565,Z5000,(R Z7539 u18 18),Z565⟩,⟨Z1409,Z5686,Z1409,Z1409⟩,⟨Z2168,Z6462,Z2168,Z2168⟩,⟨Z3138,(R Z7068 u18 18),Z3138,Z3138⟩⟩,⟨⟨Z761,Z5133,(R Z7639 u119 119),Z761⟩,⟨(R u32 Z1531 32),Z5855,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2308,(R Z6640 u119 119),Z2308,Z2308⟩,⟨Z3439,(R Z7206 u18 18),Z3439,Z3439⟩⟩,⟨⟨Z1095,Z5256,Z7802,Z1095⟩,⟨Z1770,(R Z6114 u18 18),Z1770,Z1770⟩,⟨(R u112 Z2432 112),(R Z6799 u18 18),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3864,(R (R Z7317 u18 18) u58 58),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4741,(R Z7349 u119 119),Z161⟩,⟨Z1145,Z5287,(R (R (R (R Z7834 u52 52) u54 54) u58 58) u116 116),Z1145⟩,⟨(R Z1843 u52 52),Z6164,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2478 112),(R (R Z6833 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z386,Z4900,(R (R Z7477 u52 52) u116 116),Z386⟩,⟨Z1335,Z5534,Z1335,Z1335⟩,⟨(R Z2027 u119 119),(R Z6350 u18 18),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3006,Z6974,Z3006,Z3006⟩⟩,⟨⟨Z621,Z5045,(R (R (R Z7561 u18 18) u58 58) u119 119),Z621⟩,⟨(R u96 Z1456 96),Z5738,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2214,(R Z6514 u54 54),Z2214,Z2214⟩,⟨Z3193,Z7100,Z3193,Z3193⟩⟩,⟨⟨Z920,Z5168,(R (R Z7682 u58 58) u119 119),Z920⟩,⟨(R u32 Z1577 32),Z5986,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,(R Z6688 u54 54),Z2338,Z2338⟩,⟨Z3589,(R (R Z7242 u52 52) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z261,Z4763,(R (R Z7387 u52 52) u116 116),Z261⟩,⟨Z1188,Z5308,Z1188,Z1188⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6214 u54 54),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2775,(R Z6881 u58 58),Z2775,Z2775⟩⟩,⟨⟨Z497,Z4926,(R (R Z7498 u18 18) u58 58),Z497⟩,⟨Z1360,Z5565,Z1360,Z1360⟩,⟨(R u112 Z2067 112),(R Z6397 u18 18),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3042,(R Z7018 u119 119),Z3042,Z3042⟩⟩,⟨⟨Z671,Z5070,(R Z7583 u54 54),Z671⟩,⟨Z1490,Z5777,Z1490,Z1490⟩,⟨Z2239,(R (R Z6580 u52 52) u116 116),Z2239,Z2239⟩,⟨Z3260,Z7157,Z3260,Z3260⟩⟩,⟨⟨(R Z984 u81 81),Z5191,(R (R Z7721 u52 52) u116 116),(R Z984 u81 81)⟩,⟨(R u32 Z1628 32),Z6042,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),(R Z6726 u54 54),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3716,(R Z7274 u119 119),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z300,Z4793,(R Z7409 u18 18),Z300⟩,⟨(R u32 Z1218 32),Z5376,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1966,Z6264,Z1966,Z1966⟩,⟨(R Z2864 u54 54),(R (R Z6911 u52 52) u116 116),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4951,(R (R (R Z7516 u18 18) u52 52) u116 116),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1397,Z5652,Z1397,Z1397⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6434 u119 119),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z3100 u116 116),(R Z7054 u18 18),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z724,Z5106,(R (R (R Z7619 u52 52) u116 116) u119 119),Z724⟩,⟨Z1512,Z5830,Z1512,Z1512⟩,⟨(R u112 Z2275 112),(R Z6614 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3339,Z7181,Z3339,Z3339⟩⟩,⟨⟨(R Z1041 u116 116),Z5231,Z7781,(R Z1041 u116 116)⟩,⟨(R u96 Z1652 96),(R Z6084 u54 54),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2404 48),(R Z6765 u18 18),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3827,(R (R Z7301 u52 52) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4854,(R (R Z7438 u52 52) u116 116),(R Z350 u69 69)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5417,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1993,Z6314,Z1993,Z1993⟩,⟨(R u113 Z2937 113),(R Z6948 u18 18),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z588,Z5014,(R (R Z7543 u18 18) u58 58),Z588⟩,⟨(R u32 Z1418 32),Z5693,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2183 u98 98),(R Z6474 u54 54),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3152 u117 117),(R Z7078 u119 119),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z767,Z5139,(R Z7655 u54 54),Z767⟩,⟨(R u32 Z1535 32),Z5862,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z6650,Z2314,Z2314⟩,⟨Z3455,(R Z7213 u18 18),Z3455,Z3455⟩⟩,⟨⟨Z1122,Z5262,(R (R Z7806 u52 52) u116 116),Z1122⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6126,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2436 112),(R (R Z6803 u18 18) u58 58),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3876,Z7321,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z4745,(R (R Z7364 u52 52) u116 116),(R u66 Z178 66)⟩,⟨Z1152,Z5292,(R (R (R Z7838 u52 52) u116 116) u119 119),Z1152⟩,⟨(R Z1866 u98 98),(R Z6178 u18 18),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2482 112),(R (R Z6857 u52 52) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z404,Z4907,(R (R Z7483 u58 58) u119 119),Z404⟩,⟨Z1341,Z5541,Z1341,Z1341⟩,⟨(R u48 Z2032 48),(R Z6359 u18 18),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z6980,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5056,(R (R Z7565 u18 18) u58 58),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1471,Z5744,Z1471,Z1471⟩,⟨Z2219,Z6526,Z2219,Z2219⟩,⟨Z3208,Z7107,Z3208,Z3208⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5173,Z7687,(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1581 32),(R (R Z6007 u52 52) u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2342,(R Z6706 u58 58),Z2342,Z2342⟩,⟨Z3616,Z7257,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4774,(R Z7394 u119 119),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R Z1197 u119 119),Z5333,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1924,Z6226,Z1924,Z1924⟩,⟨(R (R Z2782 u114 114) u117 117),Z6892,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z501,Z4930,(R Z7503 u18 18),Z501⟩,⟨Z1371,Z5573,Z1371,Z1371⟩,⟨(R u112 Z2074 112),Z6404,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3046,(R (R (R Z7024 u52 52) u58 58) u116 116),Z3046,Z3046⟩⟩,⟨⟨Z679,Z5080,Z7597,Z679⟩,⟨Z1500,Z5788,Z1500,Z1500⟩,⟨(R u48 Z2243 48),(R Z6591 u58 58),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7161 u52 52) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z989,Z5202,(R Z7726 u54 54),Z989⟩,⟨(R u32 Z1638 32),Z6050,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2376 112),(R Z6734 u18 18),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3733,(R (R Z7281 u52 52) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z320,Z4816,(R (R Z7417 u52 52) u116 116),Z320⟩,⟨(R u96 Z1232 96),Z5393,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1973 u98 98),(R Z6280 u119 119),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2887 u116 116) u119 119),Z6920,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z545,Z4971,(R Z7521 u18 18),Z545⟩,⟨Z1401,Z5666,Z1401,Z1401⟩,⟨(R u34 Z2138 34),Z6444,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3105,Z7060,Z3105,Z3105⟩⟩,⟨⟨Z738,Z5113,(R (R Z7623 u54 54) u119 119),Z738⟩,⟨Z1516,Z5836,Z1516,Z1516⟩,⟨(R u112 Z2285 112),Z6622,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3395,Z7187,Z3395,Z3395⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5242,(R (R Z7785 u52 52) u116 116),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1656 96),(R Z6092 u58 58),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2408 48),(R Z6776 u58 58),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3831,(R Z7308 u18 18),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z356,Z4862,Z7442,Z356⟩,⟨Z1284,Z5488,Z1284,Z1284⟩,⟨Z2001,Z6324,Z2001,Z2001⟩,⟨Z2979,(R (R Z6954 u18 18) u54 54),Z2979,Z2979⟩⟩,⟨⟨Z594,Z5024,(R (R Z7548 u18 18) u119 119),Z594⟩,⟨(R u32 Z1425 32),Z5699,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2187 u98 98),Z6486,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3156 u117 117),(R Z7083 u18 18),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z773,Z5144,(R Z7664 u58 58),Z773⟩,⟨(R u96 Z1549 96),Z5872,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2326,(R (R (R Z6657 u52 52) u116 116) u119 119),Z2326,Z2326⟩,⟨Z3463,(R (R Z7221 u52 52) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z1127,Z5266,(R Z7815 u58 58),Z1127⟩,⟨Z1799,Z6138,Z1799,Z1799⟩,⟨(R u48 Z2461 48),(R (R Z6812 u52 52) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3880,Z7330,Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34545 ok34545)
