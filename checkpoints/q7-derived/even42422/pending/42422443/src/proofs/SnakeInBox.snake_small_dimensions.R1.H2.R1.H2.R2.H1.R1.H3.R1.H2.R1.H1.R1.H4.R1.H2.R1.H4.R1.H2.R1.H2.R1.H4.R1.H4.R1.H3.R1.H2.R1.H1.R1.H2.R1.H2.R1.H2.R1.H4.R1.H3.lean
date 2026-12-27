import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s35954 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359031) (lf 15570108452) (lf 90117)) (node (lf 4362346521) (lf 6715371526736136437776) (lf 4362346521) (lf 4362346521)) (node (lf 7315431437) (lf 8265096203806836424750) (lf 7315431437) (lf 7315431437)) (node (lf 16040943787) (lf 1062960569982378058) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731907719) (lf 3490145) (lf 1098986069003108400) (lf 9731907719)) (node (lf 128105521160359) (lf 756688302966538264) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327672045637) (lf 1117005965339246656) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 93467615510536) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035244966473436872716) (lf 963877532305375248) (lf 8560280149878373056580) (lf 10035244966473436872716)) (node (lf 16443187379) (lf 1116976278794076184) (lf 16443187379) (lf 16443187379)) (node (lf 8389369941) (lf 891787499385962504) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933496) (lf 882782497342357516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 31337759285257) (lf 10939269178) (lf 31337759285257) (lf 31337759285257)) (node (lf 70922862534705) (lf 7600878305864728363048) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906709733) (lf 14966636582) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 8707745989688981749780) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3473729) (lf 1098969576328527910) (lf 1597579)) (node (lf 1466531) (lf 7895990169053459496976) (lf 1466531) (lf 1466531)) (node (lf 13893165199) (lf 1116992771199549494) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 15570108511) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 3285391) (lf 1099005860212703280) (lf 2885804043)) (node (lf 1400973) (lf 7822176175558769311768) (lf 1400973) (lf 1400973)) (node (lf 1098999269653364932) (lf 1117015860944044096) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114419) (lf 8560117987306438590472) (lf 16712114419) (lf 16712114419))) (node (node (lf 10134659219) (lf 1116999920173121560) (lf 120959835799626) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 927837185984806940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 105012755988492) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419804) (lf 8707754992490189996044) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 828750302635278484) (lf 136352529055808) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15369674949) (lf 963862685005905960) (lf 15369674949) (lf 15369674949)) (node (lf 15638257863) (lf 1564720) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 828753594659684388) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 97867943788586) (lf 13221568645)) (node (lf 127005338443943) (lf 1008885487811117072) (lf 127005338443943) (lf 127005338443943)) (node (lf 63227757764691) (lf 8265105215404137693238) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040714415) (lf 630578717038575624) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946263563) (lf 3449251) (lf 8117450199120411656248) (lf 1946263563)) (node (lf 131403384971431) (lf 819738699360550936) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553951382) (lf 8265123246295321624660) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130791) (lf 9002956938666584981512) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981044251920580612) (lf 878301994170105896) (lf 134155988795496) (lf 10182981044251920580612)) (node (lf 31339772715033) (lf 119852807749660) (lf 31339772715033) (lf 31339772715033)) (node (lf 942183) (lf 9932890132) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 81367081975828) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 1117015865977405536) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15637995717) (lf 8265123222106065813544) (lf 15637995717) (lf 15637995717)) (node (lf 13282196222757368004648) (lf 12819300408) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473693) (lf 129749620228132) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 1044932977064558640) (lf 13355835527)) (node (lf 26940786663433) (lf 7896161305839299887120) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605361377491) (lf 8322023482) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175177961) (lf 9002677715489687502856) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956871) (lf 3506559) (lf 8707854095871248138296) (lf 9731956871)) (node (lf 62125695639569) (lf 1080947480969347096) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956933029609626) (lf 1826879) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259515496) (lf 747674506507878412) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893331) (lf 95668450836526) (lf 10268893331) (lf 10268893331)) (node (lf 16711622825) (lf 119855089664028) (lf 16711622825) (lf 16711622825)) (node (lf 1925283) (lf 111063492804644) (lf 1925283) (lf 1925283)) (node (lf 2105473) (lf 9932505108) (lf 2105473) (lf 2105473))) (node (node (lf 1319055) (lf 8043465042451602014224) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 954858784151781422) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175145129) (lf 1062972120760156228) (lf 16175145129) (lf 16175145129)) (node (lf 3211559) (lf 990899676335603748) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 1062970465587003428) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 7822176171160722800656) (lf 6510092321) (lf 6510092321)) (node (lf 1495254456089526284) (lf 8855401021365870575662) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 9224444023324234301610) (lf 14966997074) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731907717) (lf 3195235) (lf 990902974870536240) (lf 9731907717)) (node (lf 127555698237606) (lf 83567178907672) (lf 127555698237606) (lf 127555698237606)) (node (lf 12544308438262509879316) (lf 1008922871206674496) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 909801896485978120) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 1080971122617221136) (lf 9003074065242245660740) (lf 9731956877)) (node (lf 1515669) (lf 92363272028188) (lf 1515669) (lf 1515669)) (node (lf 123709890978005) (lf 1004418174752014344) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615731) (lf 1044912086343614476) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330428900450345598996) (lf 131954482479162) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806492703664705503264) (lf 8855256902879259574312) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15906676933) (lf 882798991828877354) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 8117477200926966628372) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3178821) (lf 107763280150566) (lf 872488965)) (node (lf 10773348921001831055364) (lf 9150368766067990708240) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1974479) (lf 981884780365217846) (lf 1974479) (lf 1974479)) (node (lf 7584210991) (lf 15839518828) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3457393) (lf 107764085456946) (lf 9597722763)) (node (lf 15839084684) (lf 9150341748868272947224) (lf 15839084684) (lf 15839084684)) (node (lf 1098999269653250196) (lf 136347764326464) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712114389) (lf 7748515291257270468616) (lf 16712114389) (lf 16712114389))) (node (node (lf 12013723795) (lf 10939219996) (lf 8560280153176907939914) (lf 12013723795)) (node (lf 100617327796375) (lf 1116988373152940060) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585337444088922204) (lf 1004410478438940684) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 14020088513050675347548) (lf 9002920912068589207564) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269787) (lf 13087244352) (lf 1269787) (lf 1269787)) (node (lf 56630687883271) (lf 1116985074618204200) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781959) (lf 134153237332016) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 1044926379994693668) (lf 3522833) (lf 3522833)))) (node (node (node (lf 882786900221427845) (lf 3391821) (lf 107763548586026) (lf 882786900221427845)) (node (lf 127005875364007) (lf 927820693310537744) (lf 127005875364007) (lf 127005875364007)) (node (lf 63227757748243) (lf 8855446061760190873654) (lf 63227757748243) (lf 63227757748243)) (node (lf 62129856913457) (lf 8117197971152999383048) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731940491) (lf 3219847) (lf 108863999754296) (lf 9731940491)) (node (lf 1071961176664260774) (lf 8855256894083166552088) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398278219) (lf 1008922873085821012) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880247) (lf 134149546344456) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408787) (lf 927848736896958504) (lf 9003074085033454960744) (lf 14295408787)) (node (lf 66524816023593) (lf 8322023452) (lf 66524816023593) (lf 66524816023593)) (node (lf 106994141370981130044981282) (lf 1062954525352886292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105535) (lf 990873288056274964) (lf 2105535) (lf 2105535))) (node (node (lf 10478164982626875768844) (lf 131952335093872) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1908933) (lf 9150593959243499175976) (lf 1908933) (lf 1908933)) (node (lf 16175145191) (lf 891820491177246788) (lf 16175145191) (lf 16175145191)) (node (lf 3408159) (lf 1062947375842476068) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 945857082320945200) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 9150539902853831098384) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056162730178) (lf 1008922871206674490) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 882780298319003656) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 756683904920084496) (lf 108864805060676) (lf 11745222791)) (node (lf 11216124826914795094032) (lf 8265069170114444247064) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725987057755) (lf 666607518017028104) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710259417144) (lf 909804095509135372) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282159251) (lf 963865988708352046) (lf 12282159251) (lf 12282159251)) (node (lf 11584834533905444192282) (lf 1117024657037197340) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8929278100447367282850) (lf 1564708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 1098959680723877908) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 684626316519211024) (lf 1564827) (lf 1564827)) (node (lf 981897982089117834) (lf 95665833590830) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449976939) (lf 13289119814) (lf 7449976939) (lf 7449976939)) (node (lf 3309867) (lf 909835981346619428) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1099008059235991588) (lf 1335429)) (node (lf 123156108083344) (lf 8855193839290336739344) (lf 123156108083344) (lf 123156108083344)) (node (lf 43435743043599) (lf 9150593962542034059310) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501035) (lf 1062964973599031378) (lf 8389501035) (lf 8389501035))) (node (node (lf 92919001391241) (lf 3178857) (lf 14764703792) (lf 92919001391241)) (node (lf 127555698237576) (lf 1080947480969052184) (lf 127555698237576) (lf 127555698237576)) (node (lf 121510330785941) (lf 1008923970718318656) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867109) (lf 1062924286098276360) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10805715081) (lf 79173159247888) (lf 120959567364166) (lf 10805715081)) (node (lf 134152768077972) (lf 981877083783626780) (lf 134152768077972) (lf 134152768077972)) (node (lf 14832845012) (lf 990896930509520904) (lf 14832845012) (lf 14832845012)) (node (lf 8255266875) (lf 101164465455116) (lf 8255266875) (lf 8255266875))) (node (node (lf 101715094462613) (lf 116553870237760) (lf 101715094462613) (lf 101715094462613)) (node (lf 614467) (lf 927833887450021928) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 14966669354) (lf 7449944167) (lf 7449944167)) (node (lf 3416479) (lf 127553281785876) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 111061815083046) (lf 1409392645)) (node (lf 56628540153895) (lf 7822239221555506102288) (lf 56628540153895) (lf 56628540153895)) (node (lf 16174932113) (lf 100063880151094) (lf 16174932113) (lf 16174932113)) (node (lf 16175194347) (lf 1062970465587003455) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476787339) (lf 3178869) (lf 120958225186866) (lf 11476787339)) (node (lf 61026184060971) (lf 783709902341521432) (lf 61026184060971) (lf 61026184060971)) (node (lf 65426780905495) (lf 9150539936938691559502) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147507) (lf 8707745983091911983112) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161436819) (lf 113260637044764) (lf 127557442535506) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 1080963973643681820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922144) (lf 105013292859412) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056879) (lf 129751768203276) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 1117005970372755534) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504384708614) (lf 8855364989270316662824) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 12819251250) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 1062942977795899428) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 111062083518506) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 1008885487811166224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438002440724053245970) (lf 1080963974449463350) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577312605488510992432) (lf 666607514057605128) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973579) (lf 3441021) (lf 115461069619256) (lf 1140973579)) (node (lf 35737416622121) (lf 927825091356999704) (lf 35737416622121) (lf 35737416622121)) (node (lf 138003542139091) (lf 8855446079352376918102) (lf 138003542139091) (lf 138003542139091)) (node (lf 9150697582724241866934) (lf 8707908112678497615880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 954846693886673028) (lf 1008898686447255592) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11511308765289750265880) (lf 1117005965339246620) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1876163) (lf 14965669924) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 765693303735009300) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 6198790635077291409424) (lf 778273) (lf 778273)) (node (lf 127556637982856) (lf 1116985074887098408) (lf 127556637982856) (lf 127556637982856)) (node (lf 136905372803301) (lf 13153894463) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522847) (lf 990893079265738788) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 1062950674377408560) (lf 22541666230281)) (node (lf 31338833158153) (lf 8265123208911926280208) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929206034056095482002) (lf 1080987063388209210) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332403) (lf 1044909887320260616) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187857) (lf 783715955024183312) (lf 8560199085085080240196) (lf 1187857)) (node (lf 63225878470707) (lf 8855392002071987912728) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241869853) (lf 860280996443275272) (lf 6241869853) (lf 6241869853)) (node (lf 136905775456441) (lf 1062926485121433612) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429905047) (lf 1080959575597277230) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 7600842277067709333544) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 120952655151140) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 101165002326036) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826959) (lf 79168729743376) (lf 1826959) (lf 1826959)) (node (lf 6241738821) (lf 1008901980485582894) (lf 6241738821) (lf 6241738821)) (node (lf 8255266891) (lf 1062958376529264710) (lf 8255266891) (lf 8255266891)) (node (lf 3457327) (lf 990902974870536228) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 891803990382477350) (lf 1335431)) (node (lf 352291) (lf 783705503892357136) (lf 352291) (lf 352291)) (node (lf 13893198023) (lf 1116988373421981742) (lf 13893198023) (lf 13893198023)) (node (lf 13429788193594314408036) (lf 14764728412) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 6198790635083801870468) (lf 3342697) (lf 1044956066809086000) (lf 6198790635083801870468)) (node (lf 11745452171) (lf 6715371531134182948888) (lf 11745452171) (lf 11745452171)) (node (lf 134705007206597) (lf 1080983764853276736) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724918087124272316500) (lf 9002812823478508863496) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1812111379) (lf 107212584779800) (lf 8707854103567829532742) (lf 1812111379)) (node (lf 65424767508531) (lf 92367298560028) (lf 65424767508531) (lf 65424767508531)) (node (lf 778331) (lf 1062954524547579912) (lf 778331) (lf 778331)) (node (lf 138004951548122) (lf 8560172032700990390284) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 101715094446217) (lf 123158389325888) (lf 101715094446217) (lf 101715094446217)) (node (lf 1663171) (lf 1116985074618155048) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 107764957872176) (lf 7449927719) (lf 7449927719)) (node (lf 3227913) (lf 8707854076080038838292) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 129753513033766) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 819734305340571664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16175079569) (lf 8265096208204882935862) (lf 16175079569) (lf 16175079569)) (node (lf 16040943823) (lf 1062977062656868447) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 3252619) (lf 7305793459875714990136) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 8855220865286147522584) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804116164807) (lf 9150593980134220103758) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798679) (lf 8560199052099731406856) (lf 7986798679) (lf 7986798679))) (node (node (lf 46730922074131) (lf 131954482479132) (lf 127558113624156) (lf 46730922074131)) (node (lf 1515577) (lf 136347495383068) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 891817739512496148) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 9003001976861882023948) (lf 1007711) (lf 1007711))) (node (node (lf 15944730714125) (lf 1080981571400237142) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430036103) (lf 9150539916047970631720) (lf 14430036103) (lf 14430036103)) (node (lf 62129454227497) (lf 882810542673657912) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522841) (lf 111055640854564) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 8707908131370195288106) (lf 10134560903)) (node (lf 31338833174565) (lf 7822347307946563190800) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605092925651) (lf 119852807749690) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192107241) (lf 7748299118475156291592) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301723147) (lf 3359103) (lf 127555697705016) (lf 5301723147)) (node (lf 62126769446959) (lf 927825091357048856) (lf 62126769446959) (lf 62126769446959)) (node (lf 138003407855819) (lf 9150666047623862812768) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528440295481) (lf 7231790286609372577804) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691192343) (lf 1116999921246863400) (lf 3691192343) (lf 3691192343)) (node (lf 101717107875993) (lf 1117009263874179100) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892547) (lf 107758515421220) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 8707628896098669903892) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 684626312492679184) (lf 188431) (lf 188431)) (node (lf 5302214667) (lf 8264961095818015064110) (lf 5302214667) (lf 5302214667)) (node (lf 136904835899561) (lf 1044942878508122180) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260709) (lf 891820483057057828) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740061028098481635332) (lf 3375457) (lf 13153894448) (lf 9740061028098481635332)) (node (lf 57728186064937) (lf 1008885489690476560) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132995624981) (lf 954876376337989696) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 7231871349203642138632) (lf 16443662547) (lf 16443662547))) (node (node (lf 26940249612297) (lf 89619861864464) (lf 120959433146436) (lf 26940249612297)) (node (lf 16308953267) (lf 9150593950447406153752) (lf 16308953267) (lf 16308953267)) (node (lf 53332555767837) (lf 860288693024784392) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956185273) (lf 8560036924712169029644) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31337759301653) (lf 95668451377198) (lf 31337759301653) (lf 31337759301653)) (node (lf 516143) (lf 9150368779262130241576) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 129749620613156) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 7453367392674450538516) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830097) (lf 1080943082922541072) (lf 2214830097) (lf 2214830097)) (node (lf 6241738765) (lf 7822347324439237607470) (lf 6241738765) (lf 6241738765)) (node (lf 16846266603) (lf 13557555274) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 14093533220) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 15838576676) (lf 155653)) (node (lf 6509830169) (lf 756683906128085008) (lf 6509830169) (lf 6509830169)) (node (lf 7315628045) (lf 8855392014166615818286) (lf 7315628045) (lf 7315628045)) (node (lf 16846250187) (lf 1062972121162809418) (lf 16846250187) (lf 16846250187))) (node (node (lf 92919001325703) (lf 3514795) (lf 945864778902454320) (lf 92919001325703)) (node (lf 128104447402121) (lf 783709901133414424) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995510293) (lf 113258019799104) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 801715503818473480) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035244966473436872712) (lf 1008895936393117712) (lf 8707854102468317904964) (lf 10035244966473436872712)) (node (lf 1466517) (lf 783718697226534940) (lf 1466517) (lf 1466517)) (node (lf 6241820701) (lf 909832137216704520) (lf 6241820701) (lf 6241820701)) (node (lf 1153058410315186360) (lf 909804095509233676) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 31338296188937) (lf 13086752826) (lf 31338296188937) (lf 31338296188937)) (node (lf 11806208975238511067168) (lf 7822239234749645635624) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16443580645) (lf 1044926379995160614) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 108861583835156) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3506497) (lf 101166210285606) (lf 1335443)) (node (lf 1315073083908046852) (lf 8043564121643404345360) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 16040714383) (lf 927841584031465526) (lf 16040714383) (lf 16040714383)) (node (lf 7584211051) (lf 15571083368) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033287691) (lf 3375473) (lf 1099008059235991600) (lf 5033287691)) (node (lf 1941675) (lf 8043537104443686584344) (lf 1941675) (lf 1941675)) (node (lf 990909030104334484) (lf 123153624596544) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662549) (lf 8707691939896383438856) (lf 16443662549) (lf 16443662549))) (node (node (lf 10403094675) (lf 92369915805724) (lf 127556905664586) (lf 10403094675)) (node (lf 101717107957927) (lf 954858784151683100) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 122604942032908) (lf 1827031) (lf 1827031)) (node (lf 14020102025499227619436) (lf 111060070252556) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 828746454143238280) (lf 8322023459) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14295801989) (lf 981877083783823400) (lf 14295801989) (lf 14295801989)) (node (lf 15638257831) (lf 778288) (lf 15638257831) (lf 15638257831)) (node (lf 3408145) (lf 882796790993436708) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 101166478721066) (lf 10000375941)) (node (lf 100616656707719) (lf 1080943082922786832) (lf 100616656707719) (lf 100616656707719)) (node (lf 63228026200147) (lf 8855401025763917086774) (lf 63228026200147) (lf 63228026200147)) (node (lf 8855513644349823500462) (lf 6789032397843495747592) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140957189) (lf 3506553) (lf 8707746009480191049784) (lf 1140957189)) (node (lf 131403384971407) (lf 7600878297068635340824) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553853078) (lf 8855419056655101018196) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130775) (lf 120955406614536) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 107213658472488) (lf 134156257230956) (lf 10182981046450943836164)) (node (lf 66524279136297) (lf 123151745286172) (lf 66524279136297) (lf 66524279136297)) (node (lf 942187) (lf 14966489108) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 882786895388770324) (lf 2105591) (lf 2105591))) (node (node (lf 10478164982626875818004) (lf 123156242071648) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13356277897) (lf 8855419032465845207080) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860044840) (lf 12348809272) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3490077) (lf 134148203610148) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 1062947375842476080) (lf 11208417415)) (node (lf 57727649128487) (lf 8043735258429244735504) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410953375891) (lf 954876376337989690) (lf 120410953375891) (lf 120410953375891)) (node (lf 17248952557) (lf 747672307484622856) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745239183) (lf 3539327) (lf 9003002001051137835064) (lf 11745239183)) (node (lf 62126769446929) (lf 1116976278525181976) (lf 62126769446929) (lf 62126769446929)) (node (lf 9224371956382669815962) (lf 1564767) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950943288) (lf 76969035464716) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893319) (lf 95668450885678) (lf 10268893319) (lf 10268893319)) (node (lf 16711622809) (lf 1080987063388209180) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 111057050353700) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 990873288056373268) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564833) (lf 8264825971336519286800) (lf 1564833) (lf 1564833)) (node (lf 120410416439435) (lf 1008901980485533742) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712016041) (lf 1098986074036666436) (lf 16712016041) (lf 16712016041)) (node (lf 3309863) (lf 1044942872669356068) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 1098999263142838308) (lf 1106053)) (node (lf 10805780625) (lf 7895963147455695224848) (lf 10805780625) (lf 10805780625)) (node (lf 1495254456089477132) (lf 8265123225404600696878) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1941613) (lf 990907373118521426) (lf 1941613) (lf 1941613))) (node (node (lf 92919001325701) (lf 3260771) (lf 1062960569982206000) (lf 92919001325701)) (node (lf 127554691580040) (lf 927825091356753944) (lf 127554691580040) (lf 127554691580040)) (node (lf 12544308438262509764628) (lf 1080980466318344256) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727597867123) (lf 9127198728) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956873) (lf 1116999919636250640) (lf 111063962566726) (lf 9731956873)) (node (lf 2007225) (lf 927833887449874460) (lf 2007225) (lf 2007225)) (node (lf 123160135155924) (lf 12818907144) (lf 123160135155924) (lf 123160135155924)) (node (lf 8389615723) (lf 1062926485121531916) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330428900450345598984) (lf 113260637044800) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 96718788228421268019740704) (lf 9150404808059149271080) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443547845) (lf 1004410480452206634) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 8707773011286746021908) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 8560172046994641551398) (lf 1409359877)) (node (lf 1315106069256880132) (lf 783705508321542160) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695889) (lf 1008906378532094006) (lf 1695889) (lf 1695889)) (node (lf 7449960527) (lf 16376127604) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403029131) (lf 3482023) (lf 108863597101106) (lf 10403029131)) (node (lf 1433647) (lf 756688308603781144) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 8043735292514105196622) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 107761266884616) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161207443) (lf 4295254044) (lf 8707908148962381332554) (lf 14161207443)) (node (lf 135801968418983) (lf 95665833492508) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585320401457348640) (lf 12818939916) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 14020102025498824900700) (lf 115458116829196) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1946378259) (lf 1008919577168183374) (lf 1946378259) (lf 1946378259)) (node (lf 12027736550504854511682) (lf 92367298756648) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781927) (lf 882810542271004722) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 882798990016725028) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3457357) (lf 8560172049193664806954) (lf 1105927)) (node (lf 6715398561535624495238) (lf 954842291477413904) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 63228026183699) (lf 9150593966940080570422) (lf 63228026183699) (lf 63228026183699)) (node (lf 62129722695729) (lf 8559919828922833928200) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731940485) (lf 3375485) (lf 111063023042616) (lf 9731940485)) (node (lf 1071961176664260750) (lf 9150404799263056248856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357961242) (lf 9150666041026793046100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 8560280116893024223240) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876933) (lf 954855490918711336) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023577) (lf 954876376337989660) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 1062930883168428052) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 1062930883167944724) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 131954482577520) (lf 270363) (lf 270363)) (node (lf 1613961) (lf 1008898683830009896) (lf 1613961) (lf 1613961)) (node (lf 16712016103) (lf 909834889686761540) (lf 16712016103) (lf 16712016103)) (node (lf 3440927) (lf 882806686598234148) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3473751) (lf 12348489776) (lf 1122313)) (node (lf 31339370061861) (lf 954842294161932304) (lf 31339370061861) (lf 31339370061861)) (node (lf 8043744303020015894674) (lf 1080980466318344250) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 909801896485879816) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 756694357259911184) (lf 8117459212916736180292) (lf 13892706439)) (node (lf 11216124835161333628944) (lf 9150512885654113337368) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53332555816989) (lf 105012487553032) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710125199416) (lf 9395535884) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429642899) (lf 1008901984982138926) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909034) (lf 136347764326428) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876069) (lf 778276) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 97866467393556) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237135) (lf 756683904920027152) (lf 1237135) (lf 1237135)) (node (lf 1053955576127045770) (lf 927837185984954414) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742795) (lf 13288333382) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 13288128548) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 7231889380094826070054) (lf 1597573)) (node (lf 1335331) (lf 9150341744470226436112) (lf 1335331) (lf 1335331)) (node (lf 12322920488879339946054) (lf 1008901982364893230) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727060930661) (lf 1062964968028889170) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10268844169) (lf 3211625) (lf 15570108464) (lf 10268844169)) (node (lf 1400875) (lf 1116976278524887064) (lf 1400875) (lf 1400875)) (node (lf 134704470319301) (lf 1080981565829988416) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867093) (lf 1098953083654111240) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 720655664502898824) (lf 107212048400400) (lf 127556637229126) (lf 720655664502898824)) (node (lf 1499191) (lf 1008898681950502940) (lf 1499191) (lf 1499191)) (node (lf 15034196180) (lf 990866691188293640) (lf 15034196180) (lf 15034196180)) (node (lf 8255135803) (lf 7453367388276404027404) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462601) (lf 119859854393408) (lf 101715094462601) (lf 101715094462601)) (node (lf 680003) (lf 954855485616898088) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 105015306240048) (lf 7986815079) (lf 7986815079)) (node (lf 3383707) (lf 129752305074196) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 8560199068592405823526) (lf 2483134469)) (node (lf 30239724199943) (lf 8264961079325340647440) (lf 30239724199943) (lf 30239724199943)) (node (lf 1974497) (lf 8855364996966898057270) (lf 1974497) (lf 1974497)) (node (lf 16175194343) (lf 1062970471157170268) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 3277173) (lf 127555295051826) (lf 13624270987)) (node (lf 26941189316623) (lf 7600842268271616311320) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104422856248672278) (lf 954876379022393422) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147495) (lf 9002893888271801679880) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 123151745048604) (lf 129756465823826) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1116992771199516700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248821469) (lf 860280997248581652) (lf 17248821469) (lf 17248821469)) (node (lf 1056863) (lf 134149814779916) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 113260637421646) (lf 14698111123) (lf 14698111123)) (node (lf 14430101703) (lf 927833890537193512) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642343) (lf 11946156082) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408153) (lf 97859890708516) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 120957688315946) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 1080943082922835984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020455122562727954) (lf 1116992771468492854) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242032) (lf 6124985639985762959368) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1140973575) (lf 3473789) (lf 8117513249515194957880) (lf 1140973575)) (node (lf 26941189333009) (lf 1080947480969297944) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510733439131) (lf 9150666042126304673878) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 9003056017858387312648) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 1008913530189774888) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 981901273039798300) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 105015306240036) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 7231889370199221420052) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 6420151563962208682000) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 819750793585803310) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 13154902084) (lf 16175145189) (lf 16175145189)) (node (lf 3178789) (lf 1044936275599491108) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79790579942186610048679940) (lf 3490139) (lf 1098979471933243440) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 8855419019271705673744) (lf 57728185999397) (lf 57728185999397)) (node (lf 1744981) (lf 1117015860944044090) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 1062924286098178056) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175854093) (lf 878297594512916496) (lf 8707773037675025088580) (lf 26939175854093)) (node (lf 11289920813158002606098) (lf 9150539907251877609496) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605853) (lf 74773166424072) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283625) (lf 1098955282677268492) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7896026202252887867526) (lf 1080971124630487086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 532543) (lf 7822203205952626606120) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 122610311200804) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 8117396136133673811988) (lf 8657969217) (lf 8657969217))) (node (node (lf 8191210140627507527822) (lf 79169132396560) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315480645) (lf 1080959575597252654) (lf 7315480645) (lf 7315480645)) (node (lf 8255266859) (lf 1062958370959122502) (lf 8255266859) (lf 8255266859)) (node (lf 3178801) (lf 1044946171204288548) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 11140464678) (lf 1597575)) (node (lf 417827) (lf 783705504295010320) (lf 417827) (lf 417827)) (node (lf 16040714443) (lf 100059853570102) (lf 16040714443) (lf 16040714443)) (node (lf 16175177963) (lf 14967079004) (lf 16175177963) (lf 16175177963))) (node (node (lf 1138699) (lf 3178861) (lf 1062970465587003440) (lf 1138699)) (node (lf 15772016811) (lf 756688304174596120) (lf 15772016811) (lf 15772016811)) (node (lf 121510330671253) (lf 1117012562409111616) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101522781798484) (lf 7231952413996934955016) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3422724115) (lf 963859940656201752) (lf 9003002008747719229510) (lf 3422724115)) (node (lf 30239992635415) (lf 819750793317302300) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 1062924286098661384) (lf 778327) (lf 778327)) (node (lf 68727732084845) (lf 8707745985290935238668) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101715631349897) (lf 131952334995520) (lf 101715631349897) (lf 101715631349897)) (node (lf 1728707) (lf 92367298707496) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 122608700391472) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 8707908119275567382548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 8707908129171172032550) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 79169132642320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131956429406352) (lf 8855392018564662329398) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943791) (lf 1099005865245966440) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 7453367412465659838520) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 9150368770466037219352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 1008919574550937678) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 8707773004689676255240) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944596496389) (lf 10939760668) (lf 129757136912476) (lf 15944596496389)) (node (lf 35737953558569) (lf 113254932676636) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 909808494965243924) (lf 876645) (lf 876645)) (node (lf 1007679) (lf 8707908114877520871436) (lf 1007679) (lf 1007679))) (node (node (lf 18143888187405) (lf 117660831416406) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 954855488301465640) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 882806688410271800) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 393252) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3195219) (lf 882803388063301680) (lf 11208302727)) (node (lf 22542605918217) (lf 8265069165716397735952) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211795902611) (lf 123151745286202) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194349) (lf 81372987424776) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301723143) (lf 3383707) (lf 129754720993336) (lf 5301723143)) (node (lf 62125695688721) (lf 954846689523925016) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675210) (lf 1080987064193646688) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926621122617) (lf 81373255860236) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5838675991) (lf 92369916493864) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297257) (lf 116556554731548) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892515) (lf 122608700391460) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 828743699055116308) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 7600743184681767469072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6107521035) (lf 8855256906177794457646) (lf 6107521035) (lf 6107521035)) (node (lf 15638241449) (lf 1044942872669577284) (lf 15638241449) (lf 15638241449)) (node (lf 3309861) (lf 909834881834975268) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740061028098951421956) (lf 3408225) (lf 990899676335603760) (lf 9740061028098951421956)) (node (lf 57727649128457) (lf 9150666003643397701648) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135158341) (lf 981897974504865856) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 91268592222216) (lf 16443662515) (lf 16443662515))) (node (node (lf 82208726765350394861289480) (lf 79169334018064) (lf 127556503011396) (lf 82208726765350394861289480)) (node (lf 1089971177395601554) (lf 1008889887736987672) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389402717) (lf 882810539452432392) (lf 8389402717) (lf 8389402717)) (node (lf 1153058410315284712) (lf 93467883945996) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 31337759301641) (lf 1008906383028650038) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564855) (lf 783718702461075496) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 134153237332004) (lf 7852564549) (lf 7852564549)) (node (lf 17248952545) (lf 107762072190996) (lf 17248952545) (lf 17248952545))) (node (node (lf 4362346525) (lf 1116971880478375952) (lf 4362346525) (lf 4362346525)) (node (lf 7315480589) (lf 8265069182209072152622) (lf 7315480589) (lf 7315480589)) (node (lf 15906726091) (lf 13556768842) (lf 15906726091) (lf 15906726091)) (node (lf 3195187) (lf 990907372917112868) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 16375513124) (lf 155655)) (node (lf 4362346513) (lf 756683906530738192) (lf 4362346513) (lf 4362346513)) (node (lf 1495254456089526340) (lf 9150539919346505515054) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16846250155) (lf 14094426194) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268778631) (lf 3539297) (lf 13288128560) (lf 10268778631)) (node (lf 128105521160329) (lf 819738698689249304) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327672045589) (lf 963886874261880896) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 828737101985349640) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035244966473436856328) (lf 1008913528579162128) (lf 8707908145663846449220) (lf 10035244966473436856328)) (node (lf 2007219) (lf 819747494782369820) (lf 2007219) (lf 2007219)) (node (lf 68725718556701) (lf 945860934235734024) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410180968632) (lf 9395634188) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 84626873552489231146975240) (lf 123156241842234) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705568816) (lf 7896026211044618059816) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15638241477) (lf 105014769352746) (lf 15638241477) (lf 15638241477)) (node (lf 3252619) (lf 8117459186528457113620) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 8117396146029278461990) (lf 7158066364012550996100)) (node (lf 1315106069458231330) (lf 8264925050528321617936) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8781650092016033906830) (lf 954863182198341686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 15839256684) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033385995) (lf 3408241) (lf 101167015591986) (lf 5033385995)) (node (lf 15906201741) (lf 8264898033328603856920) (lf 15906201741) (lf 15906201741)) (node (lf 1098999269653364884) (lf 1117024657037197376) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641205973) (lf 9002839845076273135624) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013707411) (lf 107213658325020) (lf 129755928952906) (lf 12013707411)) (node (lf 101717107859607) (lf 1008901980485435420) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 105012756086796) (lf 1827023) (lf 1827023)) (node (lf 14020102025499227619420) (lf 8117477196528920117260) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 828750302635278472) (lf 10939760704) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1026937276495052932) (lf 1008898681950699560) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 1826864) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 909818389160312868) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3342667) (lf 7305793452179133595690) (lf 13221601413)) (node (lf 127005875314855) (lf 1116971880478621712) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033483997203) (lf 9150548930943806783542) (lf 50033483997203) (lf 50033483997203)) (node (lf 1974385) (lf 7231754255613330292744) (lf 1974385) (lf 1974385))) (node (node (lf 1946296333) (lf 3539321) (lf 9002893914660080746552) (lf 1946296333)) (node (lf 131403384938639) (lf 7822239225953552613400) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 8855446078252865290324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 127552476479496) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046451145187332) (lf 92369916002344) (lf 8707908158857985982556) (lf 10182981046451145187332)) (node (lf 66524279136281) (lf 131948912050204) (lf 66524279136281) (lf 66524279136281)) (node (lf 942147) (lf 990873288258060308) (lf 942147) (lf 942147)) (node (lf 2105583) (lf 909808493555646484) (lf 2105583) (lf 2105583))) (node (node (lf 10478164982626875817996) (lf 123158389555296) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1908935) (lf 981877086065737768) (lf 1908935) (lf 1908935)) (node (lf 13282196226605860028456) (lf 14966784056) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522845) (lf 11945787428) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3539285) (lf 882806686598234160) (lf 13355901063)) (node (lf 31338833174537) (lf 8265096187314162008080) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605092909203) (lf 1008919572671742010) (lf 133605092909203) (lf 133605092909203)) (node (lf 17248952553) (lf 74770012209160) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222795) (lf 95668450910254) (lf 8707908139066776682552) (lf 11745222795)) (node (lf 11215908654132681310224) (lf 83571205734424) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1810525) (lf 860264503768612872) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259515448) (lf 828739301008506892) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282175639) (lf 107214061174830) (lf 12282175639) (lf 12282175639)) (node (lf 136901614182553) (lf 1117015860944044060) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990819) (lf 122609103093796) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 1044916484390125588) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 8855121781696298680336) (lf 1269911) (lf 1269911)) (node (lf 129207314768011) (lf 1080959575597203502) (lf 129207314768011) (lf 129207314768011)) (node (lf 9150666052579048063144) (lf 1099000917779185732) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162411) (lf 1062957271447273508) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1062977062656868388) (lf 1138821)) (node (lf 15100813465) (lf 8043537100045640073232) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 8855419035764380090414) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 1004423677276291154) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10268778629) (lf 3309923) (lf 14093533232) (lf 10268778629)) (node (lf 1044936279962468488) (lf 954846689523630104) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330785989) (lf 1117009263874179136) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306159701) (lf 990866690986606600) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731940489) (lf 79173158985744) (lf 8117477228414757322822) (lf 9731940489)) (node (lf 16443187349) (lf 954855485616750620) (lf 16443187349) (lf 16443187349)) (node (lf 123160135155924) (lf 9127583752) (lf 123160135155924) (lf 123160135155924)) (node (lf 8389615707) (lf 7231925394598193938444) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428900450345582600) (lf 113262784528448) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 565315) (lf 819747499480105000) (lf 565315) (lf 565315)) (node (lf 1099008067021611204) (lf 12819185706) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3318163) (lf 115458653700116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 8707745999584586399782) (lf 2483101701)) (node (lf 1368103) (lf 819734300911386640) (lf 1368103) (lf 1368103)) (node (lf 16175079631) (lf 1080963973643763766) (lf 16175079631) (lf 16175079631)) (node (lf 7449731119) (lf 16375513183) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 3506545) (lf 111062620389426) (lf 11476770955)) (node (lf 26941189349415) (lf 6715398552731947221016) (lf 26941189349415) (lf 26941189349415)) (node (lf 65426781003847) (lf 8265096221399022469198) (lf 65426781003847) (lf 65426781003847)) (node (lf 1117027414004498644) (lf 8117450172732132589576) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12013756563) (lf 10939269148) (lf 9003074068540780544074) (lf 12013756563)) (node (lf 135801968320663) (lf 100059853537308) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695200) (lf 9396019212) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056891) (lf 120955675049996) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 1080977171206242382) (lf 3959660571) (lf 3959660571)) (node (lf 12027664488512300269574) (lf 8043708250025619996712) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 891817741525762098) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 909820588183601188) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 8707746001783609655338) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 963849490866372624) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020456222141603906) (lf 1008906380411404342) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242088) (lf 8707493781512778776584) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 79174300680324) (lf 3391869) (lf 8117477220718175928376) (lf 79174300680324)) (node (lf 1071961176664227982) (lf 819738703387082776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357895706) (lf 1080980467123880020) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781943) (lf 8707854069482969071624) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295441557) (lf 963877533915988008) (lf 14295441557) (lf 14295441557)) (node (lf 66524279021593) (lf 1008919572671741980) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 105014769303588) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 747678905225494548) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 136352529088632) (lf 270359) (lf 270359)) (node (lf 15637979273) (lf 9150666016837537234984) (lf 15637979273) (lf 15637979273)) (node (lf 136904835915945) (lf 1004413780731969604) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473695) (lf 909828284765110308) (lf 3473695) (lf 3473695)))) (node (node (node (lf 22541129293831) (lf 3490135) (lf 990893079265738800) (lf 22541129293831)) (node (lf 26940786647049) (lf 8265105194513416765456) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929188018558074372242) (lf 116556554731578) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 9127100424) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 756683906732064784) (lf 8707755023276515573828) (lf 13892968591)) (node (lf 1466419) (lf 927825094444171288) (lf 1466419) (lf 1466419)) (node (lf 6241869909) (lf 74773166325768) (lf 6241869909) (lf 6241869909)) (node (lf 136905775554793) (lf 990868890009763852) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 1080959575597105187) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532957909018) (lf 783718698031890472) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315726437) (lf 1826852) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 7231952420594004721684) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564823) (lf 783705503086903312) (lf 1564823) (lf 1564823)) (node (lf 1053962173196812426) (lf 954858784151830574) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742763) (lf 14966898758) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 990900775847247908) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 828753594659766310) (lf 1138823)) (node (lf 303139) (lf 756683910557270032) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 9150666020136072118318) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584194661) (lf 1099000918718709842) (lf 7584194661) (lf 7584194661))) (node (node (lf 11342585993) (lf 3260777) (lf 15838576688) (lf 11342585993)) (node (lf 10994736874783047434250) (lf 83571205439512) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 117112149942421) (lf 1117010363385823296) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676557187077582389332) (lf 7748434226463977652232) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1204243) (lf 878294296514854936) (lf 129755660517446) (lf 1204243)) (node (lf 31339772796967) (lf 1080956277062172700) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 1044940126038065160) (lf 1826911) (lf 1826911)) (node (lf 16846315739) (lf 107761535320076) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520954912905) (lf 123151745286179) (lf 88520954912905) (lf 88520954912905)) (node (lf 1614019) (lf 1008898681950650408) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 105015708942384) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 134150351650836) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 120957419880486) (lf 4630618117)) (node (lf 56628540137479) (lf 8855256889685120040976) (lf 56628540137479) (lf 56628540137479)) (node (lf 1843345) (lf 9150512902146787754038) (lf 1843345) (lf 1843345)) (node (lf 16175194319) (lf 1062970465587028060) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 3309941) (lf 134152364916786) (lf 11476885643)) (node (lf 61026184060967) (lf 7822203197156533583896) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104422856248573974) (lf 8265105228598277226574) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147479) (lf 108860778528776) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 123156241842204) (lf 134154512400466) (lf 1220629)) (node (lf 9076653869361651826838) (lf 4295442460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304993) (lf 860285395295158292) (lf 15101304993) (lf 15101304993)) (node (lf 1007735) (lf 8560280119092047478796) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 963886881576763476) (lf 14698111115) (lf 14698111115)) (node (lf 13893165191) (lf 8265096200508301541416) (lf 13893165191) (lf 13893165191)) (node (lf 62129454243881) (lf 1044940128856637490) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424537) (lf 101158828245028) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 127554758180906) (lf 4765048839)) (node (lf 1384489) (lf 1116971880478670864) (lf 1384489) (lf 1384489)) (node (lf 102158438020456222074355730) (lf 113254932676666) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323209264) (lf 666607514862911496) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 3154255887) (lf 3506557) (lf 9002956965054864048184) (lf 3154255887)) (node (lf 62125695688745) (lf 1116976278525132824) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003542139083) (lf 9150593986731289870426) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440393833) (lf 666609713080860684) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1677910035) (lf 1080956280485314600) (lf 1677910035) (lf 1677910035)) (node (lf 12416639129) (lf 1008922871206674460) (lf 12416639129) (lf 12416639129)) (node (lf 1925351) (lf 105015708942372) (lf 1925351) (lf 1925351)) (node (lf 2023647) (lf 7453250299084138692628) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 6715299469142098378768) (lf 221199) (lf 221199)) (node (lf 6107553867) (lf 819750793988456494) (lf 6107553867) (lf 6107553867)) (node (lf 132506789388457) (lf 13154115652) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195173) (lf 1062950674377408548) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9739988966106397196292) (lf 3539291) (lf 891820483057057840) (lf 9739988966106397196292)) (node (lf 57727112224777) (lf 8855446040869469945872) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995625029) (lf 1117024657037197370) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 1098953083654012936) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 819744752043212816) (lf 9002920942854914785348) (lf 26939175854089)) (node (lf 11289920815357025861650) (lf 8855401009271242670104) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510321749) (lf 122604673695752) (lf 6510321749) (lf 6510321749)) (node (lf 141303956283577) (lf 747674507178983436) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1253401) (lf 1116988376039227438) (lf 1253401) (lf 1253401)) (node (lf 516155) (lf 8264925063722461151272) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 127556167467044) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 9002839851673342902292) (lf 8657838145) (lf 8657838145))) (node (node (lf 1318945) (lf 954842291477118992) (lf 1318945) (lf 1318945)) (node (lf 5033730061) (lf 1116988373153087534) (lf 5033730061) (lf 5033730061)) (node (lf 7181262891) (lf 1098987173548294214) (lf 7181262891) (lf 7181262891)) (node (lf 3211569) (lf 1062960569982205988) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1044926379994775590) (lf 1204363)) (node (lf 1368227) (lf 7600842263873569800208) (lf 1368227) (lf 1368227)) (node (lf 13893197967) (lf 954863182198292534) (lf 13893197967) (lf 13893197967)) (node (lf 16175177957) (lf 15570108479) (lf 16175177957) (lf 16175177957))) (node (node (lf 2885787659) (lf 3244397) (lf 1098999263142838320) (lf 2885787659)) (node (lf 15771984011) (lf 756688304577249304) (lf 15771984011) (lf 15771984011)) (node (lf 134705007206549) (lf 119855089664064) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936103172250566740) (lf 7453313342881852227592) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5570207763) (lf 963877532842246168) (lf 9003074066341757288518) (lf 5570207763)) (node (lf 65424633159703) (lf 95661404307484) (lf 65424633159703) (lf 65424633159703)) (node (lf 778319) (lf 1098983321566609416) (lf 778319) (lf 778319)) (node (lf 70926889558125) (lf 9002893890470824935436) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6789122479188201341064) (lf 131948912074816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 927833887450071080) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 111063492804656) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 9003056024455457079316) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 11408900138) (lf 9463472261)) (node (lf 100617059377319) (lf 927820693310488592) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 9150539923744552026166) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1099008064269221996) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 3408249) (lf 7748515317645549535288) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 783709906368053272) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553951430) (lf 9150666037728258162766) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 115457848393736) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 783718705078321192) (lf 134155183489116) (lf 46731190542357)) (node (lf 35737953558553) (lf 116553870213148) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 945860935041040404) (lf 942181) (lf 942181)) (node (lf 974959) (lf 9003074034455920082956) (lf 974959) (lf 974959))) (node (node (lf 51129237020685) (lf 1080987066810892384) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 8855401018067335692328) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820840) (lf 891817741928415288) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391773) (lf 120952453464100) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3277139) (lf 11945787440) (lf 13355786375)) (node (lf 57727112241189) (lf 9150512881256066826256) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361361107) (lf 131948912050234) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194345) (lf 8117233999950018412552) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301985295) (lf 3408255) (lf 134152767569976) (lf 5301985295)) (node (lf 35737416572945) (lf 981868287690801176) (lf 35737416572945) (lf 35737416572945)) (node (lf 8191345281055680184474) (lf 1117015861212676192) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077753) (lf 8117234002149041668108) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838659603) (lf 107213659013160) (lf 5838659603) (lf 5838659603)) (node (lf 136901614297241) (lf 1008923970718318620) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 108864469516324) (lf 1990891) (lf 1990891)) (node (lf 1827007) (lf 882786895388868628) (lf 1827007) (lf 1827007))) (node (node (lf 1319067) (lf 7822104113566684741648) (lf 1319067) (lf 1319067)) (node (lf 58829979639883) (lf 819750798014988334) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712081641) (lf 1062957277017636932) (lf 16712081641) (lf 16712081641)) (node (lf 3326245) (lf 945863679390810148) (lf 3326245) (lf 3326245)))) (node (node (node (lf 84122371432583) (lf 3440993) (lf 1044942872669356080) (lf 84122371432583)) (node (lf 57728185999369) (lf 1080943083728535568) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734814781461) (lf 1008919572671742016) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 8117315064743311228936) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035172900632860393480) (lf 107212047908880) (lf 129755526299716) (lf 10035172900632860393480)) (node (lf 1515699) (lf 9150666008041444212760) (lf 1515699) (lf 1515699)) (node (lf 6510321693) (lf 1004410478170505224) (lf 6510321693) (lf 6510321693)) (node (lf 9445854497302812360888) (lf 801717702841729036) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143619751945) (lf 1080963977066709046) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564847) (lf 819747495050919976) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 134155384815652) (lf 7852564517) (lf 7852564517)) (node (lf 141303889133792) (lf 8117450179329202356244) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 6509830173) (lf 79173158928400) (lf 6509830173) (lf 6509830173)) (node (lf 7315628101) (lf 9150512897748741242926) (lf 7315628101) (lf 7315628101)) (node (lf 15906726059) (lf 14966931530) (lf 15906726059) (lf 15906726059)) (node (lf 3277107) (lf 1098993765584617508) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155659) (lf 3506487) (lf 1044956066809085988) (lf 155659)) (node (lf 6509830161) (lf 7600815242275805528080) (lf 6509830161) (lf 6509830161)) (node (lf 1495245658788495372) (lf 954858786836348974) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 15772246187) (lf 14093639762) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342520455) (lf 3162467) (lf 13556596784) (lf 11342520455)) (node (lf 101166412513416) (lf 83566776254488) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135043605) (lf 981901273039798336) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 882780298319101960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 1080953530431176720) (lf 9003056050843736145988) (lf 79724190736521)) (node (lf 16443138197) (lf 92362869375004) (lf 16443138197) (lf 16443138197)) (node (lf 8389369885) (lf 945830694914506760) (lf 8389369885) (lf 8389369885)) (node (lf 2056315) (lf 990868890009862156) (lf 2056315) (lf 2056315))) (node (node (lf 10330320810210796666888) (lf 131952334995514) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11806492703664705568800) (lf 8264961092519480180776) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443613413) (lf 882810541734133802) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 111060607123476) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3547567) (lf 8560118003799113007142) (lf 1089541)) (node (lf 10773348921001831055364) (lf 8855220860888101011472) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1843407) (lf 963870381587300406) (lf 1843407) (lf 1843407)) (node (lf 7584211023) (lf 15838576735) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3441009) (lf 7453367409167124955186) (lf 5033517067)) (node (lf 1941645) (lf 8855193843688383250456) (lf 1941645) (lf 1941645)) (node (lf 1098995421161226388) (lf 131949717749824) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114405) (lf 7453367386077380771848) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 95668450738204) (lf 134153975529546) (lf 14161191059)) (node (lf 135802102669479) (lf 1080959575597105180) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 882810539720867852) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227553884) (lf 8707773006888699510796) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 828750302635262088) (lf 8322048064) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1630279) (lf 1080956277062369320) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 120959097602096) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 11140382756) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 7453367404769078444074) (lf 13221666949)) (node (lf 100617059360903) (lf 79173159174160) (lf 100617059360903) (lf 100617059360903)) (node (lf 63227623530515) (lf 963870384137617462) (lf 63227623530515) (lf 63227623530515)) (node (lf 62129856946281) (lf 76974940848136) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 7453376419664914595896) (lf 9887580933094851559428)) (node (lf 855780147877691534) (lf 8264961083723387158552) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1794139) (lf 9150593983432754987092) (lf 1794139) (lf 1794139)) (node (lf 16577880279) (lf 129751499767816) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268876947) (lf 107213658521640) (lf 9003056064037875679324) (lf 10268876947)) (node (lf 35737953443865) (lf 136347495432220) (lf 35737953443865) (lf 35737953443865)) (node (lf 942115) (lf 1044940126843371540) (lf 942115) (lf 942115)) (node (lf 2105567) (lf 9932406804) (lf 2105567) (lf 2105567))) (node (node (lf 10478164980977407000588) (lf 1117024662070427760) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630345) (lf 8855446054063609479208) (lf 1630345) (lf 1630345)) (node (lf 136905372803303) (lf 1062954527768805432) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 990889780730806308) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 909828284765110320) (lf 13356032135)) (node (lf 57728185999399) (lf 8855391997673941401616) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605361344659) (lf 1117005965339246650) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011731837160) (lf 828737101985251336) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706443) (lf 89619861569552) (lf 9003074058645175894072) (lf 13892706443)) (node (lf 11216124835161333678120) (lf 7822347312344609701912) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6510321755) (lf 860268901815189512) (lf 6510321755) (lf 6510321755)) (node (lf 13872496543863466164280) (lf 882782497342259212) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429659287) (lf 954858789453594670) (lf 14429659287) (lf 14429659287)) (node (lf 1116994424628641944) (lf 123153624596508) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1597603) (lf 115461539381284) (lf 1597603) (lf 1597603)) (node (lf 8658067553) (lf 1062930883168043028) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269903) (lf 9150269686876188377104) (lf 1269903) (lf 1269903)) (node (lf 1053962173398212802) (lf 1116988373153038382) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 945864786217418822) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 1098986069003108388) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1099005860212703268) (lf 1204357)) (node (lf 15100813457) (lf 8264898028930557345808) (lf 15100813457) (lf 15100813457)) (node (lf 61028197556295) (lf 8855446057362144362542) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194667) (lf 1044950575089516626) (lf 7584194667) (lf 7584194667))) (node (node (lf 11342520453) (lf 3342691) (lf 990907372917112880) (lf 11342520453)) (node (lf 1044936279962468488) (lf 1008889885857382424) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134705007206611) (lf 116556554731584) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329415253) (lf 1044909887320358920) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10805715085) (lf 89619862355984) (lf 115462009143366) (lf 10805715085)) (node (lf 2007189) (lf 963862685005709340) (lf 2007189) (lf 2007189)) (node (lf 15034196186) (lf 14966390792) (lf 15034196186) (lf 15034196186)) (node (lf 8389615675) (lf 97865930522636) (lf 8389615675) (lf 8389615675))) (node (node (lf 84122774184073) (lf 116553870213155) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 92363272175656) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 11409285162) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 120956211920916) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 108862791794726) (lf 4630585349)) (node (lf 30239724216359) (lf 819734301314039824) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101190289) (lf 1116992771199598646) (lf 15101190289) (lf 15101190289)) (node (lf 110620845065368920025317422) (lf 16376389748) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624254603) (lf 3539313) (lf 115460666966066) (lf 13624254603)) (node (lf 26941189349391) (lf 783709901938868248) (lf 26941189349391) (lf 26941189349391)) (node (lf 47834326425623) (lf 8855392031758801862734) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 8560172030501967134728) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 13086752796) (lf 120960372670546) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 954863182198259740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 14966423564) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 127552744914956) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 1080977173353726030) (lf 6107144219) (lf 6107144219)) (node (lf 12027736546106338197510) (lf 8265069178910537269288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 945860937054306354) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 11408850980) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 108863060230186) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 981863889644290064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102157552558725185994768402) (lf 9150666024534118629430) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991999184944) (lf 9002641686692668473352) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1171471) (lf 3416479) (lf 8707773031077955321912) (lf 1171471)) (node (lf 8781505959233624260750) (lf 83567179153432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733439179) (lf 1117009264142909524) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577650871) (lf 9003001974662858768392) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408773) (lf 981877088682983464) (lf 14295408773) (lf 14295408773)) (node (lf 11511056563710617518104) (lf 1080977167783411740) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1990885) (lf 12818186276) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 7231871355800711905300) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 684626310076760080) (lf 270351) (lf 270351)) (node (lf 1908873) (lf 1080956277868068904) (lf 1908873) (lf 1908873)) (node (lf 15638257833) (lf 1004418178778546244) (lf 15638257833) (lf 15638257833)) (node (lf 3490079) (lf 12348489764) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541129293829) (lf 3359067) (lf 1044936275599491120) (lf 22541129293829)) (node (lf 57727649128485) (lf 8855401004873196158992) (lf 57727649128485) (lf 57727649128485)) (node (lf 8929206032956583854226) (lf 1117012562409111610) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332435) (lf 990866690986508296) (lf 8255332435) (lf 8255332435))) (node (node (lf 7600842263877932630150) (lf 878294295977984016) (lf 111063828348996) (lf 7600842263877932630150)) (node (lf 32439284424723) (lf 8265096191712208519192) (lf 32439284424723) (lf 32439284424723)) (node (lf 8389369947) (lf 122604673597448) (lf 8389369947) (lf 8389369947)) (node (lf 136905775554745) (lf 1044912086343516172) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642887) (lf 1080959579020197934) (lf 14429642887) (lf 14429642887)) (node (lf 11585104751532957843482) (lf 783718698434543656) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852597349) (lf 120959097602084) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 7748461254658811691028) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564815) (lf 819734300642738192) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 963865983540789294) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960491) (lf 1044943972181205062) (lf 7449960491) (lf 7449960491)) (node (lf 3408175) (lf 13556596772) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 882796790993518630) (lf 1204359)) (node (lf 319523) (lf 6715398548333900709904) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 1080959576402952238) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389533805) (lf 14765514844) (lf 8389533805) (lf 8389533805))) (node (node (lf 11342651529) (lf 3309929) (lf 16375513136) (lf 11342651529)) (node (lf 10994736881380117200906) (lf 6420223625954293252120) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134704470319253) (lf 117656066375744) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936103172250681428) (lf 97865662087176) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1543675923) (lf 783715955561054232) (lf 134153707094086) (lf 1543675923)) (node (lf 31339772796951) (lf 1116985074618007580) (lf 31339772796951) (lf 31339772796951)) (node (lf 794719) (lf 1044909887320743944) (lf 794719) (lf 794719)) (node (lf 16846250203) (lf 8117450174931155845132) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715631349909) (lf 123156241842240) (lf 101715631349909) (lf 101715631349909)) (node (lf 1630403) (lf 1080956277062320168) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 122607894986800) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 8560280123490093989908) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 127554489745446) (lf 2483200005)) (node (lf 88859811120685952419553314) (lf 9150404794865009737744) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1974417) (lf 7896161326730020814902) (lf 1974417) (lf 1974417)) (node (lf 16175194287) (lf 1099000919389798492) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624369291) (lf 3342709) (lf 8707908135768241799218) (lf 13624369291)) (node (lf 61026049777679) (lf 8264925054926368129048) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038389123694614) (lf 8265123242996786741326) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147447) (lf 111059801817096) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944596496403) (lf 131952334995484) (lf 8707854110164899299410) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 116553870163996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564941984) (lf 882810540257738772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007727) (lf 8707854071681992327180) (lf 1007727) (lf 1007727))) (node (node (lf 119857170497674) (lf 1080980469741125716) (lf 119857170497674) (lf 119857170497674)) (node (lf 15503909063) (lf 8855392010868080934952) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642341) (lf 1062954527366152242) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490073) (lf 107756703318052) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 129753781469226) (lf 9597689991)) (node (lf 26940786663461) (lf 79173159223312) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410953392339) (lf 116553870213178) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132188991536) (lf 7231790284410349322248) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 5301739535) (lf 3539325) (lf 120958627840056) (lf 5301739535)) (node (lf 35737416622097) (lf 83571205685272) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510733373595) (lf 1008926171620704346) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440393785) (lf 666609713886167052) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1677910023) (lf 1080971124227833896) (lf 1677910023) (lf 1677910023)) (node (lf 16711622839) (lf 1080980466318344220) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 107764957872164) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 93468420816916) (lf 2023615) (lf 2023615))) (node (node (lf 778267) (lf 684626312090026000) (lf 778267) (lf 778267)) (node (lf 7181295691) (lf 7822239238048180518958) (lf 7181295691) (lf 7181295691)) (node (lf 16712016101) (lf 14966882372) (lf 16712016101) (lf 16712016101)) (node (lf 3227941) (lf 1098979471933243428) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 909834881834975280) (lf 9740061023700435124228)) (node (lf 31339370061833) (lf 9150593946049359642640) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327672045651) (lf 136347764326458) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 6789149491433807593480) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175837705) (lf 89619861815312) (lf 115461874925636) (lf 26939175837705)) (node (lf 12282388627) (lf 8855446045267516456984) (lf 12282388627) (lf 12282388627)) (node (lf 68725987057749) (lf 860285394489851912) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905641238713) (lf 91268860657676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13745439023113) (lf 1116999921649516590) (lf 13745439023113) (lf 13745439023113)) (node (lf 516151) (lf 8855220874082240544808) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 129755190755364) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 7305793440084505690132) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830105) (lf 1008885487810871312) (lf 2214830105) (lf 2214830105)) (node (lf 7315628107) (lf 95665833639982) (lf 7315628107) (lf 7315628107)) (node (lf 16040960235) (lf 1004418179181199434) (lf 16040960235) (lf 16040960235)) (node (lf 3244337) (lf 1098989367538040868) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335435) (lf 3440961) (lf 1062940778772693030) (lf 1335435)) (node (lf 1400995) (lf 7822203192758487072784) (lf 1400995) (lf 1400995)) (node (lf 16040714439) (lf 981884780365168694) (lf 16040714439) (lf 16040714439)) (node (lf 131957302051044) (lf 15570821224) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5033271307) (lf 3211631) (lf 1062977062656868400) (lf 5033271307)) (node (lf 1053937981793255562) (lf 7600815246673852039192) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134704470204565) (lf 1080987063388209216) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 101164197019656) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570453523) (lf 1080971123154092056) (lf 115462277578826) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 95661806960668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 1099000913752653832) (lf 1843423) (lf 1843423)) (node (lf 68727329366109) (lf 108861046964236) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 720660063086346376) (lf 131954482479168) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11953940565910645915652) (lf 954855485616947240) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 115461539381296) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 91262686642212) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 1062942977795948586) (lf 10000343173)) (node (lf 96218610196615) (lf 954842291477364752) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618231379) (lf 954863184882860086) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 5460866824533992112136) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957195) (lf 3424633) (lf 107764488110136) (lf 1140957195)) (node (lf 96218744414351) (lf 819738698957897752) (lf 96218744414351) (lf 96218744414351)) (node (lf 999917328870719638) (lf 1080977168588996686) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130803) (lf 8117513223126915891208) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981046451145187346) (lf 878297596123529256) (lf 129757942218856) (lf 10182981046451145187346)) (node (lf 66524816023607) (lf 117653516058652) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 12819005460) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 747678904554389524) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10477894764999764770828) (lf 1080987068958376032) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630405) (lf 963862687556223016) (lf 1630405) (lf 1630405)) (node (lf 13282160193960349040680) (lf 12348547128) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440925) (lf 127550328537124) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 990889780730806320) (lf 11208351879)) (node (lf 31339370061863) (lf 927820696397660176) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410819158163) (lf 136347495432250) (lf 120410819158163) (lf 120410819158163)) (node (lf 141303419347177) (lf 8707529810309797806088) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956875) (lf 3441023) (lf 8560280143281303289912) (lf 9731956875)) (node (lf 62126769446953) (lf 1008889885857677336) (lf 62126769446953) (lf 62126769446953)) (node (lf 9224371956933029675162) (lf 1117024657305698416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926621024313) (lf 8707529812508821061644) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5838921751) (lf 819750800632234030) (lf 5838921751) (lf 5838921751)) (node (lf 12416524441) (lf 1008926169741606940) (lf 12416524441) (lf 12416524441)) (node (lf 1925315) (lf 108858027065380) (lf 1925315) (lf 1925315)) (node (lf 9445859000902036996286) (lf 909808493555744788) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319063) (lf 7895891089861657165840) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 95661807058990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803241) (lf 1062957271447494724) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162407) (lf 13153894436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92918464454791) (lf 3473761) (lf 1062957271447273520) (lf 92918464454791)) (node (lf 101716168335497) (lf 1116971880747565072) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158293) (lf 1080977167783411776) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 8560036922513145774088) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035244958226898321416) (lf 927831143100301328) (lf 134153572876356) (lf 10035244958226898321416)) (node (lf 12416606357) (lf 1080947481775046680) (lf 12416606357) (lf 12416606357)) (node (lf 68725987057693) (lf 891817738707189768) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284664) (lf 828739301008605196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 31338296188949) (lf 1080971125167358006) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953509409) (lf 819747495453573160) (lf 35737953509409) (lf 35737953509409)) (node (lf 6778560549) (lf 12819152934) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 8560172037099036901396) (lf 3162371) (lf 3162371))) (node (node (lf 2214797329) (lf 6420223621556246741008) (lf 2214797329) (lf 2214797329)) (node (lf 6241689613) (lf 927837189072076846) (lf 6241689613) (lf 6241689613)) (node (lf 16040943819) (lf 1062960575552520266) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 14764703780) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p35954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151602e8e9f1f9e09d44198545219615ac8e1858921b617ac11387d70f0a22743c491b50c311e2602e8e9f1f9e09d4419856b2386162486d82270fb21e243d587d30f0221643f2877f0a8a432c2f58215238a43742d885530a961c7c86b83fb1e22011415082912086029c14a87910556144c1278015086a03323c8c473042a0e446df8dc30e3e435c246849b21a23dc4335811d23520fec3c881af08a5470e02e8e9f1f9e09d410a88330ad608a48e4805d1d3e42fc8e288330a8a432c1c890dd0ad61f6c3c6882f073e0fd41f88473090e11ec8e18f1121ae3dc4868804323a212ec0a881a5041a144a8e4c05d1d3e42fc8e288330a8a432c1c890dd0ad615442a791c90fb61e34417839f08e6121c23d8f7121a2474423651c980ba3a7c7e78275042a20cc2b58228a38f08543e98228a38701748ddc5b107a11c1610b859704d2014411c80770b7e0b6c83547018e0a1d0c3804833805a3f3a2a2c5450aa21534419838f219210641f548338a8a017474f856b0aa215347e7827507d6089c3e987811066471a8dcc56b0aa215341cf848108f6470c1f6454580ba3a7c8e290dd0ad600740578f110052151485f838d23720e7c8e491bb21ad46e602e8e9f015e3c44014856b105e1e343ed8fcf214b09d4113454580ba3a7c0578f11005202e48218219003a471486e856b0b123f3c86d82750bda089c3e98781110e100c86b854521a20e4c33585490b2a0efc86445458aa2153c24691b880bb017485f858923ae436a02ec54521ae472402e4545a38a43748ed866b21a2017400e85510a9e429486580af2376133c7888471006a12ac8e290dd0cd6434426785450a8215ac2a8854d07ce103420c90c9073e0eac8e7d185105142968e290dd23b619b4852866b21a2151402e801d0ad6154c2a783f321b6473c7e791bd0fb61e3441782fb073e00742a8854f1b8a11cc23681710d9e0f1c26151db80ba475c86d8589217e472486b91db208602b405c91d4a3930ffc1f891c8a3b715ac8eb90db239e3f3c83591d90fb61e344178589217e0e3402e801d238a43748ed90cb23760e7a8edc56b23ae436c8e78fcf20d647643e98781110e162485f838d042a17d42a48595078e43228ddc5510a9e11cc23d91baa3b309bc11351d78b62182c8e283cb0b19473638f84850d35017602e91ad879642fa112c215044901768e290dd0aa215348e687d30f02216402e803d007e3c447b883f507fe121c86590d7235a0fb202ed1cd0fb61e344178fcf00760e3402e91c521ba15ac2a98551004a47447b88487073d475678883f5219547463ed878d105e0e348e290dd0ad6049c868847b073d47368e68fcea39f16247e7803b217d017602e805b2046085c2b58fcf04ba00ec85f858921b6473c112405d80ba47447e751d3917222728e8c05b2046085c2b5825d045101767e7804b00ba43243e987810fbe016c81182170b2a097411c91d120860ab483551d180ba43242ca87d30f02012c419838f239e436c2c482a5217e3c441d7840d07ea465486551cf80b6408c12e856b0faa1e0c449805d219216548da85bea38b161c86d91cf238a3f3c2c590bf239b00ec2b591cca39f162c85f85872396436a8e6c22704de41aa8e5c3f30802472686580af1e2147163e987811066162c85f838d0b0643642a8854d238a3dc41f9840121963c4402180cd021a3a7c1f591c7881a1064864859500a60eba8e2c7db0f1a20bc2c590bf238a0fcc86551c58b1642fc2a8854d238e47141f651c79f9e162c85f803b071a15ac1cf51c588fa120c8e1d0d7099e43428e0c78911661a6a8dfc6cf02e20cca8dec215045546ee86891b9899e11ba8dbce9f01ee41aa8dac64b20d51ece0ca818f03e51e4e2b1854f07491e460a18141001207dc0ab81c50f761ef43c987910f8e1ecc0ed804d031546ce2be822aa3631b3c0b884c0a35f07f40ed852d0f8e236c43c51ad898e133c86891ab872619ac08e8452a3530854239848d21a2047411591a7828646963ec88a10f55468e0ed8871119e1f228d0c6ed0de61d7a8cfc15b0d6a062c374919d8f6e220c461519b8c6e0b328ccc37702b21adc19086e91002236c45d5195873246528cbc5a305020c940318250a32b181c05c83eaa32715042e05191824604840f9518f805a03d47dd518d8ff2231c4585181a3021f7a8c5c37d0595462629286410849461e0b28355033920ee43b883a9147236c451483f918e20fa8c2c7811065460e4199181918e2242425c8ab109545c61ca91709f5b17b42f58faca2ff231c3f2517d87ee41ea8bdc16703e5411e2f685eb208d45e63c4885ca2ef16541d751758b8220d63c188928ffb1e243fe47fb8f0620d23f0c7e111921fea8b9c8c90fc145c62c5849f07490b1e1be82c690871e34421516f8fc223243f3516d918e1f7a8b5c10522d321fc3d2c8ab0f49459e0b5816f004945960b681690049458e0b181610049458606a82d70205457e0338250a2bb203446d88ca87130dcc1c4515b8e921d1414c82ca844f08541135159a2aa267c47e82db12c945568aa897305ae24228abc2d905c628628aac2d905c623ca8a9c05f00c607ca8a8c2d905c628a28a7c04507493b568a79151005200b476a5151a29e39440198e3ea29f00ac01880371c8145368a68f3107fe44ea8a6c40107fa3cb28a5c209070d) (ReplayFast.packedGroup 6 0x22e442047f791721fda3cfc8b90f3d18be464862e8feb23243fa4887918e221a3bfc8c70efd216646388588e7f238c39f489f91ba1cfa447c8e10e7d223646f873e9117236439f462f913e18ba2a4c88b0a9122264448548910f221c2a447d1911e15223e7c88d0a91076e3e781da8f9b1f340ed47cb8fa2076a3e3c7cb03b51e3e3e381da80131e3c004478b8f1600223c3c78700111dfe3bf8008a50f011c24d83a486d30dd41b4436d86ea0db21b7c37506dd132e28c84ca8967146c25944b78a3612da25ac51b0969104e28e8412882f147420b44538726114a942c5170a5914a628b85288a57145c2955271872a49c2932c20924c948de28f9236a4570874915514f872a453a905c523241548ee10f923aa4630e6c918526b840e14ba3f2c7750fc9477e1cc91dea3cb1a148f24dbf873236fa8e2c39923891e361c7878c8f2701143c9519b86fa466a164c37d05910b3e1be82ce884b149421244db8a42136a1d2c39507490fbe1cc83ee87d30e641f443e787320f9a198c37b06610cd61bd8334866f0dec19b4469873611a2128c21d04a1093610e824c84a708741294471873611c2235c39b08d5092e10e824a898b148c26244c38a46130a260c52309810cbe1bd832e86670dec199515b81ca456a17dc22105f50a7e10f829e877b0e5c1de43eb87320faa1f6c39907d911be1cd846e897b148c25e44bf8a4612fa29bc51f0a6d138e29084e289bf148426f44dd8a421372270c52109c1499e1cb926aa4730d749335229873648a22b3c567247146c629191b0a37f0dec8df5197843a465a8b8c04722e14a0e0c4928190fa1ed646087b48597092c12885a7059549fe8af82510b460f423e4c7c903b549f601c839ea4f7480c1cf524382ce490c0cf486d910621b2402c8c1100949e631b8666916b1a641cf882f116949de08d9232a4eb1eb445a527380be49a412752718b120e92937c20d034949b602d806707a10b163af82c503e549ae03385ad077949a607480e500490e7e1c6839ea4cf0dec36281650665499628b87750a59498e3ba84f9027a2a648eb925ca4c3498423f847b1ef549867c6848721ed11b61cd846ca4bf059c922525d83f6496e0d681c2a4b306d406f81f2a4af1db427c8a9924ab07f444281c30f8b209c3e25253841248f2298c5170a61494687d8f91090644e2927c6330c6215a2926c37b02ca0cba925c5170eda14b43708b7f90fa22fe46088be9533145c0fe84f90a59246648c8b7f153a0cfc54c4b7f86960d145bf4919869a0d0c1a48ac0922b246448a834b128d24661a68349123149262d185e4a48f016c01f80989e530fcc2008f28a4670e3401c814124060e7a236c68508d92e2e5c59232a48b148c36583b70985490e291915f24561b2c2615241841a0682236c13108d948fe28184f516c9268606289e6924325644d08347124148f628b87750a5a224c1c4523b8732181c2b452398ab2006c1285237841a14da91ac5ed013a152414a888f0fd720643f54b8ba46a0d1c19e8b8aa46b2ea41a08c2ea4672b2c554833b15c548c6093846ea45f489c915522d802e0262915c05b04a148a6290852308d1489e2d585a70ebd0bce10d82f2a44b11f4755522385b62fd2910c39b024e11b290fcec308f23af290ec39b08d9486e44b879b90ee1e6a451c21d0b4609323f6c8a30fd9486606a82ba859b0df416652178ae21702879c5ed0bea43ca90ac2c9242318fc31d85689e6f086404e8296883f0f4420f83bc9e4f3c440c08eda9e373c9c78d8f1707e63cda78dcf2724220fc478d52138ae20e7a908c3f71e4f3c9c79283fd1e25483e3a587410e0548363b28724a417059c260510387f20fd4881520983ba07940cf482f90ee20ba903c1dd03ca069242ec11d006e11fc8d991a502811eb643b87ac845315f410a885d10b2228446387d9116208a4902c34d0d31480e41887af90321eba75fcebf1d9e11ec756520187fa0ffc72651ff8aaa155c38c515f8b5a457a8fec7510e9a1d2c124833703d60b3a8fdd13b07e60fec87c914f1e590ae6314837905b6035415c51f98ed20e1a297c5170ee214ba8fbc575005a46f28fad17f0fa547ce1388fb6a3e31bc437c875ea3df029c14a47f9918e1fe28f6c2d505be286a8f5d1eb0afa15e488451eb9fca15d47f351e984da09847d141a79f6e096c80b41a38346077c0d351e7829a12a28f2c13108e10c7e1bb831ea3c708ac41547e586e61f928f0c39700c203b41de51df815e0fa28eec8db0fd93d367a0825b1e99476e28b852f0382475e43d87bd919e1ef28e8c1670349472e32a88a3109d47262ff8642849f087412751c5815e0faa8afc21d22bd470e30183eb07ce007c38a85688def160c37b85e4a373075408051b5835e13328d4c62905aa19526dfc0af07d9227628b82090fca14bc449c8231103220c440483386ee0cec3f2c20907151f7e021919100491eae2e586fa8f2f121c08d81428f2315cc114478d8b3601541d84789841606923c2c25b0f07089c3c0c0770a8b1f54115c8c90f2d01762b5805d21b216147e790bf042a00ec115805d21b2161485f858121b61f6c3c6882f07e6432c8e585448e0b0434066454580ba43642c290bf071a3f3c01d85832372437202ec56b00ba3a7c4198fcf042a09d42a29023238e1e043ef82290faa1e0c3cb88930e09)) (q (ReplayFast.packedGroup 6 0x43f29d0c4fb09fa139c5b0539f88ae12f254ac4fb09fa2a529ced14d21f14e6e9758165060606825adc4fb09fa13d45ad53998eda4c2e101930aa72f0dbc9cac80f10394ae610492b8a3b720341b751c78a0e185c3b281fd23b6471c946486783f21d940628866a37307e43d387c323714e460629390a727035c9c8c1f923b645a4080538f81d2091c166533fa67e0402981c2072606040a9c6c457098148d628b815b246a14c29c5c1ad06ea07e49c581bf01e603dc0c2c7c70f6a06129c5c7bf0f761ed43c780f503094e26028823aa6df19049b7538783d60cda9c2c1fd23b54e0e3868726a7030b6c329537fa6ce070a9bec4fb0a0e2d929bdc41526f3214c43f537782e2130a9bad28525121c925fec0d701aa2ff2946c76725194dce93482cca6e30e6c1cc84dca6df03b416648578f96215a9b6c1b303e531be387870d18dd1f0608187c103854dae3a1874526bd4da696d81c4a6cf1f0c40a47ef901e1fba96ec1ad0e1e4b740e251c790fe1cdc8e35365a5b61c929b1c29923154d861ba880d0f1e0db40a982ed06654d7611e82c9058e1d4c9ae535f847a0b349aec1eb06694d6e22b91b0a53f03b494f535980d608b42d8828ea6af01149384057833200fc02b8098a6ab4a24942418d83fa04f40c68a98a6a71ef40e2535190d221f2951d2a308294d3e09e81c0a69b21c443d534b87124d260e293478f86208a9a2c0d702014c16982839e90cf185c99047fd90ce21e4298415782ae055417987fd0f0d4d0e0b384c2a68305640c5533f8f4a1f32940c22d066921464388850831b4a040c6533d8ed24b9299dcf071e020fc4781533987ea41fa99bc6c70ebd4cd61ea93338c5a105233fc67f0ebd4cc62e0932f906a1f52996c823265722042985329a6520ffc1fc9076a65341ec1fa9088a64f115c26f93258e961302991c77f0fa646f2990c0d50c52485298fc1ad03894c763b48388a5474a8c080531b83f24bc48ed531981aa0b5c08053178ece4a1298ac1ad0e1e0dba8bdc52322f54c4e3b4931187124c3e393930d91662072955d2ab0ca54c2e298928103154b8e3b992e2a61301ac116828aa60f075497253058fba20c2981d1690a614c0638983d509994bfe14d8608a5530e1c954818aa5fb459419a52fb81ba105a97cc13d03114bde30e8568a5eb032c0648024a5e7138c27084570a254bc60d684ff03fa21ec3de80c503894bbe04892ed8416044a91ec2e324794bae0b28332a567189c95952e985ae035497252e780860332972c389257a0402971d2c125c322bc32952df8c2e1d9428381af0e1a0f5439392c509994b7639392db8f8a235a96cc29f05514b5e14982a8a5ab07840f5819ea5a7059419a52d180b6093a8dcd1b903894b3e2d1824ea59b056c0c552cb8c4e1052964c1af09e64b1e38684cca58b206446a52c383b20612398c13d0385195e3a984c28ca3195c3988650a58307ec95fc77307114af63d38822a577038c8c552b98eea0e2295bc0e325414ad60b281a0a567035c20a52b191521952957c1c5255b475c94248af904a22ba955d2a50a614aa63db8822a54f189c32a52a5910222b2951c84f0f414a8631b918aa53f19048c5529d8c5a0aea94dc0fd0f82071294cc103242619523e0c7a50f814a5e8bc882ca52b1c3426552938c4e1932948c86909654a3e0f581a4a51b4a14945c727251322cc43d527fa4d649ce8b48102a4b320bc3e75243911621e291ac78f10f1015e02b805903e548be3c587cea2d745ac935521983b6223a90ac1010ca6484e3d488aea3f3005404c48b58af622d22a4c8a10a9147be1d984c2a3db1c3446051e99f6e15ec7e151db8ece476627f9284a39b039416351c79152194a8e1c637059146d640b8884a3671c942ba8726a35f15ec8e342c586fa0b128ccc219246945de28b91ae859708741655161843a49fa8a5c21d2485440e1be921497170874917492183fa476a3c2c02d0f09246610e9272834f47a40d3452d8eda14b248ac575239922761b9889c91c70d148cc48e18a42496246fc3fb22052376017921291b7245449048d986f24862467c9191715233617091ec91930dcc8fc485d842a2172463c5f523dd230628c91b491730e3c8bb48ab806e46ca3c8c2150f2120ce3ba883291070e648e1479780721e5a3d5c6c10f5521de2b991d884470854111438b86e60e2a14bc219052d0a5610c829487bf0e441ef4873840a45821d5c38f07550ec61c783b086430ddc190423b842e08ea11bc217046d08e610b823885770de415d436b86ea0daa15ec37905790bd610d82f4904f0dcc8a5438786e60e1a1c2c37307090e0e1b9838288a30e4c22843ad871e0eb21d7c38f075d11361c9844c88ab0e4c22a444f8726113a266c5190999105628e84148f97209c3e54825904e209240bc827102d202641388088f73209c3dc47a9904e1ea20edc88303b51f0e44187c2909b220c42648559106215240cc88310e51e9e44187a68f6f220c3db4009903200223eec8190fb91e7640c879c8f1721dc3c5485f90ee217a454c8ab1151214e45588528fe322ac3f84869918221a2459c8cf119921c6467887090c7233c4314849919e2122407c8cf101d222e46d888a8f1f236c3c7486f91b621ba433c8db10cd213e46d884e901b236c406480191b62002450c8a11165202e450880a9083) (q (ReplayFast.packedGroup 6 0x51546724d25807635bc1bd837d00b6094c2aa82270faa20d42df864b1b3e0ff42008da728463492a2cc3f300760e346b7821b11121f443fd87dd28ae09543c85457a86e0dec1be824b049a4ff402580150aaa33fc68183eb081a22e26b7d43706f60df42c7859504a6016c67f4d61a8a650dc1bd837d1aae33ac6ae8d7b1aee4ff402d859504aa353c129864b0aae16fc4488d6f07e635826b7c38d043651346a685ed1ade221aa29c21b286e0dec1be945304aa09d4125824d1aae35746bd8d77009600542aa85570b1e0e3414f8d4d0bda0fcc6b083eb081a22e43fd88891adf19cc6b78d66a8a72254a298d689adf0dec1be83fd080235bc690848f28ab133c057846f07da005c2aa8252a54700bc20083f32545514ea298dd299cf00b46735453805a3894a28c40107e61e44951c59500a61f4c3ed87d5230a1e6c41a88b900f201dc2df81ff01ae192c32392a2a89f00b43e98790a89b0df4a25c60701720a7a6cec2270faa367441a94498c9616fa673cce7106134562ca838f289503066bf9437018215ac2c2858b0b120df41bd854b049a0954129805b0a9a005414f854f002e0bec68a804b1c3e37a41be829f1b1a35a40168e2b043216541c794490f221f4ca25d185110e22e42fa85ed081a0fac6ff54498cda36c268acd1d1a3233fc68a8ceb19e233dc2f6838f0b2a08543368887288f1f4c1125445a65e16faa20c5ed110d50e600583a499cf1f743c84695801e0e92180c55705f503066bf874906f61d5c67383cb079251040608daf0e06233c6e040c19afe0f2c06094451a16339c1e583c90d2a0c0469f82551a56387c7158595288e15bc44c85bf1b42192c1538e2486030f24029847309261264a1c8d3f1c3e385c702811d288e20f443088b9081a50bc6fc84c908a619cc6d883010521511e01582550fba1e446b453318ae64cc43c854459afe2256a1b8de88d2b339c239943722e24a1c24a8de903c61d2429b81e90ea2137c3ab86fb04aa387c7158e171c0a16543358695061250ca34ac56f0b822254450869509f613bc66a5443805a1e42a20c1ed03c605340cf40c19afe03046738495250e07a43a884df1c2e0fe42018df91c4a50bc2fd84290c3d03066bf8ce70792030469f4daf8e920dec3ab8dae81830f2c6858d7f018235a269ec51d01ba076a69ac9d5067e2762060c473286e0dec1be8d3d049a094c12a804b1c3e03041c78de8818308540188d351b6250643c880c1023a381269ac2150062046c69a4d3d9a7a387a6d7c3670d521bea69ec557006211cc13a8de9071e014c69e8daf0fb61e426d7c053071e0854018879b00ee02fc3c5811b1b6134f610a803106f60bec08a8d358f2203063e987db0efe1eb406081429a671f4c8c288b899cf50dc1bd837d074a002c006800f004e011c02080450496094c12a85550aae163c2e7829f1a561d5c0f684c3243a0dec17d8de9071e36bc6a38ce71a6234cc69a8d3d0ae6014c10a809d023e50f41134daf9b1a0e3c04e8daf1a1550fe42f87da9b5f35a4029837b05f60854a1f91850efe0ec408e811b095648746d7543f8fa64faaa1ec78b0fb550ee17d8310a8731d440f484930932137aa1bc37b06fa50d62d6806704a550ce6e08e2b0dba387aa18c5dd0df550be1bd837d07ce0fa42aa801504a536fe2fd8dbea85b0054066542b8b0a4a1aa14c4192329509e98291bca84b16541d55423899e36faa0dc58b2835508640387b70311507e1bd837d17aa0d14558541d8cf21ab2a0dc499229d50661bd941782621a1417d54158bf6187aa09c585229d504605e92d6a3a7474c30c540f899e1442a06cca5068a30b293ac66d023649d417987ff0ff21eb4458814106961a6293ac33f067a49d2902c66d0236503417987ff0ff21eb44589205028150361a0834324eb050493a86988f3f1e7c3eb540b837a050aa04c59500a60ec2a03c0970349501601b8141234a089aa01c595242d50068de869927ff22843ec53fd86f60df49fdc05b04954e063149380a7f30dd4387888aa7ef200440d53f58ee6081417192e4a7e7087c10e82c8a7e3119426253ef8eee177c333467f8d0619fa9f6c70f0e4d4d8e012926926c54fae01b8222a7d303140fc81c4a7cf462c166829b048215a29f2c20d02ce14dc3a184c2a667037499953e382ce067a9f0c7430ea6199a9efc6b502b612d29bdc20701ae4dec29853dd805a09c42be93db80f215162a28226a6eb1d9c9ba53d98ef21bfa070c0df01c200929ebc1ad0e1e0db29eac20726894f4e35e815f06414f4627f81c4a79f056c35a84b2a79b201440853cb8a0e4b729e4c7dd0fa14f1e58092dd15a94f1684f8ed104da40329e1c2711f7d4a26944872aa7834f0413c826b20194f067e08273213d3a1674293c11fa609b483753c184f609d47da4e859d0a3a841378e66a77b21f443f88bf11524ef437453bfa36a4a129dec73d0c994eee29893b3101222129dcd165004a0bdc19953b7a2ce130a3efc0ad043e1f7a9dac6b7068a1b8a9d4c34527514ece1a28159229b1adc1904f1b891e138a46fcf1b11be453487751db835a1c3c8ed53b183fa13e4349924aa54f16ec95353afa75e400413c8fbaa75f09ac1399092a75b05c426253ab8d6a1b929d4c159273104be097812b03e54e9e22f850ea74b2e5c5e7931516294e8e8928f3107ea) (ReplayFast.packedGroup 6 0xf5e01d857f0d1901ce1d5837b06fa168c12980150096002c4518255050650dc1eb80730af6214c6ae8ceb1a6200bc0c084871a2221ae8f1839e90a7214c68581811a7d214e2bd803b0d1b089c3ed879b00f2342a039cd5719f6366469b857d005a060411387db0f3601cc07880f7019a349a1ebcdd30af60dec1be85a304a6005c00a804b0016228c12a828105060f5c34680cd01e2342c3f6c02f0fd91a362bd868d1a9e33ac690802f01ee1fb61cf91e300ed1a362bd85bd8076351a1ebc47303da078c0d2815087570dec1be88a305023702180c83b0f9d0576060815d060215cc2b88d56860337642bf8d7482bb387c6bf80c11ad20eac3a4875702ba1b4c1eb86fd0b0e1a343f6868d06f60df401d82271a2a1f5441a85bd00d60c042c78291049916f6a1b837b06fa35bc67f85bd00b619146cf82528d1b0954139827527fa33e21ebcd7f0da60dec1be889506c209342c783d7060209d4685430180760c021ebc37d1afe0dec1b0824d0a9622540608cfb04ea1fb2180c2270faa20d490b415d9afe03046b4821502ba35341c6803b0602089c3e987db0faa46143cd882f106a33c446e8473090e11ec67b8dad242e16fc34688870c4634e40298d11075e0ec403b83d701ae4f3c20a885310d534e66bf9437061234e26d6d43706f60df42c78595049a094c69c835f1a3b002c00b815099ef50dc1bd837d19ee163c2ca82531b7a34e4005804b002e4f740ba815099ef1a24a19921699e30eac6b4803b0602089c3ea883506f60df46b78d0b00b6094c2a585550b7e191430f430180760e3410a837b06fa095413a824b049a4ff41808d6f002a155467b829f0cda33c48de87d3230a221c2fa945682bb35fc0608d69075605742398d1d1b0f00eca134d1d818235fc6f185870fda095413a93fd19f51fb66bf9437018237242ca82150c160dec1be82250fa61f6c3ea917f0f3620d42e085bf0c8a1dac30f85550bf617f41298dcb1b0e012c02d88c719f618a401687ed00ed05766bf8d691a3a05746d5c8991b3b1f741124d1d86f60df412a8275049a4ff468e854b0aae1ab20aec15d1a99354e2c386ad0aba187a6a6c0c11ba505766bf80c11ad20eaca1b803b044e1f6c417839f02ba37d46a6830f1a7135362c3847d283a379a0aecd7f018235a401d83ab044e1f6c417839f0fa646141c6821506f60df42ca8d150b7e19146a9847d1a9a0ce40ae804b1b5505763b583af0762189c35a93ab118621b442a84b303b2057420a83d90f1535363228d7f01820eac1bd837d1b4e35326a9cd7f01820eac6b48d150b2a00ec11387db0f361f4c8c2860b1b3a34fc322837b06fa354c02d8dab84a6369e2a58d9f8aaa187a6a9cd531a3936763b580531a2201dc1d783b102ea07fc31387ed1b260d2ca0f4d9382b64eac6c2d19d03111fb616d93810fda23626bbc2e305b62fb26b3c33b187935862fd91c49aa7161c1bd837d061a1ab42ab8d4d849a094c02d82909a93161c3564d25899e11a268cc48724ed345601d8d25044d344602980789a0700dc0c0827127b5225613f93fc87570eaca1b88951b9237646ab8ddd0b2a344467d8275005a340c1134d11a86e37242ca93fd04fe09546cc8db90c961b741128ce7a65e16f244ac3ab1a2a225470f8d111aee00ec6738d1927fa09fc12a8dc7044e1b74692c7d5106a500a673c03b0b2a19b410d838d00a609d4a278ce7230a221c1cf83af090211ec20683d71c6638446ff84cf285d344670f8d690cda0dec1be8d1104aa09d4125824d27fa516400a85550bda0a7c6784d15875634546ba8db5007650641808e0f04aa352268ac38d286e34546ae8dad1be2085401d94190602379c12a866b08f6089c3e987db0fb220bc45088dd0d3635bc30888869a2b3494a0c830104aa34546bb8e110076352623d8d47a60a089a68ac30104aa50642ca838d06f60df46888d670cd611ec68a82530aaa155c17d801d024a0a7c6988d4d007208642f69259073d34561c6837b06fa012c00a801700b60bec675855d11ba0a7c4148d4d04323452180c37b06fa092c12680170601344601d82150b2a0e3411391af0fb61f544178835073e500c2df868d1a0b183c44343aba86e0dec1be8d051a2234941d5801700b60bec2ab867b049a378c6fa8d1d1af638f412a802f28a10eae692837b06fa092c12982550b1e0eac6ab8ddd044a340e3ea88350b7e192c6cc4ce580a6060403c43ab86f60df4129855705f604941258255283250dc68183ab1aba379c6728d389a0735dc7088d4919cb00ec3c8847d26090eae1bd837d04a6155c17d8125003a163c2aa824b04aa50641d58d671a6211f401c839f105620d42df864b1a9d0eae1c6821500761e443e987db0faa4a8c8c2882f106a0fcc1cf85bf1a06183c1f58ce5110e103422083aa9a4b50dc1bd837d1b5636b46a98db70076349412582550f2209542ca87d5106a16fc3258d929a4b00ec02d8cf704ea5142688cdd91aea38ec6da803b28320c1c7078d4708fa509a682ce1f28a635846e98e25007635bc1f98d03289a34142f68cf127fa36143258255288a46f2682c3f31a06516433486731a09340e01d8d6f1a064ff412a8d9c9a0b0dec1be8ce504aa092c12693fd002a155468283ed099e0ff46884ce580760dec1be8d251a0a089c3ed882f073e0ff420084731a22)))) (q (q (ReplayFast.packedGroup 6 0xcd26c0c27704fa4f0a691c481090e3e5a68fc2010311247627592849237246c48e85689a1307ec1028201139d33fe27c8f8e99cb18e42b4489d8eea2272670c0d70c4e105a430c0b709ae0fb242fc52126d91ff635487008cdf189c9c4464983fa07122f8c1fb263d145619f833d15f1142e3b693aa8993499416f8885104a1f92257d44f08d5127e33682f287631db410187fd279d036e06d83b11a5e142c70d83f91bfa4c142018e288763036c022858b074a0ec42b98d6c8763036ca2f94571bfa470470484af071e518c1d8866f0be21f3c10a8d6c8763036c24f8d4328be506c70d94571bfa470470484c90796343c0158053095e225c3ed811d08e6338434494630a2a217c2298da510c2216c13d879d0ff617042df8ce507621ad43b586e50c92223242fc53d093e350c1e58d0f1b4a00ac13d82271ad912be06d91c11c12127c6a1811d08e6506c70d94571bfa517c42f84af0a8e33fc71494571bfa0e3c1e58d0f00a600ac3c580a7054a364267fd45707ee37f2257c11d19fd036e29085250b62375c06d84af1a4634bc71483f323be37f20f8c67908e1036e6eb80db0ae200e41cf882b106a07c4a3185bf1ada09bc6d241f19a1236046d2864500b61d640f8851f0a4a192c71485870c3e10ec2aa85fd012a462c1274d09a8be0e9c8dd48ab806e469c1134695842a22ac8fa88c681b7036c34a8dd7090e38ba34ac69508e6516a34ac0db08fa375a06dc0db08e6153c914858b289a383206dc3cb08e6517c29185212622453c06d869508d5036e06d8d0908fe142c68f40db826a3b5423980db1ada014c1c7857304ea3854688822b0faa429270ac2750ae6085409c82270fa61dfc6fe809f1a5d383670a8e3708fe383270ac48508f23852988c47328e24c4470d84851c5d51c670d84791c1151be0158ce4a8db162c8a751a5a34a365aa35c03d015a1c12a21c11b05e54ffe01c839f10521fe408d82f3276648ca6dfd3ff044d365e01b81409ae709cc1134d6584fe48aa691cd43095e14846cb8d231b7e45c4a218d651ab60fc46b9530784de09d467a4df780a24f6a6cbcd971a8645c46eb4d979b2e388c2b98d43260e12bc290803b1a5e089c6df87db105e0e7ca218df708ea386a6fbce0d07e237da983c497260d365e6a18e2304de09cc1868d96a2d7081c8b55441843215b4a2054638b2e1654a2f478580a21e12257d463260a518c2579465817a0aa2a31d4631a86513424d946490ef00cc43b546998ba0b6c5ef47c183f21f02a33c59700a209a411c54659bae0fd46fe450b8a3e148424c850a88971dfc2258886a8c7386c1fc8dfc8f631ec40c5485790ae1052a30c0d72605517e29185251b02499c6f653298a461484994545d808e49c2a2dd3111c11516695286528f5f09cc3c841438f5e050aa2bc5210a4a477a446c8bf1119515602a859b075d1e1e8bc8786a8a7080c3b6928528a32dfc374519f869a467aa27c54f0d2947062499310905b4704416544d8a3e148428554438a3e148424e850aa86f1624943542f8aba11c2257c5210a4a02e430383ee895b147c290850e881f12bc2568411081e486206dc5210a4a0fa41f3800d0a9a0e9206cc0d901b61dfaa13c8bf0dd1503e171940ea83f4d2c942540f8ee6189c10293ad8a8a0e2a9c4c77124d64d2e9528654a67b1dcc1c252b1915e19322a2d2b1104101ee2a2807aa6770ab411c5329824e11c2983c5230a424c1a988c67924514c1e093846aa3cb0e6c8f253058a421494951c5fb07cd49663b3872aa42f141c06281f90eca0b8c983934aa3c71da43869310a35f4ca499d4f5f9dae3d7c1fa8f5c8ce319c438782f49c7b08741444e3b8a2e13dc349852d16fe1b92719c7770e0538461ac83349c1f09eca244dff80aa08e26fac5a31b7137c642f87fe9bcf17ec1f54de3842a22aa6eec555049d376630383ec9b974cbc1134dc984f63f0a6e3c275288536f62ca8053075d36e619182509b6f165c9c44db584f609d47714dad8b2a17026d4c769272a0e1a6cfc2fd0521366610a88610fba22aa6c3c6cf275935fe019802d1c8933e62679230912b35a46e98cf9112935d63b783871a6e1b9267cc57f007611cca134895912a374a3f0c57d0cda089c17987f90fa508de67c87d3044e14f429c82f30fc208da67cd16d0ff233e244acd691a5635bc44a84831a7d22566b78d3f1c2e121c6ba857f007635fc11387d322fe01cc10b8da1055a231c44a940f1bf135fe039825704b236a41858d949af707ec9a54d75854236326b7c57f1b0d355e08f8d569abb15fc01d91bc9aaf19cc2294d4d9a7a223a6a3c2ad1b4134e63b786e5071634de41288c49a6301cc1b882b3056a4862693c76f071534863dd81c49a2b15342ae86ac99ff13242294cfb840a4cf267cc2370a820bca67bd16d047133c6007801d019933ae12d8226912b11f470248538c2e4852346c6dd0d310f5e03b921b0b7d0eae2ca85be82bb0b6c1718ab0818319e490e40739afe0dec1be80c102ba228c14180730756374c1eb803b005e33aa1ebc3d7061e35ea1ebc57f06f60df44518255044e1f6c417879b06f60df42d182530096228c12a83d700f20dec1be88a30506342a1ebc37b02ea0df42d18253002e002c1cf847302a10eae1d58dd306f60df445182830b46094c02582551ad234fc1eb81811a15) (ReplayFast.packedGroup 6 0x141446494d9903e208c3da87c329b136160ac86b71b0956660d68d3cab2f4fe440d559586660cc40b6824ea9af535c3e35359840654dc5bf876d26b1550e2829542ab270d7cab855918d6a4fe23ffc55f0c850c7e10185170d6e05641bb876b09fe4a1443e88790f6a20149fc888b03120c7c9d98709026e00ac17a805100ee1e6c3ff558f8a1214daac6c21d04420cc2ac5cb7f0dcd56260fb928510fa21ec3da87bd29b353640c45587873a0f42ac2d3f90e1e232c392487190e2227aac1c59d0bc956069eb81ad26fd55fe01687811b8d339631e8ce4aafb1d8c34986e4aaf73e4c3258f90aaf3192c87e5577a1b642fc2008f10aadf0d4c11e956eaaeb117434354cda99a22eaab9c04302a155c60a681a2aadf0be4198556d87360e5c25e556b84420e6c3428568aad3178c3815359aa0e4ea49ac9484aacf0d54975556585f20ccaab1c2f925d54a0e2dd95569533080c09e92831531558686c826f1f9d557e3a287530d420d5c37f549fa93e20a2aaec579044d556e1de83d0a963087c10e94788dd752c413786ea9e8b3d0c397cf4507e63d2a375c257206d1b9e375872f0dcd556634986172285555e35a86e8aaab116425e5289a51209dc7425541aa822fdaaa9c00b04a5552e3b3954aaaa30d7c148554f8d261c92aa6c1fd13e5552e27d85288c931924295554988063c52aa3d3012a8b214499a55438e4a4b6e96d81c2aa832fd43498beca6ab4d549f6549986965262a9fc26f04ae39faa9ec26d200154ee13d826104da3ea2a7bc7630d2653daa9cc0c5262136166c286e4aa6f1db42985535803a005c0775533a50614aaa98c171066d54be1fd8ec6aa5b165ca228d5ca4b34d5492c552b82be12caa94c13d0d26364aa93d30927515496035828aa4ab49549424b8582b2056c5c25523847a0a22a90c76d179919268eb8648830f1ed40c3478d8f1a37faa8fc7a501f954760ee84deaa370d2c19e8c4eaa3313fca4d5517867e5212a3dc76b28f5545611e951386a60a22a88c1d312413abe7f1826d1d5d543e0ac831eaa1b138426d81b32439542e9fc8a42aa131db4a83c203277554163b88530aa071dc429445498a921a6aa80c16f04a553fe2ca9330a9fb014ca4bd497075553ee35b83450dd153e63b894770a6153de280872a9da30e8475dc6ab0b193ae6762864b1d8d01ee016807a9d3b1dd49854e4b9da23ae41fd8e4a9c870fcc72191c51d393936a7b8ebb07ea3932a7bc3f31d6d45be1568dff22de231aa7ad0e91bfe40a2a79c785207153c6a738226a9df00b46e380530f01372e6e583aaa33b062c8ce86e4a9db1edc0c554eb82e20cd2a74c03b044d33de67b87d2a3a7474c3eb54e7a93e1f4aa23d17f288d53968b480fc9bff166c6ff54e3a2563cec1fa9104a9c31fd43ea8226a9bf07ec46454dda27e3cbc20090fa839721c440e41c9835e4da49c141c7838e072c0e454db835a495aa6cc1d30385535e402831ea9ab13fc9c291d70391478693391e1058d534e6658c8b067e30eaa68cba7067e2e22a67c27904be3ea2a66c80127a54aa63b792a8a9970d3457054c980c60942a63caa7174e0cf45c454c59fca3bc41fa8ff4a98751fc7fa8fe507e24022a60c067049d52fe73182631ce152ae03194aaa97b39b41308fa6a8cf0ff477351818b2e519c8c085bea7ef1dbc10093f6a9770804a1354b995c2526c57b4e3b84061adc71d54b78f2a01da7cecf7f1a463e72a13c387284e207aa5ac7450ea61c0aa59c6b702b24862a58d00104c63e9aa57c05b00b20cdaa56c30b0df520ee3b682030a611f8e9368250847345bc11c478d8fc620ec3c654ab864a0942a54c3f31cd53fa61fd84149fb33f641f98fe8a7ef4ecc9fb8386a94f00ac73452a984024aa2a52d0010c96400aa4cc2012931522e104948aa9474a0c298547388364654a3954a184125262a4fd17f118d52760f58112a93749944498826a9331dd49968826a92f486c03b54958c8210eaa49c6dd228552463899242a91f04bc238548d8e8a1d4c37d548ba8a214c2a44c23d1c21521e20d9194a90b1adc37454839fbe52061f98feea8ff51fc7f083f71fb551fe1f983fd1fe151f65bf8530a8f7193437488bf114d51e607182c6a8ef21fc454864ca8eb51d47ed83fb1dcd51d620083f31dd144b60ee81e702253cf6884912d07ea3cf2a39c643239a0faaa38c41b2389516e0ad930aa8af19b408d82f4a89f1a2c443544d8236127a9b1d3f326c54f9e90893e6a46b080c91a532185b64c82972c20525c94fc62ff83eca34f1b1c8d3468d8ade1a3271dc7631c75383e2b68e0ea7a307f49e8539b86aa4e6a974c20525d12e2e9fe8b8a9c131674704491d83fa24729e1c033044d4e2601b8226a6ef15c493e4d3d86f234f299ac0dd26694c060d89300a633081498c523d840e48f2296c5170a5936960b68da49b6f09a46db4e1182ca38426bfc03b1afd4db636393f0a63b07ec98e48dd871a2372463c219118d209e3ba8826a623035c10288c9257a03f2944ce85245309ac13c8e70a3eb02748e0c5ed052946ee26783eca34f15942b19167004a0ee42614d738ae200ec6b950a58d9e4dda7cbc59d0b3e1d7a18fc6b7063d38de05680a9231538be3b8861725124e1270ac01d001e043c0664e0d8ea61d34343924e9c1317dc2c0856880c301840f94da58486)) (q (ReplayFast.packedGroup 6 0xb6453e55df855a1a52338c5e1054e19c2471c1af14e519c6338809122a20ce42d8835f06a60574aef82db05ae2d1461688bb0ec6329a45dc5b1290a238c45d82ad101a329c98a8c5cabbf07fc048915128f62fccaf58bdaa8f718841718bd50d6e51ec6bcc61717ed19c604895f9012245442d882e582ea0ce412a8353239208cc52995df146908ce1bc862105b21dac4f98a2f03ee1adc0ac948511c6230c45d82330f6e20040c4818b2a1e04d409d813705ca1e5411587f90faa295c33882230c2e35e444551c982ea286c5138a17239257aab02cbef2bef58145105223a44657da5f7cbef05b60b5c64955fdabd628d2911d22305c657f25f7cbef05c63022afbd5f714e9581652682d914dd580e56f960185ae2adaaffcc1105ae3282af9cae305ae2aea911cc9f05ae303a8a8d5f322a2329416b8c14a2a3454491155f3abe629eaafcc35f02bb57e40ae89d905b2274aafec2db17e157ee104954cabf32b844f282d7157157de51282d914a157ce8a88a54abbf577caf5c6b7265557a6678942d019a05ccae155e1815a0332aedc011003e0332ae8c0912ba13bde77b82ad1df55746af2942d801650b2ae7ca7714fe13fc4fd4a8595120cfc54255cd835a1922ae4cacf067e2afaae2c763194556be019955c81230254048535589fe4d52acec5870c3d476e8ed881aab2f1dcc1c3557f816a57a2aacd2d70579546e9b0881aa9e700ec01b8f7aa9731dbc1c340918122196ca5c54bb824e0542a5cc0910bee10acae88642a05f40bc27154278c2e4a32a06c76d0ede327a995c76f284d472616c820103f62a0a817c4e108be144a048c091205e472403395e4a3930a2c817c3c5012138ee86d864b21b131262ca8e0e85cb01dc016802b1e8d02463a2875b0eb21d34172828b244e10dc21595cb07a20e54ace821d0ad218048e48291067208b421a809101e20954af2835306120bf4624804b265533460298c47805a1e0a622cac9067e2b8261bd51b28192ab62bc8d028fff1dbca5d4781805a1e0411142e58e8a1d6c3ac874d1f2e10dc21586430c0215848e487ff079216c421a80910c421d4c15480bd01960324084810f276e0b9419c82872bea08b43cc81f303522ab457a81812bb6578454a93bb0c9257dc5484af59d6e3b1c1f98eaa955b2ab457a95ce955b2ab4ae295db0ed6238c1a58c2a955b4eec3b8950510f61ef40df95cd2bee238ca4c8b2c85cb1d143ad87590e9a3e5c21b842b0c861804154810f021215848e487ff079216c442f828106160b9242fd0cb21b60fcc85f42e584aa03c40488437086a0aa406580c919a21d4c9db875b0eb21884143806906a60c2497a812f10be129c28782e5297257246248e3b2bde0ab4af583f720a10b9617281cd155a056c0ac8c45188e556461b4cd18ea64edc310815322ca1e6417295c9188640bc6688c9f16c6336c638851b03f61da4acb88c8a05f145c9dd94a12a6e1db462e95af194d1e6603195be85cb0b94af990fd228615eca7942e5a77652843b88aad29464c2c01582e500ee014c028902e85cb1e6411587f70faa0b941118faf055a3e9aa79cec729e6400a995ceb9294a4cacabd802d042a088cafd87d2a6573ae4abf94a498871ad435b8c42955b57849958aaca7770824afc4c49ab9252e462482032775312664f93f718914eeea50876d277630b2a5cd5db152a52e2afdd12320aa42cc1c880a702361dfaafcc1fd04062a2257ac37f15ea546caf055f7955a0cfc54455f59b4a4ee257ac3810696576c57a8aff15a6145c29886b52b5d4cae3b586b7290a51ec461932b2be757c416c8617182557c630b8ca2abdf40e41569056abdb144c287848d09c557ae82982ad2069564628d9590abd3180414f55e7801a4b62a4ec1df29395786af08afcab97152cae5401980320054005824322ca01a2af2c28b05220d4cadf55e38c2e4f2a556cac105b22ab2ae6d5cd168d578657182d91575577e0fd820115220b6454155dd85b22f9aaedcaf715be0b6455b53b7aada4edaaecc597205d575e56f81f7168556ee33d95baabab2c7c97d8b3aab7b087c15440918122575406580c908560d7c3ff95bd0f12190c2b09162abab082c97781eb06be0692ae9c6010551107e20f85a507a102461af80910f12058cadf865d051d57462ce85a70515573e5a28c9f194e53560fe94d4ab9b2ca416c8b68ab97153432153d399224f4c61547ff8ab21ffaadfc75b0e9a1d643a295beab933364a508ca4ab8f17fc1f555c599b2328416c8c10ab871d6c3ac95c1815602a40f955bfa44e094aadec59d0b4e0a3aaddd56b094d56e600e81509b0b0d146c255b78dba44f2adac34b2b6713f4a4d55258b625492ac4c13d0a0a1d9cac455b18696566aa99d15d27d91fbe11682ed0fdd524627c95328fdf0af43f78368923b145ca48891cab5f4fe443c52ad89fe4ab49e84e3b981e305c6018e3b17b5495e4368822937355b44dc405980b205ca6c2c76303ee04f43498d84a36b07f40d69505236a0da254cc4fd1241074e54c81d3027a495a9acc34526b15146a9b86b528a156b63a28753286156ae04b9592812302440b283590f1156a610e8286ab4f0d54ab155a588c21a1aad1c2070a6156861368e7aab3f07ec4648d372af956762ab855d0c8521c628e93010e2621c2a6cc1f729b20e1aacdc13d0402) (q (ReplayFast.packedGroup 6 0x4f5c30582ed0e460ccc3448153062204d40c4547ba2ae28ea8e4c61727d90c7e18f809122a20574338947b25364724b0a8c5d17e606b4a9987bb2c35472616b8b27018a4722a3dc1ff05c61dacb0a95fd018a51eaa99c801101a4ecc1569314aa4f185c8ed89f3147657a4a92d5332629476e16c88c922ae476c4f6431f8122188418f92232bd6057447191512c1a19c4119930913e628eca9282a917fa109cae5552582b20d141498601053e4c5400a88112b7e1ed445f818b2a4a521218fd5eb02ba238c8a88671068a0954a9393a926120c7c4f953098d6e0d1499585b102b20d1498446718ce2581a119d5f9046557fe55e82d715c957962779546ab8b2b7cb0089e2946754e45288a5b14f228cc52082010a3a1adc9fc881b297154e63b795c4aa3f035c06a8bfa9c7b30ac16b8bd89a4357fc53b4c0b807a033255bc70f148124762708c0a85cb141c6514233812238f41728635123a08cc05e87532c42547c19c9617156e10cc56f8c7d19462d0c62d81ff0a3a035c28381ad0e1e4d846904ab785ae0d2c2198ab6aa3f50b4af2806b0c6a547c219953915bd547ea1695e5007a0334035863503fe10cca8f55c38ec64b72a8fc0bd0422570c0a9953918fa2fc45a18c5b0a3a035c1bc81ad2a3e1f32a9cc2d7164a304ca9c8bfaac430b9471e891d086657fab0fc291064a0a2aaf4c50713e538f671e843305c938f648e809114a229dc4f18a791a120d2ca5c88230f8627dc05e8a410a0e17c2172c23305ca02448ac891d244608343a9835f2aa238f4b0b803d02ca570cafa5309a7ee4c249544da59aee369464548e3840207dc4f942e58122454411988e305c94a6eafe82d7182d238e471815c9b4b0b5c60148e383fe02f4a1695e500d64724afe96150ec651ec62e8bf3035a141c06a929a90bf369452542e5812208cc48e9151244657ac0ae91592c1a02f43a982e51c7a0a441449617007a0914afa80af11c60d2caf4885e91c7238c529485f8796217aaf4c5f72ba3109c3214da594ce0b6450f42e582ba0d4ca1695bf2bca00f406680ad00d60d4cb0381590672109cae58bfd05ca4aa45298a1b0c9657ba5fec5f70c3d2476afc891c9567081ca9b491d8466247431a95e92ba2081c5fe876d017a14c443f87a5156601ac1484ab3840e03f46d280d701aa2fac1a58ab2aba30d7c05e8bfd123a18d4af48339040e1db4298887f0f4a369403595d09b4b081c07e8da501ae035455955e9abf257a2b0ec2090a61586602e8568abd308ccaf4891d17fa0244a16852704224eec31a876d017a5794b0b806b007a0334ae1815302e2586450d89f3149227645268a3b06f203740d69234ac3358641a589cf152a57344eb5619a73227a4a8c89ceabd30d7c9dd8bfd0eda14c443c884f0a4e02441088339123a18d4318874d06a65744035803d019a4714af480ab2b86054c979939913b6274c99a89e0aba308ccae8491d923a57e611995f6abd757ac52b4da58eda14c49cc887f03b2547a48ecbfd04660244afc891d1c7a057410191590a4e02f43ad87590ea60a44b0b806b007a57d405580a9042254dc0f9887b10fe054c3de87a5273203f41a581d52c2a13f49f4491dabf202440ae8bfd0a4e08cc10887532c2e369471e91590eda1d3431095e519e201ac01e8025015e02acae1815302e2581435a961913e6286c51d83790762247421e84e3149d58661a59398ac2f0a44144805b2b7d58264598720abf30d4cafc809104662ff40ae95070ce319c41719608abf30d4c048823317fa0574a839606aa4f294cafc8a26aa0f1db4a93950697fb08cc5fe95f7812e5542af9cb4705ae2ca25fec09117fa57cc4f34bfdabee02448a896110ece18d45fe82030a4e08cc05e942d26fa579403594e5a9ca4a12b08cc1905ae32a2afbc203012202f453f8a4509f657344fd5541a2c60692a28c76d28a1533616c89eca7630ecc8524bef826211ba338d611185908ce3388233012e0a1c048859d0ea62fbcb0c92ea97df50b41294a35a2a21db451a820717de585cb0a86b52bfa13fc942887d117e1b84aa0869305b6322a51ac76d2bee1ad451a8a5714964ec44f94a35946a0cfca669516ac330c0c0d1561785c60b5c102961d17b522ee445871b0dc108ce33885b1017a02443a985e122a2057411982a7117607fc8e495fd0ec65854a3d8bf318ba035438781ad0a0e07143dd880d26c24f5c28d82ed237e2fbab0acb452bc70b6c58f547b85b658649e58bdea39307fc17182d70696305c5938be50a0e17c49a394b8917705748a880bd2c1a22ec5298a5711c727cc51d81f72bc522ee0ae80bd2bd645441a5820111760b644fc95b10a0e1ffca5c8a670d6a208cafb87c326b6238c0e248bb944e185c86d4233812217840ae91510b6208cc8e496172bfa1d8c2d8947b05b630b445d8b44a8f751ec5f955fd994e0b6c5fb51c985c60b5c1a58bdb0d6e1ffa119c5e1054e05742d882552c2a47245298233143547262f0815d0b620804b0a91c905b257f2b0ec6b7067e4caab0dc50727d1586616d8d78ac2f0d14b088c36ac270ab43c65607945e28d6b038a349a6b584c69a961586960d14517561394aa279c19e8a36ac230b6c5ea560f94aa573ca4d8a76ac1b1dbc3b58a52ac17241c16c88f8ac130b5c5ed560785b2285aafcd5eb05b254644fc55eb9456) (ReplayFast.packedGroup 6 0x25cac98287045a56fc0339343146913a61af961686d313ec942431b8eda51f428542e583ca07ac05d9162857b17fc20d83e6853f4a6c17195fc84670554119875b0eb20d7c1548601053e55fc05882bd041a07cc0b28799012e0a1a15ec2330552180414f957f28960a4c0aa835f2b7a0244310875306360b941b485d50c6a1fcc3b1882706ea1c3c2748b432a3e2fc463e93150a3a204c40787f1113e0af435b822d1c2238f2274c7630e9a145c48e887913e2139427f84e909c22d024f8c2072509247638787630c421d4c40693f9262a0dac35b82ed25d62cb2413c7630c6a188462a8b3518b62f7c06b81f909fe4a1443c91dd057a08b42f082888bab488cb0a8a2d28d10da60aa80910e9a18841b982d7040a1da41b486350fe617545928be317f64c54387851d101a203c40d88cb113e52e436b872509ca13cc48e45d5804218842ea820509f61c3c28b876913e117563b4820506be1d4c58e84ff250a22144128827067e2f4cab1924f0baa57da3f9cd2117ce57ca1b4c2e305ae488c593931b17c90b9604882e50fe61db45198b4906d23182519c76d05ae2cac5f48369835a0c7e103831e863708cc154829302aa0d7c0488a330c6a0c6c1b489f314a228ec516c1fd262a1fbe27f8767277d0da6119815506be0aa41498a330c6a0c6c04883690c6a18843f78a2d09f6141c4fb4a2d8ed228b44fb8a2514b64c5440a880d0f86215446585f1266628f61fd93ec945b1c3c3b485172bf627c6942887910f622149fc88b3104a1c9436b88268fdf18843a989f1148228f450c938501ba21e444291dd104a0af4413822d067e384451643698ed234844fd95cf148a57ec9df93148637055404886210ea627f41728a7914ae28ac52f8a4703fa06b428b837301ba0c6c40d8827067e28e470887ef25d50c6e310875323ba20343c782bd06d208b418d8e11147128ce04895eb24861c3c91195fb09f628cca138a52a55f1a4c27b9374a48751ec5214a33812208cc0aa915105521804af3957f289628cc28788df14ba16141e6959307492976afb81549467488caf584fb0a2e58343a6862125e61384b0295ed0d6a49949d188790c2e542a4e9cf3307f6449a355c76926024b149f6431f818a13f495741c3818a4f2a0aac1c308660552172d61114fd05560aa831f2c06055418f87f3038618d4a8f8a5d2a7218843a981ff0d56316c5a18c7d06ea06b4387851d296638f41a993610f760b949f446ab83fe547c1b9834b05ae2c945f18bfb035a1c3c28e88c91046206c0ed815917b20d4c9b0431f94ba05543b693bb063e57fc35582d715124c6c56746ab95062abc27f92f125090c7e9dd8a5d0eda145c11981c302aa18d431986310c425264355831f01aa28cc19c834513a65394a898291045a01ac9219537166a21e49fc91dd109e1ad415e95d5167e0a4c1d391bf0552361c30e956aa9cb17840e149d3965a274c6bb4a3383864eec18f86330c6218843a98a3306a656342f0829100d64e640a99565248624bcb0c524381aa1db427f91db818a5392519c3790eda145c5198b35165a1c3c35b92432b4528ce3b68d7710fa22fc4e994850b62541a4e9d2f118350c7e58f831f17bd1aae28b86350c6618c43108753190631845a48bf701ae568c1ba81ad246a21e464b91dd109e1e3c20b815302b20e9c35584c506a646fca75956b045a1874aac47f399460b5c60946ab98620b5c5ee415594ba070c31a80910c421d4c0aa8a5113c6289453c89f71482296c684834b146606b4387851d01ba23241a9951a82ab29740e1863501221d4c3b693bb02aa27644e789d313ae27a44ed80dd0e1e06b427f85170d5654620aac76d0c8a09548ed949913e6286c1758a49147635dc27f83790fe603740d6870f10f245dc3fc9375101a54cc0aa849f27ad4e2ea2582a8a3b7526452b4a5d8122348452e95f32c222f9e9c291db05ae4bc45f351dba5e2317a52ec0911a42070c31a87531452297406e8a4514fe1c3c4fd81ad14aa1dd4ae793bb0a2e583c355d285067234d49b08878863f4bc46bb41c3812205748ed831f01224544119835303864a6c355961527163172398c5050e614e2e048915103fe1d8c5f995e92bf1476628395269aef1d8c8ec46ab86a607fc8ac875306960b5c5938be52b62300c464881b101a4f5c35582ed026a4e2a0e1c35303fe02448a8862105c61dac16d95fd2c2a2f7cac88d770a0a04f40e15591812245443b581ff06a60b8c16d8bdf0c42580428381c3835a56040e182ed0f7646fcac89604ac032f7c0489159046604d435595e9902a141c3e19527835a4fa29c5d1bf066658140a9851b2715476e048815d063e57ac04888e322a258341a991db14a627e45138a43069623249ca95f8a3b702441a988e322a25834a3d952723b60d2c50d95f9101a232caf491c8aa4f53344f951db81220d4ca3d88e322a258341198753035a476c50d95272bf220543e195e9038557e60d6870f06ea18843a993d7262a0bb415791bf066658140a9851b0d6a4862a93c753012208cc8a8835323b65834471947b22b204d409e8a4b0d56203446595270552182caf493ecaa4f02448a8960d0526549a355c75306a656349eb931505da0a4c19883110552091435586a30bee15a28edd47b0e1e238cb0688c923b6207c40d881d05261ed440688b30552))))) (q (q (q (ReplayFast.packedGroup 6 0x116c9345367835a4c549b393e8a80315f4a00537f835a4dfc98a4f999f323e041f88f8aacd703a41285669a32a598c1f5467d8d0219f43af56678d8e1d7c34084c49fbb11dc7ee4ffb88f63feab32cde7232a598e072918aacc321dc13787d70fee0b9aa70d4e105cd597e2d18250a53b1c3c98a915d0e4919de33b86750ebd371606e929c9b8337146e081f2acbb1b0435f8568acb7178c1b08290acb3189c329435d82ca0834362923906ba068418393d8acaf1b3c9a1947106aa5302b2ac6c30df5594e3629488aca30b8c9a755a38ee2568ab27c73d0ca9592e1a587e4ac5b1b0c261446788ce138a80ed64b16ee284416b8ba690bf369442f4f9fac5a407413982671f3d05163138144ac9b16a43af564bac960b8c16c89feac972dbc16d8a04ac931de429b5647a7e60094934805b059959165d48a1305c62f32813c25704d6409ab21c2052bf507c625481f1094559061028388ac7f19e423452bd840a03f495e83869ed33da483d909d090e3d8ab16d06f2c5a3ed2847d07b211e11f47b1563d8c060f9a744ce8d07ee3a22970c74d0e82199a921c7410e961bea1c2c2092485036e06d8e22828b1dcc9708384827f15fc23e811d2809000e0a28003027d58ee2c085550bf247c42f2543da87a088aa4bc0530c9615b413d9496ac7358e43b982e3142a4fb4501563997562e3c3b293eca83f1dc40fe941eac6f0f5431387650c2e13bc386864d115a206442a84cd2c6b075420a563396062c5416c8b08ac63162430f4ac7868e0cec563562f8582586aae5c7710ece329aadbd5cb2b6d57ce2438d6e90cf0b6c43355a78afe57ca9dfc60b277d54e63b6953891c707fc471540d8ed65032ab2c6c92ac955be364956eaa1f0d14a8755558d8e555297dc62d25f553ae36495a6a9831b3ca7554718b5a53029b6c5ff28e12f9e0b5936c88970e4c225440f8a3a103a42bc51d10ad055e0ac8156883f2f9c20f501da03a09647df562d84ba4052b15c34706922bcab14d0f91e5a0fd4890562789a606dab12c5ff07cd588e7dd909304ba406ab10cfbb207a425c7b08695210d586e02d91e8ac33079426f4cc189e213f46604ef59e12097477a4f69ac323da42408f5cac3312142419080ac2f0b4416f8c02abf30d2457c4b83867e2e0a625d5f906760d24625561581c6044ab08d0d904c6408a2d3c5a70499583e615834115bd5746616834115c131060ac815b1881572eae582d105be303a71ec7711c7939f67ff8e7d04ea44e27d0cfa12ba156deadb8ba4ac1b2a9c54e82d9152d4aae955934eac0f053c02454778ee251dc94254d9827a5362b01d601278952460fe813d2921580674882751f8157fea4e8788abfb082ca4e819eabf74aac95f55f999420d0c615553f974a2e1c19f8bc8a97f08240fe8b089fa73f4c73752ab915e4aaa765c48108ea3b0273ece7d1cde09747654fd39cd20ffc7204fa1aa7654fca5f4f6f96e62e7c16c8bb69d4309b43c04e7f85aa0b7c4b14e779eda3dd423d8f6e9ce3047423e92329ccf15cc8a44e639f4239dc7388e6304ce399a73bce7704e6096473f4e779cee3a827d0cfa11f5309f413282711f513e86afc8fa104d23f4aafcc27504b6409aaf9c5770ae24032af6c5730af215fc88251e98b4e093a86ac271188d39de12e8e76a17b165c12e93309d2b47a42be857f21013986730848708fa4352730d0c508fe42f272cc66b0cda3a5272bd5ed1cae396423d8e60abdb57b4243847d1d8157b6759847f1d5157a683c9097090e3d82af3c043092252ea747ce8f04e63992aebc66b0d355756745901b04b63eeaae8ce8b2b9f424c134901a8c9307f4324559185fa5642ae6c2d51561572e64f82d517e156de5e382d916e9251e4a395b7133e0b544b255b785be0b444b9494792ae24fc16c8946ab230cdc1b3557f9d163eec13a9092aac73a7c7e7825b20455346a688bccaab31dc4a0f5537a04643641348e9e95870cfc56155338af215b480055279e8e06047e7551b9ef6060485f5513a1fa542e8a1847b2265541e01c848711694066029805120312fbe3428beea9cb1e7c111547b806e395aa34c57724654efe2bb91ea94bb29749df545983fa57322a2c7730a8a4b029bcd3792665364e0d68d7a98470d146114a33827a364a3ccc79914654efe9dd95d6950b04bc23547858af21e123ccc34b1509145628a879906962b1a9a7c77307154cb67829301a0f20fd484352db918e15fca234c1f835e06b460f52c582361f82955c7730ca54a96a81929ba54a1942921d32d0fc948fe83590930dba425a817c771255533fe09e8cfe9c7b51642954e1183ee4d3a690c2090eea14c444992b898a722bc95f4c21ab6e44e25f3c397072a0f425e9c29901920aa252ed3bb040207ec5474a478262129a355c4ef0d5528d638781ad1469290638681af09e6132a51ad2db0e4d28ce599833d152527c610081fb1525247611e8353012a0a1a413c2c1050d204e424887a8fe74e3428747f1a6fa48fc66747998a2a312a2cecad5067a3082274c1b3205d08ce5808155867a314a048c155012208341198753273508ce119865b02aa0244119859d09d11756ae58bfc8b3b17dc2ce95d08a17117428940918466024432c8a5c812302440aa82330a161d4c1ac958d22b2558c70495f68a170244911809102aa1d4c1af84e90b62) (ReplayFast.packedGroup 6 0x28541718baa837744e4325913a82ff0b7c1708a5682af367445b400583d200146d894190ea2055c26f8e1703c61d2429b8e0500e607b40f7837b0eae0c1418182fd1ad238ac69f84a51b821bfc2be803708ee047412c8dbf280a22ac27984ff1a8e33520abc0051b6250647028ce300e607b40f781e303d20dec1be81571c5619ac18182fd1ad234fc6e0857d006e11fc08e8259044e36fca0288ab0fb205e40bf82291142114c34c870d035e1b6c36b834506962f546988da082af00146d881571ba60dec33d82fb001e5bea002cd6900e6078c0f481ed03de06ec1848dc104b20c541878e2b0afa055c6e98047044a1f4c8b687f9093e001408f823b1c0a165c24a94bb1c3e0f340d241bb837634ac6b48d3f006e055c6e98073042e0a8c6c68da1013a095c156853b00aa01446f483c31a15085e0dd8e2515f20aa20ddcd691a7e00dc0ab8dd300e60a846c682a71b42389412b82ad2aba1f4c8b68dff077e37a20abcd6913e2389401d81570bb236c41878d3f02360a8c6c6807303da07bc0f181e91b42095c1568237062a0c2c6e041579ad245742ec8db11c5600ec2bf89f11c4a01cc0f681ef03c607a41518d8d237a1f4c3fc8157090e34fc1848dc1062a096424f8da1000a575a0abc9f11c4a15fc71585d91b6200ec1518d8d237a1f6c41787d911421eb43e9809d0cda0e34039821719c60dc4a0083f50d3637e43b185fb266e387ca1985970d1a237436a8309110e34fc2f785f302361e5c0a0888f0376055ca7653378b02198430f515d93e238941538d2a8bb3506470283050bb238aa6a3c34b2dc927c66a380bd073a22544f8830f1c55351e2008d2a95f30a84695837d28960fec6fc49f186fa27c46c6944b07e637e24f8cd69007627c42438d3f08f63814a0c8db10aee01cc2f691bd0fa645fc3fc8af9093e001c6a3829495f301cc0f681ef03c607a418a83091b8127c62bb807313e210041f98d2b1bf2010c05780cd01e204346858da100a209843f649f188020e7444a49a181b619da291c523266d0c662f09278839f2c044f88af915c60c6454984ff270a21ec3de89a1039d0c665498b0113e22be418c80e32e06462a4f8c9f1160210ccb804aa98cfe0bea4f8c9f113ce2b8c1028b010ed22a4c4d096fd278d27c621c8afd0632038c8c5829315aa2c0454996fd262a4574b7748538eca214a18ccae3160218dc57e86210c2e0c6455482df13e257ea18cca9313e218dc57e85070c2e0c6456a4acb8a9e187a18cc64115d618dc57e87730a3a18849f688cb11a6235c40693f9115220949eb864d2b2e0c642d883392a462b2ab82c2e32bf55c0e1498a2d15a95c0630b8afcadff12a48dd84a6adfb2c042838a92adf71264b7cc58b0749073e2f88ad4820b30dc57e40ff81fe073c082564f8ed6207c41088bf1152593c37456f786ee05643e556f59ffe121480256f383c607b40cf53f58d22184c390448ba50a122c431887a9af71da40d784f31af54e5e06b93f4a2fb0fcc8be52c1a58206b49cb56f184ca09a437456ef8eca4722b76c0510ae21fb294dd29b24d55bae3628702add30b6c314934b8ee24d2cad14e779cc239da179c11f05e55b9e2b982248bb311ec6b745cd8b9a17642b444c58e961312b72c345184a1a4c61856e3ad9e56f2b70c5770ae215ec8a4479f806646f43cf80c6adbf1604b6ed6d50c3d5b6e2b8857b22815b6685f90d108fa3dc2a65c34929955b5e57e834719495b562aa854d0bc95b4e2ac85510bc95b462ad85530bc95b3e2b085530c3d5b362af85510c3d5b2e8d8915ead934294a3894c0ad8f177c3bb835b0e055b163628332ad870bdc19756c1812e068ab5fd24f0ccd44ce7c990fd08fa44cab5ec201040a278ab5ac0f7292d5116a228dc6abaf0ab4b5a4dbf8afa36fcaeb52598ece4962b5dc11d08fe19ac22956b98b125052b5bc04501995ad604e853a8a7f06cc099453b8a7e14ec29c823984720a5229fc22719ee1f4c29f96b3a2fe0a52997c57304ea371c9978dac99ef33dc11356b189fe07f49ba56afab46224cb2856ad8d4a1a7c2b456ab861e0c2c0d056a9860a46fab4fc1b52d3d59f601e967cad4f02cc1f55369ad2a5a1c2704725a6d21c92986c725261a52e2b52c0c51af555f646888bf2af9567e19f959e9bbf384c23e8ddea3df1b0c8f74d379a6e1b8a9b2c50526ca1cc2b51c5830d595a1e1cc85872d0d5a8602383a4ad3f06cc012569d86c6068ab47d68f19715a6e22b9555273e12fc3a586cb03ca459c2b483e509c54c3e9878386ad334d1c1c3569783ce138ab4ac7150e2e15a2226c57b08995a4e05b83ecab730034adc56918b3e1b1c2b4568f8d2632eab46c0452d015a2ea128d00ad13079426044db8bf217ec26d56878bf615a2b42c51d0a32029c2fa83deacab1de4b2a5683a84a37aab40c0af019959fe2408e18a46312449185297892233e2226c47b073e4a5c28c851b0cd61132b3ec0af0049509628e851b284959ee94b844f8a32146c08e844ea4171b0c905567980a60eb2179c67305e501f603e87888f0700b406680f10f0559de3e98dc6aceb20f4b39c7dd1b8d4d46a829351096959c627f923ca9af1de491b41198232045c08d94d6ac470dec362875ea5ef186c97b519f83fe01c48cf4dd9817237628a9d15304a51bae3759622acdf1b2c261566d8736)) (q (ReplayFast.packedGroup 6 0x236c2f0898912720e5c1ca83d111b617842d885e309ce242421a89bf138210ac4d789c712b20e641cd81fd0a6221f443d88bf11661ba437084111d6e43bc88f910b00a615ec23d87ec88230ce40d684fd06ea0e541cb895321d23aac208917702a605ec3c4891e92a70fcc9f689ca89cf00841ca8013073203c44a989bf09ce41e484383f5019a3c12273c9c712ae25cc2738205131a0d2c19f891f047625fa4c6c4e72656256635786b51371255e07882ab22b1254e07889c70a4e2acc21d887f127e1e944b9843101e20e541cc915526024c62480c6af0d6a55b448048ef8e961d0437f48db872e0e541e888ef11b610c44ab8397072a5b344c990fd212a3b1c80191150afe0b8c02990d491b70e5c1ca83d111de0ce40108013073210cc21b85dd0cc2236c0d180cd029a250628988de91df16c41cb839b131a10cc21b85dd12a623bc4ac82070eda2acca28887d129a22fc6c39485128126362d8895708622664477898d040a5abc2138952933310c421a94a112a5264e30b895c931b2524a0788ee9307498487f8f9508fa44d24b2c23d050d24be6958f9e886326a4218892e91fb081c71e4431a56e23f44b293710862267a4b2c99903fa1d9c28384e712ca2634942887910f6213c3de88b32666260c51e931e91fb4adc4cc81fd0ece141c47e928510f61ef44c98982a6e3139c4b28867085623f295bd2b70866267a95bc4e712ca219c21a88fc89cf139c49789a9256e267c4c1870f0c2e3ba421a8998a56f139c497843913324adc14989a9145a260a8cfc76b233d4a663d2887f2509467e06b862705c216ec94c5129864e0942817c0bd263d3fc63b6852893833fc44e08771138d3fc63b5876d137d3ce6103902e9e4b1dac2dd919e91833ce476780f72139214696588511181139e273899908665b2a273c8fd040e139c272898313521d9c942887b0f7a24bc4c9c0c5263d139eb6580210026033449f898d0c8a0aac1ca839911be19848d793711326139c1ea8f25225259847f85371a6e2260c49781e7254226a41498a2cad9723f4b65899f13521d9430b88fd125e141c06292dd13055b2e0fc892ead6b03148b5493f8c8224fab3bc01b0ab23e7c38186c504a124fe1cb839901da1092479c93f05ba0b44479493f91de0b5c49f5675a25e43e423d913cac8b059c25f518981da4622b1ec54b0aae171cb5f56178c2e38f2a62d475298958461a6834915c957b698a939529bd575e808864b201d533e1718ba48fe71fcc28952558d4e1c027edc67d08dd3c4e0fe84eb24a92d4e27384fd09ea2d4a77cd2f30a1d3ba627f81fd25193b863bc87029ad335a477480351fb535a6019803b1e2534ae69594cf2c21351e268871884c7098c6b483f51dc2095c6a34ee19df209bc77055a789f613d45dd553196de4bec5ce494b929613d44a854ef92aa24f416c8944a9db17dc2fc875ea927078415182c6a8832dd416b8ba4a86754644f5541996f20b5c5d4540781560332813d02705c20b7c4ec540594fa0b7465353c7827a28d29d3c2df14954d9e90885690bfa462a660ccc127422d52815d02b154d4d365ab8c8b198a5464666534185464aea990d6f51e8d49ee2fb85fd25754576353858ca1630b0415450af85ba327a856c50726cd41069b795c7208142ae4fc82d7164d41068ca82c8a0673f7c7fc847d1e8d40ae4f282dd15c1409e4e88a9d05c62a9a7f9d5ed2b4e3f942b68fe29f8b400436e90049f4b524c89f4e2b9f9e16f485f4a7bac8a29ec17082df14a929ee53d82dd194938960f081a09c2f299c70b8bb69c3f4dbc8ca4e1785ba322a702c2e105c62e7a072c37d01ca02dc0f94df99f26121c8a14de99e5611ec79945a98b521b0c1de4ddd899e143a6e0d61717da0b546454dbf9b7e0b4c1688a4a9b7f2fb416e8a1e9b63144c2878da1899e129a6ced3a70a253636274850e84c736347d182631fc536361378257205535a66b4826f04ae40ca6b4cff304c63e9268cc57b1a311d262ae87489a8f098c77748cd919a351c16982d114a5351e51382dd17e534fe17b91be9a63408c156904288cb0e5c1db816b08c90bd633682f488cb130423285689a5709bc8134d0b8c6e024267cc2a3253d338e502833f1401335613585bd8afe16f25f7c27904d6400257cc0e30599085e0d7821693e301742f290d8916f0594a644003a4f6000a455c6cf2a611d462678bee8e930a6c881444980a60e4c8c2877f0892502236dd6cb24cd1b5e1f685f31bb91b5601496b48d33180c26a83ec8ba31744b2e45f39bb24a7c1f445d9816610741f4453b89aa58f224fc2511146017c8c54371880242a41fd90ad06e23dac20190b122e20f24943849b0a9a153c67c90b307960f242f9838f07f6165485790b51f8a3a5c29d866b017259dca20904086e30dc420185d9093d17ce1df90aa8bb3123485843718bb2003c1d285850a9a00741b883fb0a7714ec85945d98bb20fec20185f3093f0dc40188fc5215e08541c9811d093e0efc6e390ab00a607a43e980bf0efd17ce8568315216117661b8855d0a9e0e9400683fb093e14ee1df90ab1f8a42b41f59675081a36f224fc3c921650dc61e58e96862b133c237423b841a05941ac9406846f07e4062932084530cf416c92aa839313cc0e4421783fa13ac297934d099507be19e934083d309d4a77417f82fe) (q (ReplayFast.packedGroup 6 0x25e43b4896125ba182cade413b924e141c4bc400192f2258c49381fb12ce232441088a91036203441187c3103e22fc74c896f0ee62394109821d12c206b49eb93151e0604ec48b835f06aa0d8c49e96d112be25d473f85bb05de0bc435b86e30d261a4411a80010c4a08c46c193f880031f3c3e887ad0fd60a54000809d028206fa11ac5ef0c1a193a09dc96303f6232440f88bf0ee6088410e813b12be22ac1ab835312d225d4941893c8277258c0fd88c91036203498a93d70e1e06b440e88b310461f0c40f88050ee6239410982ef05e20564760813b0a0e071439391b3013a47d48cc87e90d761e2c11a83209d83258c0fd88c910461f0c7604f0392c607ec46488230f86088418881351d83141c92e4967924e25e474c896312de1dcc110821d06720c444b3891706960cf4760897492cf258409a833912c607ec110801f043a00440a6924d12ce257c282833b146a24f430595bd0e0a0a1a74cce99124d3b061cd895e9d33258c0fd896f12f21a243b98961035a1c3c2838725017a5b8a72cc0bd2b79385e27e92529c0b543c9e693d69ba30534188472b83fa13fc4429316859f18ec16747298e561cb439447ef83ee1fbc9eb4db98c82571a6b2c5a3050648aa07dc1ff258603ea6a6c0af25cd34ae32d86630ced33de2bf85711f7d2ace4aa861712b528f636085ae939b0334973803d27c5272e72c8e990ce63b024e3c1fd03f607e452849c583f607e447c49c183fa13f48ed49bf919a40724ddc51309b926e65da8b0d173e54645dd49b59e0641dc200908a9363385c70293a7141126be0c08e8a93531dcc9d6499fa04e40aa4ccc5810c3d1a7e009869f0d4a4f9a4c9c5e306c2263604a8290931315ec1cf497f8eee49e24bbc77728610e163ba838492e71ddc2ef86fc92af18a44ab495d8b621ff24acc7792ad1255e11682ba92a71e3c3dd81be8e171c2c3848888929b1adc19f86e49293426c8be9088928f55f4a7b49439e7a3ca487a83fb1e3924fe3878209255d21c61ba876b10e124e628e8856924b16ec995491f86960804b2849138ede0d2ca6c48718c4e21c2485c203294524266858666920b081c93948f390aa20641ea9635258d215e3168d4c908b582443d47838c4e5c1237bc8bf2769159e0f281a08ac70d94b60455f8ee60b6432a45598c4e51da273d49d034911561ea91ec852f035c42b409f813e17d414b4431a72a4f5a207c57f29d10e6e3628330873300c493a43978a36146422a4009801221141ef4395842a00cc04f9322845708542bc85eb279246f2010d3a3081e43bc1fd8f14803758a437b90ef07f23c52009c22b0042006c0098eea803700841cc8fef07ea006a010c01b07320e6c6b78d5d08e61f5441a802108621e0c1ca8399081e4e8c2bf85630abe0c346a493372d9a1b4c3bb83970c8a171412a826f2ced10c61cd843107ea3cac23e8eda804308ac009c02100261c12218c3990736447c23e8f86881f0fcc2734397a2460e061fa8f2e80370e5483c83951fbe24141cd839521ee0e64877839721d23744218801b04d60dfc1c088f3055624fc4ae89251286252438781ad081e1e344a690291b0e159a00dc395045642fc00d826f079e43ea00dc39b072a43dc1cb90e90456006c2ac88f305560f3c87d8573044a1f4c8b687f91bfe40a46b28db906260bcc85448f3886223cc21b8946920b0e547ef822b012a09541ca839921de0e5c87480210026033478a803304461f5441a83fb21fa5b3432285e121f615cc1d549018b3633da46dcfef07ea3baa37bc3f107fe3c8a2a8c7672559139e2008f2288231b14b63422b872a0e5c1e8822b08223a2c2a88fbb072a41e4017825500361564138825b20d6406c2738db920b91546330891f2129139e1cd908d0ce60e5483c85592da61bdc369909708f622d2208c41108611286a5e82572b4110461cb839507a2157c99b8397072a0f44115841109420b7c4848435137e0e64a50827715e912862d88433086e17744858901120a1db42188349291510461158397072a0f442af84e705ba10c2115c431072e0e541e888db0bc21044250855105c65b341158617138a10d4489422b88220e5c1ca83d10aa20b8c763911521fa014c017807704561f54801857f044d246e1fa91268f0737a41fa8939224d15462af84e7923e4cdc84a44a188221dc41cb839507a2236c2f185b10942139ca81887f115215443268617139915463148627136224fc4bb44e789f62732250c4110ee2128446188810f0512862088771072e0e541e885b109ce1abc39e86b52ada12844da84f52a0621fc454891b0c99128627386af2ada1ad42088771072e0e541e885b107361544373868909421394a8193bd1237185c4dd455191b610c4357956d0d6a158c2a8855f0ab20d2cac9891a89cf10443b884e70f07587421844e7872e0e541e885b108221dc4370868909ce24e41cb839507a2157c1cd8783266e544a49cc39507320e6c877847b223d247e1ca83990f1341e41f9908689cf21fc45484110ee20e5c1ca83d10b621b84273878308220e5c1ca83d111b617842d8864d0c4e1894b668ec7222a43f4029802f0af60ebc8e7839e8f0710441cb83950042004c30a83f307f643a47558f1500a61e0c7ef44e788220e5c1ca83991d6e43bc885908700a615ec3f682e3086110461cb839507a2) (ReplayFast.packedGroup 6 0x518c3ae87590e9e1d1c3aa83a70b5e036c49d85bf11321f744be822519dd25f67119463127616fc44c87dd1c46371c6b6497b87f234bc3308e2328c60fc4322897b0796366c6ad857304de36ac2df497b87e225ec6f683bf1bad25ee3308235126e0e9c1e885890ad20a943348e2328c60e446c882190bea35b468785732792371a49dc56f0ae635f249bc9370aaa15742b09158926f1d1c49a89371276380c1f88de092770ff41fb8dcc926f15342b0855d0792476a49ac5210a4a477c71484031a5d211e36086bf0ea645649f744cd835e0f542038847109e21bc20a8737099924c627d889c925b080498449298ea61d1431e8639121f239c37f4907835e146406b91a308a9240e18596a891ff1af4a9548f9829a5a7247bc4fb2935239e35386a10ad1236616b82dd16e91faea3890a48d23047423e8450846b1a444878691134a24ec3f5823513911a4634888d9046b10a411a48738d120c42348c2350852109c47388730d2226f2439c0010ece081c27d928510fe22a443988fe91cf000447c89070c521d9430b8653114a22cc47b96ef0a0e239a47cc235085a240c27d925311f123fe4cd893691eb100c83f48eb89f6494a439c7650c2e4e023f5c7730002031497447d18d861bfa3bac20702011a4600086291386185cb2189968963185c955438989e64a5218ec457097d08d6000823511ce000425886450c521a4447f88f7121e1d9446c81ad0002037428e8221043a271447c83891046206c69e91dd27f2054c15d86af063a0cdc47a4691800208d625882db046912c64c384b10d222614494898100020b5c70b469191ee12c64c384b10d2225ec48146918fa2081c00080d5096225f410e869125721dd441187a7020601ac97a8cfb0cc224c2348c69112591dd600087751cb24ba23e8c9871386261c4be84b1135624d44cb81ad000218b428e87d110e61da440d87eb27f112c64c3800109620b5c4968997000212c416b8691a6362692258c987000223fc481851d01ba23e416888eb121e23e447381ad03fa00041bc8221043a4e14258887911ea0d4c348878e92f7348447c4873800208744cb89ab0ed24ba4b2080bd1046206c3d3885523ba21cc9998dc507a625ec498825b07921984a62497b843a25ec03589510bc20d4c146499b89fe494c4cd4987886625f64d688d9139224dc4c3870f035a266c483893703f20004316851d06f2088410e87690fa2208c40d8d3d1116054c35787eb066e25f297ac561043a4cdc145528382364a0a67dc00101aa256c4918945018a33ea963d54508a93cf679e819e80c3019403052c38bae172c2b452b7818a46e206dc22d244e168c06d52b581d60092957c35525694a560d792950396537a93fc20724fd055e2be827302ae1a32180c301075d114e08e8452a55b47d40db48f389de189c47952a98ea61d1437e5283842a50f245ec5090a6e077c9c645c589f6585a2e1c5a3043a160c37991a10cee18142b445398b8a14e42e145a58b4a5932431c6e70912218c45e5275812e596a009c01326cd49ce009963ca4d3004c9b945d1802617423a4c0130e91173600985cca49f004cb56521180264da28fdc0132cf947d60099694a3db004cb4d51e180265a428edc0132d7d45de009969ea2cf004cb235165802659728b1c01325f9456600992f6a2ab004caa042e580260b9200cc0130031440e00995f499cb004c6724e0d80263832704c0131c1143d6009936281c3004c07050d580264f9a844c01327711f7e00987dea057004c908502780264bd248cc01312314076009924e9f7f004c8814fa7802647ea7cfc01322c93cf600991629e53004c8b34025802600922b4c0130ad11c8627786270c2e1d9438688f311aa1c8278ed1950be65894b314e9d82b63a72781c68109a211c2774c21d0dd53b0601b8e998cda500273fc221043a0d5c1cd4e2f8b76593a6c1c221043a0d549264d778bba1b0c719496383fa258a4b0c54f12c115460fe855090e3081443849b38ed2590222ac4ef08a9157e314855e8e0b00f4382485190a253ba4d0c0731341262e3ba961c92f304b417d407d82c601f24bac2092d7925be102965088cf05a4b6141b38366119a4b5c7752b9525a600982ab000249a24b3c3772965258e3b3935492c3155cadd473183ee1cc23ffc34b0ffd074e3b681d292bf0d2c954493d89f638ba498d53b2b9d249e0fb8d76922f0cf49fb48f18ede545a472d29f23c1236600088d905ae0b6c4cd48d9ac160002438c2d70715214600082d105aa266a3f5c81b23ba208c1bc80d5040a236418e81da8fa31da4b20931d11cd0ad623985bc83631adc0ac83790a3206c40ed94b3100e0ad4190478b8bc20a2a3c1c82310aa4cca395c4330a1d1a460a9832e8c9f09947d3460d8b7619522f7c1672c5912c6387820906ee145c0d6938509fe21e4a4d880d0f1e0c5c1b6443988e21292178c3490b7626a211ac235126224ec496861705df08143c14235818a07e411a862701ae4e5c42989a4846b26cc90b898a846306b41ba81f90a3a1c3c3b293ed11aa232c42a81db111612c467040018002084ea58821d043e470caed96e282830f54428413b8d6a21c2000c001028204ec21c896a827725e409d892712c625843878213017a17c43e2872a8427249cade860b1dd1050609d8963124e07ec47895db018a)))) (q (q (ReplayFast.packedGroup 6 0x2722115c39104551fae3f588aa87af15bc1eb566783ca02ec7cf563b89f658eab31c46d130559768bb9692aca300746f3564f97560d04618564da51a2eaaac4cbf7163e2fc4ac48ab0970f2a945d2833d170d592e2549647894e134c28756438ede364a742c9971d0958f633b86acac77141c58956359a1e59bc2b456298d9616ba8d3c16b234d58960ad895eac3718dcb0d4ef59dea3b8ab11c1a71d0d587658b8b05067e2c22032c06502ce0ef2b0bc99b025e129a1ebc26907ad582e04988ceaafb55f48aa5609869a0d1c5a355f986f615a499b867f2b2957d6afc8adeabdf1ddc93993e10cce1bf431888e6abb72f2c6908baaab9f3b1c89f900303d24452ae5cb8d17560cfc5e8489d89fa2272831cfbb1d16424c0f490849e073c0c253459f8b3e1b4277ec6c302e50dc677e837120c5570699b92eaa8430564a1093b29c4b07ac71255bd86be0c42addc309033d56b618781a2ab4b00f40d15387a70e466aad0c6090ad1567eaa78286a34f116c25f4be7a34e11945f3450b8a16143aac9cb950e1e2f2aabec043034555b6002875eaad31dac37453bf8af615fc9df9010aa9f168c67d55458cee19f4253413f830204faaa0c3f1224954ee17e8309026554ae3a987450dfd16862d0966eaa2f18248f0518d8292009248ad18d12294e0e3a59516a66b459437d4c5998b24e0c99a8bf698b332749f68c58a66b4cd49c18c82aa2f182499b55138d82094aa81d16512ed528e00294a2a9ef18c492795aca6130054984406180c20ef2a77d26d04a553b633e921c9e671b7479954e9939233eaa6ccd5111bd52f635b959ea9670d4c91354b1821e04240f954a3a66e1d7aa47d48d29170df4164918b00be4f22a31c05f04a1517e473948ca88b09bc998543da2be0f42a18cd8d00494fde4e8833d14014f9e19e8b8ca79b2c645d58aab17a256d45e553c9939209429dcc21106ce0c940f953b5a2be240c93353ad8906121c80544cd89e21332291c5230d9615a29d3c4871e654e8e9f6938318b14bd697a8ca8a72b528453c5379a6f2292a9c0c69312854de6534833f14614c16615930519414dce1e8842924cd4dc65288a2f14aa54244ec536984062762793cf271c8d4d9e8fa95a4a6c7322c578833d187543169b18483090a43129b1d0c1090e438a7b9c4811ee54d56243848521f1434e7b990e308fe434a99bc6cd0d9215a2994d1f522ee1382991c2ab000218fc31d924f2919180e301875ea6330c3c38046f59bf243f2377c6ef0dea1d7a98bc5fd0ad14c2600e8172a60f16f478a5305868a2b7a0cec1e103d6373c0ce5301816203ba97ec00503e54bde8ca8020a5eb30c41a28ae4a5d3152c12851298b5644a294ac22d00e619fc1958d2f0ad149f693383d0a44f50d41e85203845a01cc0f98f9f19f547c60159496a34b4a7c21d51a3884a10ea6e5c03b0afe09bc6e551a184fe4b428c8c19b032633f28a9c19b032607ca881c35328690f5e028859707ad4286a5f9258a107239c9544fdb9c661c042c391649f2f04940124f29a34a4faa789c62d26f53b4e8bb84de9d1f02ec0124c45825205ca082cc37188a041261acc81067a30d272cca2505a22942714d5ef1bfd388e79484be87270e3c1c9908292f7493c4bd4e1b816e02cc3d94e0385be0b545fb4dfda3ea13826fbc18f032a37126fac581282937b69bc93849bcb0dec0b281f29bc31ddc2ef92789baf0d6c9ae48939076224cb254dcf828e052c4b44dcd87c21c5cb4b84249acf359c136826f1da5371667e92e6930f14144c341a1841a059c0d04d9b80c6017c0f94d9184ea16f26c5c4870b7936062bd927c8f2f121c3cb9203131102d605a81f29afb1c3cb584d6d86c21c026b3cfc3214209d47494d5b86a6440a6a8c3eb07d2180c26f4d43878e130a69ed5271cd9036e2bc822480c3036c03045c381b6170a2d2c0db0b4934ae06d8d2a81cb036c0724d2f81b653b2694c0db1fb52aa606d8aa8950b036c5424d0f81b6599a67ec0db2b8119f606d867c8cef036c33b4cfb81b6454a67ac0db2c7533be06d96228f67036c3d94b8b81b63e5a33fc0db0cfd1f7e06d87de825f036c097405781b6015a162c0db0589272606d9226938b036c5c549ad81b647c24d2c0db2341266e06d91908ebf036c3af41f381b607ca4cbc3391b024a2474749878ec6553a392c1ad0e1e1c924c2c1fb2d3249724c0c2d105a629324bec0db0cfa523a4bdd1650dfd24ee02d8283259d24de3ea8935906a0eaa485c1af1e251d762a785e4895b00b412d8df681b7036c2568e1a8eb300d41cf4755850237d23a7c5a10779000e01c80028e8f00cca0045258692359a290c87f0f4a1dd228fc15b1215036e06d85211bf9036e1f88dd7079214846fe83f11bae036c1df8dec81b7036c1e58d0e81b7388c06d85250a3e10ec07881e91ad91486982893481b7036c2928521126e0f9c6fe40db8e8e10dc06d474787e20fdc3ac87471bc20f2433340db87e20fe41c886450eba1d643a787470eaa1984711946312f6155c4be83cb078e34a46cd85af01b6356c152893b1bca08541378d8b0b7e17d44488899110e1f743358de31b9e4ca46a1497d9c4634bc4be93071aa209ec677497d9c46518c4be8cf51aa215cca22497d9c461d643aa897d28be08b42d783bf054a33f46ad8d8b0ae60ab48c0497d9c46) (q (ReplayFast.packedGroup 6 0x3dbe36290888d9b1b349684f219e422a9cba08ba69e43532cb6b4edfa1f63e4424391409d830b84ab04dc19b823dba3a3cec10e8e00cc01b8ede8e8f5114a578541223a1d1c7904ec19f36452476090b69e1b3c341fd90a69db300cc01b8ed8a95f1654a2253b9ae762d128b3d167137d33963a9874d0d0e3392956c36706fa42c412482bf0ebe4ab49dc5167a45a47e404c91670ea652ba3aec5570eb95d2e23a913497032a7c5c0833d173941a65d582d916f53d6e8328f5b08fa41a2428c21310a15a468c4843aab13425c83c8481212153de8fc922d22ce26faa01d4032b6e25aca7b963309f20634a4d8a9ca9ef500cadb896b2d22526cac482d529ed558616f8a50a80737044dc4cf599ea26628c1d1832805097612e907c97df2fbcab05749962a2f3c5e38963172d5d1e58b8bc917a228b45cc5745a0560b32ba1cf0100623d72b48cdc12e860b5416f9691163d5d0ea7b973b05a2141460b527ba4f6187aba0c34b17995cfe1948310ae7b4e3c87a573bac660b4459356919b820b542828bf6acc758cc16a8b1eac37441c2429100a9ef2b845a28ca718ba07dc9e3501789fe2bfa12ed01704ba3eda9f9c2490ad12b2e2ae8acaa45b003c91652698952129c2848470a3ab51c42d688e4a1ab11ccb3140578852015c8ca83cb21aa0082318c437046a18c286ac2a300ad0e06891838121f5236e6b788daa0cf40046b790fa80af0aa402b8777086e0f3c11a861b0c3a3f6c18593348b5f15cc13794e080af419c8e1843708520f2c1e783c723f20aa46f386630cb6015c21b82350c361874b4888cf1f7d015e30e865b0cc6186c21b91f90852379c1e583cf08660f1c11a836706f6429499b875f0b5e1a0c19b81e503be05a402b90d4a0cf10dc21483cb079e10cc1e391f9248e4ff4b0d805b0132003c1548de70c36198c30e8d9520ce48ac2ab8367119e50ecb1e84732199419e331875f214a4354383860b265a006c272851308e64334afa8bef25164f3277fd0671dfe0fd483250d586163c0cb7e4fbfa3aa42fa675c02d19d51a7e109869e8027084c0094229840208a26cac7431b2918ce31994f68f2f00e43cb494d8ede25326e6d3f324d11d262a6874892c315744b04715842643522e8c2131f7d096612c85d08c7318e46e641b38e2a06caac6c4cf091a15341f6801d0a9e11baa0fc08f010e025411a8024939308b44e453bd8b561d7a0d8c713036108c606b823080130e44004536583ee4d921cac391072924e61bc89388a8f1dac9de44498a8e1122114c629045104661bb8118a54f1dac95353f58ed64fd28c0c4fd283d33d62fb8cf484d309a48c05089ab1a4222839cf5b20ca3ed4af99072ae7300f48fc80cc8b5f187421b823522b240742d75737ac762f2ab82d7050a022d9a5aacb5b2e0a2d52b9aca952d8e13f427d834716315cce1a68a54a3f300348fc5731a1f243fc2428f7aae5f33f406655a1886e08d4ad045258a4a30941a18c8cad8b373c71256af9b7e2e7c50482d716e525e64bc83108cf719ecb574df186ae5b12179cd571be20bca42bcca319421d8c42b572d994614046445725866656347cf55f5abea5c925dccbb9279954f6a9e8ec49027138c270848d0a25101620288132509215e52e885715bd5cae414839e90af32445f88ca118b631f45a18ca30d6a056c1bc8856a78f140c9e352d98aaa4b62b94c50f00351196a4d8464ae0709ac7454bb9ac762ee4a4d8b8f28b22c225dcd63b17922c4c5d28b952c8606b4b814aa197722e7c1a58aa0abeb57d41a3834d19415c9e9e697252c7614a494588790e1e213c5c8933316d95c965d28bc906962a92b91cec3212209ec89c5593ab264c3ab23d6470a255c864e99142a61b1d8c9865163ab1a458ab8fd12f227244f47ff866b02ad5c768488f0507f2421ab8dc4e3091a37f2b8cc5e105215c5e33e84c0ae2b0d2c982c33f1599145628a9304a19b3f3c6b790be97072ee45c18b9e9aab0fcc8664d4facba07ca096c12d03e5097e8ca82a884b301cc12c825f1a9d243e97b82a88ba3355403945c78b8e197c30d85d1121d5c4e3bb86fcae23186c7ed570f968e0d0c596570d9d361004751570b82ce4d0c3ab9634ae132e3c5be833f17315c1e9878ba4ac9f593c57253e7a7ce2aaab82c5030a0e3322b81d70329be07ec2839348a61f1da49875703964a0b4458948578e1e215ab80ceeb07f63fba626cc4d125a3372b7ec51300355bd68fa8686adcb167c3af56d3a2723ffc88881e91d85568680e95a09df32b94567876727d91926b258ef9095111963248b088047008c23256cd84165274add4f039e0612a2b65c51309a2129a318c7770c615b1e27d84fd16915b0e30289ad800a26b2945c7672516552a318c6310ccd21163b3884525095afe27d84f5191d3e9e7d39120ad7b0bb49eb56b18222042c0f945238a461d7a939c77724e55abe33c8132a30f082c8c356ad8c6e169a6cac21d0e964cdc4e24d559b2a095c6aa40b7816e0fa2b4bd69720d55aa62e98568ad3f3b0c7ff826d2121575625095d4ad3709ec1378e6cad3357a47dd8d6f20f15a5e74f826d1f9d5a560fd838aad2700144d252f983ee4be242bc1ad10ad545e3a59516a8bf052c0a380248c6318c4319945ead2357e499b85aeacfb09c412c8e7aa10718c43199082acef08b412689c980e6) (ReplayFast.packedGroup 6 0x10c3048b910ebe3be40f8d1f52e6a143c0f88fa69723010c46784672bea10dcb6b8207046a1abc36493370e922e44550921d2b4e498492594189723233c02184372dae5d0c00695f5040e0f4c78586892e6a4f349ba87670e6e1c3c9bd8b90ae8710dc11a974185424e0a304d0951d1641e47dd8f61203215dc681429d819a02bc14e8608a86710dcab18429079242fc86d91d39f9e55dc2de83f307fa432c86b91df1a9a133cb6c4697941e2814a198a14897310dc11a816f2c1a18dc34b87430972474a34bc16f0d2e457c844c637271e4222b27c06722c5474e8e990a502de0a6c24f4697a14a1a5a844d089003a43d2a8bc6371b99049e28694ed137501a60b3970b268659140349517024e0a7401251d38ad2478433e84bc9337474c11340ef81de266a85bc017036d070eb2781c3216d5cee2c283a4ae730fc4845497d894e49a4a9a897cae53107c2d283d0ae4f01941e8566f82ce4294b378250ac6b189c2e241ed843e58d447341e383c607b40d25703878a468a947c1e1251d338e6718a1292171dc44855697acbe193ab17cd6f1d35582e7328d6f1d0d26be83589af1ec1558eb4b960b2d2e09dcb174fa981d64b3a327c64f2ac539ee2c2924884cb09947d48e7a8d3b060475542678d3a4dca132c26704ca3b12b75c3f322415b5e4e88a130696281224fc5a3093d5ac67de82711d1916963af85a50da106de00a81b71b3559f699b8330acc756544514075805e01d2b1ac6010c0a2692b0dd0a52c3558ce03881ff233d1a761e891bf22bd1a5ea6484c28a7b1a7429e8696a31b053c8c6562f9d1609c47dd464facfa193a8c0c6292301586e8af94c92c5958368d8915f097a12fc2d594c8ac175c0c736416fad92092ca38824d02de59ba327c64f1cd957369a7838b281a3362167cdd9059d53de7bd8f8d08ea3e3a825d04b1fc5532e14d9336a88b34bc4cc5431a2ee02da8a4cff91e8e11fc80250f18afa4522167c55524560b3a475cbbb173e23ac5da504ba20e43c482586951efd50be3a391bc9e0f12a478384a6a7cf45dc27153c98d5212a299cc2a12575459e3a99382803f007c0869338825b58348b38ab905a22b82094c12902594ee62de8fb4a6735ce400f53138ef25baa8b3c2df2b99451e13785bca137180c1f34f9da376157418a4f0da0f23d8424190909e17129c25496ff099e50ba783c4d308e107c628781f0936b180c1f648f5936a3c0447a907a936b26d41fe83ff1e1526d684d84011e0d06360c689b482233e74088961a9b43368425446038bfe180a77cd5c727cd3b6602096fa9daf5d0c01c80351dad348e19c870080b7016cb178a4799de4f22092c125148d33e62548c598a16129a5d4c37b0d8a34ba00fc3cb003d195e32b963495f34254566d08707f63c124a0cb8f05b22db23a3c03b1db104467ce8d230906451a044c73726250206697861e80af0f1c8d1401f8222015c00f808901020f1c1e787fd0e8e10d421582a9232a25023a3c7010d4252d492a8851137e0aa414d916511ce1c0c51e8779214e144cabb8bef273a569c5c341c3868e0cec5664089803e0224085c42b121d0226040801f0222015c1e7957729ba3c8432581c28103447400fc11100ae1d1c1e78435003e49543fe94152df9007e3a3842b086a0f3c00f80570c16044404083d30bf6465430f8a5d00ba3c84afa87712e6a4a1443d88b317de2be4b9394f90c424aea040c747021610d400f805710a2020404482a31752582c1bd96672d6245dcb944ba982223efa57cd5f514ba09e49e6925927da1b745cc401f8e8e182c0888057265a17ec1e784350856379c00f8da71596187cb438a5d24aa48fc8358f212bea5cd471e92530c4e32023a3c05723f22be44df874700ae2be44df83c7079e04448c4843b175252d49078779054633bca454ba995f2015c30581111f7e070e53d899f069a070a57cc05702220f3c99691f91bce17ec11a8da715960a8c30f9687253e495491f92d1125e2be45e641c3933e238c53d8f210ed60d2c0bf8a05171e070c5844af997a22c5c4a1ca13242e2ea23a3ccf91bcd06369dc93391e1504461848111031a015c9f983cf22ba0f1c1ab86d306160bf41548af9086a10ac8ca88df298a250c28984730e8d2be6a468851078e1b4c8fc89bf29ee0a6c01393350ef210ec8c4936f1b625bfc91589b10b1e4944a2293208e8f35bc3a38ed91d323c320c6c30900ae0444185860b27e621441ab833900d6369c91583cf248652348b38089010210d4085842b15f256dc151896b14ba238427e949b250a21e443d884f1166316477c818d280636c42548dc0a80745dc27080bb2861459e02b9167137d4f9e441875ea7730fcc9f352ad8ef210ea916cb2f167a2a345ab82291645459ea468da7054648ac16448e1a772598c16f963282234fcc8b38089085610d4487860b021604441b3805710a20dec19c806b06160c24151922d1bce4a8c6d888e109520c941639402a45b042c1bd96672d62591c00d516780ae4fcc42883c706ce47e491689bf079e459ca6582a905360c2c2c69337255a558621392f6a55b26fc428843b0efa4ab49b75167807e0bfc8b354cb937e4294a658cf90875532e1858acb24d226c490e8982846f1dac11b53f386160c24b4c53e787f63c0288ed0791e0a100484a50b7a7ce593a853c29b27e5))) (q (ReplayFast.packedGroup 6 0x1f4c8bf809ea6eb0e9c6704ef39de63f9a93ec42724f94b4ea38824b0b4e017c21252b58496228c9364a9381ce1092210cb0109fe2a4a19bcd9d08410be617c8336a4af50343b3877119bd039e07392b485ff0bfc4b04cd39aaa43e211bcb13141e2f1c5ba82371791313e172819e9887310c62786bd19a50eee1dd9628a20f11a490e96512a19171e43085c694b31a046a34229818a27745258a67146208a450f41459496299c0a28a589fef369ca0a8fa689a7369c288824f09a613441624e8f887610861da842108323a3a779cff71de527d65ab8b3d13ea0bbc5a54ffdadb615f42b991069d67323c6668cb305de29aa5b0ceb31ffa2d8285dc67d24413fee92b93de9fbb140c2808b189d9742ecb3a4b619fba3f9a276c5010a0613b45b04eb3a0163fec7f04ea99d963aa423b8eb2a1774b4c24090baa5a75d2c87f51b7a36e4d3a32bc22d22be01cc26187430cad49862dd8650a49716ec8d4520189da140c5af5007a20235bc80351e1a4da092a79cc6291e713ff624084751ff9474e06280fe90a7189c42951b7915e194204fd0ef2092027c78a519b91b63f7a3acd6db0eb143de1b1801e9fef0fd47fb50bd91b6419c81490bd1fbd1d5e3a587530eae148a867ceeb1fbe0fd47f750c586aa007a20ec37d087610748c450bb88ee43da6aacd6f1dd60ffc7ff4d4f9a7e0fd47c38487224d10762fd841d1a9d22ee9008eb108063912034cd5500d210dc11a9711117541be21b8b0d14122ed45dd931b17253e9e8fa84e296672cccb0e4b838a4a2e0a556cb09018a2812034c43320de3e9c45d80691aaa0a3c21b82350c36187455695cb2a7e1d9c671961d018a52fc305963b25ba5c227d3d06f1aaa0a3c7d38437157e1a5a837cd551cc52cceb87834906762cca80aca5709fe27ca7d3c2a711753dd66448c39067e331a7b9c0c528b13db63b6947d0eda1b82556d33725a502d60298aac816302c405a4c3d868a306a55fd1b71e211e663b1952883c7078cb6b473b987a0cf46464659868a0d2c612426981ee3ab2034c06904d210dc11a971100d21e622e3c41d03e50d062e383470682306a2e3cacf06762afa198d3f7140901a61348437046a171c13485df00d10be60f596072ccd09a67b68437046a09a432c828f119e186c30e933706620be480e846729820dec73186630e761d7a7b6c6590f31197e2008eac8cb309a421b8235050e233c03485c90ba6196432f861b22b257e499b94a30d064e1a789cd3f01ee3aee72d84871d9134fe9d38eda99ef3aac07b8f1484d319146aa8cf71a7e09a267bd5370c8a33da134ce9f204642fc86c8d3104d133de832901520de3ed467b952c9aef283c4f58a1512c6280a6aac661117534fe15188bb850e01a2438d0c51eda3dcc7ba4799851e01a23c1c799165a2a241a28b46883f107c45d8a0f17922dd45d78ba52a721e0c43848bb92621d9c5028b6f1e262e7236bd459173118260f596668ae3258c5bd42698ae209a220fcbcb070a2eaa133c2671f4e0ff46aa4267a18643841f890ce84cb081c0fe89ce80d30994034843307a210a49b9926d04ce51c48af85ad0db635dc19586850c6e34fc87a800d083e1824afa8e850dae2a84ad3830322be05c43f98f8f21f2121c9da913c8daf4b8421b823526b63aec36b90a72b41107e0a581a284cb107c0d1813500d24f849698e33086e10cc304814d04ca54fc671961d040e569c29580c510f61ef40e3441f886601a49f08e33086e0f4421483a71cc6182446794c1066a07ac0b6919b083e5b5cafa8667040e1d84298887910fe213c3d29531117641e484a84012175182621484370c114306502949b141d42ee3ba93d501aa2dc2844cb0d173e22745da4fa7a1820fdc85d4f0b84225cba45dc8bb0696506277cd3b920c901a621980688b4316842b491e12e2d2e46062964295432a84b158adb069a323225cc67d08d107c633b96a283c7078c1a3973283c727641a489e680d307c40d1814b029a5cec2e98068824f18dcb9e406983e2068c0a580690b46078c25c814d028e4a3c9038437024e53ac9108b91049e10a400a80cd0a265362093c5a3086e597c1268429002a18dc950866529da4654066812729b12e4621b8235214e4a82034c5dd03e2068c0a5814d2e761974034864f03e2068c0a681350a262e44181924c97235874a9f95cb09fe535405e939c80d32e440f881a3029a051c0a5928f2336078c21b8235217e41ac86e805d2d5e120423d90d721a21994a76867d062a0f140344b91ab5a07c62ee81f091772a7416b8a968e770c0c18288ba8c1342fc86d956323a507c6a1988cf2ac610a41e483c50cba1994852860903e2243c21b9681119e17242e9873a917743547818aa08e7710dc11a9741086e4224a16824e83e3243cafa84372dae081c28b88cf000a16c402181f1238a180c357832b06224f34b9a86890ece552c9ba925910fa21e439b873b0e1e22fc45d8b9883e3010c00592cf001e00142e485d3086e08d40f886c9214e4e0a3c4c78921291826a1988cf078a4294332865d079210a4304890f119e57d42e485d3086e08d423395172bf25a045c88ef906060cc277cc4370e960a725c8c467000a10dc11a974103e307c43af4609879210a4487800d2866233c23383c5214a199432e83c90852558cafa80050b92174c2d88437046a) (q (ReplayFast.packedGroup 6 0x7c13f80950612106c213864305562a1412a8d4e9ba745fc8b688c7208a37fc8094d4fa19e53cc11293830fa6353c8b694f4883710ec20d843b0c8239d2114c065045225f61b090f68453369c032809504520664042809705460d54185825121125a62114c30b00ca007c1a9830904fe09548cf809500d6182c19c82a705460b241149699095211cc565915102ba19c49d49223084e14cc29a85092546236c6e9897d09564dea114d19d2bd2321c114922ca33b454414f885f0d261d8c8a8815d0ce2238c35b8159233940868108a6aa11f45dc7d34ead811e507c6dcc29918512a168e68db88a1b14345428b53211e3ab2945c23519e247ea04ac095235f024c00f519f878e019276eca5d0c1613949459706853f0a7caf54cf581ee3b0a2cfd6611d89019676e8435061601942cf85e319e9167e15380652dbe0a0411a8581133250543a4859f061212a48cf885f235d467e6a797308b3f3b7429980650546167c1e2830900ca5b7c151828104aa0d4cb4c8581282a4dec255919ea6f7236c9bd459f8b025054b6f828104aa0f1418495e9000a0d4c2cf84ab1a9e4dee81490492c2643a2810d30f14953a4e7e1902104b63a4a990c1e10a6d116e87c845b1ffd467e002859ea1130b244df4edd854e3b7266bc4f119ad167e565859f2889412e4f982e116893c4e16e82df1e2629cc1c48a7c9e270b7416f89f89dbb3b7467ac065000a33d276ec30b00ca178c032830906a61604a0a96fd133217e42c0941515961df4324859f000a34ba756cdc1235d39d6048932c9c3f387ca254dc99d96001485d4d679ace403c6e48e749c7b50f47d04c6f80e2467a631d4711f4130be39b8e3c985325a41634b0f858243d256ec23f0049241e5408b1307622c3a0dac1b51ec523465e88bc909fe2c5a389c27b04de39ba2b8c3b1152914a6170929a8a432db411b85711605134e0628b02858b1484294409f9d5a35bc7374065858a027c6d3820d07a2109c03295ba89772c5c0628a12813f0c2c04f4315a10a424c9978e8a813f0b1421a82a3058a027c184828b26f60b1c16493b503d61d4cac8409fa1120c24b4c809f05460a9c1628309253e0aac6d394ab045a01cc1e8926d24fa457c36d9129062a11cc254935b01024a8c2b584bb11b6412c265c27b04de39a225dced527050c564d883151155116e7c795f322790c56299853509a506d672e80f71db9027e84483092d320a8c11f82a7058a0ce41b0830905fa4f242b5854d24fa0f44024929f047a095411680732d9e182c0da8473094e12a422b843d097659b42728535254607cc0d4809f039e244c4718c6f261e295462f8c2f1902326c5a3837502b2241a04fc09f062a1d8c38793ed11a2235446b880510322094265845b15ba4ecc614445b9a1252e218ac337052e329c52b8b49193a320c38980d702810a5e48b8c5105c628e20dac3d1074e49f4024929f047a08fc1168acb2d9e182c0da83d31bce5994b2e82bd013600748ad87530c421d3463183150a6e07d414b8fd31d661e7c29f8159122e116c2838b3c8f3f2bc44ee82e315b50a5eb98879f039e244c2808f1314aa317c6178c81168e0dd40d68159052d3c4e464930f10461c3c42a841318cd244e66f8ca905c629fa3cfc79f0a021a4c89e479f866e4c8469f8f1307fe1e7c4898a5698c7260c26f84c11fa63acc272815308b614fe5348c8d05c6332a22dc7630d6e0c84403880310aa22cc20993ed18c506d693e8049036a116c0b5853f2771116e01290f512d202ec3a99688836b012422d802512d211bc0da80baa7930a9c18480491596369c162941517fa004c87a81e703d654ec22dd27d08b6118c9dcc51100354cd63bc9334a76b1de41ab9243291d02062998080a74f201c426840aa70748049c18fdf21fe412434a90eea70716f41cf8fef293e3eba900cf470b7a3dea8e6d1952399376694f8dd9231111d6847908d08ea41e2881c02f00723942162c2a30589422666083d09fa7309451882e318753c067db907d04ea3a1a687c22d00e6155ca808d0e9dc72b2c6d385872d0e2ff42124d33a0f216f47dd42c5854e0b12660d10328e12d4e5a99201198133fe6e380531a6531366268afa9987488c0ae91512a1219c2655c26f04f63f4a643cee30b7a3c02531c23d05150cde57689e915ca0bbc57f43279956298c64382ef19850b169c18337058a0c2419c851306160d84a468cff06c20c9a67fcfa1059242246e095b7025a33fc4705383858a0c246a98513217b22ac6d7c51316aa334a455d7311a7e0ffc7c7935522790b1618482c505165b3ca598049051608fc18584a9094e143c6ce8db12d9625a4a0142c588e60cdc1848ed5058a22ac369830b279236c485e48f791ee564a455cfa10c160d9c17e830b11560f44b4c97491b4e4f3447295b711c2258c4a042c5858a0c9e1ab943c858b0c2418584a70952012419b8daf2d9e1df41b38325064e34bc52c82c51b3a143c6d880e124da500a162c77d04220b149bdc9bf2d310b16b2582c4866f0d7c19b830925aa4bb41858355287a3e84163937b137e57a219bc30900924b5497692092d9e0c2c8f384a707a20cdc21d537b97762ed45db8a09173e59c458650898a2656248445323a64642664b4918a9f7b3ef484c82751d19469607092eca33758548d2409fa33635fc7fe8d6f044e) (ReplayFast.packedGroup 6 0x8861108f96937b087c98b49b7846a10dc4de4955846a10dc4db4345846a10dc4aa41b1868a06c25f3c54f17cd0c061c783008463189c1184fe3a3ea5c6a7e9c21d24053e7e11092949ebf161c9084c4b989654fa79cc6230c4a221a78bcd4305223c4e1e284c298470d2c6114ef5a66e1822134c2691e2d0186b7980608c1318241994ef3846a3824b814ed7a60e433a030d20907a24f8c03042658406099275fc23d298137a66f488da9237246c7794de99bd211ec1fa911e923716f448d8de88d93155c36495949d6725a4754d02b23153a3e9c782470ea6458a740c2db147539d6046808500491d5e3a187568a433b2c6d74237846e35dcba48f390a41335e9038cd69bff3f745aa4db7878a109254bca9716f20d2c5b74d2f89fa5ad267ac69314f52d6674292490c9d17f6103954c866b0cd49ae952326d61d2c3a985fd0bb6528a597cb2f16b20cfc59e4b6196c235fc11187db0f3601e47548ebe99af08d474783d095bb0a6456e4c9d87a2109c1de4b519a6a03143c14b4bae4e069209dcb3516822cec59f813b16892cde3b5864c961f0d241a18a2e95270f2c94381a2950b49040d1808d05c9251e1228288866b4d7411e8299050e0cd40478f9e9003141c66b43b7876e12f2368c1f9018a4852355c801128e2d2222fc9f314a6293c96f8a4888730b8caf141c980ca0f240e4808112fa01941df86d3062b0c547dd41c980ca1624040823506c20d5c4df81b78c3e369c56587492cd6004a040c06507961aac0db830900ca16241aa861f1596369c5fe96df0bf20724b5c82350b124824b8d92d52de65ae42c4825d041a4f8c0cf86d102c2020421c43ed803a04cc22f83ec9233457c8c492d290070f2c1e4828a8d570d7c0db4389871e014c9414325887a0e220dbc1b7079201920dbc1b706ce0c4c00f8309064a0a9c17e8ed509173eec8498e8b04ea122a192c065036e0d9c0e483a30b12187c2fe85f90bce369c5fe96b906f6007c1848235067226fc164918b271e4a7c8948323064a079c48c843b2e3604cc040843d054e1aac789904b2e4620062788507193906de03281b707960a2a245d0971ec23eec962905c836f0d4c153848b03922004a1a8065074608b418485890c165ae46d38253036e129421e971d046a0a7c8a8815d0ce21d8c9d98917100e200c43688b3279e58148f693a30a0e251e2778b40836f005c11680730a1214d40db448b86a607240328801074616246d38bfd2d72094c00b848a900301942c4823510021d2430f4801900201942c482ab06120a8c94f8bfd2cca5882400c23f048209fc12a82a703920c2411a80650b120a8c565861f17fa5ae400985e70d5707ac0f382ab08e60e8c87a81152a761234b3688e50d563b5440089470fd245fc3d687d304463d1ca058eea928f0a54463809d1e45200674090551df63ebc82780f703d11d6e7f783f91dd51aae1558337a27a3ffc7c790530d2a44820e4c33706aa07222eac20d033d072619b81c900ca16241d28041001e002c18482352d72187c6d38acb0bf209443a489bf02ea4824193846f243a204c2b5c20d27c50c9e1938fba866f07240328589074a0104013800b1b4e0cdc1278fa1137e0d9c1898fbb04461f4c8b6850da036424c6db8e8a866f072403285890612187c1b383a5001608d43a49129066d13b60bf9405179d0cde2c4861f0bfa0aacb5c96210b12187c1bd8d2f0efa369c565801303ce17f494f89b10b12187c2fc8acb2d720dec040829709c2441c27641c986be0722193cf61212e21748464297877e42920e4c0650b120e94020828b045a002c184833906a6369c12993570b12187c2fe8da71596004c0f581e103ce4a7c15596b9074a01040078235073a182c1df919b039211bc90e8dfd098613943579621052e1e7c7e98eb311c60564190880710024e9c3db881b0316232407b8a4a852f0a5c1938947039e04f44fd8b4716d20bbc5a843279cb63e447ca8f831e8e1a4c997429792260cdc47182971692143461841c9846a182c7fb85110a6e1d84b8e851109da0c9c3cf8eb30e1a238c2b584f3039233d4810456b967a2d2c3558b3689db13b427b450d827a508227bcf8f227a11fc897448b846a0efc549843a883b08fc587441b89ee122a161c23f21e909761df91a2828743d4129406582861604032828512fa5b72114cffd2db63f9c2b78fe2828b00140974143845217dc3ad874d0e8a1d4c0328095233e369c565959d028605142ea91a104ba06640c9819b012e02349a19237095226fca3984232a1a07cca03850c84bb01940a282290286007c12a85f72b3a523404895891a6505160a182290e8a019404a8235233e05140c9819b010a023491b841c828b08a40a18065012a007c13f86410e8a10eca498536828708a42fb959d291a08a42fb959d1b4e019420d81990326066c04b81450c86050c5429472828b1d6c21384232c8e07ca0a1d19f00ca106c11487532686023404b80850336064c0cc8bfd0ad617dcace8acb0eb6025411a82ab083a2a140a184a724d233c409782c32d32098c6a74143854e019404a82290bee56745fe841b0332025c046919f150a1904155856b0c160ce41518c29022a353c1318ef504ba57a476b839f028a20c47af80c502852a163a68745218a271220dc2a700ca467c11485f71b4e56745fe856b0546)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236c1348f2103c633dc24c849311825c7426d82e30d5509a68658f11157e42fc1fc849904c70efcb694231836a0964153860b04c6109c1348701119e078c7908e85046233dc17c923f09763c1217cc1e31e4229ec4cf817f05c63f143b588e316122e3c9e38d6e852f141c51a42319d0a0efc14b82f902fe0b8c5848b8f173a2e84283823085f348fc18a4269836a3a1412c8701054e369c02e8e9f21ba27c455f8fcf0c3e15bc6e38a1111da28544748a130bce1f4c2d9944e84c706d43808e85046f0964151860b08764a7c4df823684b306d412c83050c36187411a82632b8210cc18786890546182c0d183cb18b23f6c8f0892f04d211cc7ee8513283a4312134c269219a58ecae54269a19a312c85095ca84c706d400f8e8504b21a2430d861d054e182c11a86630cb610cc52e8d2b1fb60e749e6963b0e5209a446a88d7119e2134412840b11922ab212cc263086609640a6851328ba06d430d861d046a0c0cae0814702960a8c331865b21320be41e393fb2e1624bc6e4906e85f3098c12c814b0546051c32d90990cc610cc0a6851328ba06d430d861d046a0c0cae08175054e3a1403488eb045a092cb3b807300961a045b04259836a0c441318433046a186c30e82a70546198c32d81a307960f1c62c970b21aa096483791e7024a258428796cb29460bea12cc31121aa09644978d9523c21d7c17b8f031b5d098e0da801f1d0a08d4825861b0c3a0a9c30586630cb610cc9e6963b04c609a652e801f046a528c3838d77251a57d455f4263803e233c55f90c0836b122c330830b036907260428f3c836b07241858235211e06d2126c801066d06d6214865b0cc60be4219861b054e0a8c1848355036a021404683cb049a479c13196692df9098eb4c88ab2d5d09360358339046a13942878db12d96522c4e294032d32033c13190c128325104a9c94a113822c220dac2f906aa0c2433184330c3a0ce415382a325aa5bcc95081b5049a09a220fcba52a3e51041bdc0c525c909a634b88c121765cda126cfa11f3e59dc12684a509b209a2193c37b09fa141c53c4269ad3e169c3ad971d07f209b475b41b58cb60be433183090c160a9c1aa82a325aa4a840da84290866191419c84e50a1e144c24683a3064e0f4c29d96771f42430420f826928323fc4a204327a41205d411a8c4f102607d438383270b3e2e949878bca8b3f5284b2643278b4a167c19345a58b4a4e5452b45a5a51a4c3c52841b5ade610cc1e885a523ce06d22d2c50f0a2636c40cb96cb0c921692483d17103910be617c848b8616072217cc23505f20c2c847437b93ee13ec4fe42f98cc210cc1bd830b05fa0c24655836705f2007c1538ed506260efc5ad848b120e5b4a1bdc43306160bf41848cab06ce0be419c837a91a327444f58a13140a56d4507437b86f60c4c30d86450b12007c15382a30c1608d4331865b052e528c252843d0cfa456438c91fd09b23834b8e88d1120e35da706d7231daa122c85d859f1cb132ae6558ddc8b3f0b4c2cf4cab86ce0be419c82fd093212342c482351c1a10cc28791b1286e1394189861b054e0a8c30586630852528c38391f523fa32ac76e93cc9957007c76a8a5d003e122c8d191a1251a4c3c28e8c7c85f3019400f82a7054608d418482fd0616012417c8637254242640f381eb0266423c1518065238618dc1be836704924564331867c85f30be4185830900ca0a9c3058ddd0cc2007c21981b591d604447b48cab036923ae5aa96af1f7a23aa6eec4330a250be61858065046a423c1858309095208d4032861d0c360d9c99b830b05fa0be42ab84330a150be611a80650c3a186c1b3933705fa007c15382a322b210cc8e68ddd22520be28e6c30b0612129a8d1cf7305a2526c6094f739692295c6308f731945468652e928d261e215a8cfd553074946761488289010e272412946098d8a18222e7c5cf23370904144512f8d424b0a0dbcacb1b4e26f411a81b7253e4c4c21d4ee387920f2c14843b585120f3c14340eb81d60ed47714d2b80d208b403991291a564562894c5c9220f16b41e850f78bc24dcc14550c5a12244e489790f91f1e3ffc23e9146a1775284b634ef5ac763bd458c4db5800a58f22cfc5a71b6a0b742cf8e6c9f3f457c125943907a1200640093a116ce13bc5af4eefa82e0914ab54c59ad8a4a820cbcc590a2506460cb804303225cba67bccf720f136d6136827b01ee3bba2d3cf2f1b6a391a126c24d0b4e47fc9de48c1920e4242134c87b109221e4427840909a603149998b0a836b144c6bb906f1fba3da446081b5090e09a25adcb5516b65c125b5d37d16d613f466e49079d8603dc796484b88161c9c42588d29107091444148d191a2241cb1d8ef589fa2f2a441c6630cb610a4a518f9f11063bd2285c50f0a165bd2340d0bb0d02497c8ac508f8c3a186ca815089857e4c02825c61d0c3617748b29712a08b1dac3b28b6a8c73123c2878639078e0ed4024908e958f2b1cb075021a2ca1c0c2e5897a9e530f14b484daba1ae3c441ff90be8d3b480446d90cf1e521a7485f45c18ae636ac2e04c358bc61c02077d5b901de0542611cc2318693dbea16928a900313f440046cb86ae3dba31ec2132e890ede36583b6877718f41dd4a598bf22962809c52724ad3ff62ad92728e93084c3a44ff786a643127cbc4e511bd) (ReplayFast.packedGroup 6 0xbbc20f81ab08c90cde02b93e1285a33c417e80bd08660cdc1a990f702e600f4785433788660ce41b3801f26e64e1c7d08bb885f317242e982f8866b3684214919523be0aa217cc1970a1e5b2cad042efadc248ca134c4cb1d5d09361fe83f31f1106ce7588ea707f6391209bceab1fbe12b48144125abd234ca077d6bf2e5901ce103936880af03bc039805706c23b8a077c05700e6178c092806505220f1c077959d0b0e0a2404780870bce50546d386d304aa0a9c1518235061e0c143048253055604dc6b4932d0702433ca57910a8277342454441378702433c2e087470f2216543e9904f22fe029c14a412580ae01cc11a861b0bc63f6c02b836100e503be02b807301de019461a40ef80e608d484740eb95862b62073c0c51e59020642f829f0d264542039c081061e015c077808101d60ed41168073054608d456580e7012e481c0a38125047608340a582912a9e160475940e781ce0204adc82a3054e03bc0758057076a3b8c1818acb1b4e04dc2138de71a3a095411a813b05560cd47df8b51219e3c5477d92db1e4504ee996825310be454414f91bf0d26488448d90fe826f3474289843b253e094c8df92210a4104965658057012e4a3c092829081cf0204181847300ae03bc0758ee3054e039c00d8d551b5617ec7ef90a921fe2664336815720cd039e0778057010203ac771847304aa34cc073842706060534153823509221424951813b049a0cd48df8136827743746f490be81cf0204077805701d60ed477182a70546182c073843a824b37d477940e7846a05240a780e7253e053452e8473045a0954699922302ba454414f8cc3202614c4a4c824310f65b1c8c688b3251a4e8c38383e3280503ae4838064810303bc0928d5301de0494075805701025b04077808100ae161ca0a842708e63b8c12a82a7046a4cb413490cd066a240c09bc15d22a20a7c1a5847300363b5c27285090276031422f40eb88e604942c3805701de0204b608ee3076a0a9c15182351b4e10ecace80eb282a4a7c31c82530946240c21e932d19a6488c8a885712c09049602b80ef01023b8c153860b046a0c4409282ef084e2b2c0d98581078a0f3ca0a8049066e43544fa80572d820954153969924021e7c09b869c8367109c18896c104aa08d4148806b011e0f1c19b90d5036627d406282f9190d0cde18890a5282e50ec00e8e2285f343540d989f5219a419c29f80c51e650bbe092805701de0204b608ee3076a0a9c1518acb1b4e10ec94f8311045a01cc10882ef276225e467d42efa1aa36ba092c0ef01020c4402b83b5045a01cc77195ab094e12a44b0812514b2505c19583291e2e49a4783877d042210ec3af842303e502061858080836b06b4aa141b394c2292c534962513b903be02b85e1036a0a2411680730522023c15382a3046a10cc2148ee30cc6196c07785cf2cca42648ac81b3134219f428788011d96334a077c0570bc206d414880970866084411a861d0512023c151861b054e220c3318ee3085208b4039808704aa094c8ce85570e3245dc17786ad0a2603bc188943b1dde00746a889ba85df11cc17790cd19a6145427e878285df14ec134d0cd049b2d4476b41b58616015c184861d054608d421984290cc6196c0da82ab06fa470c95096650482079c8ac867d1f4e143c12641b588660c2c02b83530612178430e8269036a08c440182378a262d6c22d4231a33e53ba0dac23504d2456432d8663085210cc18582fd0612015c2f0861b054e182c0da880319f106d61af821106a60ce41168cc104a6343c039804b002a366c33e83eb035212942728259046e06d41189093212e3eec7829087211a41742b7811f072909a6219830b00ae0c242f082a704d2144c177880321790bbe13f8cc105cb144c5ad82cb91825b4a134c58f00ae10cc331842906160c242f0861b0c8a095415382a30c1611cc1348803051612a41e38db104525a648338d4f1dee16fc44b8899105e1f743ac942f1fbd09a62ab835f06a60ce466089c90b561c649cf82590e0e08dc27290bb064e129442b8c4d09b25c7416b85071649096628b851b0a3a32d2118c72d04b21c3c118425984b2215c16b8be284b3526c18f8b34836b4dc4a508ab7036908de8d082319ee606d6a508c4c80af015c1e781b4836f001433b41b580ae06dc1e486610b0206d415382a30c1608d44cc941517fa08c42fc8779084e2ea424f948b0c9e26fc77f8237034649bc0a582e4846f0cc45c081c3298e035c17786270eca1b44584423180ae0f243308581054e505479489bf265906de02b86612dbd015e0da8231036e007c38094b504b2161c15382a3282a023411a82e5061e5aac54281e100ad08c611881b70796007c0428259036a0a9c1518235046e08342138acb1b4e09a46a982f906fa5b148c582c70ea64e6c16542f9937e48fc5e88a13179a2c5c4338b7884d3053454285fb2d0e36841f34237846e08c60da892f036e007c12c82a3046208346d3922b25a24e6cb628753231508c60db801f010a06d449782590546369c21d929f049d06de0db8259036a068c0a68231041a109c6d3945d169508c60da81b70346051c0a5814d04b2068c15382a328ba335a0dbc231061e161c0da8e8504b209a40db89bf135e2a7455589d11502485c553426984b208c46a984730b0e505430f81b5054e)) (q (ReplayFast.packedGroup 6 0x1ca636289588e331d9430b96588da3189c25846cda556208c3d388551fd2040203fc07d00fe007a34ec69d0ee2548234ecbc70ed62f22340c5bd1d5507c64d281f0886310c498e455f85b2314c2af467d85b2157c45792b889d713ac9ce40c78066539406340558b360152275c67d2a9243f218dc43706361a74509431b886610dc36988d10d9a10dc3408a090636282c0b393e1271a28342198a0f13d613ac86046cd886e0c6c50586d30866283c19c8ce32d923164501829313d628b450a4681886e10cc5078a05140624fc50a431b886610dc50a84370d3a1a04333831b13a24f8421b8a0f140a262c43c880d0d2e0ce467192eb05da280c9eb89ea8d3b10dc4f587770cce18d4503927913fe4b8411a8a150866283c9c28ded10f60f4c3de86330a260f5450684e1035235dc1fd93d08d0310dc31b89ff06f2188450a851b14261d8c35a8681111e1c3c5014681886e2204219954b141d0c6e21b8a05040205d432287610ef61ddc5078a1303c6262c28f945106363a7443e802b0ade21a4a7e93de8cfb0ffc1fe8f308cb73ae474546498a12115c45e85370e96547231cc02d27b5182687f904921de577c81445cf949e295c51d8a492bca286a262cedb1f0e0fd47bd41f383e6576488941e7a31210940f381e103d61314a7445b3a0c23a0c13a8fb287770eec8fa45a79472295c53f891713d116962548a59094d167e0fc80c5038115c65ca8baf16ea551c5e0455380ee486c6d644e988ae2002011c3090045041e12a81248047008c08383c9050210dc03282a91c3e0082083c02305020a9c150947907920d841a98023050210dc0788435020e1df404882370952129caa2850f09a2115cb7243b787ee43ba175c58900c90b9624683a48047008c153843700ca0b942c4912d051610d430f8cc12d7217e4409855285cb162421b927a84c73b7c26b864b1bf1008e21a8023021e0424145821d01e20bac11f9027025e04a415082e525761d4c9b6868709d23634815880104c61632175c28b1982008c1b08353021e042412a833901e20bac025906301e2573c2b883b72a66089462387d51d8a24d475a43b78b3e573a175c07d14ba0874078902704a604bc2c783b720c610dc07885712b9e310ca99859f044a1f5c3ea87f7106a0bac2df94a1265633622cfd0011e8e3fac8f88e6c85cb1d3499c40df8c960ba2011c0df05160aa4160829b2c2a083c120912d043a10acb3482e50536090411f821d077e0ef4024858d0eae008c56e42e587a2154c1728ed11fc515c6ae78eb9294a192c3c0820b80a6444a06fc28b05fa0d4c89682a92896082c107811319f6037c96c420b8516330410580f1159a573a105c28b198209541e88ed501e2573c17289d32e0211cc11187d310b2154c263859f0ae21234165840304163c7a2cfcd5723563daa2b8d11f07f63caa2a9c50f10020b2a1ebd3d715a50ab601583d68473424478284032129082e7238f2f292e3cc202ac2ad00aa08e20f9c5950b3640da0b1c42b2ab5041e7458fbb20361e1484a4093865e1b34975407d800a024c0f9807d251e082c0d281610aa605940838437086a058c2d8965f2bfe409c327821310a2252c1be4163885607cc947920702c6068c0a5807d041606940b08b4b0ab6409c8d24553a5de56a481341f38ae20f2c0f98309241107ce2b8816306124b520b1c107041607cc976816102c6032c8138553074915c621b835f0416024c21583630ae2032406583091e7a156cb6880608ae3024cb66456198c60f420d9ce4d0365117e2bc845e84d309a4780454596fe55a2290c941172d139e236831089bb567c14844db991e30fc19f8cce89b34efc8f54107812605348c3810689af55e487d4107829a041c04981a2820f0534083407580ea00bc435448b87fa55021cad4a91ce5041e24580c9017a0e54105889509ae064c08381f30616479cb0b9627094d135e185835f06c6082c9f18395091602f444a80cb019210dc084819f1e7a479cb0b81630aca5b4426b8f032e51135e299877c86fb0df49298b0916de46045d344cba78241c4872826f1fa9122e049848a816f135c05b44bb80ca0aa2256c57b1059125624a8f191e760ff479a4495892a44141ff9144892b100c2009100872b024c1ca441fa2ce559a1cac48b04160e540d2816302c2079481385610aa610ac0d183c9086a2a4c8e28135092a137420f448b8416139c1cac14d0729107e10e828b1f4225441a2841f12451196abf969b2a79117e211900d0aea403a211c5730ade15b4808441f9216253a1becb1316ea2e941be8bc687c7100c1fc9124876b409ca4e43958416024c0cf816302c210dc1b1835f076a0e5481396d11dd10ed61af820b0126067c0b18161086e0e54813800110a20d144918945156618a49714395812657f21c0c2272aba43c21bec6290a8901ce4ba807303fe294219bd07f0b7a3f0219acbc70c2e2f2a17cca110c2e2852177c735261901ce4ba807315bd08a6978892680070c2400141abac46069c73482571cf104de8088fc91a323d2a001c00300ae0cd415080570041000e02b8335086612a427284a708e608d415480bd05fa592c44a81970a1e115c17c858d27c2476c4bb8761066e56f41aa80030e0a066c0c980a903e5000e0ba8057045210a4219833925aa38f49b992a1218204dc11492010006) (q (ReplayFast.packedGroup 6 0x140f34191800a064226ec00509b9171e00285c68b4300142d044b9800a12e25bcc005216d07b600281ec936b00144da4b61800a585a094c0050251180e002860296b3001484d4a47800a291a291c0050a452d2e002954495e70014aa74aeb800a52c2377c0050ddd2aa60028aa895bb001467e4ad5800a33ea566c00522f51ece00287b28cff001433f4ac5812a491a561c2e31a412ade9c684572c312acea7b96d90302487a2e1c0050582170a542c0ad00fa4b9cad2807d2bc125be27f81fd270a475c98f4481890612020f7c20103dd1b3610282e30c4e035c366896e8c1b1ff43064a59a0564aea51ace0320d1272620a8e751d09259e2c4893991da5052051c0050145225e00288971815238e006801d0585119e006846690230d2ca5c46fd90f61ef443c880d0f264c7a33bc361000a084c42385df1bc21ddc31b86fd0cee466c8ac480f8d5254aa34fc5e30d3d1f861d180488d3f1a7c3804467803a36e2161c2c31b99022ea44823d0ea60a1c166846701151f2ea2f81a28f7f056c49c47ad8ef627223cbc5e12bed1e4ea0893148eb30534920448189023e5239dc70f0ed21c7419c930e8e3b4fb451a88cb026a2034b5e83108d93382495446bb991e185c645414189e2050235ccfc51f9d1966003900c8c8f0014022972e8c5f08fc614460d886a144a2f4c5e90cb22b1419f8ada8bd31cec57945998af215cc84f45538c6e525225fc0a5220903ae61180eb15d504ee4e288e3027512b621b87588937168cb314485843a407431b86c92d5911fe5c5870288db1dccb4a445190922072190d60d23a90bee21b807d154d0ade18d8a10809b15d4336802b05f623a4a83871d0e3620a4026882a84371aec3df87bb100a222c2cc832081b3014c2cd826126750286001843a809b1e5c68c81f70ff2515c0d6944d0cda046c10d848700720e3406c836f0bda221c02684510b22259a026c04d01421dfa06cc6b706ee056408d821b00720e344088815101e201445f81db113e4ffca7d80d90b22191c2f482b70c5d00c6018802b00723912228d6f7118a53ea1edc73d28a50f6627b848508f244d21d7cbf717560b4c52b43adae624d54241913c87530014b974099812a026217dc4ad13110b960298552845723b4032417d9eaa0fcc7a94177907621f445f876d2a121adcb7893a882731dac306412f8aae53ac1284115936233d427640a7ab1a12341d2800d001e3e72052d12307f63cbc003d12307e6001c87d40a388a655ca003c4bf008a506c80080052282001c7c8849b07960efc2298ec522260544029817500fa4f740c890d8800f400425f941b22820014022821522460e4401b8de30fa61f6c8c287ad0f3608ac898848d05ca0f2c3c9854b077e3b148898053000e028c3bf80a707b24154a2a83ad206e12ac90e846d08ca005c70a812f21661f8415f831304a5028e7629113006e04e42328d10800f400488980532262461401b8e1d1c4208548918391000e1dfc08a811b243a42cc85282fa800f014c00380a307b202946cb83ad075e05f40bb86b925221f1a115d00122461f2c23f83db0cd6047401b82150722378c11587d310b21dfc22883a9077e444a25fd12307ee44e225ed555097a46c471184bf234e1d0c3a580ab015a077c4bc94e8939b059c67e89cc8fbf14cc28944538246114c67847cb9b325aea2aec55d1509187673f8a588acb15943e54265800a1f7a039c26500e5017e02f908885d718741754aad84a2155c10e854b1d52092a2fec2090a4e297403e85fc8fcb1f94ae64a9d84aa2d62549c5ff28e5195e10e8656950b15945f349cd80fa27324bcc2131d651f2e2ab897880b74ff402d421f843e429a15dc87923ba22141bc87cb0576054c9404a618a12592252cc6c51ab528363bc87032626544a505c1d5063d281e27f89f5a70a258c516887b0c160a4c3de902f055127c62ef836121052726106958e911b01ac2d882908dc7223437149c583ee07e40fd89d89383329c27f8b448c3f0bac30f49bb84aa007a352c6a50bae1c02237d423099e15742ec846f1c2a04ba4d2c4191ac126862fd84cf23760af400e846f1a52153c331941493370fec7c349098ef624221ddc3bb0a4525e6363936692ef07ac1999462865f3394212416d82da0cba4bac3fd2e710a3e94f809723a2499c3a7828e92d34924b6a967c92c300146fb4959968a10e44f9494fadfe06324a5c095079211ccab18e2a8047008c14849459d3e436481196ed217d250604a893f800a008a49bd17708dd24d60fb9598925f24bc1a3834d18bd24be56a8349159d248e28096ee9237141cb77490b9d8229d2483d20f296a291a476c43700ad23ae1ab965e91d3121c6c048db84fe007a46bc26d188d04fe138813e91a315cc13a89371b8d22f62b98937271122be2b9827500a618e2455d6c50599225e8c891f8912b10641e84883add644ea435d58b1075219e14d948a90af3f341f98fd490a315e44cd424d9f3209347be83f71ef120b6144801e88a70484a58441584aa007c74243dd823a00ac2ca918510b23ce44438dbd08a60f7406c8414900711cc90e8eca8f4314d42544003886e000a3c2cee124aa45923c0ccef1df91df630b90948ebf1e8442792b28eb7185c930408b811625a23acc0570ccd1d1e0ec93028e6b080435a834b1a711cb6038801f1d15) (ReplayFast.packedGroup 6 0xf24b398e2084b30f241df83cb1a2e33b46809425107a1f7443b8cf283a30efc6ea41578b0e24e208fc673023e0e5a086c9b326ed00ce08683cb079200cc8c283bf02ae5a2c68b4157821a00cc8c283bf0792263cb418dee806704343e983cb006638b46868e2723ee35aa086c10d1baa07441fe8e18821b37540ab8e2d021a343401782591a820db422688e91c0e20a4267918523be263c20c8dea84b3343401780331c4e38b42268e07092211bc12c43bb805e00e4674436d8066389c12cc3f31bf504360ab810d1c5a096423d84871c0e35044b095e684b335bc6b5415782ae34b20ebc51d0a2e096422b8cac82af00cc0ab8e2683a300cc713415783a20efc1e483cb1bd6055c71041d1880237520abcd0d0daa368a063c4011c4d00ce1538033018e17ec1df85890796147428b8057085610d4a4e89ab04b21d5c26140c7806638b415385890796147428c851700ae10ac1df8435293a44b44d58cb704b249147f1962d2d1e32b204ec57b131222d4415854122e900ce1158dc30a46388401984d51b460fd41ff82a30a4608ac4d0860b1c5a147428b82790dba0eec04e8d631ae2357c2fd841907ce1c0465885091971027636e83ff006a1ce40eb8733139a055c74c87d30fb2150c8bf88a10a7a1c9c465880d06da3cdc6c740338a46135411589a11b46182c71681d10e66376c6dd856f04f21b741518d591b1200cc4e68157013a1f4c3ec85430a8245fc45082951e6e1ebc29e82db018e141c38e4523854e268429149f187ea37ea2d6c757273d148e28e85190a2e015c04a842b078a10d4a4e8259195a0c7465b44d5854e34b21ddd1832849079e29183bb09aa47d426885ad03cd26861538e2d134237524e6c57d04d64f0a4d0d67f1a5a11ec23983f51bf6268470349b3a39e50923e8c7790fa123664b081a08f0f23645d282d317e10476227811d0f0d26c68bc844e932315b43759448931f147428d96789317192c6e5448b8856015a0f3cd8703cd0ede24583b721f9220e44190f892e74f843f9496580fa10dcae8807d086e0d1c19d8ac8928f0f24abb44af9f9610047ea4469895e11a23d7c6dd19ce1eba0e4c00b002a072249fd1071939211e3bd86669067059c6a191d080c3109c1e283c700c11c8e6e089b1055603ba389c7232d5e1c4c000872301de217c42388331c660d8438948338e4603bc38985dfad5e177c42f4723980e1c8c2d88833180603bc50f8bed1366208445489318c2e1942391cbed180e20cc601877301de287c5f089b30e1e207445989310d12185c39149318e26348c49848338e2624c44198ab517da0cf45eb86c5068e2dcc19c80010bbe25cc4f886a127de251c8ac493197da24fc213843317f224c4601493f90662ad40778a1f180207fc1c188231102262a498c0ef0d9a287a419c71306c61c4c419927516e520ce4198bed01de217c835871306762f5c91c82ed16462f842188c06910b59dc37548338e2617742198c01180e03bc50f82070ece13ec9428885104a1c4c3bb800117da24c438188470d8a5abc5b9883317ad24c619c83652d5e24c2389cbed0e2624fc2198c00927f301449f9499156924fe077893f12ca5abc1c249658f2e1c4a49fcc05127e2ad41a58bec927f1c4c6028bed06921e5c5b947139646301c5f68c0301de485c50f442f89fe1bf2104c5b10dd503be077871300fa10d41048437085e2bc41a3934c885f2d5438980ef00fa0b7c2178e17151910be38980ef068e1322104c07d041210dc6628aef068e10ba389c3dd0e2610d45da4713961a10dc5db8bbb0c2e258c5c942098412080457745b782520c422a4caef1872245c66343dd81de0f7421a899300fa247421b85e9269a17a452e842f96aa1dccacb8823103a2204459852f1992472463443dd93260f7421a8c0087bb025403e8ab501de301441d887d117e0f7449f8689129a0d4c5eb43dd931a152460080ef00fa2ad460383dd086e300c2178bf90c4e16c407787731646185c95894de8a9303bc60385492a322c8a2a4c0ef00fa2ad41eec34b0bc63012101c765279503be21a8c8917da2cf4077929f0526315c5168c8e81df0f746468c79086e322c3138c8f012a01f456d8c89040603bc35d85c50ab2264c5cf85130e250f761ee8bec8a3f3fdc1b343dd8da601f42a48c8507ba2a845cf851f086a322228fc07d15b610dc64585bb040651421eec095086e322c4c8898f0da601f456d80f104aa10d4644851f0406056c35a876b2a0a4d44985887d10f2014c45f884f07b9147e19c89650bd10f760ad86b504064d441d8876b2756514428f930b0cd616dc01583dd296d152604a86d300fa10ac4e68ba10a922ea6185893e8a932e7c21a8437191616ec63c86270ed626444c7807d15b6322410194f92a0a21ac2ba887d117e1ba435886b30c2e183c2a44ba180fa10dc645842b18f2189c56d8ba1173e16ec21a8c8904061aeca7c4ba180fa2b6c21a8ebf19124d6461249cd86722a8475f85e887031e441c044778af211da27bc1ad06d911de2ba8fd687b30f6427b8f9508ee3e324a9c28b19820a420bdc17b0302254a002c005139911be002846e88ff001423f4b8b800a454a25ec0050979114e0028452970300146e249a1800a26821ddc0050775008e002802296ff001470d40b1800a02c2483c005120d07c600281f083cf)))) (q (q (ReplayFast.packedGroup 6 0xf242148069036e465414c829b018e19fcae09161001603341e480208cff01cc19588ed0e6610dc1e48429086606dc14c829b232a19fc97385d30b9210dc11a856911da178446793370a16237a33fc8ed0542251a0dbc43725420aa40f081eb170101ce1958311079e0f240d19563086e23b439985830bc210cc31b81b7046a01a42d1856905364a84039832b12ee1abc15480bd0d1216c433f95f51eda5cd436b8b168cff18dc2c18e2b08e636d2195c5e10c6e0cac1e78aa9002e597c1e4806886570f3c31b867f11da17843998437046a0f142e985c9079210cc852856900d20a6c19592a12ada180c9478303060a47d486a91e5094e143c550826686df06b40ed881506dd1e3e1bb837306ea306a3c3caab0c2e2a9a19dca1314aa0cec51b476d8c9602923abc50f25c2204a27cc4672081047e1b687b0806b04f427c811e805f00d4017803b1c811d1e14d897884af11e472882571ca51cfeae4834b187916762ce8c5e8e732b1c5c34733886e015c2ee897e8e5f4d4c1d94727a0fe45f483b456783ba159a374c7871cb2283a371ce5b244a3af236ace9b1d465c34721467381e2015a331c0c5151119866418a5f05c632fa324c26b27d5190e55686ea8c6b2a6c19e8b7c8c6342c4048461b96c249a22d6c437204e5854ae986428b570054b27457b95260632212c42523123ea22a4d18b259d14f647685dd0c61128e4768630861b091c3654003886e128c186843308520efc1e283c70a7a000c289830b0141000e05e82a10a92254c19c947106163e8400181d11371152621b8057067218dc164918b045a499c0f592d512e60c2c00181d116aa11944dc8a630a922cf462b945919111526a4d85488a8743bc46390488a8316f439744a388520efc1e283c700d2499c2a08429077e0f1c034926722520c3421983c50a7a10dc11a864519e2015c9f092e113920a443f1947102e218dc4b9810d07d259a455b85e71a2a37fcb4c81d1094644e48a38ffe861b10a41df83c5078e10dc186806925ce499c2a0c0a9015a4a84148816e861b0efc21b8191061a000c051453d91da0f1431845239e8e121c802451daada47d44da451baa721ba228cc0d709990e361c6838f21d1145e81c8e29222913567a98f7700aa3d3a261c8571f95128e7bd90f91fbe43f487f80370e3e214224bc02d28f5124e723952f1d6d120e1068de48903328416b8a76887310e4a66447b85c21db4038834d0e8e4e6223cc26d04c23cfa22bc32b0b56094400b8aa8889f45a4ad1417b855600048154033806605ea10dc03304350aee01982ba889b00cc371404d806601321ffc033243104660198118830b00cc0c243f5806656121f3c03327f10f86019933e877700cc9b043b780661f1a1d9c0330f910eb601987cc83b700cc0ed436d80661e3a183c0330e7d0a96019889e84b300cc447422b8066222a0f3c65d0875075e110972483a35cc41d684811f1d055e9928ed2823f1dc4a889490821b0edc44140c78b0606dc2b4403384b20f140868deb03a2075c035803302ae031c6e18d6b1d0a381c09f8d41060e36cc207943f023d031e6b580330cf2075c0ab802f03a201ac74280c71c42386424781e707e6389c2c38d490da6103c99887d30b1e20fc4de96851b1d031e0ab80c707e20ff46fd89a51c4d07460ab81d7006638846b5822b1c0e0744152422b806608ac152c30d1a8108ae1ce8d9108e6120c0f383f30456389a12cc10d1bd5075e686810d078e37aa0e8c47d2cf623720abc10d03a237aa08ec07d12c1043608681d702ae00cc7108d41284a20f46b587dd061a35cc6e1410d83ae055c08e80c71c0e3884a12810d106e11cc241884103ce0fccb428e27054a363a0abc1571c4e0a9c0634157879e055c12c8dd50aee0ff4239811d00660db41dd839f105246144c78d07091e344a1b6c033093a125c705425982ae37541f983fd023a381c0f3c0c71c3211bc6fd41d79baa055e019858b023a031c8a784931c0d04760638033087a0474a0d8e1922e235041e5847906da343208ecdd50066047423e830f1a81047608e844f023e00cc6a083071b65047642d87fb131e509468683cf1c41031e08e843500ae09640638d2c823b146428b811d16be147465b8d2d08560f9a08ec11d03ae096469680330a36145c20080c502ae191421b89b707fe079c53641579a5a047406282590802075c23d839d0066146c28b8157046a0ffc5368057076613546a58df3099e0f846ef810d14ca38e42c185ac82af34b408e82590802147428b807d089a2ba41fa8e2702ae00ca1facd2d04b20fd423d8d3b027a35bc6b1444d9a5a0964200803309860f8422b411d8a3a145c5a6811d085627da08ecd2d04b2145c200851d169a24cc28d8b5d03ae11ec01a839d071a03c405f84d500ae0ecc2678d4b1c2637cc6ef811d021a014c71c83cf1a35079e71386350b0e198c330861b03cd0ffe28e8517169a031452d41d7889a01f4215847b04b234b428e8517169a2ba40eb83ff027a3512226c0570899075e23d8259073a147428b81d7094632b226ac2591a5a0fd420080571c01130e12c89f11a590e5e3248743072d11ee187803288af5674713444d84b234b420083ff1c690f9e0628a70872f1d0455b425984b237521b6c98f107226c470342599a5a09646b583bf06da20f44c78dea86db) (ReplayFast.packedGroup 6 0x246077879e8027005cb2f801307921242009c4730026024406381130262453c73b411380260c42063c0131ee216140634091802611cc0078947062204c49388e768027004c1de80172cbe11cc04885e32d4502460098063001e19ec0ee83a88027024408985830b46005c12980e31aca018c896867b0026251a089c0170b46094c0488583043a044c33c82a114b1044eb6c8473001e5cea048c0170b46024412940c79cc204c4188409188e63dc40078091041e5cec7308d9d10e102460718145079239da031c21d03ca077c8cb806302260244063816b2cbe359457982ab0252116c1ee83c9025639da094c1df0122044c8cb81eb0b6e018c0b5965f03ca077c5798265018e04a40b48091232e044c1168173036e09542d8831128760f2417682a10d0a4a7c14782510a7e0cb448b828318750cb66128c57167a38146474283922e0b8c518425193ba2bc456d940f15cd06de7b883c9062250ec3428e6082e7465c1de416b865202440899197062105a6031828282531b4c063809102260994031919703d6077c0f28311065204a4622943b282e19a434187d10a2605a486984df16a505a67b8851309be05a45a980371fa105a626f8b531fa2500487140c78122044c03191970b46031cb9f8250818f0244089826500c6465c0f581df018e08f41888129188a50eca0b84a707825552063c091232e044c0ef81e50b465cfc56a40918792160c34491970226099403181eb03be0794116821d0b6202440b8816b2cbe359457982550bc21c5422d8679077a178c147813b0d460a848c586212db2031c6458af11996245c61d40c7818e565c1718773103e28c44ee86f714d1031e3c78c25191a315c64786b70ed61c3c226409180c60244b2f858303d607940ef8af30e2a1a8c8cb81df00c602440f28af304ca05cc09582ab02265b64077805719e2251a048c58303ca168c10e8169018e0cb48cb81df00c609940db81690b06044c2d1821d01225b64238892911ce18ec2fb85ad0bbe41aa238c58301221d148cb85a3043a11c44bd40918652044c8cb8091090a4922048c255047a0244147447180c6465c2d1863b049e41ac4078090865b19e4060848f08e215a42ff8dfc818f05a42c18063232e07ac0f285a3043a031c33c80c1091e11c42398dfd2476462c248824e818f05a4031821d018e11dc19690270b461bcc344811304ca018c8cb81eb02a616c48c5824f04aa1784147815d22a2581437386b511861ffc3db895925f238aa23bc2a1065b09940db847684cf01cc96740c7865a55b42d1821d018e180c2c191f50bf2465c245849108e61444133449184aa38aa245c21d0b460cb4ab680c70c0a018c0f5854885071784967919700e506de141801e8227465c03182650242122c2488ac503d6077c0db80430226015cabb41b78242018c8cb848b00ba4b3c10e81b689234b3c10e8585008e06de0128299036d122e1e4848b04aa04841328063232e087402180252b7211cc715448b850611de8cb81eb03be044c1de428f9f6a41947ad85bc84cb465c2d188b7050656b403e8057232e168c45b8283034601f48cb83bd232e168c45b81e503be0a0c0b284dd02ea018c0f5821d04ca55f48c5828f253e02bc31d814d2826095426186d508ee014c86444778c7215f423b90e688b7409cb0a43bd80ae251a1dac17b2315022e6658c8b0692534c1a58bb715e2022c11d8cc481632b7405882a88117534c6458ccb06922edc19c834b15e2022c5338da5072f322c5ab925309fe33321bec0071f350bae01d9102807300e401b94a685cb3de47c085eb09a905b6284839682c71dbc3b48cde81c300b4172406595ba587c984401b814a451200cc0190cfe015c07880951b4e019405d8993003616241e483bf17fa1ff49a083a50016093c7318dff2da5006e15380650176038400c801a81c317eca0a899924a902ee03280571b4e5b3c56582a3012a01f424580190cfe182c36b80e10d12161c7af8a9d14b202ec4008a5d05224f3492c857081c3015c04a82a7293a1b5c0328da700fa122c00c867f01763a1401193cd2c760384b5c8de725460f4400a83bd264e56e422d40e1812a008c742867f00fa4f34b1d869d14ba5b3c565860b02c60384b8e4163854629642c4801a81c3148438e88e081770a9c00c85810792505400d406580ae0bac30f85f900ca0efc1e49415012a006433f86d709c2200407896d280eb05a41da401980ae1ebc04a80190cfe144c24894370a1e369c239849d2d9e01d42c08df50e6501d638080f1012a0f4421582910db6398c4a2807d119e46c40b1830302d9006633f82a72dc62b2c6d380192d0e259c6d8401980ae0254153867f0a261f84b71850f0b4a363415186d701c202ec012804b09c6123c409847315961ebc03e80f109ca50ec74784c50b620f1400c837d0b3a41cc4d78e952c1601d48f9459d825a34f4135826d2c5d0df6078859d06fa34f47508680898b025407882911d0a49b42ce8945135e34f42628cd50c1116962fc959d2c6216923d7c057012a19fc17580650a26123428796cf1b4e5054399cfa70daf0a9c896467f886a015a332c19d05990cee6718b0f0675167603e843705f62aac540812d238e2a92195c73f0b3906deb2f92cf2e7a049c4bc955f2b0501ce33283cf00e60cac47685e10c6e10dc11a85d30b92)) (q (ReplayFast.packedGroup 6 0xd2c1dbc6cd076d1296584820529ae08343d68b1505c605349578b330da20ede2138b0a837f141c50a80c51dea13945d581bf29ae08343d6814d255e2f3cae586cd076d06fe5d58a15098e155c2728aab094a06fc0d68b9a894b285406b83b7884e2eca0dfc15b06e607e40ed836d076e208c3dd886908ee06fc10181350d5215242528b8d087a23fa2aec34b00b9156e1a586cc8aaf2f140b68bbe8907481c94784828397072c96445558ece282c9c845498d8a1aa41ab93d88967095432141cd90da1e9c25981d9039a040229fc1cf157514ae283934929bd1486b00827b04de39ca28bc8cf06ce017226fc8bb09bd142e6b781aa8a074ec421d44df9c92197c76644dda57e207445984dd199e29ac5c88c6c89bb485cb778a3e839301f411a81c8845f28141178a1a854b22cc15244d59f4a017222bc74308ad13163b5924a892f002c3174491a35e225a23fc6c108fd122e363855c8643156c19041638ee6058a03fc07f2859121600585aa88f300ec24b447784022042238c54f0ac9116e0778712889b155c285441f869224921eed6d112d10f063c0956c86d3360c20f435188f23d321a7c6a52041064603e8190863727440628a8084070c6c1014089811257ea18dc2e508662f22172cb1717a22e641728bcd0e1e07f415342e5962e2e640d68bd10ece10dc18f8a12854f13eca1342858ece0da2101cbd1162e0a1421a8202850b250c5e64203979a2f4430b8b1717a22f244b18b9883e74c749a3873082fb05ec8f440ad8c2e080a003c00700ab02547b740078126001c142805c800f0a9c049817d012a302c056809b04aa07cc13f8007213e44ac82c903b0bea01541e3911283e7001c872417d812a0f2c0be80570f1105f604a8c0b015a0f2c049805d00ae0c2413f8255078e15cc2d894f303e6089c3e987d522da20d44c8851681270f2c8d78c0b00ae47e405480ab0f66225c7b78cf102fa024c6b784730dea44cc06088d90a260432049d1af1ede225c60580ab23f202a43d9817d02ea015c056809b285a430c8268f8121e641fc1e3826b0c9243b43e987d900aa45fc405902d052a2ab4155831302ca024c9678351060a3e92147c2ab259d05f68d78897181605f48fc80a901561ecc147417da35e3dbc6058057015202b404d942d0f1215e401e8099235e25841e3826b078208943e987d922fe202c0be82e5079e001a172c26b0c9622f4874417da08e0f1c0ba817d05ca0a5455682ab062624ec1a789bf05ae0c6a1e0c3f322160f3c4c58006851f46bc7b78f7120d60f1c1e7800704de192c45e90c707e642e2146c0d52dd2568c2d8887923ba255c14642838506141c2818c8e85072d242808b3c84c32da41a58a9083ef07dc47a414f84ce01a200cc4370031044e0a7811284331804b6141f782d60632089c0d9008e004402181130a2623d2089c043055200440238427232a0632008c03f008e010c008800d00164634184811305220a0c154956105220a0c0fb411380860c3c184800b002200348c6945f007e011c09a8219022610dc21a842b0a2600640b4c28f0551044e02b82a905260e3403481132bde10cc214974720de46549c093cc8227597c2e9816902264b3a10cc309007e4a24005864f259e0984008800d231a517c0238043001e0f0402b82a905360f7410c81692ac90f764cf83dd0d8a4f640fb43dd94f604541a68fd704da3a921e0c2ab293a10d407783c52aca144c8528802871b04ec39184ed065a0d045848b1505c627aa1a0c50526fd0cb65018b8f05c62e5a190c54b0aaa0924b3e426184aa098214bc3410c6a2e3a147d19511bd0a0e2f180ba84cb15fc6684261ad2e4a22128caad058d08662e496a8805f1ddc9564029805e35fc73480291dcd083e5bf945e83db55b490781ed0dfd07de28984ea83cb178448441dd8eca185c14b41b7aa96185c2a3417387fa3a420b5d1950c0e171a095d4b5147904a6328921323a5031e2fe89c71685018e45b926e80bb017474f809500ba3a7c8d6806300ae436a031c39d00ba3a7c305957707e63dbc865405d80ba031c035956301b2018a02ec05d07924362031d0bf21b638ac23983f307fa018c09490ca818f031c06cc8ed003102ee47680ba818f01744a390d880bb16c4063805d1c7641aa02ec5b100ba031c86d806b20d609ec44682b7157e036444680c721b604ac81185b100d642fc1e883f307fa51c486590d7015e50a42f984cf064104c600183d0818f16c4063412b8b2e41ac09590db0ada383c44c87dd19d63f3a095cfcf20d601442b9867311ad04a686b846f1a9a5b6206cd0d91d3e3f3c6e387d5106a0efc8648c4920d5031e02e805680c7017421b8019079255dc02e83c9217e10dc00c90db0aee025474f83c52192014c1c6842b01e241ac1fe83f321ae432c05b91c5232a477c57585e72086133c031821921a2408c698826101b2166c3c687ed22e61104444405d931a01740634113aaca087a02ec09521b23a7c02e807d086e03c400c84350856042486d906b0c9609ec58a8aa7178e2ec40fb84fd0a56435c43c884f02260efc94390c923e23dc2089ce9f21b241ac13d864b07a242fc1d383f325f6432c5bb936d2852462a063c4371e22031c85f80190802436a063cf1121b2025474f8029086e03c400c83bf21b64324a4b906a8123024457882d915b5) (q (ReplayFast.packedGroup 6 0x8427d8473093a16f4900946f21d113ee289842704bd0876185956301b2168c10e858309f616f42bf84730d5a5074051867522660fcc28e80531f0604fc887451d88e618e46818ab31f0e1f7c9b680af0a3913ee87e90e90af2014c18784fa8a4b036418583cf2ac60f241e285831cda3fac7ef8053200615dc29287ed080211cc775941d014640ca292c0f101ee3bac28ccfdf0aee0ff41f98fff1fde0dcc28c90331ff2549c738920087bb0f3c18583dd050e145a1eec30b079e0f24034830b0b060a1c18283dc8a331274adc92e6895f12bc77244fb9a063dea26ec61709f64a6a26dcaff0abe2af224fc30b00b9123e10281fb13f1121606b862723964b2a237c0391e850eee58482d313e50e5e14f850708710dce247846e829f10dca16814e86db33bc24f431b8d8a228a002c20d000903fe078831b15022a8c28c8a9e811703fc6658ccd0ec6022c5ab8c8b0e460db41b98d9318d50dce5ab83bb018a299a1b6c50716ad03fe07f8cc501161c8c1cb40ff81161c8c1dd8a6716ae07e407f94d7084e139465780d7018a04043d187bd0776299c5ab81f9263e31aa07fc08b00ae0eec57880ff1915022e6458373011649d41b983bb15e24d8c26d836c86e70eec5338b5703f233341b9838a85070a0c9668053090910c60b391ee8117022c1ddc3bb191601f457883470696015c4c98cca877710d49a6436f835a0dbca08872e8707036415440ff96ae299c062834714ce0b7410280ff0f4a20841c140ff94ce0b7403880fe871703142954373835a31aa1b6ca671916217c666820506da1da4635838b10461f0c8ec8b5686db299c22d80d510be081419c808b16ae33341b6931d26c6206c3628c6b0e1e06b41dd436d94ce116c06a885f01160dcc61d836d18d50dce533965310be333498e88230f864764635436da63a206c0fd8373086206b418b836c89b7255419c83470696015c665951526ba55bc14d85cc890b1da41b9955727be1cd435a856f075616543458891106a4614443870b117218ac183442f9e8209d47b243b388ca06fa1ccd44d0b650d1604a8ba8866f1a246b6428d8a262d6c74641c7838e471447a413382c204ca0e3c1c7129107ce16d8c7f258e32620e3c9750e4d0516369851680af2f3c1468a11028a2a9c0ff8057176e2e9c58a8b970ed204f428295b1035a1c3c1a0925b130a080c0f982930f760ce4a6389bf253e1b145d880d70775051658a81c7028a080c5d3876f172e0a3450881f900ae2edc5e782fb8a0a031439241c7828a080c02b8bb70d262f3a0a2cb97028a2f1c1468a1126362f3a0a2d4d7028a2ef41468a11084e0d745d88b8901ae057c1468a11018a2e9c1b984e503f21cbc0d68b96828b0bec10681450d860d8c419414585f608340b38057068a080c0e3833929a2068485294eb0d9e5b248d884850296373c0a241c7866e0a345088ba7179e015c5db850529be208c3e180c5038d0cde17d8ba7179e015c5db813503420d54a5e8b8885f72f3c5e3828d14224e149788b9683bb18eca95863f249d015e5e7828d1422015c5e38207050a21ec3de8b1523b22e5a02bc1bf162a0a3402b8bcf03ba2f0c17d828d14222f3c5cb92d7215907761468a11179e06bc0ee93e90f762034437845517624a7c14993a485f705b45de828d142203145d3876906e607e41508b97035a476439281dd0a561eec3de8689253e0ce44068bb127ae035c17683b31ba2056c553428d974e10d45e382fb051a017217dc2fb06722f3c293833708e601745cb9749162a06b43f78d7d0aea13fc2a883990b350cde5db8b9724c62c52146c1bf086a2f1c19c949a850708047fd8d268397072c98e41dd81e226fc5d38769037e5a9207ec28d0bd201f49bc8b2f03f2031407e94d318ae02b426d40fd8bd22cbc03e9379018a0a0c2f4807d26f2116c06a81dd1eea1dec5c185e1051a30941bb8c8d0d6e2cbc0fc8339085a10bc63c919d00d6136c316870701fa1d8c3d48306850717a40ee8f750ef62e0c2f08b2f00fa4de4062828d191a07e493c860b09b60a0cae18c56851b17a45c180970bd22e0c217833729a507760ee8b83012e17a20eecb830bd201f49bc842f29a6077419c845b1b4a0a32217c5e12aa10cde03e8b2f26f2485c26d41dd965e17a403e937917061e5c02b94d303ba3dd419b84ff0fe2323c19f8c3e866f07e4935923d191e10bc62b41dd97060ce42f48097050e08fcaa8879729a601f402b937903f208d429296c1041a04d4a2f915b0a6e0f24272833705c6323c0ee8c56866f0cdc26e86ba8b3b1afc343459ba4ba475c9324247801600541239162887310e44ac4589adce35749f58f7e887310e48554587a2ae2f9416b8a428b034d7ca65935c8ae3209c9ae4237861210cc1e4843708520c2c050823689cf11cca5d8eca8183030427343ff835a1c3c1ff4145a5fa051449b44d589aa1c0410145698af2399a2b2c26116890ab694c91d283df0d2c0ac88f1129a07bc9d982ad1a3d155eadc80110c3913be19e805c894b07e41dbc0c501590bc61a485bb05e20e2c39e8d36837f3bd421a84a51dea13940df8b1909de0edc58841bf894a141c27881bf178912967ee8b0d0a0e2eea0dfcef509ca06fc58c83b793d62c242528a810aae0edc19e854916090ede4f58433076e2c522abc9eb0406155c2198b148aaf) (ReplayFast.packedGroup 6 0x4b41a380f105be01f405d82bb952a494a096c32900fa10d452e80f1017604b41c286290b8a18a419c807d086a29743b8825503862d2463086c5035a10ac64196c701ba0aec9424385865201f421a8a5d01e202ec0708095163e2fdc5588bdf00634e1443d88b30f7a13fc018412d865201f421a8a5d01e2095405d80e1012a10dc16a8a35025a2384229938510f61ef44598bdf0063258c4b7870f035a1fbc92d920d0c2602f4398803124090ca603e843514ba02ec078877104aa10ac1c2928510fe22a4264846d05aa28d41948beb0c2e16c4949446d817603c41c284c9085601f421a8a5d08da2fdcb1a8bea88db02ec07883850ee201f421a8a5d250a21fc454846d23510e160788255017610dc22983852d8d11b62d8832888a728d427f88e0868b0d1c80b8a9081e303c404a95628653095407080950ac103c6194825501c20d5c07892b50dd503c61ab8255012a03c2194c0bb086e095403e8f2104860ca405d807d086e3c84a508335968a13fc0fe8c5c8653329c66f8c1705a2224a121c07d086e528457040f19146575205dc42b003210d40788c7d19462d0c05d8ba50a4e025412185210a0e189c3b283450c99090e29384352be203c6215843501760ca45e5807d15f60d1c29382df138603c452e824319750ca605d843506522c4c19a94df10362034293807d14ba03645ca931505260aa405e80ac866b02ec21a83291626254403e8aa501e2149c0708095086e0ce439c86c5066a56dc16c824700ea37c4ab28b9505da0bdc0d693d7204e20540c187c3001a0a6439889790d4a03ba19ac0bb00fa10d419c8329162603c42938a5d086e4c7441088a9066a10d4044865112ba37fa194c52700fa10d452e82df08a611b41a38329151d11b616f8435012a4aac8db86210c4e18a4236842b17f511b69a0852088a7185c29342438c4e26a4104c5b1086a038404a820907a249b48af92670b521b6c03a83570fe60fa483640f18a4e02ec1218765086a03c45d28b43194216ec2158c7d0c4e185c2838b37068b229445993ed18b503c629380bb068a0b7c29380bb048601f421a95f514ba10dc19a80f0868b090c03e84352bea2974258807d086a2974afa934f0e6e18843138629068a304495d8c7305264b045b24345904222a4121843508561d6c5d7424380fa10d4afa8bcb16ce328c66e82df1c5e11b205dc095132615441a28291050e168c12182530afe0bdc05d8453016a0c4205dc0e10176042a2bfc095132615441a282432b52038481380bb0aef0aa42afd44b0041090e21a807d012a0a1c121851500b9154621a809500fa247428a8ba900272474109809505220a1c11f8551204e114c0094551812a0a4405d89468a4f10d421b8cdb0a4e10dc21a8b63193e01f457b809513263364ad8834b01162ea404a894b0521149e21a8437193e10dc21a807d15ee015c1a38435086e2d8c66d801918e2141ca6f881b101a208c3e187930be1060e36581830091117e8048eed08023f82228d57b1ec1082e0ee92ba81e306fc47b40e1879202542328095079200641df852701c2082c21b80f120021ae44a080570c963eea078c0190a4e0f2404a83bf0416117c07884511d8a444c02988d72125114600c852707920254070843708a23b2436e805d1282196c02b4451812a0f2400c83bf0a4e0384105843701e207a488b86dd00ba250402b864b2109082e07895ce81c30efc00c83c9012a03c4ae78527079200641df845100ba250404a843701e2117c23280570cb6082c849908501c23eea105d4a50c96082c46b4451812a0ce44cb84508a7709dc91445278616162c1df842b00320f2404a807d086e03c4771841500ae149c8a782a9232a2be43b695ce8a4f3b8c1e4807d082a06fc1df809501e21264b694525a1be41b432590e089d3126428943e989d22d6a15ec521278902de29d80b707d20af42ec92fd002a00741e0451d814a538a28cc617011113ee052913e893b1f4c2f696b284cf168c13385e488a31c04207c2910405101e8b88700876b1bb435085c312ee0ed2110c451080d060e08982208067060c01943dd835a0e2a1b9c0d505b649fa194c507011108761888329287507f60fe89f483db161c5ef8e810b0e317209fc03f1a3a0262084c479237902d61e7830b2b5a0f2418580b502121bcc37685cb01b20aa4010948703d90426185805d01b20f2405a821d223902d61e483cf078a0c2c2c181090dda172c2f180d907ba558c05a8eab1d8e16f41fe83f308e63b0c75b80a306e61b8a05ac0d92ac6017424e80b5081e06fc3ed879b09f614941f985191f06442c09f8373221d146620787db0f3615fc2de805d00a63344a3780f11f0e08d41b9851c816b43f487480b51ef5127635480a287bb042406c83c91fbe400c1fe83f31ffe3fbc9b680af0d325a4a084c3c9079e0f1418583dd0b46036424e95631f7639b47f58fdf2006014c2bb83fd07e614647ff8fef01e210ac084810f26da02bc1b987ed016e46548c5903300223f4a24ec30b00ba03641e483cf078a558c24e9085212a3a2c69980530af211cc68180a31ec11496888946f1f1d13ee88a946f1f251276185805d043b036418583cf2ac60f242c18525043a3aac76385bd080211cc723941d01461b8a10ec52501b20c2c1e7956307ba0f241e2802d04461f6c3cd821d09d6))))) (q (q (q (ReplayFast.packedGroup 6 0x27b22acc001142d15460008a2a8a8f000450d452780022892291c0011439148600089da8a37000452444db800227a2264c001141112c60008a6a893700045254499800229ba24bc00114e911b60008a5288a70004507443b8002274221bc001144110d60008a28885700044f144218002277a203c00113a90f6e00089e687af000450a43cd800228e21dac00114fd0e160008a2e868b00044f94335800227e2194c001139d0c6e00089ee85ff00044fd42f7800227da178c00114f90b960008a2685b300044ec42d580022932161c00114a10aee0008a54854f00044fe4297800229e2146c00114ad0a0e0008a7284db00044f042618002293a123c0010875090e0008439072e0a7c91181fd03d908d60008234842719b448a944c84170c2c1e4804884131a4c9b241d3975a2c2c5d98d7b1739072e8328fb704e23a1a0e3cd7917e5070e78d84e083831bbc2688510836f23b49f74197a43a0004934843a8307060c2d183b483070c6c24d417391da4f820aac2011a4e207c45f88690f6a20949668071050504b60fd8d7b03960fec8f1411791da0aa2027c04f022e1dfa087c48d2825042e243804c81e30d7c02e40ef818a4d12071c70f130d0386312919880830d8c07081a300820f3438087fd2df103860238407079a23e4b9d40cb8afa15a205dc36301760f34a1581a281771c0424c858b2d421c0476c81a2813f06b4295409581e606f41b7407d802e020c1618827092d0126024803500ea09b4af440759d763aaa024c035079e3b7c13795e8806b148c7ef4031985e2112011c1d10e45006674681731d0d004e36e8202800301f421a8a5d002602ec01a8031000200640648022802700640008031017601f400980491555004e00c8001006a02ec04a807d17520a442d8867d00ea3064580891d02aa004a03ac09517520a442d88019000201f421a8a5d017610dca4c84db123a4c14009402380fa01d40118c7729322b5a03aca9b00935264172402380fa008c59c94a109fe0cac929891d2bb9008e03e9499150e528427f873f24a6247416c8aae803310d4000807d14ba02ec01a803100322cd46308b8f18be4e1443f88a9012a185c49e82a70d121cdc01185b1166d006605d80e100922d24b639459017a0064085404980fa10d452e80bb019200d2000c00100fa10d452e80310176264c5d58b8f140e2c22000c9930176027c06584ff24a601f421a8a5d13ea00d416c800129420ce401880e1012a2db414b86c5048e01d46f8956505ee0c1418190270092060cb9e86c917a5032e04f807d086a297405d80350062264c58380c98e1e0a9a04fc031013e264c58c409f9326027c19c80bb006a00c40708435012a01f4555895b03862e6c362926317761aa4aed8a35048e01d4ab28df105da0bdc18191b5204e0124149973d0d920aa204fd5b3017500d601880bb086e015c01a899300fa10d452e8437013e09840648a0700fa10dc569949918e9032603e843715fe526466f409f8486526ca4c8384806b02ec21b807d086a29746538b45138227d462e4031817610dc01a8031066a329a018c035017610dc018896b00fa10d452e8095013e4a14a4d8879101a084c12a807d086e0ce44b28f21068e1b141238a9115fe01d46f882ed07ad027e01a80bb00fa10dc1a294a1017500d601a80bb086e25ac03e843514ba10ac04f80cb01920d1c15d40cbad8e4a14aac887f0c4e22a44988c828193027c2158019006a01f421a803114ba02ec07089a90992188427292bb0536071a04fc42b006a03c4018821304aa02ec21a809500fa027c064820916d61322064c5b106720ca413e87fd0519027e04a8031006a00642d89603085603c4109825501765b1c04f820904fa3a3419c860c813f185c6544035812a00d42d8864b00320af201ac2df006204b45a4807d15ca03c465480bb086e25ac21a8a5d0426095407080952d8e4a1443d87bd0856320c2ac81b7017a032c064803501c60a6c8ca8c61014a06b4961912f0382384409a8197013d038e03e8ae5086e25ac95d94790c7e0c340e194c922be516cb168c96806b00c416f80f1025a32a4215807d086a297405d96c7190615640db80c90196043c05e801916922b9410980e30556038413b826d006a03bc3548b6105aa4aec10593230ea618ecae385d72586074ca6142d58d52084c14d91952986029426185d725861bc40e9c2ff089906de00c80e1036e09b4154919528e906de00c80e1012a097c0d9412d85be01f421a8a5d01765b1c30b94770e6e4a32078c0bb00fa1b4c078812d06520d34544861712c62b3a096c0bb0b7606dc078c5bb017610d403e961101e20b7c57289a3134e2d2441d886b0a8e21f42ba88bf0a361ac4359860f110e22c40e9869a81e301f4b0885bb086a297407884c92ab20f6c57240f180fa5b1c4498a94806302ec21a807d086e03c43b8812d0062297416a82df0fca132441088a9070a224c1789261098a1c7c55e4385886a2daa16ac771086a01f452e96c7250a21f443f88bf11520e1421082d517ea16ec0db4421870a10d42108bf50c521712210c5bb0a361cf409c4385995213145fb4031825a03c405d807d06525b1c03e80bb01e204b4194843514ba1dc40708095250a21fc45483852c120d346548031125d0e1655884c515c50ca616f8349068e1084929412d8652) (ReplayFast.packedGroup 6 0xba402791c120a1013e2b693890fa600dc32583910bd621444648769103e208c4028855009e4c4495e8cbd186607648a6404f806e0854468804f01ea105c65e914d1865069e30980d906fa069c2b68f471eae17b4a238294834f397c7a58f8b1eb2539c6e3419796622d14548891716d1043e022932328da1bea032c01906c200e421c8019017a0ce403284e5053e0d7c1a981ed02ba04ec2fd878f015a06b40ac852b0e5e2fcc06a846c80cb00e42f28019054202f414f83970ec610e419c835f06a607b409d85fb0f1e02b498f81ad0e1e1adc3e1852b04b22fcc158905280731b5c0558613003203642f084a325c20794409850f1002006c18580d908460efc36b80ab0c26036400c85e125c2204c400850f054202a4950864504aa0f2c3c5835f06a6084456a80650b1e12ac2df8891113246143ee82251cde50247f6401980720f24150810f034e180494f82ab09da036401c830b0032124418485f5017a06ec1238723094e142478e819703a63d14109861700ae520447581aa842740447f28fb11fea527c47441d38da60c2c27681bb09ca036423c81d300ae16f430b876510964424384940083a70c2c27681bb06ae597c285419783a6091c01c830b0612177c3ae8197214a00141b341a78072074c087801909220c24150853d0866197418584e50a2636c40508425253e128436481a70405074e1e280388377036437a80490c2e015a01cc0390922119201cc10f09220c240dd830b0006015c06c83bf08a2015c01c81d31b16135a0e9d4a500ad00e601c84d92bae0e043ed882f03a61bd41cf910883a7192c8a041bb821e006424881bb00ae139405e84ed065a185c3b2870f2b0e212a0ddc0d9085210cc13483d0821f043c1848125077e006436b80d91f7606ec2cc810f09220c242fa81d3229e152c7b0803727121f4c3ed916d0f363a2c109824f295638dc32385350aa5084e10981750a1a0c54189814483a706ec087801901b20bf424686d701520114b7d8613073a13942ef85f5017a0e8419782690a6a1424219853315ba074c02b825b04061dac15e85a50afa364c2d442bda72e035c58484cd174509a636b80ab0c261d5c123425b8176523492183c083770f240dd4213a03201e20ddc10f061204961858124821f3eec00c849106120a842ef85f506164fcc36b8213037639541a8810f085d084e6b38e93021f043c10941bb8152378c3e987f90376043caea82138b0a011496787552cbe38dc09389790e9a167473d41bb8dd612cc1898323073100662488309054217d40dd82130032184c7dd830b01b20a3c13a825b057a09a47b342bd87920292147ce891d2109a6851903f057a422c80f828f0d29006606c83dd04d206ac185875500310f7684880d907fa4252109c1bf212206ee248830905420364109830b07ba184c36b80a909920f2400d81bb00ae4a8489090531d863e3c7ff913d2bbe234481a9471222113261e4972287bb0c2c109849106125a7c25481d1161a13240fc833917262e7c1ee8bba891f06ec098805684270c2c0df84910542036418482130c260f2415e80a507ee09ec1378e6a842706fc02484a90e462d6c31492a10ef64c820d3c0d9067217f4a4d852d17562c2437e8b8e8223044480340198032069c851907f1ece57cc7e041a79ed2084c0d38f6307fa3d72109d08107fa42720d3c1a720f6013482f41a7837e0ff40d3826920b6597c1898212846b08d473a40018002123a0f3c00103cd0eee00083ba83db00040f646d780025ada36ac2350f950e5e000839683bb08d40ee408180020202117c001045d160611a85808a070004281420f846a083a196c00106590e36000838c805f000401740c78002031a368c0012a690ef600083bc8cc3000433046c980021ba2240c0010901055e11a81568277000409d45538002154a323c0010c8d0ebe00083ae856f000415b46c78002271208ac0010229028600080a0897b08d425e46c18002571221cc001087113b600084ec865f08d419746ad8002242a352c23528bd1a6e11a87848b9f00042e745a78002169a17cc00105f1113611a844c864f0004193434f846a0d3a34cc23527cd017e000805e84bb000412e43a980020ea214fc001053d1a5e0008b508d0b08d499a46838002244a340c235231919fe00086968b4308d42d0429d80020a7219dc00106750cc600083308cfb000480a41e38002078a33dc235286119e611a8e228ceb0004760467380025aba338c23522cd19a611a965c8cbf08d49944633846a18ca326c00126e1192600089808c8708d4473463f846a4b0a31dc2351e7918e60008d4c8c6b0004973462f8002271a316c00114f518ae00088cc8c5300046df461f8002267a0bfc00102fd187611a91fa8c270004b46460d846a47d2304c23523d9181e11a91768c0b08d48b24603800258e2300c001137d17fe11a91548bf7000433845f98002217a2fbc0011a6917d6000942c8be70004b02415d800205722f4c0012445179e11a93b68bcb00048a845df800233c2066c0010199084600082108bb300044ee45d3800227922e6c0011431172600088fa8b6f000448845b380022432012c235004916b600089fe8b57000450045a9800227aa2d2c0011409166e0008a428b0f0004522457f800228ea2bec001140515d600089d68ad3000451145618002)) (q (ReplayFast.packedGroup 6 0xa6c02d8761084e0a4c29e891922be010491583cb0a965054a3586a90fbe019c24a405b88fe190a029c075005e52d490780530ef24c4c23f948b0536190a029d6c50a7a00bc90794b500ea1a24166918b0526014c020805b0ec21aa45f7809589da015c1968dff253a027a033c4ed00ce015c1968dff013e192ca92406784f20172020c04107a1014e1e3926722be019c0d186c300a501d60178700809f0c3400e973c805f013c18180750542013c182929f005e23bca95836d059101dea67845280eb01d41e7969c80eb14f403a84ed009e0bb409d861f012a036415490b10526115c03b80a101d20b7462e8b4527b21fbc00c40e98b3611b4387836b068e36a2050c53d05c20b7c1a2857f145a4f6400c4077827614f402b8077013d025609d801f0a7a13b4027864f00ae027c03b8293070501de29e832d035a1c3c30f82ed06d6205440687c3103628b4398872300ee169422988c90a920cc203bc53d065a0edc02b4075860a013e29e80750622160c37986a103061aa40bd863d0ba21d241cd88ab03e207ac074829305420a8c3c7801f0276187c38385a1009e127c7938057065a0e345c28331012a01da03ac30f00ea0a842ef80112a56426203ac0d9079e0c3c1548293002204d429e80750c9e02841c681492a563732050d52b0cc901d618782a905320a4c008853d0b460c34a64807511f2069409a81f5041a558c0504107820e0b5416f8498820f0b741708c92814313b402b832d1bfe4dfc04fc5a900ef0b8c5844075acbe0aa414d8d1d00ea08443bc834e80eb597c5bc88ef0c7e1afcaba406585b20b4c5584053822643d400e81d680a317d4967402b80ca0f3402985b7076a16cc14680750b4e136c23b881f100a543c3da815904021dbc46286b706ee06240c594850dca07bc08d80512de200ac2cb856f0cda01dc3ca87f91e72221c17a8711060d01d61468075052e0f34029807f864e526a03ac28d079a014c1da86b7054e07ec21982f100ba107c1af83d680cb0f3402983b5104a0a34a5c81fb054d014e1da833f0519013e12a830b0c9e0aa42e18266809b0afc38a4039840a0bda01bc2eb08f211ba00cc6ad0cea42ba006c07f0c390006000801904aa0c2409283c90002006418482a105fa0c2c08382550bbe184c36b83cb013600344a98f611f763a2c01b905d07124212006c25501b20aac0068039009a3d0472a8f511eca12746e3404d9f76166401b82270fa645fc8e0903c807340fc7b38fc12116166401b94f0801b09fc7564001809a013c01c803d004e0034000801906120a842fa80bd0616014c49f828a80a703641b0835f06a60794032929f05560954140874f2082014c37a90fd0b7a084c2a0405381b2136402990ef1ba61f4c1128fd91f5645bc7d1405381b20fcc03a8053221501d61ca80751add014e06c84d900a640c44808fee809b00e401e800100320c2415082fd06160132027c01906be00e401e800100320c2415080bd01b20ce409d82fd06160d841a9804d03ca0284145822d009e0f441d3809f032e411408881a7168e0b8c17f41a78f1e069c59a8b49165a2cec38786b72766189c4048306834f245c171831a82232a2c54493970651027e0d38111013e06ec0568ae50b4e4e5c57641bb959e15d49cb8ad0813f2b4c570809f15fd069e34181a7194a027c63a41a7815a317c63393970b0d044608881a70376306c0568c2c837714acad881ad183e05b460e41a798a230c42d393970cc104460ac93b3122e201c3e187b710aa4be408881ad038a139428384a9191d04462bf8c5d19c23152027c04f0515028606c81e50502109c09d8339014205741cb8439053e17942fd81ed034e1d8c6c281ad25ba17e4295816d038e07cc23640a1858e0b240f587531e25013602685e104864a7c123404d86a60954145804f01b2091c05086450006144c5ad8111009a3df47a48dcb1f0901360dd8e6f201640247f08fc7275a01320ddc8bd21d657cc88d410fa986093445e90eb221a0fcc88c404fa53e489a01cc0cd015e02a400080190612177c2fa80bd01b20d8401c830b05fa0d7c1a9930915ba08440f2806508ce0a0402740658f1e04ec2f981a7072e10e414f81ed02ba17ec2f2892d02b62fcc236870f01aa0dba027c0d90b1a238c08782410ea61d3434385350cbe1e842354039819a00e41858339000e00041848479042a006412a80d909b2089c3e987d5106a036400084d900320d8405780ab01520a842fa80bd06720bf41af835302761e3c027806509ca06ec21c829f03da05742fd85e5034e1d8c38781ad25ba4c7c3928e0502b214ac308821b0cda267444341bb91c6043c3a9874d0d0e11c422c8510834f10e414f80ad03d9043e06c84670e2a0a042c64065815e0364086404f84aa191495085e125c207943c592f304a6143c400858f0b7e006a01cc0cd015e03640009483200500061e480390dae026c309801904aa0c2415085df017a036403282ab253e456c47184670ea61884116827f047a043c0d384fb01b20004801857327121f4c8bf804f118e4492027c0d920ad000619c804f1f5a3fbc00082951f5d00062b6864b0fd21f9c8bf8843106a1fd444d82e705d2186400088c9104621540dd80d72622312420b41bb80022d3c1ef81af0715013e2b6864b067200dc9c485af0fa61f5c000917f0fee) (q (ReplayFast.packedGroup 6 0x23b42f0817b0796025c02580030a7a069c01e818900360954322828904221c1402a85df075202ac0c5872b1002043a0c5c4e308ba070c10e417b80960004b8c4117a2223b0c4688ffe81f33a2c7dd88d1210903d6000804b885203d408b804b0c6e23b447182a905360fac0c640f582f65c6419c8117005223b42f08ff30096062c3b084330556006c12a8645055210a48ca81b31f2e531446887910b5e1f5c3ea949b0fee20d417485390b7e03d407c94b90b261644411881b10aa105c63283e71975045e77183bf11da0aa4214919511da006c12a86450612045c0329701117a3c7c1fd910a822f006c12a88ed0c8a019488a88bd2005012e025811711da425208bc1a9022e012c1fd90868353012c7824117885201fe8ca8116809723b49c5804b036d019676d899b1f25012e025817b06a65c62025c5e12bee17840bd828b045a5c6419c842911da0aa48ca80651a1612b43b083bf086605cc0c4801b0616108c0fe82cb0a26143c1d1848d10261a649cf81a900960824ae7864d2e0201fc46b86c103ea31044af42098f1e082410980d5043608640fa92351929086e360831f151108663c7821927a631f46208c5b168624d44034219aa1248d4613421397e22ac45fa950917a90826a4d82d70d822f6448b81f483fb0efc0bd801b11da19141f184931e3e23447754065882201920fac481182106de476802082f723b4154842907964bda032c17b00ca19dc0db85e1079652343c5858b0461006e2f088ed227e178421480a5232a0e0c000801a83e702bc066401bae321784219825511da10a41e5801b00aa097a00dc51d097e029489583f10036196415a851283e301cc01741918322066406c802107920efc24984fb032205d40f98f1f03e23cc20f9c4fb03e64454457900283e70fec88581f1915e5c020f7c0a51e5e006c1fc912a83d721842e396a725f9079e1b187fc83cb02cc5c541d78bde0f1c2b541d3a696541439e85448283035c0a041c781ae214a088c11104c1071647695a0825b13c409640ef83f203ba0ddc35b0e5106c63a98456834f23b40f241a5804618b20c5c8ed0631062647692e082f723b47fe416f877a0a42095c54f089904961709260822b008c08a411b8c2e2b82063c44f0ee900e631785fd0072031a088c43f05a903a648295a281bb308486b40a19242075416240778c8256fa03ad23f1d0a080a032c77711da17743198666809f1b0c2f340499c960f2c28e402f80460194101802f009e06b403a83750b5a07e43008b6f00921dbc03b8b75085a2dc406b84d3037e0e2c397872506722a5c0a98693013f1d6422d407780ca01d402485ad009e4c6c0174075805e013c03b807505ae0eba027c065009d00be032802e80ef01d403b931b0d9101de032807505b610cc02b407580460194101804f0b4a00bc024876f00ee114c04f807503c619fa04fc879270901de219860080eb008c101880d00ce4f5c35786b705da559c2d540658c56019403a82dd163e0ebc5ef931b08661b2203ac0650c56008c2b085470aa2173421a834929be208c40e8881103222cc071845b00ea01dc9c286c880ef10b40b6852308aa15a203ac54729be208c440881b03f6008c21a876f11da10dc35a83e70c424e1429388470b624caa032c02305a20b4c1d783bb0afe0aec3b1870f035a01d432486b500ce21e446580e30c52019431786c90cfa14b2032c2d305a218ac216851b00ca1eb4963826080cb0b4436387bf00c901d616883bb05a615fc0d683af0e1e008c15d87630c5601d4363806500ee18a404f86c9085a05b428d826101ba06c41c296c905fa1faa04fc57f0cfa07f203bc763041101d6168802305a60aec1d787630afe0eec03a80770ce6038c46580670d6e595c1c2407782ce008c3ac814d0d925b240b781a30cfa0cec1c283c7045e0c74287902480eb0b441dd82d30afe0ebc01182bb0ec618ac1aa83850d6e019c46580e30c5201d43178a070d9101d6216816d0b9d019e3878379101a08ac029c2b12629013e5818b0905ae16a2024cbab16f60b5c1eb402f971e2db416b857c804714f4300802f061614f427680490a7a013c033802309ca01d401780d906ae0d8c4be82a90b1a04ec1e8829b0d0a457c3758057013e0cb44fa8076809301d4033804f005e036429e80e9014211cc1b182a90092187c149805281d3036410c82a8814300bc29e804f00ce008c39184a70142044403a80d901d20aa2088c4d10a12079c4d640e98a7a00bc14c804f00ce008c39184a7014201d406c83ef0041028637c8641253e26b45a5829b1a8d008e254802280eb00040174067861200ba027c3c9009d014e0338056809f00bc1b1801f077e119429e84ed0da6015c00f80d91d72529430b9115265e44fa017c04f00ea00bc35086a7060a240c1cd8321043e2392017c0a100ea1a8435386a9005e013c344853d22be044437585d10ec21de41498094809f03a4029801f005e0f441ce804e822352d4381948b05361812027c0d9005e52d4050804f0ef24c4c433869a809f014c52e80750d5214f4391802f09da187ca5a801f0d12017429d80570eca196c0c0957b08360044027873881d301d401787490256190a050c02f241d019e1c6813d013d016e04f805680a700bc9078053253e4dbc03a805b05360924321405b805e01d4029936f253e) (ReplayFast.packedGroup 6 0x46cc35986b1233103864068771263e1c3c9eb93ed07ce28b49fa920d0cda038200fc06d003d0ab635b83430b7655a2004c391055a0f7c004883f108620a43e78447073d0ab62258829073e1114221922e851f1c3c1ba830704c6205c18b93d684c707e41ff42338046009a114c3010969086e22f840328cd062e15d818b18be2d1c2528ca8838b4bd4b8a82328197041411e81c50492057410a834b051e060411481a880ff032c03f96988197036406594a501961ae4380805d17de080c04b81c48197036410d80cb0796098a065c21b00ba09ac3808057012e071406c80cb00ba09ac11287d5106a0f2c76f83ab0dba0f1c88b421b81b2017413580cb044a1f6445087d5106a335415383cb21f507160e2821b2a46084a153c2a70dba464c34642a781b2450c32583ab222e0f0c87f4251873a12bc31c84c2848f462c128875325d503d62ef81508183037412380f5125a0302041c00b002a020c2ff42a3804e1e2214fc693039e566c0c541b58672193c14b8b330672068c09a95710c9e015c14b95cb01fa0cec10197090eca1c3c34981f903690a5e0df829717560a7c5e5802324a50a7e14b842707ae2ecc06b8b1900ae2eac3b983d700460dea14bc02300ae0a5606c877c83cf08343618832820f23e41e781e68007000c08341978006065a04ac00301290a3e001856483db000c0f6428380060e5a045c0030115015e00180568103000c040427d8006140a13dc0030659058e001816284f3000c3c340918006024213bc0030af509a600186ba84cf000c25d41158006045212fc0030871097600184ec8033000c00c425b80061a7212cc00305f10936001825c8493000c14f424780061a0a122c0031e41090e001875c8483000c3914105800604120d2c003034908de001861e8463000cb6a422f800625aa10fc0030bf5087600185f88437000c61b4219800617ca0aec00302b9085600185e88427000c2f2421180064922104c0030ba507f6001859a83eb000c5f941f180062ae20f2c00318fd07160018afc8387000c60441b78006125a0d4c00308d9069e0018334833b000c5a2418d800630b20c5c003194906260018c9e8303000c62e417b80062b220b9c0031931053e0018c148263000c178412780060b9208ec00317c9046e0018c0e822f000c593410f80062f6a086c00312e1040e001896c81ff000c57040f98006324a07ac00315fd03760018ca68183000c62840bf8006305a053c0030505028e0018c0c804f009c039c0d92129009e01380730156028c1fd9087212e029c1df8393211a421433580c1017e3eea060c3cb1d1502fe10a85950ada371c4688d050fa5028e03983c901463c12013c0730792028c78280732df6009c76c83c9015615b41fd83bf1f76119474580f9210e421410a95af0c1e029c1c7859503d21f4c443908d017e1122051d41b014502ae1e4909280e70f2484983bf210a3eec30580730796184c14780bd212207a445788d119fe0fdc0ff875f268901ce0398f04814b000c0458cb30d761b3425840a3800201fe1e5870100eb48fc742840e80e7100c848405b8006046c572405980062bec30b8af6808b000c1234029805200f6001803d168a0b7419a403d85c20b7c1a240298006016a00dc97d0e01004e10180fd18962ccca6d9708800701cc0098237002605cc00187772959000e0148013000601141b383bf00360ecc01e401b8026006c476800305fa0c4c219818900b2144c6c6850f08e60e8c24684c7024e00bc1b882f3211900f6322803c808b004c01483bf0866062402c864506124824409850f100200f2014c43300260ce402c801b000623b432281b31f2e063428e802f04f60aac1548ff30052531414994e129360112009c05d00b201fc0398059014616c403a827d002645c40d1800311da006c0328181087610cc0df84e91181028e03a80590036000c476864501460f240528f2f213e09dc07b82b68147006c00188ed0a3a07c40c6407f803606da009c01b000623b4b908701002501d602c8073003623b4249407380b2006c47680698796008202cc429003601fa028c08d010a19ec5c586d103ca08d2025c4fd055901165898453179642b45ca401f81a6040a00dc01b0002000c476801f0796011402a809328d63894950802f1f6e3f041f98fb8808b047400d403d822e44e200dc0010a7a006cab88003007a053c098803d8006011401e802f0c6e38dc066403d87923a1400d83c903121b5c0558613073a000c476864504060adc91f81c322e226bc21480fe8037000c00d803d008a504cb7c8074807b377401e80a30bbe006c00188ed0096233c55084751ed2240c060404ba0ca41c41fe906c807b068c01e800300960f24028806880970c3c00d800300e900f631b8a85033a462a00dc003005e01cc001802f0c6e38dc02e80cd0866265c6ff804511da144c24740038096191402c84330a262d6c2ef800301ea006c12a88ed2e323b8c01e8055012e0544087405982f60164184971880b3012c00080970866012c0bd83cb008617840b9818911da0a2402a85df28d63b44187830304220ea406e8059048a0714095810c81bb012c0bd83cb086623b4021830f0bc23b44a3580550512000c0c4801b04aa555430484bd07d2071491880dd0b1e1704a61417b82f6062c23983cb04aa34ca0c5c04b0002)))) (q (q (ReplayFast.packedGroup 6 0x3c00e803d008e32a464d82bb02823202023c5bb031a185c93088ad114a1f0c3d38819109a22cc02380c5056a07e40948101081631ec03881d50e1a29042cf93f51ce1011e28d845504c100760ff81a504ba0b842dd851b2c6e0982007c6ab0352067406e81e502e611540d788750f8a4fa2002c4270046009c007801d0bea1de40ff830b000a0f3c48386ea800b07fc002800f0616193c05a927c801f00742fa877903fe1eac007824f0dd60f3c000864e801f001400e87790006008c2ef8233001e477c06c8001069e077447792fe801f144423594d71d96003a00ec427003900f60ce8b49167607845a0401d8006007401e85350ef2008c06c8af9020e02da01ec02301b208e200ec0030d5600143bc802301b207fc28894d7084e003c01e801d07b23b2c09f8d1d008e0f24adc96a10d964ba473e401d88d611a425c801d27e2237a01ec5110d561a24b1f803d01ce06a414681110c2e44da01ec19d16922cec3908b40801f126c59e80c50116126c6478c79038e2b6a002c6c300061de42138b5901b2008c15140038006109c0b68005007a003cb2a86a70006109c0b68005007a003cb2a86c31dc21de402780492c1a11840be8a4703820d5c38b964903be195a024c00f0dd607fa007c003084e05b4002803d0d861de40118051001e013c06c81ff079e175c2e5860d2ada01241e490950c9e09dc1349573041501262e585d72c361b6c230817c807b04ec0ff818b028a42948d8843d007a01241a68060809301240964061813202cc115813d00c102ce06e828d2c66320a04cc345033a31bc59d40618a021a4c43184890b7621940d4819d0f521ee403880c501f500f60ff803d04ba045411b8241078e14141a6813d2d36218a028c04f000a014404c81ff078a1192028c005009e026409d800302da109c06c90a5004a56e40a281a503161de4b16815303be014429b833900c2139406c81ff212a09a43c780b30c2e06a40ce81e5030201c409e80d7035a1f02059c28d1692320c6308071027a035c0d6818480c300141044051a12a26bc02d4025804a118c33c404f800a000c00580150772013c8528516809303fc54482b515b10016001820d02ce00140058015010a07241dc848b029a4f9494b8678800b07fc0018049000a059c10680d900a215ac0a68061099e118c05993e5008e0f1410d849504ea137a059c607159a02cc01240518006039400280d90332014403440e5800a083406c91d1034202340428607159a5b14107802f15f10126001820d01b207fc02491d1079e132a024c003000a0364024805100c2133c9f283bf09d501860b3820d2c8a0ee4352814b02ae0f940f5405182ce497c106816d084e15ac0e48051011a03941f580250a9a118c1d280612c89012600180f9031600140b380d903fe053403583cf009216ec0d4819d018a3bc4137909481f3482ca6b81e703ae133c0c8400381b203e400181a502be1df4146415f83c6000c0c5842706ba069407c81ef0c2e2d2464b8c83186207e406280d706ee057c1f081ad18c107be00181a500e505362ea819124dd000e0a680f901b2109c00180290efa2d22001c76b03fe07bc170817f022a000c28d85070d6a189c1fa857e83df425430b818c829b03e40f1820d0a1248dc53087610e821d140c5842702990636136828c829b07fc2dd80d9052a07fc2dd80d9029a4abc0e4818d232a13840f7946b241107be46f83c903dd0a561a280291676121484a802722f906360ff85bb031a0a340bf826d856a320a0c6c6170a0e42548a2802f2cbe0b2207cc1e3041a06a40ce80dd01f207e4062850704da142491b8743084e079406b818106ea06b4397815f27360632136c0dd033a141c0d480c503f203e40f1808b04da062c3b186930e4a0602136c1a9033a03140fc802306ba109c0c681e506ee057c06b83e1035a06020f1c1ff03c6008c13681a90e5a03fa136c1e3004604ec0ff820904da0a345a48c9700e2056c8e987a5052a109c6414295851a035c6308375035a0eb2136c1e3048b008c14a42098046036402d909483c703640f18509031603640ff82090352091407f819d01ba01c4283805d0a3e3b0a104c1ff04121df400182370c2e3c941a285072275078e0c581ff04da082430b9095022a09043b5813b05c200f4001823703c628ca136c13b0116091407f819d01ba1e6407c422b8116126cb198c7884132b941468f25192d0506386814083ff015c5d585a5171e129458441e183c21c620dececf037a393a0e3c1ff038d078647988ac825b136c104861704560784136832905b204b496f815d057e1482115c1e104da0ca427984da83c315d426d832903c2057416c931d103a22cc48d820883c3136c15e842b01b207840b6822b0ae9078615e842b03c214242ba80d904570ca42ec8209124623543e187650c2e141ca92829305b251942f841e18842036419485070412185c15e842b0eca109c71885210c4e07842ec85750e1e248ca9288cb11a60a4c11588a90d6a1af432983db080e375c01141e184120af421586170652141c21385210c4e036471882d9027657ec11b82a507b659240f083610d3d0a96194850704121d9435a85750e1e0a94b7742bf84121d94194929f052654942ba42bda7760ca45038574856b03bc90992a685630bbc6ba40e18e1e038498f93ed145a) (q (ReplayFast.packedGroup 6 0x1441b0892d029d01b602081f100c213bc087406180da007c08d8061008207c43b48127040a0164028807108b61414ad8813d029e155c01e870f035a56049b282ed10e501c60f885490aba053a036c05906a60142030c12700c2155408d406180b2014403081bb029d018602081f12b62116c1a5810d0206049c0aa81c302da05c436784c1064a028a020c05900a20104087806d003e046c08b814f02ca0d640388061013d01c602c805100da007c08d81170082043c0b283590ed2049c1028759007a116c04082fa80db0104087835d003e046a020c05900a20c4c04b8041029e0cfc02c80f100a101062f18365008250d41444061a63a207445980e3023900f65f48b1d17be047490b85cc80630cfc02e401f8062007c5fb8ac3017d00c62a8801f803e049c30b856112c6173200fc01f022e2b0c58f401f818a25bc00f811d05c62f7a00fc207050a016400f8767007a4e448c780d301a203149c984ff0142081c142887b109221f4434861709ba23f4018840b08121cdc31188e9090e20a4418809d230a20fc42c879d0d1622e41ef807927be1a4410b405984aa016202dc42716410166017806101b24254036805b0006014430b8b2b084e2ffc15a86cd18320ce402c406f957a485c541406d8006016c01780bf022e4c7406285072372208a030c003005e0184690811a80c300bc06c90950c2e000c3b9802f00b601446098b2b018a227401e84fd01420ce41a3806b026a068c55e405b805e049c06c90950c2e154202cc77900164c4c907888480a300bc06c909500ae185c5bd401781b2002c1e4800305420c3c1e7864f040601741a584d91c3e2be4a6281b3001e01ea005c3cf002e0184187952b27b2002c18785e300460364181812b047218e431a8045015236da005c5e30046172c2eb80d90016016a00bc5e30046036484a83c90346014413c81cb07fa0fcc02c86ed002d016601181cb0c9e41cc18895e911de54acb5881b11ade55b42998db11f71002e03681a3002e1b1400540178bc6000c01180d9212a175c1e481a300a209e432781cb07fa494c02c93d9060a060a005c63f0bc6008c06c90950bae01b402882790c9e597c451800b002e1d1a036c63f01b2044c18788ef2a560a72030c1130bc6008c2e585d701b21d2c3a986bf0c0a0a7402dc2a924762be2028c5e3004626ba027c5710b01012e09e834080930aaca254047834e07f409895ed0351007e08b812725e2047200ec12d15820b8c0bd400f85ba0b8c02b4009a0fa1004784400584b24252001c0050046036402380030efa06a2001c00f03fe01c400f8a89001e07fc036806f003a081c023801f00060014011819d1256568c063887d10f6076406880d710d2212459d84312d8e2cfc30b85c5254a00c4204840b0e7a188c31285b9009e002425b40479692007e001800f00d600741178005004607fc00f80dd051a031c03881d515ca2a6409a969c803f0014011801d0aaa011a001c00f017a01ac00e822f000a008c00180d90072007c023853110fe22a4b6380c5033a2d2438c861716764a9489d85b101762254010401f801e07fc02380710cc5003e00e80050046000c0ff801f008e01241179461040e03640ce8b3b169224acad180e901da21fc06996c71152012c30b85c522d600c42dc85b50c4602f4061800f07a610642029115009f22e418091850d1e5caa024c01d008e007c0028023033a2c7c06a80e8803f007c023c28d03520914002401f803a08bc0028023007900760018048800b000c02382c3000a07e45a140058006011c5a18047000600740ff8ca1000a32244ca82c30032013c64886b500a21034030813924c2188c312805b118621b43d3801f0c2a03140e6810108820764114405b8006011c0ff801d19420014644804f19221ad4a9c85bb00b5018635a95390b76229c45f805b8dc21a4c65140518586006415a8c7c809f011c0018ca1058600740ff804f114e22b445f8855055a30ac9d890a526ea31f2027c047000632840ff8019003a57c49304047800a00740ff804f031616ec1a6847b10d6126c349828c800b007400181ff000a011c2dd805b00c201cc096823715b20144337407383fe000c00e8005008e016c03085bb14ba0d3423d883b02ee514428d8879070a0b54313884f214a4d6c1d3826107aa104a030c2c315be58cc63e405b808e001400e800303fe016c16195f515be3c9402e8c9127620d9a02dc0470006001452e801d03fe013c2dd834d08f605dca28838527620b52027c047003a07fc2dd8005025a0144027852880a3001427e8a88809f001402d40478006001400e81ff034a0aec571807119420aec6978b46801f190406c9189049a0f1c0d940058316011c035801d03fe16ec001800f1686006416180051945003e001803900d600740ff85bb2d8e14bc43c887b10fe1ef445988a9098a012c170800e8097194430b828d1a5e2d22023c003008e0126651801d0c2e000c0ff801900e5011e00e81ff0b76011c1a28b492d8e185c2944047800654e400e81ff0c5e011c0bf828d0b7613f406280a1026a068c19c81d2808f000c317801d03fe4e1443c887b10fe1ef445988a9098a185c092800e807b081c025401d833a000c0c481a903024c6c06e400f8afe0d140d487710b920a3433e80e0800b185c0944003800a000c0ff86ab084e) (ReplayFast.packedGroup 6 0x272c75e805f1d923a5ca21885d037203cc0ac811e80e304ec045803b027a073c14f82b101fd01be003806f037a1c7c0628e4880df38fc2018e5c80cb001c745402780020f2406c8027227e0364013909500ca03dc0f483bf2229019606c8f30804f009c05583c906a60d8419c8f2f01ee0e0c01582930c2e011a013c06f0616095401682230fa61fe41e48007051608b41a9835f06c2036419c800d00e2009c3258383032e0304149804701ee42b478789d328ae0192038c4e50af2095401682230fae1fdc1e48007051608b41ce835306be0d8419c83d3070604eca2582ab004e192c06f819729c203140b18221070d01be1e4806f227201bc1e484031e5d01be003806f004e192c1c182931182016a037c0270c960f24003828b045a0d4c1af8361032e141c060406b800e3b1a02fc0071c8d003602f800d0792001c17e83031d0a068c0024025800e009202fc00d0792001c6cf40458116185c0524041800e01d2012c1a30049003618183050019009600380050c9e3a142c1800b04210036006800101b2136400381090fb620bc0128d6f08e607444c186f507e61d447c388e9224d009600381a3001a01040128005186a0014150804526ba057483c4045a82e129c4c1809101fa3be2012d51b1d55003617e802501b200340044025808203640124041800e072c01fc26b00b9009626c942f0fb61e6c0038037034600141488c350bb6251c755951b1a2201841e2804f02ba41d2006c0071ade0034138805c801b11cc26f81b30ea2395a004c5bd1a7e100437a4007800e00240ca8147031e0364058823480130f2c0038309000e03640048005079e00fc1448025084e003407a815105520484091805f25fa14d40b4400d800e0f3c06c8009000a0c3c02e8ff3044a1f5441a87d91142021c01f84730d0205242de8041001a34cc15384be8083017400283cf05123fcc154841d01720104153851c804b001c1e7830f00ba00fc01294bb0a262d6c273971e804b001c06c8009000a0f3c144830f0e02017423985bd20f2135c0654007804a001c1af80091fee0234042802f07960f1c02284910079011607691891716181c1678668800f0f2c003403b82ba087c109825f0492361410e4007804a0ce401d8427000e00f606c890e80770024002802504fe036419c804526de001c1548e1f00823e5c01e40258796009402e800900760834b6092af00ae0a5c0018b330676485cae5403b804a0f3c0048005010e023c416807f00ba16243ed806d078e01bc01d882f01b23fcc1cf84731a2a109c344807300d60184a91857703da084c12480bd0dbe140409d872504bd01be06c806e80db036434d94b5241e283414d829d055101aea6e91c509f50096012809700120a5c049802f04b6159c042808d079e01fc34480d9008a0f1c2a99189253e13e487a8293053604bcb37830502c204cc1f68d25012a08e2012c3cb079e20b41e3804500e20024002808f010e01ac02e806d00f209f42fb851501fa041403b84f506e6007c47180251bb101e61e7882d078e01c400485890fb620bc06c8ff3000a01ac02e94f300de0e7c0398079047a018203cca5d02ba085410c82131076056c1d8887d08fa061a037c06f20f101b61e3800901b20f3c23985bd1a66480403690fa80e300241e785890faa20d43ed882f0da61ff41e3851301b23fcc00494f300e20e7c78692510a7253fc325911480e703643c48055223901c683c90fb09ae14e2037d0fb1ef601b687484d71179018609d8697038a1e0c19580ad02090106154944b15f100f601c82150492097c4fa81ec801301041e5803d01b20174139826b212a0f3c004405984aa000c13582dd05be011a020c04105260954001805905ba0b7c02dc339008d016601e80d9008226ec0c9819b079607da020c3cb04ce00f612a809280631bac002c0050082008c01880030402015c95f882300a2000c01882010082008c01e805680a3014458c4005808203640118004808301041eb80310006080c1a5820100b2232440e88b300ae09640df860280b30104018820300060d2c1008057269e207445983d7037e5bbc2be40418062000c101804100ae247c41182e300a306fc95b404180ae0b8c1008b19007b06fc28c4031800608dc09682051556015c13c81bf011100be01780d9212a096402b801f00061dcc01796411036477415c829301aa0364a3292e4803f007c2a381f517ee2c7c252803c803f01b400f8041006201ea020c06f025900c6018804100b201441af823b00ba0cfc2ac9217163500c600f8abd00b201441af823b00622f7200fc01f00b6154402080731832156c038405b80f2007e00f805b0a4e0184020405b8082026490b807316520264020855b00b50266039843506960164028892d00ba0d4c2ac407b80e6010421a8b29242e306203cc01f182501be037804080e7016402885e300821dcc03c845b00e6154419b8d6d061e158401e8563035a1c3c9b2812c80e701cc036c01f00d901e600f804100b2014403681bb00e615442b085590a0e01ec2b4850900f101ee02092df084e148a03cc5e301b2535c096833d06c21492039c0410ee60b8cb208821115201cc595871900b501ce020877305c6590441187a7242e03bc038c42717fd01b60208c130a4e018690b8b24808302fc08b806d008207c4030810f00b2))) (q (ReplayFast.packedGroup 6 0xf2406c84730d46020c067802b000a1e0c08281c5065603ac3b28627051d00167b8806500ee0464a344003801200041e48003050e5b04188809d006a024404984a7004a505a001c1a3013a08da000c009079e0c24004830b0792000c2f1828101b20d7c1a982fd002a001401d8000800b036400483c90616000c17e801506a61e3c1af813b0bc60a0419c85b109521394002808b014a024c04b80a9015a056435b80130ec61c3ca29806706de02343dd88cb0566142498f93a3080201e2009c163070e019c40d400580120f24001828100030264000803c8007000c011800906160f2406c82fd0029000e00980050276002418583c9006a000c19c80d905fa058c1c388231102206400a8237034a097401482df05ba249c0db82410952129c21e8a410a12029a00ad09500e6006c028401382ea002418583c9006a036426c82fd002600541209095003601ca00ac00906160f240ba803501b2136417e80130006058c96a8243067216c400b8039070e206c410880d115200540138057005e01fc03d86210526006432a4027800606ac059801b04ba00a416f82dd04ae1c6c0fe8d1909ed006e031805f0216016200ac33900120f241858243002e0d5411880d922c200540008383052600644a74017a5aa08342b5861a801f0fcc01f40098012011400480470ffa003c013801701b210548ae80052cb6006c350800d0096013402a851301110136004800f082a0014b2d808f010e01b4013404b827603641548293009a01bc04980a9014a02b40258094808f005c004830b06c2008cb4c404586124c6200bc009002e1ff40078701082a0014b2d808f2df1005e1b0802300dd003e004800f0e020c3c0048563001e0a5c9d7805c801f0d8c004c00906720114007806f009e022a007c009008a003c06c806f0126022c1a580ad010a01c400b81a902f21b7c36c80d506f204ec05481ad03b62054052805304c5011600480d9008a01bc0238009067257dc0d2804f861e02aa023c00901b2003c022c06f0062026c0428104806300140018347046d003e037800906720364afb8003034a003c1bf834906760adc0b2817f248215f406484528013002402e4027851200c2004c00101b2003406c82a9052601bc0138009010a027c02d8e1f01ee236c021402780ba57dc022800101b20aa4149806f0033000c01394a10031011602e80012bee03641548293008a1bac013806e808b109c06c82a9232a0c2c106830903920d54023812f00ea01a4106914b0392109c0cf863b22c205841d1921d01620904022909480770aac01d402f855600ba00fc04f003d001e00382508167001c09b404d809a007a01ac007006902c6003914880fb01f400f40ad855607b2040c2ab010102ae00386b881530aac12f40a585560922051c41d003d02860039032813f001cb80409d800e34f204dd515003d02669b7801e812f0aac10f409585560872049c2ab02b90236155821481170aac1094089800e51fa042c0072949020e38a801e80ff0b3400f407b858e007a03cc0071f4501de0038fca80eb0a6400f4073800e3eda038c0071e8d01be0038fba80d7001c7ef4065800e3f52031c0071e81017e0038fb280b3001c7324051800e3f0a023c2ab0495010e0038e6c8083001c7d7403f800e3fba01bc007200900ae076801e804b08f400f4017800e4002009c007216a3e5493b8fe6801b001c80140099dd6001e06c8009006e0014015802f000e4a3c00982a10bea0032009c0090056001c01282a9006e00140d18147022604d4ab8800b002e00bc2d182c100c65cf4009805c806f00ac0039562804b00dc18780090056009401b400d8012003412340378056002401b803f00ae135430b817e806f00ac38080408057010c0048037000a0d5413d830b0012000c00781bf004600a401581fb04b21cea021c03700020aa41498058806f0c2401b800106160aa402183c915f208e470f8db10a6a465c0b54043800e119201bc0090006425402b8339267a0964411861700a1009e001825d005257b413d400981b200dc004800705220f2401380470c722bd201bc0d900bd00b60a38483041a020c0a1402781b200dc1e28037016a011c035804300ca009c016825509b2089c3ed879b21fa16f4239950b297605d4688911480d7019401382551e6243f484a80f704ca4452032c027005a0954aae87d322fe011c02f80430542019415580cd03e6026c8e0854307e64142032c009000e017c14382910b460a840238043017a009c01682552aba1f6c4178579026a003400f837903e617d42ed825306d219c407a813b066611cc0a9839f20f2092412f81ed050606b439782af26fd017e004800705220a1c154805f047a08fc14c86d5001601840b7405f8552009c2af40478012003418880b5006f00240038290804f002400383c905210026184830b04aa00dc004802701b21bd42de40378012036401390fc80130c24000830b04aa00dc01380d9001100de01b802701b243ec78a828107f60aa470f90ee806f0c2c12a8007004e00dcaae87d70fee0d4c06c85b1051600242d88cf720f2037c1559226804f0c2401380d900d6009c023800707923b12023c00104aa036c3e987f9004e0f24003828b045a0d4c1af83610672003418580650c960e0c09d819701820a4c3c7804700de139472d8071091a) (q (ReplayFast.packedGroup 3 0x176c000801f06f2024c05480ad035a010c02082af0065002e00280090002002c030400d800a0024000800b00c2036403782a90012001401885db00020f2400f80490041001e0048003061e01bc000800b2ae2001c009800d010200da006c0090002000c03783c901b2004403e86a5015e0034007806a80270004004800b00de000c18785a3000e051cab88011026a036415486310526028c0168095015202b405280390681001eab88115006d0016000800300120f2406c800700ed000e004800100160f2403780030b06068c04e8237012614fc1438025003a0014a0e80a10121001635b812d027600242c180010016) (ReplayFast.packedGroup 1 0x241e7800300020c0c0058005000e0a1c92681b48017002c00682a1017a002403780050062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35954 : (runProg 6 (evenMask 217) (s35954,get4 s35954 0) p35954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35954 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R (R (R Z7284 u44 44) u82 82) u108 108),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),Z4771,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1943 38),Z5490,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2739 113),Z6623,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3762,(R Z7530 u88 88),(R u100 Z174 100)⟩,⟨Z1005,(R Z4904 u78 78),Z1005,Z1005⟩,⟨Z2153,(R Z5730 u96 96),Z2153,Z2153⟩,⟨(R u113 Z2955 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z377 u40 40),Z4028,Z7763,(R Z377 u40 40)⟩,⟨(R u90 Z1318 90),(R Z5056 u126 126),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u38 Z2365 38),Z5995,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3121 u108 108),(R Z6949 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z579,(R (R Z4470 u93 93) u96 96),Z579,Z579⟩,⟨Z1624,Z5239,Z1624,Z1624⟩,⟨(R u113 Z2568 113),(R (R Z6276 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,Z7135,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R Z7319 u88 88),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4807,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2010 104),(R Z5596 u93 93),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2806,(R (R Z6679 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R Z7565 u88 88),(R u1 Z206 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),Z4930,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R Z2183 u108 108),(R Z5748 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z2995 90),Z6826,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4116,(R (R Z7808 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1366,(R Z5094 u78 78),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3198,Z7007,Z3198,Z3198⟩⟩,⟨⟨(R Z614 u108 108),(R Z4548 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u100 Z1752 100),(R Z5262 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2623 113),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3392,(R Z7176 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R (R Z7418 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z950,(R Z4845 u93 93),Z950,Z950⟩,⟨Z2086,Z5639,Z2086,Z2086⟩,⟨(R u127 Z2852 127),(R Z6714 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u38 Z256 38),Z3861,Z7648,(R u38 Z256 38)⟩,⟨Z1168,(R Z4980 u96 96),Z1168,Z1168⟩,⟨(R Z2238 u108 108),Z5843,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3049 127),Z6873,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4204,(R (R Z7847 u44 44) u108 108),(R Z483 u26 26)⟩,⟨Z1402,(R (R Z5143 u78 78) u96 96),Z1402,Z1402⟩,⟨(R u49 Z2515 49),(R (R Z6151 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,Z4716,Z693,Z693⟩,⟨(R u100 Z1847 100),Z5303,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2671 u36 36),(R (R Z6474 u44 44) u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3455,(R (R Z7213 u82 82) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,(R Z7498 u88 88),(R u65 Z127 65)⟩,⟨Z976,Z4883,Z976,Z976⟩,⟨Z2121,(R (R (R Z5662 u93 93) u96 96) u126 126),Z2121,Z2121⟩,⟨(R u104 Z2897 104),Z6747,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3885,Z7683,(R u79 Z331 79)⟩,⟨Z1201,(R Z5009 u96 96),Z1201,Z1201⟩,⟨Z2345,(R (R Z5934 u44 44) u108 108),Z2345,Z2345⟩,⟨(R Z3092 u44 44),(R Z6901 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4322 u93 93),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1435 90),(R (R Z5186 u78 78) u126 126),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2536 113),(R Z6202 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3264,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z744 79),Z4746,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,(R Z5447 u93 93),Z1911,Z1911⟩,⟨(R u100 Z2692 100),Z6564,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3500,(R Z7253 u82 82),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z7288 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z4777,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5496,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2750,(R (R Z6656 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u100 Z180 100),Z3767,(R Z7542 u88 88),(R u100 Z180 100)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4910 u78 78) u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2159 u44 44),(R Z5734 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2965,(R Z6798 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u104 Z383 104),Z4040,Z7768,(R u104 Z383 104)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5062 u78 78) u96 96),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2375,Z6008,Z2375,Z2375⟩,⟨(R u63 Z3125 63),(R Z6956 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4504 u93 93),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1630 u30 30),Z5244,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2573 113),Z6311,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,Z7148,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R (R Z7357 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R Z888 u26 26),Z4811,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5603 u96 96),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z2815 63),(R (R Z6684 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R (R Z7592 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4935,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2188 u108 108),(R (R Z5752 u96 96) u126 126),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u90 Z3007 90),Z6842,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4142 u78 78) u93 93),Z7812,(R u65 Z446 65)⟩,⟨Z1381,(R Z5100 u78 78),Z1381,Z1381⟩,⟨(R (R Z2475 u40 40) u44 44),Z6064,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R Z3202 u30 30),Z7015,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z618,(R (R Z4552 u96 96) u126 126),Z618,Z618⟩,⟨Z1785,(R Z5266 u96 96),Z1785,Z1785⟩,⟨(R u113 Z2634 113),(R Z6398 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3399,(R Z7185 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3672,(R (R Z7448 u44 44) u108 108),(R Z87 u82 82)⟩,⟨Z961,(R Z4851 u96 96),Z961,Z961⟩,⟨Z2099,Z5647,Z2099,Z2099⟩,⟨Z2866,Z6727,Z2866,Z2866⟩⟩,⟨⟨(R u86 Z276 86),Z3868,(R (R Z7655 u44 44) u108 108),(R u86 Z276 86)⟩,⟨(R Z1177 u88 88),Z4988,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2300,(R Z5849 u126 126),Z2300,Z2300⟩,⟨(R u127 Z3057 127),(R (R Z6877 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4224,Z7852,(R u90 Z495 90)⟩,⟨Z1412,(R (R (R Z5147 u78 78) u96 96) u126 126),Z1412,Z1412⟩,⟨(R u49 Z2524 49),Z6162,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3252 127),(R Z7049 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4726 u126 126),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5308,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2679 100),Z6534,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3462,(R Z7225 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3719,(R Z7506 u88 88),Z139⟩,⟨Z980,Z4887,Z980,Z980⟩,⟨Z2130,(R Z5689 u93 93),Z2130,Z2130⟩,⟨Z2912,(R Z6754 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z3981,(R (R Z7736 u44 44) u108 108),(R u79 Z343 79)⟩,⟨(R Z1205 u22 22),Z5032,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2351,Z5959,Z2351,Z2351⟩,⟨(R Z3096 u44 44),(R Z6909 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4346,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1468 u30 30),(R Z5190 u78 78),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2540 113),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),(R Z7094 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4750 u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1919 u102 102),(R (R Z5453 u93 93) u126 126),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2701 49),(R (R Z6582 u44 44) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3524,(R Z7257 u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7292 u82 82),(R u65 Z22 65)⟩,⟨(R (R Z810 u78 78) u96 96),Z4781,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1990,Z5504,Z1990,Z1990⟩,⟨(R u38 Z2761 38),Z6666,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z184,Z3793,(R (R (R Z7557 u44 44) u88 88) u108 108),Z184⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4918 u78 78),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2169,(R Z5739 u96 96),Z2169,Z2169⟩,⟨Z2976,(R Z6804 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u104 Z397 104),(R Z4047 u126 126),(R (R Z7787 u44 44) u108 108),(R u104 Z397 104)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5068 u78 78),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6014,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3139 63),(R (R Z6977 u44 44) u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z594,(R Z4527 u96 96),Z594,Z594⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5250 u93 93),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),(R (R Z6332 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3331,(R (R Z7164 u44 44) u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R (R Z7372 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z926,Z4831,Z926,Z926⟩,⟨(R u104 Z2066 104),(R (R Z5607 u96 96) u126 126),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2834 127),Z6693,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R (R Z7623 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1133,(R Z4955 u96 96),Z1133,Z1133⟩,⟨Z2209,Z5821,Z2209,Z2209⟩,⟨(R u63 Z3019 63),Z6846,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4158 u78 78),(R (R Z7834 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1389,(R Z5124 u78 78),Z1389,Z1389⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6102 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3234 63),(R (R Z7029 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4644,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1789 u36 36),Z5289,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2647,(R (R Z6430 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3432,(R Z7200 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R (R Z7463 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z967,(R Z4855 u96 96),Z967,Z967⟩,⟨Z2107,(R Z5651 u126 126),Z2107,Z2107⟩,⟨(R Z2882 u40 40),(R Z6731 u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3876,(R (R Z7673 u44 44) u108 108),(R u15 Z302 15)⟩,⟨Z1187,(R Z4994 u93 93),Z1187,Z1187⟩,⟨Z2327,Z5857,Z2327,Z2327⟩,⟨Z3068,Z6881,Z3068,Z3068⟩⟩,⟨⟨(R Z507 u78 78),Z4238,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1418 u26 26),(R Z5170 u78 78),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2528 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),(R Z7068 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4734,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5312 u126 126),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2684,(R (R Z6549 u44 44) u108 108),Z2684,Z2684⟩,⟨Z3467,(R Z7234 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z158,Z3735,(R Z7510 u88 88),Z158⟩,⟨Z984,Z4894,Z984,Z984⟩,⟨Z2135,(R Z5702 u93 93),Z2135,Z2135⟩,⟨(R u49 Z2930 49),(R Z6761 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z353,Z3990,Z7745,Z353⟩,⟨Z1248,Z5039,Z1248,Z1248⟩,⟨(R u38 Z2357 38),Z5970,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3106,(R Z6915 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z557 79),Z4359,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1553,Z5214,Z1553,Z1553⟩,⟨(R u49 Z2544 49),(R Z6219 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4756 u78 78) u93 93),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1929 38),(R Z5460 u96 96),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2717 49),Z6594,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3540,(R Z7268 u82 82),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R Z7311 u88 88),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4801 u93 93),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2004 104),(R Z5508 u126 126),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2775 u22 22),(R (R Z6675 u44 44) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z188,Z3800,(R Z7561 u88 88),Z188⟩,⟨(R u86 Z1052 86),Z4924,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2179,(R Z5744 u96 96),Z2179,Z2179⟩,⟨(R Z2989 u26 26),Z6817,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4080 u96 96),Z7792,(R u1 Z411 1)⟩,⟨Z1345,(R (R Z5072 u78 78) u126 126),Z1345,Z1345⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6022,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3175 u93 93) u126 126),Z6998,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨Z605,(R Z4540 u96 96),Z605,Z605⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5256 u93 93),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2607 49),(R Z6362 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3353,Z7168,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R (R Z7390 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z940,(R Z4837 u126 126),Z940,Z940⟩,⟨(R u104 Z2076 104),Z5634,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2846 127),Z6703,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,Z7643,(R u65 Z239 65)⟩,⟨Z1153,Z4963,Z1153,Z1153⟩,⟨Z2229,Z5833,Z2229,Z2229⟩,⟨(R u63 Z3035 63),Z6860,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z463,(R Z4180 u78 78),(R (R Z7843 u44 44) u108 108),Z463⟩,⟨Z1394,(R (R Z5136 u78 78) u93 93),Z1394,Z1394⟩,⟨(R u49 Z2509 49),Z6134,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),Z7033,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z676,Z4684,Z676,Z676⟩,⟨(R u100 Z1800 100),Z5296,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2660,Z6454,Z2660,Z2660⟩,⟨Z3439,(R (R Z7207 u82 82) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,Z7486,(R u65 Z116 65)⟩,⟨Z972,Z4876,Z972,Z972⟩,⟨Z2112,(R (R Z5658 u93 93) u96 96),Z2112,Z2112⟩,⟨Z2886,Z6742,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z315 15),Z3880,(R (R Z7679 u44 44) u108 108),(R u15 Z315 15)⟩,⟨Z1191,(R Z5004 u96 96),Z1191,Z1191⟩,⟨Z2338,Z5869,Z2338,Z2338⟩,⟨Z3080,Z6891,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z518 15),Z4248,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1428,(R Z5176 u78 78),Z1428,Z1428⟩,⟨(R u113 Z2532 113),(R Z6195 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),Z7080,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4740 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1875 38),Z5439,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2688,Z6558,Z2688,Z2688⟩,⟨Z3493,(R Z7248 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3758,(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z165 u36 36)⟩,⟨Z988,(R Z4900 u126 126),Z988,Z988⟩,⟨Z2143,(R Z5725 u96 96),Z2143,Z2143⟩,⟨(R u113 Z2946 113),Z6769,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z370,(R Z4006 u96 96),(R (R Z7759 u44 44) u108 108),Z370⟩,⟨(R u90 Z1265 90),Z5052,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2361,Z5982,Z2361,Z2361⟩,⟨Z3115,Z6929,Z3115,Z3115⟩⟩,⟨⟨Z568,(R Z4366 u126 126),Z568,Z568⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5220,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6227 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3296 127),Z7129,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4765 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1933 38),Z5481,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2731 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R (R (R Z7285 u44 44) u82 82) u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),(R Z4772 u93 93),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1944 38),Z5491,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2743 113),Z6624,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z175,Z3763,(R Z7533 u88 88),Z175⟩,⟨Z1006,(R Z4906 u78 78),Z1006,Z1006⟩,⟨Z2154,(R (R Z5731 u96 96) u126 126),Z2154,Z2154⟩,⟨(R u113 Z2956 113),(R Z6793 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z378 u40 40),Z4034,Z7764,(R Z378 u40 40)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5058 u78 78),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u38 Z2366 38),Z5998,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3122 u108 108),(R Z6951 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z582,(R (R Z4472 u93 93) u96 96),Z582,Z582⟩,⟨(R Z1627 u30 30),Z5240,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2569 113),Z6283,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,(R (R Z7140 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R (R Z7338 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4808,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u104 Z2013 104),(R Z5600 u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2808 63),(R (R Z6680 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3826,(R Z7566 u88 88),(R u1 Z207 1)⟩,⟨(R u94 (R u86 Z1111 86) 94),Z4932,(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R Z2184 u108 108),(R (R Z5749 u96 96) u126 126),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u90 Z3001 90),Z6827,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4122 u78 78),(R (R Z7809 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1369,(R Z5095 u78 78),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3199 u30 30),(R (R Z7011 u44 44) u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4549 u96 96) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u100 Z1753 100),(R Z5263 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2624 113),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3393,(R Z7178 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R (R Z7429 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z951,(R Z4846 u93 93),Z951,Z951⟩,⟨Z2089,Z5640,Z2089,Z2089⟩,⟨Z2855,Z6719,Z2855,Z2855⟩⟩,⟨⟨(R u38 Z260 38),Z3863,Z7650,(R u38 Z260 38)⟩,⟨Z1171,Z4983,Z1171,Z1171⟩,⟨(R Z2240 u108 108),Z5844,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z6874 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4208 u93 93),(R (R Z7848 u44 44) u108 108),(R Z484 u26 26)⟩,⟨Z1403,(R (R Z5144 u78 78) u96 96),Z1403,Z1403⟩,⟨(R u49 Z2518 49),(R (R Z6152 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),(R Z7043 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4718 u126 126),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1848 100),Z5304,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2672 u36 36),(R (R Z6475 u44 44) u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3456,(R (R Z7214 u82 82) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R Z7499 u88 88),(R u65 Z128 65)⟩,⟨Z977,Z4884,Z977,Z977⟩,⟨Z2122,(R Z5680 u93 93),Z2122,Z2122⟩,⟨(R u104 Z2899 104),(R Z6748 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3886,Z7684,(R u79 Z334 79)⟩,⟨Z1202,(R Z5010 u96 96),Z1202,Z1202⟩,⟨Z2347,(R (R Z5935 u44 44) u108 108),Z2347,Z2347⟩,⟨Z3093,(R (R Z6903 u82 82) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z543 79),(R Z4326 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1436 90),(R Z5187 u78 78),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2537 113),(R Z6203 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),(R Z7091 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4747,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1912,(R Z5450 u93 93),Z1912,Z1912⟩,⟨(R u100 Z2693 100),Z6566,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3505,(R Z7254 u82 82),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R Z7289 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z789 79),Z4778,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5499,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2753,Z6659,Z2753,Z2753⟩⟩,⟨⟨Z181,Z3771,(R Z7544 u88 88),Z181⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4913 u78 78),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2162 u44 44),(R Z5735 u96 96),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2966,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u104 Z386 104),Z4044,(R (R Z7771 u44 44) u108 108),(R u104 Z386 104)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5065 u78 78),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z6010 u44 44) u108 108),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3126 63),(R Z6957 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4522 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1631,Z5245,Z1631,Z1631⟩,⟨(R u113 Z2575 113),Z6312,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,Z7150,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7359,(R u1 Z37 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4812 u126 126),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5604 u96 96),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z2820 63),(R (R Z6686 u44 44) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R (R Z7600 u44 44) u108 108),(R u65 Z225 65)⟩,⟨Z1129,(R Z4936 u126 126),Z1129,Z1129⟩,⟨Z2189,Z5818,Z2189,Z2189⟩,⟨(R u90 Z3011 90),(R (R Z6843 u44 44) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4145 u78 78) u96 96),Z7815,(R u65 Z447 65)⟩,⟨Z1382,(R (R Z5101 u78 78) u126 126),Z1382,Z1382⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6082 u44 44) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R Z3203 u30 30),(R (R Z7022 u44 44) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z619 15),Z4634,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1786 u36 36),(R (R Z5267 u96 96) u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2635 113),Z6410,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,(R Z7192 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z7450,Z88⟩,⟨Z964,(R Z4852 u96 96),Z964,Z964⟩,⟨Z2102,Z5648,Z2102,Z2102⟩,⟨Z2872,Z6728,Z2872,Z2872⟩⟩,⟨⟨(R u86 Z285 86),Z3873,(R (R Z7662 u44 44) u108 108),(R u86 Z285 86)⟩,⟨(R Z1179 u88 88),Z4989,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2318,Z5850,Z2318,Z2318⟩,⟨(R u127 Z3061 127),Z6878,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4226,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1413,(R Z5165 u78 78),Z1413,Z1413⟩,⟨(R u113 Z2525 113),Z6163,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R Z7051 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4728 u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5309 u126 126),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u100 Z2681 100),Z6538,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3463,(R Z7228 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3721,(R (R (R Z7507 u44 44) u88 88) u108 108),Z141⟩,⟨Z981,(R Z4888 u126 126),Z981,Z981⟩,⟨Z2131,(R Z5690 u93 93),Z2131,Z2131⟩,⟨(R u49 Z2920 49),(R Z6756 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3982,Z7737,(R u79 Z344 79)⟩,⟨(R Z1208 u22 22),Z5034,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2352,(R Z5962 u82 82),Z2352,Z2352⟩,⟨(R Z3097 u44 44),(R (R (R Z6912 u44 44) u82 82) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4354,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1469 u30 30),(R (R Z5192 u78 78) u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2541,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2541,Z2541⟩,⟨(R u63 Z3269 63),(R (R Z7102 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4751 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1920 u102 102),(R Z5456 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2706 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,Z7297,(R u65 Z23 65)⟩,⟨Z811,Z4782,Z811,Z811⟩,⟨(R Z1998 u40 40),(R Z5505 u126 126),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2764,Z6667,Z2764,Z2764⟩⟩,⟨⟨(R u100 Z185 100),Z3794,(R (R (R Z7558 u44 44) u88 88) u108 108),(R u100 Z185 100)⟩,⟨Z1023,(R Z4919 u78 78),Z1023,Z1023⟩,⟨Z2170,(R Z5740 u96 96),Z2170,Z2170⟩,⟨Z2977,(R Z6805 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R Z400 u88 88),(R Z4048 u126 126),(R (R Z7788 u44 44) u108 108),(R Z400 u88 88)⟩,⟨Z1341,(R Z5069 u78 78),Z1341,Z1341⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z6015,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3140 63),Z6993,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z599,(R Z4536 u96 96),Z599,Z599⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5251 u93 93),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6350 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3341,(R (R Z7165 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,Z7374,(R u1 Z41 1)⟩,⟨Z934,Z4834,Z934,Z934⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5629,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z2837 127),Z6694,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R (R Z7624 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1135,Z4958,Z1135,Z1135⟩,⟨(R Z2212 u44 44),(R Z5822 u126 126),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3023 63),Z6847,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z455,(R Z4173 u78 78),(R (R Z7835 u44 44) u108 108),Z455⟩,⟨Z1390,(R Z5125 u78 78),Z1390,Z1390⟩,⟨(R u104 Z2494 104),Z6110,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3235 63),(R (R Z7030 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4646 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1796 100),(R Z5291 u126 126),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2652,(R (R Z6431 u44 44) u108 108),Z2652,Z2652⟩,⟨Z3433,(R (R Z7202 u82 82) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R (R Z7479 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z969,(R Z4856 u96 96),Z969,Z969⟩,⟨Z2108,(R Z5652 u126 126),Z2108,Z2108⟩,⟨(R Z2883 u40 40),Z6732,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3877,Z7674,(R u15 Z305 15)⟩,⟨Z1188,(R Z4999 u93 93),Z1188,Z1188⟩,⟨Z2328,Z5860,Z2328,Z2328⟩,⟨Z3071,Z6882,Z3071,Z3071⟩⟩,⟨⟨Z512,Z4240,Z512,Z512⟩,⟨(R u90 Z1422 90),(R Z5173 u78 78),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2529 113),(R Z6182 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),Z7072,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4736,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R Z5431 u93 93),Z1871,Z1871⟩,⟨(R u100 Z2685 100),(R (R Z6550 u44 44) u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3488,(R Z7235 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z162,Z3739,(R Z7511 u88 88),Z162⟩,⟨Z985,Z4895,Z985,Z985⟩,⟨Z2136,(R Z5703 u93 93),Z2136,Z2136⟩,⟨(R u49 Z2932 49),(R Z6762 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z356,Z3992,Z7746,Z356⟩,⟨(R Z1259 u26 26),Z5040,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2358,(R Z5975 u88 88),Z2358,Z2358⟩,⟨Z3108,(R Z6916 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z562,Z4360,Z562,Z562⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5215,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6220 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),Z7114,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4757 u78 78) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1930 38),(R Z5461 u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2718 49),Z6595,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3545,(R Z7269 u82 82),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4802 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2006 104),(R (R Z5587 u93 93) u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u86 Z2783 86),(R (R Z6676 u44 44) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z194,Z3810,(R Z7562 u88 88),Z194⟩,⟨(R u86 Z1053 86),(R Z4925 u93 93),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2180,(R Z5745 u96 96),Z2180,Z2180⟩,⟨(R Z2990 u26 26),Z6819,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4098,Z7793,(R u1 Z414 1)⟩,⟨Z1355,(R Z5089 u78 78),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6023,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3182,Z6999,Z3182,Z3182⟩⟩,⟨⟨Z608,(R Z4542 u96 96),Z608,Z608⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5257 u93 93) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6364 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,Z7170,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,Z7395,(R u1 Z45 1)⟩,⟨Z941,(R (R Z4838 u93 93) u96 96),Z941,Z941⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5635,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2847 127),Z6706,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z244,Z3858,Z7644,Z244⟩,⟨Z1154,Z4964,Z1154,Z1154⟩,⟨Z2230,(R Z5834 u126 126),Z2230,Z2230⟩,⟨(R u63 Z3036 63),Z6861,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z470,(R (R Z4186 u78 78) u126 126),(R (R Z7844 u44 44) u108 108),Z470⟩,⟨Z1399,(R (R Z5140 u78 78) u96 96),Z1399,Z1399⟩,⟨(R u49 Z2510 49),Z6139,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3240 63),Z7034,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z682,(R Z4692 u126 126),Z682,Z682⟩,⟨Z1808,(R Z5297 u126 126),Z1808,Z1808⟩,⟨Z2665,Z6455,Z2665,Z2665⟩,⟨Z3451,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3699,(R Z7491 u88 88),(R u65 Z117 65)⟩,⟨Z973,Z4879,Z973,Z973⟩,⟨Z2113,(R (R Z5659 u93 93) u96 96),Z2113,Z2113⟩,⟨(R u104 Z2888 104),(R (R Z6743 u44 44) u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z318 15),Z3881,(R (R Z7680 u44 44) u108 108),(R u15 Z318 15)⟩,⟨Z1192,(R Z5005 u96 96),Z1192,Z1192⟩,⟨Z2342,(R Z5870 u126 126),Z2342,Z2342⟩,⟨Z3084,(R (R Z6896 u44 44) u108 108),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z519 15),(R Z4250 u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1429,(R (R Z5177 u78 78) u126 126),Z1429,Z1429⟩,⟨(R u113 Z2533 113),(R Z6196 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),(R Z7083 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4743,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1880 38),Z5440,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u100 Z2689 100),Z6559,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3495,(R Z7249 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3759,(R Z7527 u88 88),(R Z167 u36 36)⟩,⟨Z989,Z4901,Z989,Z989⟩,⟨Z2144,(R Z5727 u96 96),Z2144,Z2144⟩,⟨(R u113 Z2947 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z374,(R Z4007 u96 96),(R (R Z7760 u44 44) u108 108),Z374⟩,⟨(R Z1287 u93 93),(R Z5053 u126 126),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u38 Z2362 38),Z5990,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3118 u108 108),(R (R Z6941 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z573,Z4454,Z573,Z573⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5221 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6230 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3298 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4766 u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1934 38),Z5484,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2732 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3555,(R Z7279 u82 82),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R (R (R Z7286 u44 44) u82 82) u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R Z4773 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5492,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u113 Z2744 113),(R (R Z6654 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3764,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u100 Z176 100)⟩,⟨Z1016,(R Z4908 u78 78),Z1016,Z1016⟩,⟨Z2155,(R Z5732 u96 96),Z2155,Z2155⟩,⟨(R u113 Z2958 113),(R Z6794 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z379 u40 40),Z4036,Z7766,(R Z379 u40 40)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5060 u78 78),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2367,Z6006,Z2367,Z2367⟩,⟨(R Z3123 u108 108),(R (R (R Z6954 u44 44) u88 88) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z586,(R Z4498 u93 93),Z586,Z586⟩,⟨(R Z1628 u30 30),Z5241,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2570 113),(R Z6294 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3322,Z7141,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7339,(R u65 Z34 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4809,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2029,(R Z5601 u96 96),Z2029,Z2029⟩,⟨(R u63 Z2811 63),(R (R Z6682 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3827,(R (R Z7573 u44 44) u108 108),(R u1 Z212 1)⟩,⟨(R u86 Z1112 86),Z4933,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2185 u108 108),(R Z5750 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3005,Z6828,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z440 65),(R Z4124 u78 78),(R (R Z7810 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1375,(R Z5098 u78 78),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6046 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3200 u30 30),Z7012,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4550 u96 96) u126 126),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1763 u102 102),(R Z5264 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2632 113),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,(R Z7180 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,Z7444,(R u65 Z68 65)⟩,⟨Z952,(R Z4847 u93 93),Z952,Z952⟩,⟨Z2090,Z5641,Z2090,Z2090⟩,⟨Z2859,Z6721,Z2859,Z2859⟩⟩,⟨⟨(R u38 Z262 38),Z3864,Z7651,(R u38 Z262 38)⟩,⟨Z1174,Z4984,Z1174,Z1174⟩,⟨Z2241,Z5847,Z2241,Z2241⟩,⟨(R u127 Z3051 127),(R (R Z6875 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4210 u96 96),Z7849,(R Z485 u26 26)⟩,⟨Z1404,(R (R Z5145 u78 78) u96 96),Z1404,Z1404⟩,⟨(R u49 Z2521 49),Z6155,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3250 127),(R Z7045 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4720 u126 126),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5306 u126 126),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2673 u36 36),(R (R Z6476 u44 44) u108 108),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3458,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3715,(R Z7502 u88 88),(R u65 Z129 65)⟩,⟨Z978,Z4885,Z978,Z978⟩,⟨Z2125,(R Z5683 u93 93),Z2125,Z2125⟩,⟨(R u104 Z2902 104),(R (R Z6750 u82 82) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3915,Z7685,(R u79 Z340 79)⟩,⟨(R Z1203 u22 22),(R (R Z5011 u96 96) u126 126),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2348,Z5954,Z2348,Z2348⟩,⟨(R Z3094 u44 44),(R Z6905 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4328 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1440,(R Z5188 u78 78),Z1440,Z1440⟩,⟨(R u113 Z2538 113),(R Z6204 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),(R Z7092 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4748,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1917,(R Z5451 u93 93),Z1917,Z1917⟩,⟨Z2695,Z6568,Z2695,Z2695⟩,⟨Z3517,(R Z7255 u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7290 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z791 79),Z4779,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1977,Z5500,Z1977,Z1977⟩,⟨Z2755,Z6660,Z2755,Z2755⟩⟩,⟨⟨(R u100 Z182 100),Z3773,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u100 Z182 100)⟩,⟨(R Z1020 u82 82),(R Z4914 u78 78),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2167,(R Z5736 u96 96),Z2167,Z2167⟩,⟨Z2968,(R Z6802 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u104 Z392 104),(R Z4045 u126 126),Z7772,(R u104 Z392 104)⟩,⟨(R u90 Z1330 90),(R Z5066 u78 78),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R Z6011 u44 44) u108 108),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3127 63),Z6961,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4524 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5246 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2593 u82 82),(R (R Z6330 u44 44) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3326,(R (R Z7158 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,Z7360,(R u1 Z38 1)⟩,⟨Z917,(R Z4826 u93 93),Z917,Z917⟩,⟨(R u104 Z2064 104),(R Z5605 u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2826 63),(R (R Z6687 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3831,(R (R Z7607 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1130,Z4953,Z1130,Z1130⟩,⟨Z2203,Z5819,Z2203,Z2203⟩,⟨(R Z3012 u126 126),Z6844,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4146 u78 78) u96 96),Z7817,(R u65 Z449 65)⟩,⟨Z1387,(R (R Z5116 u78 78) u96 96),Z1387,Z1387⟩,⟨(R Z2477 u44 44),(R (R Z6083 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3232 63),(R (R Z7027 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4638,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1787 u36 36),Z5287,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2636 113),Z6414,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R Z7194 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,Z7451,(R u1 Z89 1)⟩,⟨Z965,(R Z4853 u96 96),Z965,Z965⟩,⟨Z2104,(R Z5649 u126 126),Z2104,Z2104⟩,⟨(R Z2880 u40 40),Z6729,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3874,Z7663,(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1180 u88 88),(R Z4990 u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2319,(R Z5851 u126 126),Z2319,Z2319⟩,⟨(R u127 Z3062 127),Z6879,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z501 90),Z4232,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1414,(R Z5168 u78 78),Z1414,Z1414⟩,⟨(R u113 Z2526 113),(R Z6174 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),(R Z7054 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4732 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1860 100),Z5310,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2682,Z6540,Z2682,Z2682⟩,⟨Z3464,(R Z7230 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z147,Z3722,(R Z7508 u88 88),Z147⟩,⟨Z982,Z4890,Z982,Z982⟩,⟨Z2133,(R (R Z5692 u93 93) u126 126),Z2133,Z2133⟩,⟨(R u49 Z2921 49),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3983,Z7739,(R u79 Z346 79)⟩,⟨Z1235,(R Z5035 u126 126),Z1235,Z1235⟩,⟨(R u38 Z2353 38),(R Z5963 u82 82),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3099,(R Z6913 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z555 79),Z4357,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1470 u30 30),(R Z5210 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2542 49),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),Z7108,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4753 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1922 u102 102),(R Z5457 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2707 49),(R (R Z6584 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,(R Z7261 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R Z7308 u88 88),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4783 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),Z5506,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u38 Z2765 38),Z6672,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u100 Z186 100),Z3797,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u100 Z186 100)⟩,⟨(R Z1046 u22 22),(R (R Z4920 u78 78) u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2171,(R Z5741 u96 96),Z2171,Z2171⟩,⟨Z2986,Z6812,Z2986,Z2986⟩⟩,⟨⟨Z406,Z4056,(R (R Z7789 u44 44) u108 108),Z406⟩,⟨Z1343,(R Z5070 u78 78),Z1343,Z1343⟩,⟨Z2401,Z6018,Z2401,Z2401⟩,⟨(R u127 Z3162 127),(R (R Z6996 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z602,(R Z4537 u96 96),Z602,Z602⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5254 u93 93),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6354 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,(R (R Z7166 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R (R Z7388 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z937,Z4835,Z937,Z937⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5630,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z2840 127),Z6695,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3848,(R (R Z7626 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z1136,Z4959,Z1136,Z1136⟩,⟨(R Z2214 u44 44),Z5824,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3024 63),(R (R Z6851 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R Z4174 u78 78),(R (R Z7836 u44 44) u108 108),Z459⟩,⟨Z1392,(R (R (R Z5127 u78 78) u93 93) u96 96),Z1392,Z1392⟩,⟨(R u104 Z2495 104),Z6118,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3237 63),Z7031,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4652,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1798 100),Z5294,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2654,Z6438,Z2654,Z2654⟩,⟨Z3434,(R (R Z7203 u82 82) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,(R (R Z7480 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z970,(R Z4857 u96 96),Z970,Z970⟩,⟨Z2109,(R (R Z5655 u93 93) u96 96),Z2109,Z2109⟩,⟨(R Z2884 u40 40),(R Z6734 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3878,Z7677,(R u15 Z308 15)⟩,⟨Z1189,(R Z5000 u93 93),Z1189,Z1189⟩,⟨Z2329,Z5864,Z2329,Z2329⟩,⟨Z3073,(R Z6884 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z513 15),Z4242,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1423 90),(R Z5174 u78 78),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2530 113),(R Z6186 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3258 127),Z7074,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4738,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1873 38),(R Z5432 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2686,(R (R Z6551 u44 44) u108 108),Z2686,Z2686⟩,⟨Z3489,(R Z7236 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3741,(R Z7522 u88 88),(R Z163 u36 36)⟩,⟨Z986,Z4898,Z986,Z986⟩,⟨Z2141,(R Z5705 u93 93),Z2141,Z2141⟩,⟨(R u113 Z2940 113),(R Z6763 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z359,Z3998,Z7747,Z359⟩,⟨(R Z1260 u26 26),Z5044,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u38 Z2359 38),(R Z5976 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3110,(R Z6918 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z565,Z4362,Z565,Z565⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5218,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6222 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),Z7117,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z758,(R Z4761 u78 78),Z758,Z758⟩,⟨(R u38 Z1931 38),(R Z5462 u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2719 49),Z6598,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3546,(R Z7270 u82 82),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R Z7317 u88 88),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4805,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2007 104),(R Z5591 u93 93),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u86 Z2792 86),(R (R Z6677 u44 44) u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R Z7563 u88 88),(R u1 Z200 1)⟩,⟨(R u86 Z1059 86),(R Z4926 u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2181,(R (R Z5746 u96 96) u126 126),Z2181,Z2181⟩,⟨(R Z2991 u26 26),Z6821,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),Z4100,Z7796,(R u1 Z415 1)⟩,⟨Z1361,(R (R Z5090 u78 78) u93 93),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6026,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3188,Z7000,Z3188,Z3188⟩⟩,⟨⟨Z612,(R Z4543 u96 96),Z612,Z612⟩,⟨Z1712,(R Z5260 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2621 113),(R Z6370 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3359,Z7171,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u65 Z62 65)⟩,⟨Z948,(R Z4841 u93 93),Z948,Z948⟩,⟨Z2083,Z5636,Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z6710,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,Z3859,Z7646,Z247⟩,⟨Z1155,(R Z4965 u126 126),Z1155,Z1155⟩,⟨(R Z2236 u108 108),Z5835,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z6869 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z472,Z4194,(R (R Z7845 u44 44) u108 108),Z472⟩,⟨Z1400,(R (R Z5141 u78 78) u96 96),Z1400,Z1400⟩,⟨(R u49 Z2511 49),Z6146,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),Z7036,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z689,Z4710,Z689,Z689⟩,⟨Z1817,Z5300,Z1817,Z1817⟩,⟨Z2669,Z6458,Z2669,Z2669⟩,⟨Z3452,(R (R Z7211 u82 82) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u65 Z118 65)⟩,⟨Z974,Z4881,Z974,Z974⟩,⟨Z2115,(R (R Z5660 u93 93) u96 96),Z2115,Z2115⟩,⟨(R u104 Z2891 104),Z6744,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,(R (R Z7681 u44 44) u108 108),(R u15 Z320 15)⟩,⟨Z1199,(R Z5007 u96 96),Z1199,Z1199⟩,⟨Z2343,(R Z5871 u126 126),Z2343,Z2343⟩,⟨Z3086,Z6897,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z525 15),(R Z4252 u126 126),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1430,(R Z5179 u78 78),Z1430,Z1430⟩,⟨(R u113 Z2534 113),(R Z6198 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3262 127),(R Z7085 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4744,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1885,(R Z5442 u126 126),Z1885,Z1885⟩,⟨(R u100 Z2690 100),Z6562,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3496,(R Z7251 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z172,Z3760,(R Z7528 u88 88),Z172⟩,⟨Z990,(R Z4902 u126 126),Z990,Z990⟩,⟨Z2145,(R Z5728 u96 96),Z2145,Z2145⟩,⟨(R u113 Z2952 113),Z6775,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4008 u96 96),(R (R Z7761 u44 44) u108 108),(R Z375 u40 40)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5054,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u38 Z2363 38),Z5992,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3119,(R Z6946 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z576,Z4458,Z576,Z576⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5235 u93 93),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6232 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R (R Z3316 u96 96) u126 126),Z7133,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4767 u78 78) u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1941 38),Z5486,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2733 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3559,(R Z7282 u82 82),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R Z7287 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),Z4776,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5493 u126 126),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u113 Z2745 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3765,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u100 Z177 100)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4909 u78 78) u93 93),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2156,(R Z5733 u96 96),Z2156,Z2156⟩,⟨Z2961,(R Z6796 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z380,Z4038,Z7767,Z380⟩,⟨(R u90 Z1324 90),(R (R Z5061 u78 78) u93 93),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u38 Z2368 38),Z6007,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3124,(R Z6955 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z587 u44 44),(R Z4502 u93 93),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1629 u30 30),Z5243,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2572 113),Z6310,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3323,(R (R Z7147 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7340,Z35⟩,⟨(R Z887 u22 22),Z4810,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5602 u96 96),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z2814 63),(R (R Z6683 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3828,Z7589,(R u1 Z213 1)⟩,⟨(R u94 (R u86 Z1122 86) 94),Z4934,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R Z2186 u108 108),(R (R Z5751 u96 96) u126 126),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u90 Z3006 90),Z6840,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4130 u78 78),(R (R Z7811 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1376,(R Z5099 u78 78),Z1376,Z1376⟩,⟨Z2454,Z6062,Z2454,Z2454⟩,⟨(R Z3201 u30 30),Z7014,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4551 u96 96) u126 126),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1765,(R Z5265 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R Z6386 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,Z7445,(R u65 Z70 65)⟩,⟨Z960,(R (R Z4848 u93 93) u126 126),Z960,Z960⟩,⟨Z2093,(R Z5642 u126 126),Z2093,Z2093⟩,⟨Z2860,(R (R Z6726 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R Z268 u22 22),Z3866,Z7652,(R Z268 u22 22)⟩,⟨(R Z1176 u88 88),Z4987,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2295,Z5848,Z2295,Z2295⟩,⟨(R u127 Z3056 127),(R (R Z6876 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4212 u96 96),Z7850,(R u90 Z488 90)⟩,⟨Z1411,(R (R Z5146 u78 78) u96 96),Z1411,Z1411⟩,⟨(R u49 Z2522 49),Z6158,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4724,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5307,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2678,Z6486,Z2678,Z2678⟩,⟨Z3460,(R Z7223 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R Z7504 u88 88),(R u65 Z130 65)⟩,⟨Z979,Z4886,Z979,Z979⟩,⟨Z2128,(R Z5685 u93 93),Z2128,Z2128⟩,⟨(R Z2907 u88 88),(R Z6752 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3978 u78 78),Z7687,(R u79 Z341 79)⟩,⟨(R Z1204 u22 22),Z5029,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u38 Z2350 38),Z5958,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3095 u44 44),(R Z6907 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),Z4342,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1445 u96 96),(R (R Z5189 u78 78) u126 126),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2539 113),(R Z6210 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3267 63),(R Z7093 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4749,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1918 u102 102),(R Z5452 u93 93),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2700,Z6578,Z2700,Z2700⟩,⟨Z3519,(R Z7256 u82 82),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7291 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z4780,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1989,Z5503,Z1989,Z1989⟩,⟨(R u38 Z2756 38),Z6662,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u100 Z183 100),Z3774,(R Z7553 u88 88),(R u100 Z183 100)⟩,⟨(R Z1021 u88 88),(R Z4917 u78 78),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2168,(R (R Z5737 u96 96) u126 126),Z2168,Z2168⟩,⟨Z2971,(R Z6803 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u104 Z394 104),(R Z4046 u126 126),(R (R Z7782 u44 44) u108 108),(R u104 Z394 104)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5067 u78 78),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R Z6012 u44 44) u108 108),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3128 63),(R (R Z6966 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z593,(R Z4525 u96 96),Z593,Z593⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5247 u93 93) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R (R Z6331 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3327,(R (R Z7163 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R (R Z7365 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z922,(R Z4827 u96 96),Z922,Z922⟩,⟨(R u104 Z2065 104),(R Z5606 u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2829,(R (R Z6688 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R (R Z7618 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1132,(R Z4954 u93 93),Z1132,Z1132⟩,⟨Z2204,Z5820,Z2204,Z2204⟩,⟨Z3018,Z6845,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4148 u78 78) u96 96),(R (R Z7833 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1388,(R Z5120 u78 78),Z1388,Z1388⟩,⟨(R Z2478 u40 40),(R (R Z6084 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3233 63),(R (R Z7028 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4640,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1788 u36 36),Z5288,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2645,Z6426,Z2645,Z2645⟩,⟨Z3420,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R (R Z7456 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z966,(R Z4854 u96 96),Z966,Z966⟩,⟨Z2105,Z5650,Z2105,Z2105⟩,⟨Z2881,Z6730,Z2881,Z2881⟩⟩,⟨⟨Z300,Z3875,Z7665,Z300⟩,⟨Z1181,(R (R Z4991 u93 93) u96 96),Z1181,Z1181⟩,⟨Z2326,(R Z5852 u126 126),Z2326,Z2326⟩,⟨(R u127 Z3063 127),Z6880,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4234,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1415 u26 26),(R Z5169 u78 78),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2527 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),Z7058,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4733 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5311 u126 126),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u100 Z2683 100),Z6548,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3465,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z153,Z3733,(R Z7509 u88 88),Z153⟩,⟨Z983,Z4891,Z983,Z983⟩,⟨Z2134,(R Z5700 u93 93),Z2134,Z2134⟩,⟨(R u49 Z2929 49),(R Z6760 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z349,Z3984,(R (R Z7743 u44 44) u108 108),Z349⟩,⟨Z1247,Z5038,Z1247,Z1247⟩,⟨(R u38 Z2356 38),(R Z5964 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3101,(R Z6914 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z556 79),Z4358,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1471 u30 30),(R Z5211 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2543 49),(R Z6218 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),Z7112,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4755 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,(R Z5458 u96 96),Z1923,Z1923⟩,⟨(R u49 Z2713 49),Z6591,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3538,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R Z7310 u88 88),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4800,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5507 u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u38 Z2767 38),(R (R Z6674 u44 44) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u100 Z187 100),Z3799,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u100 Z187 100)⟩,⟨(R Z1048 u22 22),Z4922,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2172,(R (R Z5742 u96 96) u126 126),Z2172,Z2172⟩,⟨(R Z2988 u26 26),(R (R Z6813 u44 44) u108 108),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z4062,(R (R Z7790 u44 44) u108 108),(R u1 Z408 1)⟩,⟨Z1344,(R Z5071 u78 78),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6019,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3164 127),Z6997,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z603,(R Z4538 u96 96),Z603,Z603⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5255 u93 93),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6356 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,Z7167,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R (R Z7389 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z939,Z4836,Z939,Z939⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5632,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z2841 127),Z6700,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3849,Z7630,(R u65 Z238 65)⟩,⟨Z1148,Z4962,Z1148,Z1148⟩,⟨Z2215,Z5828,Z2215,Z2215⟩,⟨(R u63 Z3025 63),(R (R Z6858 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z460,(R Z4178 u78 78),Z7838,Z460⟩,⟨Z1393,(R (R Z5131 u78 78) u93 93),Z1393,Z1393⟩,⟨(R Z2503 u108 108),Z6130,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3238 63),Z7032,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z4662,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R u100 Z1799 100),Z5295,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2658,Z6442,Z2658,Z2658⟩,⟨Z3437,(R (R Z7205 u82 82) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,(R (R Z7481 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z971,(R (R Z4858 u96 96) u126 126),Z971,Z971⟩,⟨Z2110,(R (R Z5656 u93 93) u96 96),Z2110,Z2110⟩,⟨(R Z2885 u40 40),Z6738,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R (R Z7678 u44 44) u108 108),(R u15 Z309 15)⟩,⟨Z1190,(R (R Z5001 u93 93) u126 126),Z1190,Z1190⟩,⟨Z2330,(R Z5865 u126 126),Z2330,Z2330⟩,⟨Z3075,(R Z6887 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z517 15),Z4244,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1424 90),(R Z5175 u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2531 113),(R Z6194 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),(R (R Z7077 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4739 u93 93),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1874 38),Z5436,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u100 Z2687 100),(R (R Z6552 u44 44) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3491,(R Z7237 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3756,(R Z7523 u88 88),(R Z164 u36 36)⟩,⟨Z987,Z4899,Z987,Z987⟩,⟨Z2142,(R (R Z5707 u93 93) u126 126),Z2142,Z2142⟩,⟨(R u113 Z2943 113),Z6767,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z365,(R Z4002 u93 93),(R (R Z7754 u44 44) u108 108),Z365⟩,⟨(R u90 Z1264 90),Z5051,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2360,Z5978,Z2360,Z2360⟩,⟨Z3112,(R (R Z6927 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨Z567,Z4364,Z567,Z567⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5219,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6226 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),Z7128,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4764 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1932 38),(R (R Z5463 u96 96) u126 126),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2727 113),Z6608,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3547,(R Z7271 u82 82),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3616,(R Z7318 u88 88),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4806,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2009 104),(R Z5593 u93 93),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z6678 u44 44) u108 108),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z201 1),Z3820,(R Z7564 u88 88),(R u1 Z201 1)⟩,⟨(R Z1075 u93 93),Z4929,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2182,(R Z5747 u96 96),Z2182,Z2182⟩,⟨Z2994,(R (R Z6824 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z426 1),Z4112,(R (R Z7803 u44 44) u108 108),(R u1 Z426 1)⟩,⟨Z1364,(R (R Z5091 u78 78) u96 96),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6028,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3194,(R (R Z7004 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R Z613 u108 108),(R Z4544 u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1736 u36 36),(R Z5261 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2622 113),(R Z6378 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,(R (R Z7174 u82 82) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R Z7409 u88 88),(R u65 Z63 65)⟩,⟨Z949,(R Z4842 u93 93),Z949,Z949⟩,⟨Z2084,(R Z5637 u126 126),Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z6713,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 Z251 38),Z3860,(R (R Z7647 u44 44) u108 108),(R u38 Z251 38)⟩,⟨Z1167,(R Z4979 u93 93),Z1167,Z1167⟩,⟨(R Z2237 u108 108),(R Z5836 u126 126),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3045 127),Z6870,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4196,(R (R Z7846 u44 44) u108 108),(R Z482 u26 26)⟩,⟨Z1401,(R (R Z5142 u78 78) u96 96),Z1401,Z1401⟩,⟨(R u49 Z2514 49),(R (R Z6150 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),(R Z7037 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4712,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5302 u126 126),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2670 u36 36),(R (R Z6473 u44 44) u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3454,(R (R Z7212 u82 82) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,(R Z7497 u88 88),(R u65 Z126 65)⟩,⟨Z975,(R Z4882 u126 126),Z975,Z975⟩,⟨Z2116,(R (R Z5661 u93 93) u96 96),Z2116,Z2116⟩,⟨Z2896,Z6746,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z328 79),Z3883,Z7682,(R u79 Z328 79)⟩,⟨Z1200,(R Z5008 u96 96),Z1200,Z1200⟩,⟨Z2344,(R Z5872 u126 126),Z2344,Z2344⟩,⟨Z3089,Z6899,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z531 15),Z4318,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1434 90),(R Z5183 u78 78),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2535 113),(R Z6199 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3263 127),(R Z7087 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4745,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,(R (R Z5443 u93 93) u96 96),Z1897,Z1897⟩,⟨Z2691,Z6563,Z2691,Z2691⟩,⟨Z3498,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z173,Z3761,(R Z7529 u88 88),Z173⟩,⟨Z1004,(R Z4903 u126 126),Z1004,Z1004⟩,⟨Z2146,(R Z5729 u96 96),Z2146,Z2146⟩,⟨(R u113 Z2953 113),Z6776,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z376 u40 40),Z4018,(R (R Z7762 u44 44) u108 108),(R Z376 u40 40)⟩,⟨(R u90 Z1317 90),(R Z5055 u126 126),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2364,Z5994,Z2364,Z2364⟩,⟨(R Z3120 u108 108),(R Z6947 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z577,Z4460,Z577,Z577⟩,⟨Z1623,(R Z5236 u96 96),Z1623,Z1623⟩,⟨(R u49 Z2551 49),(R (R Z6274 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,Z7134,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z763 15),Z4769,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1942 38),(R Z5487 u126 126),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2738 113),Z6622,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3560,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35954 ok35954)
