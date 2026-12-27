import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s28296 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033983020) (lf 57349) (lf 57349)) (node (lf 1237135) (lf 100059853537320) (lf 1237135) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 1004410480049553444) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846119099) (lf 738671709997269012) (lf 16846119099) (lf 16846119099))) (node (node (lf 79791760533807327459983364) (lf 83565836697616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15771984011) (lf 123159127375916) (lf 15771984011) (lf 15771984011)) (node (lf 47834326425623) (lf 1004418178778546244) (lf 47834326425623) (lf 47834326425623)) (node (lf 3473693) (lf 891802892078989348) (lf 3473693) (lf 3473693))) (node (node (lf 5570453523) (lf 7379400274593406222360) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 138553498501184) (lf 100617327796375) (lf 100617327796375)) (node (lf 843877) (lf 666607518621007880) (lf 843877) (lf 843877)) (node (lf 3490121) (lf 7748524321546269409330) (lf 3490121) (lf 3490121))) (node (node (lf 88520954912905) (lf 819740897712603164) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047669792) (lf 122604674023432) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 110016824868412175078228012) (lf 6567779557548658819084) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3506557))) (node (node (node (lf 1204363) (lf 107214866481210) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 927851479636181032) (lf 352291) (lf 352291)) (node (lf 51132458639373) (lf 882796792805621798) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007735) (lf 8117396136133673811988) (lf 1007735) (lf 1007735))) (node (node (lf 5033517067) (lf 109955994943504) (lf 5033517067) (lf 5033517067)) (node (lf 32439150206995) (lf 9298059832039456702516) (lf 32439150206995) (lf 32439150206995)) (node (lf 12691900403601495359512) (lf 108858631249990) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3260711) (lf 765703203097755686) (lf 3260711) (lf 3260711))) (node (node (lf 10182836931262867980292) (lf 1134990677302902808) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772715033) (lf 1135030264822464584) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892547) (lf 747672310840082440) (lf 1892547) (lf 1892547)) (node (lf 3342675) (lf 882806689282687032) (lf 3342675) (lf 3342675))) (node (node (lf 10537361547) (lf 123155771654172) (lf 10537361547) (lf 10537361547)) (node (lf 97926681079912863791333380) (lf 882782499154460684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990837) (lf 747674511205515276) (lf 1990837) (lf 1990837)) (lf 117660831105040))) (node (node (node (lf 4630814725) (lf 109964249628744) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682161262724) (lf 1117010363385823272) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1843407) (lf 1004423674591936554) (lf 1843407) (lf 1843407)) (node (lf 3195139) (lf 7453232293481722200100) (lf 3195139) (lf 3195139))) (node (node (lf 24740957921293) (lf 100059853537296) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 900819986133090358) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191345281055680184474) (lf 990907373118521426) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326259) (lf 91266445148198) (lf 3326259) (lf 3326259))) (node (node (lf 12147925125) (lf 819738700165857304) (lf 12147925125) (lf 12147925125)) (node (lf 136901614280857) (lf 1008926177123582030) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876165) (lf 8117396129536604045320) (lf 1876165) (lf 1876165)) (node (lf 3277149) (lf 891820485338775620) (lf 3277149) (lf 3277149))) (node (node (lf 86322065875085) (lf 7600959364060951412764) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023060679) (lf 738671709124853780) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712130775) (lf 828739304229896204) (lf 16712130775) (lf 16712130775)) (lf 981891931351760920))) (node (node (node (lf 9597689991) (lf 123159128072270) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 123157785034796) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569875) (lf 891813887665029176) (lf 14698569875) (lf 14698569875)) (node (lf 3440913) (lf 7748434241857140441124) (lf 3440913) (lf 3440913))) (node (node (lf 5301723147) (lf 1135017065582231568) (lf 5301723147) (lf 5301723147)) (node (lf 12416622741) (lf 123158724673600) (lf 12416622741) (lf 12416622741)) (node (lf 139103053766813) (lf 7248609375) (lf 139103053766813) (lf 139103053766813)) (node (lf 3506497) (lf 990885383758381098) (lf 3506497) (lf 3506497))) (node (node (lf 7896026202252887867526) (lf 927825091357147160) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260109979) (lf 1004392885984198664) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282128667113555558440) (lf 74773770731528) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342701) (lf 990900776652734534) (lf 3342701) (lf 3342701))) (node (node (lf 270359) (lf 1117015863360159772) (lf 270359) (lf 270359)) (node (lf 48933166948361) (lf 1004418175557320724) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712130745) (lf 8117477196528920117260) (lf 16712130745) (lf 16712130745)) (lf 109964249595944)))) (node (node (node (node (lf 155655) (lf 963877534721294388) (lf 155655) (lf 155655)) (node (lf 2214830105) (lf 1116992771199516712) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173398212802) (lf 945846088077295652) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1711438235534573676) (lf 6789203541226405904404) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 110511187370117) (lf 83567984181264) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964941) (lf 819754092523339828) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116066455) (lf 1004423676336767044) (lf 135804116066455) (lf 135804116066455)) (node (lf 3408159) (lf 909817290588504100) (lf 3408159) (lf 3408159))) (node (node (lf 14161191059) (lf 9150287705672744402968) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277862) (lf 123158724706376) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 843843) (lf 6789140484234552836104) (lf 843843) (lf 843843)) (node (lf 3342667) (lf 8117513246216660074546) (lf 3342667) (lf 3342667))) (node (node (lf 6789122479188201341064) (lf 927827290380107804) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1597507) (lf 122604674154504) (lf 1597507) (lf 1597507)) (node (lf 2023667) (lf 7453223273088327909388) (lf 2023667) (lf 2023667)) (lf 107212584452112))) (node (node (node (lf 1597587) (lf 123158390063162) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 1117002666804314152) (lf 1400995) (lf 1400995)) (node (lf 12249124504285601103884) (lf 1004418176765280294) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 974943) (lf 8117450179329202356244) (lf 974943) (lf 974943))) (node (node (lf 13624254603) (lf 136347495235600) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 7896134304032744914996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398278219) (lf 945866978798223434) (lf 51133398278219) (lf 51133398278219)) (node (lf 3457321) (lf 7231952430489609371686) (lf 3457321) (lf 3457321))) (node (node (lf 10268876947) (lf 900803493190008856) (lf 10268876947) (lf 10268876947)) (node (lf 35737953542169) (lf 1117005965339246668) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925283) (lf 6789167505832317108232) (lf 1925283) (lf 1925283)) (node (lf 3539287) (lf 909828285704781880) (lf 3539287) (lf 3539287))) (node (node (lf 14698111123) (lf 810733699934355484) (lf 14698111123) (lf 14698111123)) (node (lf 13490495621) (lf 909804096918732812) (lf 13490495621) (lf 13490495621)) (node (lf 16711983285) (lf 765688908372852748) (lf 16711983285) (lf 16711983285)) (lf 15032934416))) (node (node (node (lf 13221568645) (lf 123158725419080) (lf 13221568645) (lf 13221568645)) (node (lf 56628540153895) (lf 1135026961187029032) (lf 56628540153895) (lf 56628540153895)) (node (lf 63228026216531) (lf 882803389875388466) (lf 63228026216531) (lf 63228026216531)) (node (lf 3318163) (lf 747687705345048612) (lf 3318163) (lf 3318163))) (node (node (lf 81000834017446539126980612) (lf 900822184887795728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416622771) (lf 1116992771199696950) (lf 12416622771) (lf 12416622771)) (node (lf 1810525) (lf 115455969452114) (lf 1810525) (lf 1810525)) (node (lf 3408183) (lf 7231952432688632627242) (lf 3408183) (lf 3408183))) (node (node (lf 5838675991) (lf 900803493190172696) (lf 5838675991) (lf 5838675991)) (node (lf 136351858475160) (lf 1117015867252473942) (lf 136351858475160) (lf 136351858475160)) (node (lf 7047274567) (lf 7453367386077380771848) (lf 7047274567) (lf 7047274567)) (node (lf 3195235) (lf 8117477227315245695044) (lf 3195235) (lf 3195235))) (node (node (lf 14832345243) (lf 9150485866255372320796) (lf 14832345243) (lf 14832345243)) (node (lf 7896134315035445444742) (lf 1004396185324437524) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781975) (lf 7748515293456293724172) (lf 16577781975) (lf 16577781975)) (lf 878301993364799516))) (node (node (node (lf 11208351879) (lf 1135020366734786638) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 136347495432236) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832787605) (lf 1004418177973239864) (lf 14832787605) (lf 14832787605)) (node (lf 3195157) (lf 7453313358275015016484) (lf 3195157) (lf 3195157))) (node (node (lf 1171591) (lf 136347495530512) (lf 1171591) (lf 1171591)) (node (lf 12148056213) (lf 117653516156992) (lf 12148056213) (lf 12148056213)) (node (lf 16980353181) (lf 6124949611188743929864) (lf 16980353181) (lf 16980353181)) (node (lf 3195205) (lf 7453313365971596410930) (lf 3195205) (lf 3195205))) (node (node (lf 48929945346057) (lf 7896134288639582126104) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980074677) (lf 1004400582565707784) (lf 16980074677) (lf 16980074677)) (node (lf 1925227) (lf 74774039298056) (lf 1925227) (lf 1925227)) (node (lf 3408249) (lf 990902974870650954) (lf 3408249) (lf 3408249))) (node (node (lf 221199) (lf 4295327784) (lf 221199) (lf 221199)) (node (lf 13490512069) (lf 1004423673115541524) (lf 13490512069) (lf 13490512069)) (node (lf 8389615675) (lf 945832894810177548) (lf 8389615675) (lf 8389615675)) (lf 15033720872)))) (node (node (node (node (lf 1138821) (lf 878304194132918326) (lf 1138821) (lf 1138821)) (node (lf 4362346521) (lf 5100797992) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 990882084351082532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1711438235534458972) (lf 8117369114535909539860) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 900803497552822404) (lf 85766202163216) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1351139264859242508) (lf 98961147297844) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1108007568553853078) (lf 122608700719172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178789) (lf 945846087607533604) (lf 3178789) (lf 3178789))) (node (node (lf 14161240211) (lf 83567179005976) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 8043708267617806041160) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 738665111585325064) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440975) (lf 990889781536456754) (lf 3440975) (lf 3440975))) (node (node (lf 828750302635278472) (lf 1116978477548240924) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 680003) (lf 738667311078342668) (lf 680003) (lf 680003)) (node (lf 16577880275) (lf 738667311950757900) (lf 16577880275) (lf 16577880275)) (lf 107214597963792))) (node (node (node (lf 1409359877) (lf 113260637044800) (lf 1409359877) (lf 1409359877)) (node (lf 24741763391493) (lf 119852807847976) (lf 24741763391493) (lf 24741763391493)) (node (lf 12322920488879339945998) (lf 91266445205542) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2056415) (lf 909808495837659156) (lf 2056415) (lf 2056415))) (node (node (lf 13624369291) (lf 117653515894800) (lf 13624369291) (lf 13624369291)) (node (lf 102816485367955) (lf 1135030263480287284) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510733439179) (lf 990902975072010314) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195179) (lf 8117396146029278461990) (lf 3195179) (lf 3195179))) (node (node (lf 99516339658901) (lf 1116976278525018136) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524279119897) (lf 1117010363385823308) (lf 66524279119897) (lf 66524279119897)) (node (lf 8929278100447367282850) (lf 765686710423339016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293529) (lf 990893079266000952) (lf 3293529) (lf 3293529))) (node (node (lf 8043618171440365453450) (lf 9150404801462079504412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834057990151) (lf 76972190007308) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876149) (lf 7231925394598193938444) (lf 1876149) (lf 1876149)) (lf 878287699444989976))) (node (node (node (lf 11074183301) (lf 117660831105100) (lf 11074183301) (lf 11074183301)) (node (lf 12282290311) (lf 819754091852234796) (lf 12282290311) (lf 12282290311)) (node (lf 12470512453668972421186) (lf 1004418177570586674) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 3211529) (lf 7453250307880231714852) (lf 3211529) (lf 3211529))) (node (node (lf 9463480452) (lf 15032909840) (lf 9463480452) (lf 9463480452)) (node (lf 99517816152213) (lf 123157785083962) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725718491165) (lf 6980100184) (lf 68725718491165) (lf 68725718491165)) (node (lf 3391803) (lf 828755797172748330) (lf 3391803) (lf 3391803))) (node (node (lf 10268893319) (lf 1116976278525181976) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751532957909018) (lf 1135043460572610680) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577781927) (lf 891787498916200456) (lf 16577781927) (lf 16577781927)) (node (lf 3178857) (lf 107759119564868) (lf 3178857) (lf 3178857))) (node (node (lf 10805813389) (lf 981870486714155036) (lf 10805813389) (lf 10805813389)) (node (lf 1646665) (lf 1004403881905946644) (lf 1646665) (lf 1646665)) (node (lf 2039929) (lf 882782500026875916) (lf 2039929) (lf 2039929)) (lf 927848736091652124))) (node (node (node (lf 13356032135) (lf 123159933640794) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 123158724673580) (lf 1400875) (lf 1400875)) (node (lf 1810629) (lf 101162049855544) (lf 1810629) (lf 1810629)) (node (lf 3375385) (lf 828752498369429540) (lf 3375385) (lf 3375385))) (node (node (lf 10035172900632860393480) (lf 123159664312336) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 138546787221568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 7305541231908302716936) (lf 778327) (lf 778327)) (node (lf 3342661) (lf 7305793456577180106802) (lf 3342661) (lf 3342661))) (node (node (lf 48932092846101) (lf 1008923974476415000) (lf 48932092846101) (lf 48932092846101)) (node (lf 16912957620) (lf 1004410478170505224) (lf 16912957620) (lf 16912957620)) (node (lf 16846250187) (lf 6789068428839538032652) (lf 16846250187) (lf 16846250187)) (node (lf 3506553) (lf 990902975944425546) (lf 3506553) (lf 3506553))) (node (node (lf 86441664369572614215221262) (lf 136347495268392) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 110514207752328) (lf 122605479493652) (lf 110514207752328) (lf 110514207752328)) (node (lf 16980599027) (lf 990868890815528972) (lf 16980599027) (lf 16980599027)) (lf 10939269164)))) (node (node (node (node (lf 1138823) (lf 981891933365026870) (lf 1138823) (lf 1138823)) (node (lf 15100813465) (lf 15032909864) (lf 15100813465) (lf 15100813465)) (node (lf 59929625469003) (lf 122606553235492) (lf 59929625469003) (lf 59929625469003)) (node (lf 1056891) (lf 7305739396888977145876) (lf 1056891) (lf 1056891))) (node (node (lf 2885787659) (lf 1116978477548142608) (lf 2885787659) (lf 2885787659)) (node (lf 11409866894) (lf 123157382430772) (lf 11409866894) (lf 11409866894)) (node (lf 66526426882073) (lf 108858027212870) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309861) (lf 90167201955876) (lf 3309861) (lf 3309861))) (node (node (lf 29139004497941) (lf 963853888912687128) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136309) (lf 8043744296414825070664) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876163) (lf 6272640657369000624136) (lf 1876163) (lf 1876163)) (node (lf 3195219) (lf 7748515317645549535288) (lf 3195219) (lf 3195219))) (node (node (lf 6107144219) (lf 900805692213264412) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 1004396184787566604) (lf 1728707) (lf 1728707)) (node (lf 16309182643) (lf 7231871351402665394188) (lf 16309182643) (lf 16309182643)) (lf 10939367440))) (node (node (node (lf 2483134469) (lf 15032934464) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 123159127375912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893165199) (lf 882798991828877354) (lf 13893165199) (lf 13893165199)) (node (lf 8658067521) (lf 990873289130475540) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944059559947) (lf 900818886352863248) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929061900174174208146) (lf 100060658925622) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733373595) (lf 111057922941002) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457325) (lf 7453367402570055188518) (lf 3457325) (lf 3457325))) (node (node (lf 12147957909) (lf 1008905282778464280) (lf 12147957909) (lf 12147957909)) (node (lf 66524279021593) (lf 1135043453861691468) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258149) (lf 7231952413996934955016) (lf 7047258149) (lf 7047258149)) (node (lf 3473755) (lf 990893080339775544) (lf 3473755) (lf 3473755))) (node (node (lf 85837127537679366701088780) (lf 123155771818012) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821732469624815622) (lf 76972794044428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121147447) (lf 7305739392490930634764) (lf 8121147447) (lf 8121147447)) (lf 900827138058944536))) (node (node (node (lf 1105927) (lf 136352529055820) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 123157382332460) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698602707) (lf 122607492726834) (lf 14698602707) (lf 14698602707)) (node (lf 3293453) (lf 6789203550022498926628) (lf 3293453) (lf 3293453))) (node (node (lf 1171471) (lf 963880277192015888) (lf 1171471) (lf 1171471)) (node (lf 12416622741) (lf 1117015865373425722) (lf 12416622741) (lf 12416622741)) (node (lf 139103322218715) (lf 120953259155548) (lf 139103322218715) (lf 139103322218715)) (node (lf 3375425) (lf 891806191687614506) (lf 3375425) (lf 3375425))) (node (node (lf 14429642899) (lf 8043681219631762702360) (lf 14429642899) (lf 14429642899)) (node (lf 16845856947) (lf 1004379691844468744) (lf 16845856947) (lf 16845856947)) (node (lf 66527500754985) (lf 8117477194329896861704) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309929) (lf 107759388131396) (lf 3309929) (lf 3309929))) (node (node (lf 14832345237) (lf 7896134290838605381660) (lf 14832345237) (lf 14832345237)) (node (lf 57730333745223) (lf 1004411578487455764) (lf 57730333745223) (lf 57730333745223)) (node (lf 13872528070710259286072) (lf 891789699013197836) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 1116999920441557020))) (node (node (node (lf 22541666230281) (lf 138553499082876) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884532266470469812234) (lf 119852807847980) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120960373522580) (lf 1004411581708681284) (lf 120960373522580) (lf 120960373522580)) (node (lf 3522841) (lf 882795692824231972) (lf 3522841) (lf 3522841))) (node (node (lf 1224996691971768328) (lf 702645107438092312) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135802102669491) (lf 1135024762163740736) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 630578721601978376) (lf 1827031) (lf 1827031)) (node (lf 3260743) (lf 8117450195821876772914) (lf 3260743) (lf 3260743))) (node (node (lf 84628054252200188107210760) (lf 1117015863091724312) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16912908444) (lf 1004413776705437704) (lf 16912908444) (lf 16912908444)) (node (lf 68726792233005) (lf 666609717644263436) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391869) (lf 120953259130968) (lf 3391869) (lf 3391869))) (node (node (lf 1826977) (lf 900818886352863272) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 1004400584444756004) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846315739) (lf 6567779561946705330196) (lf 16846315739) (lf 16846315739)) (lf 10939367468))))) (node (node (node (node (node (lf 90117) (lf 136350381572140) (lf 90117) (lf 90117)) (node (lf 1826967) (lf 900819985864507432) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 891802892548751396) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9298289549712696230074) (lf 6789149498030877360148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 79791760605864921497911300) (lf 810731499300257808) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944578863022218) (lf 123159664312364) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215151126) (lf 107758515585092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3490077) (lf 8117459195324550135844) (lf 3490077) (lf 3490077))) (node (node (lf 10134659219) (lf 702645109854011416) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 927851479636213832) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 666607518889443336) (lf 942181) (lf 942181)) (node (lf 3162443) (lf 8117459203021131530290) (lf 3162443) (lf 3162443))) (node (node (lf 101715631349909) (lf 85766202261532) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441222253865320504) (lf 990866691188293640) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7449960527) (lf 6789140486433576091660) (lf 7449960527) (lf 7449960527)) (lf 3539325))) (node (node (node (lf 1335435) (lf 900827140340645946) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 963880277192015912) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 1004410480183771174) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007727) (lf 828743702276407316) (lf 1007727) (lf 1007727))) (node (node (lf 9597722763) (lf 5100601360) (lf 9597722763) (lf 9597722763)) (node (lf 63225878454323) (lf 927840484519936052) (lf 63225878454323) (lf 63225878454323)) (node (lf 12691900403601495359512) (lf 122608834904134) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3309863) (lf 765703203366191142) (lf 3309863) (lf 3309863))) (node (node (lf 10182836931263069331460) (lf 810731499300421656) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524279136297) (lf 963883575726948428) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892515) (lf 8117315064743311228936) (lf 1892515) (lf 1892515)) (node (lf 3359063) (lf 891813887195267128) (lf 3359063) (lf 3359063))) (node (node (lf 12550643867) (lf 1116978477548273692) (lf 12550643867) (lf 12550643867)) (node (lf 11953940559313576148996) (lf 1004410478438940684) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980582629) (lf 6789167508031340363788) (lf 16980582629) (lf 16980582629)) (lf 119857706909712))) (node (node (node (lf 9463472261) (lf 927851487487967304) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682161262724) (lf 1135024762163740712) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1843401) (lf 122606955855914) (lf 1843401) (lf 1843401)) (node (lf 3219847) (lf 747687704002871332) (lf 3219847) (lf 3219847))) (node (node (lf 42333143965709) (lf 900819985864507408) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140480991253) (lf 7896107283534492270646) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675162) (lf 1004423677276291154) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391797) (lf 990883184466690086) (lf 3391797) (lf 3391797))) (node (node (lf 6641530511650192507012) (lf 1008906382290108440) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717040857240) (lf 1135030265225117774) (lf 101717040857240) (lf 101717040857240)) (node (lf 1876133) (lf 828737105206640648) (lf 1876133) (lf 1876133)) (node (lf 3318163) (lf 891820485607211076) (lf 3318163) (lf 3318163))) (node (node (lf 10537361557) (lf 7896107269240841109532) (lf 10537361557) (lf 10537361557)) (node (lf 127008023109831) (lf 1004392886789505044) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712130743) (lf 828739304498331660) (lf 16712130743) (lf 16712130743)) (lf 123158389784600))) (node (node (node (lf 10134560903) (lf 123159128334414) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 109955995140140) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929206034056095482002) (lf 1004411580903374904) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3457297) (lf 801730899531415588) (lf 3457297) (lf 3457297))) (node (node (lf 5301723143) (lf 117653516156944) (lf 5301723143) (lf 5301723143)) (node (lf 12148056213) (lf 1117002666804314176) (lf 12148056213) (lf 12148056213)) (node (lf 16980386013) (lf 14966161512) (lf 16980386013) (lf 16980386013)) (node (lf 3522881) (lf 93465736970282) (lf 3522881) (lf 3522881))) (node (node (lf 1253401) (lf 963853888912982040) (lf 1253401) (lf 1253401)) (node (lf 138001260044443) (lf 1004393985495842824) (lf 138001260044443) (lf 138001260044443)) (node (lf 108807751456828358694338600) (lf 74774039166984) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3285391) (lf 108858899759174) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 1135030261869674524) (lf 270351) (lf 270351)) (node (lf 57729259970569) (lf 81370236518420) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712122552) (lf 909804097522712588) (lf 16712122552) (lf 16712122552)) (lf 10939367464)))) (node (node (node (node (lf 155659) (lf 981891933230809140) (lf 155659) (lf 155659)) (node (lf 2214830097) (lf 102259682132008) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 1004418176631062564) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1711438235534573660) (lf 7231925398996240449556) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 83572078723204) (lf 123155503054864) (lf 83572078723204) (lf 83572078723204)) (node (lf 59926403915789) (lf 837768491032854580) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553951430) (lf 107759119622212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3473695) (lf 8117477209723059650596) (lf 3473695) (lf 3473695))) (node (node (lf 12013723795) (lf 83565836828696) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277846) (lf 1117002666804346952) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 843811) (lf 7231862342004387381256) (lf 843811) (lf 843811)) (node (lf 3457357) (lf 945853785531105330) (lf 3457357) (lf 3457357))) (node (node (lf 720660063086346376) (lf 963856087935942684) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 565315) (lf 122604674187272) (lf 565315) (lf 565315)) (node (lf 2056435) (lf 738667310608580620) (lf 2056435) (lf 2056435)) (lf 89620666875920))) (node (node (node (lf 7158066364012550996100) (lf 1116999922454822970) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1135017065582231592) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 91265841168422) (lf 1695823) (lf 1695823)) (node (lf 909375) (lf 882786898073387028) (lf 909375) (lf 909375))) (node (node (lf 11476787339) (lf 138546786926608) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 1008923976355463220) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104575551798932480008470554) (lf 1004418179181199434) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3506473) (lf 7305739406784581795878) (lf 3506473) (lf 3506473))) (node (node (lf 99516339626131) (lf 83567984345112) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023605) (lf 1135020364117164108) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990851) (lf 7231889363602151653384) (lf 1990851) (lf 1990851)) (node (lf 3178841) (lf 8117477220718175928376) (lf 3178841) (lf 3178841))) (node (node (lf 12550627467) (lf 9150395794262824747036) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 1004413776973873164) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2039989) (lf 8117333081340843999244) (lf 2039989) (lf 2039989)) (lf 15033982992))) (node (node (node (lf 10000375941) (lf 123158725681224) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192706764834) (lf 136354475212840) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 50033618214931) (lf 1004410480989077554) (lf 50033618214931) (lf 50033618214931)) (node (lf 3326211) (lf 6789167521225479897124) (lf 3326211) (lf 3326211))) (node (node (lf 81000834017453136196747268) (lf 123157785034768) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416622771) (lf 1008926175512969270) (lf 12416622771) (lf 12416622771)) (node (lf 68725718605901) (lf 122609640243282) (lf 68725718605901) (lf 68725718605901)) (node (lf 3424567) (lf 7453313361573549899818) (lf 3424567) (lf 3424567))) (node (node (lf 3691175955) (lf 83567984508952) (lf 3691175955) (lf 3691175955)) (node (lf 136351858458776) (lf 1135030265761988694) (lf 136351858458776) (lf 136351858458776)) (node (lf 7047274535) (lf 882780299661443080) (lf 7047274535) (lf 7047274535)) (node (lf 3260771) (lf 909834883848290372) (lf 3260771) (lf 3260771))) (node (node (lf 88521223348365) (lf 9298059818845317169180) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 801722103908155412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781943) (lf 882782498684698636) (lf 16577781943) (lf 16577781943)) (lf 107212853215260))) (node (node (node (lf 13355835527) (lf 981902379597906006) (lf 13355835527) (lf 13355835527)) (node (lf 10920724715757726105608) (lf 138546787123244) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1728709) (lf 101161445818424) (lf 1728709) (lf 1728709)) (node (lf 3277077) (lf 7748461263454904713252) (lf 3277077) (lf 3277077))) (node (node (lf 13892706439) (lf 963883575726948368) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 119852807848000) (lf 1499191) (lf 1499191)) (node (lf 1135030266232520860) (lf 6272523563778688778248) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3227973) (lf 7748461271151486107698) (lf 3227973) (lf 3227973))) (node (node (lf 48930482233365) (lf 1008919576429838360) (lf 48930482233365) (lf 48930482233365)) (node (lf 16980074653) (lf 828737104602660872) (lf 16980074653) (lf 16980074653)) (node (lf 7315742795) (lf 6051198665889813790732) (lf 7315742795) (lf 7315742795)) (node (lf 3424633) (lf 111057654448202) (lf 3424633) (lf 3424633))) (node (node (lf 188431) (lf 109955994976296) (lf 188431) (lf 188431)) (node (lf 110514274869385) (lf 81370840555540) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255332411) (lf 990868890010189836) (lf 8255332411) (lf 8255332411)) (lf 15032934440)))) (node (node (node (node (lf 1204357) (lf 900827140072210486) (lf 1204357) (lf 1204357)) (node (lf 4362346513) (lf 113254932676648) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688581) (lf 1004423674189283364) (lf 51132458688581) (lf 51132458688581)) (node (lf 2072827) (lf 801722104512135188) (lf 2072827) (lf 2072827))) (node (node (lf 109961364447366) (lf 900805692213133328) (lf 109961364447366) (lf 109961364447366)) (node (lf 1400999) (lf 927840484519837748) (lf 1400999) (lf 1400999)) (node (lf 9076798001593970114710) (lf 1004413780866187334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195173) (lf 8117513238520078680100) (lf 3195173) (lf 3195173))) (node (node (lf 14161436819) (lf 900803493189976088) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 1008919579651063880) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892581) (lf 8117306057544056471560) (lf 1892581) (lf 1892581)) (node (lf 3490127) (lf 990889781804892210) (lf 3490127) (lf 3490127))) (node (node (lf 828750302635262088) (lf 1134992876326158364) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1614019) (lf 1004392886252634124) (lf 1614019) (lf 1614019)) (node (lf 16577880243) (lf 6272640659568023879692) (lf 16577880243) (lf 16577880243)) (lf 13086752784))) (node (node (node (lf 2483101701) (lf 113262784528448) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 15033008168) (lf 55528357437477) (lf 55528357437477)) (node (lf 12322920488879339913230) (lf 122606687420454) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2023647) (lf 990873288056700948) (lf 2023647) (lf 2023647))) (node (node (lf 13624500363) (lf 15032746000) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 837769590544482358) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 1004423676739420234) (lf 138003542139091) (lf 138003542139091)) (node (lf 3309867) (lf 828753597881057318) (lf 3309867) (lf 3309867))) (node (node (lf 10537345173) (lf 6715425574329711493144) (lf 10537345173) (lf 10537345173)) (node (lf 35737953443865) (lf 123159932780620) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876069) (lf 765686710691774472) (lf 1876069) (lf 1876069)) (node (lf 3342681) (lf 101162049798200) (lf 3342681) (lf 3342681))) (node (node (lf 1286173) (lf 900805692213428252) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848834) (lf 122604942458892) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135043461781422260) (lf 7305712370893166362636) (lf 1135043461781422260) (lf 1135043461781422260)) (lf 878300893584719896))) (node (node (node (lf 13221666949) (lf 119859854393420) (lf 13221666949) (lf 13221666949)) (node (lf 15503646887) (lf 98960341893164) (lf 15503646887) (lf 15503646887)) (node (lf 12470404365078690807826) (lf 97862910935090) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3293449) (lf 765702102512386084) (lf 3293449) (lf 3293449))) (node (node (lf 10470137994) (lf 136347495432208) (lf 10470137994) (lf 10470137994)) (node (lf 12148170917) (lf 1008916280176607290) (lf 12148170917) (lf 12148170917)) (node (lf 1567303803656044572) (lf 14966128728) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3440955) (lf 7305793452179133595690) (lf 3440955) (lf 3440955))) (node (node (lf 12282175639) (lf 900803493458673688) (lf 12282175639) (lf 12282175639)) (node (lf 11585104751532957843482) (lf 122610311200831) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15503777959) (lf 891787499989942280) (lf 15503777959) (lf 15503777959)) (node (lf 3211625) (lf 107759388000324) (lf 3211625) (lf 3211625))) (node (node (lf 14832378013) (lf 123155771916316) (lf 14832378013) (lf 14832378013)) (node (lf 48933166964805) (lf 882786897200971796) (lf 48933166964805) (lf 48933166964805)) (node (lf 70926621024345) (lf 7453376395475658784780) (lf 70926621024345) (lf 70926621024345)) (lf 963877533110681628))) (node (node (node (lf 7305658333200028598407) (lf 1117012567442522202) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32438613270539) (lf 1117002666804314156) (lf 32438613270539) (lf 32438613270539)) (node (lf 14832672917) (lf 122607895380024) (lf 14832672917) (lf 14832672917)) (node (lf 3424537) (lf 828752498637864996) (lf 3424537) (lf 3424537))) (node (node (lf 1224988445433233416) (lf 123159932780560) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 963883575726948416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 7453115184498247565320) (lf 778319) (lf 778319)) (node (lf 3162439) (lf 7453367409167124955186) (lf 3162439) (lf 3162439))) (node (node (lf 48932092846089) (lf 1008926173499703320) (lf 48932092846089) (lf 48932092846089)) (node (lf 138550948823196) (lf 891787499385962504) (lf 138550948823196) (lf 138550948823196)) (node (lf 16846250155) (lf 7231790286609372577804) (lf 16846250155) (lf 16846250155)) (node (lf 3539321) (lf 111057923014730) (lf 3539321) (lf 3539321))) (node (node (lf 1319067) (lf 138546786959400) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 1004393987374891044) (lf 1663051) (lf 1663051)) (node (lf 16980599019) (lf 990868891083964428) (lf 16980599019) (lf 16980599019)) (lf 13086752812)))) (node (node (node (node (lf 1204359) (lf 123158390030390) (lf 1204359) (lf 1204359)) (node (lf 123156108116120) (lf 136347495432232) (lf 123156108116120) (lf 123156108116120)) (node (lf 51132458688525) (lf 1004396186532397094) (lf 51132458688525) (lf 51132458688525)) (node (lf 1056887) (lf 7453313349478921994260) (lf 1056887) (lf 1056887))) (node (node (lf 5033271307) (lf 2953117712) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 1116991671687970868) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 122608834773062) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326245) (lf 990882084955062308) (lf 3326245) (lf 3326245))) (node (node (lf 10182728842672787832836) (lf 981868287690604568) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558569) (lf 1008923977697640520) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876131) (lf 6789149491433807593480) (lf 1876131) (lf 1876131)) (node (lf 3227987) (lf 882806687940509752) (lf 3227987) (lf 3227987))) (node (node (lf 3959644171) (lf 85767007600668) (lf 3959644171) (lf 3959644171)) (node (lf 1613893) (lf 801717705861644300) (lf 1613893) (lf 1613893)) (node (lf 16980582643) (lf 7453232280287582666764) (lf 16980582643) (lf 16980582643)) (lf 13086851088))) (node (node (node (lf 4630618117) (lf 15033983040) (lf 4630618117) (lf 4630618117)) (node (lf 98967120789636) (lf 1117005965339246632) (lf 98967120789636) (lf 98967120789636)) (node (lf 999912930287337614) (lf 1004410480452206634) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8658034753) (lf 6272640672762163413028) (lf 8658034753) (lf 8658034753))) (node (node (lf 24740152582155) (lf 927840484519739408) (lf 24740152582155) (lf 24740152582155)) (node (lf 8929061901273685835922) (lf 963870381587300406) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139035) (lf 122609103372362) (lf 138003542139035) (lf 138003542139035)) (node (lf 3506477) (lf 882796793409601574) (lf 3506477) (lf 3506477))) (node (node (lf 99516339626117) (lf 9150395792063801491480) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107974297) (lf 8043744299713359953998) (lf 101717107974297) (lf 101717107974297)) (node (lf 7315693637) (lf 7305739390291907379208) (lf 7315693637) (lf 7315693637)) (node (lf 3490139) (lf 101162318364728) (lf 3490139) (lf 3490139))) (node (node (lf 10478164982626875818004) (lf 1116978477548437532) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821735768159698950) (lf 122604942589964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986667575) (lf 7453313345080875483148) (lf 7986667575) (lf 7986667575)) (lf 89620398833688))) (node (node (node (lf 2617319431) (lf 138551552344140) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241189) (lf 100059853537324) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309215443) (lf 122607492759602) (lf 16309215443) (lf 16309215443)) (node (lf 3326221) (lf 7231925407792333471780) (lf 3326221) (lf 3326221))) (node (node (lf 1140973579) (lf 981894675969933328) (lf 1140973579) (lf 1140973579)) (node (lf 1515701) (lf 109956263641152) (lf 1515701) (lf 1515701)) (node (lf 123709890977949) (lf 122610311299164) (lf 123709890977949) (lf 123709890977949)) (node (lf 3408193) (lf 891806191956049962) (lf 3408193) (lf 3408193))) (node (node (lf 12282159239) (lf 1008916277894905880) (lf 12282159239) (lf 12282159239)) (node (lf 12550758555) (lf 666607518017028104) (lf 12550758555) (lf 12550758555)) (node (lf 66527500509225) (lf 909801898499457032) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342697) (lf 909835983359918150) (lf 3342697) (lf 3342697))) (node (node (lf 14832345229) (lf 8043744272225569259548) (lf 14832345229) (lf 14832345229)) (node (lf 48933166964745) (lf 909808494965243924) (lf 48933166964745) (lf 48933166964745)) (node (lf 13872496543862660726840) (lf 891789699281633292) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 1135014318951071772))) (node (node (node (lf 40133852274697) (lf 1135043458626453624) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994736881380117200906) (lf 15033008172) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 909834883244310596) (lf 1761367) (lf 1761367)) (node (lf 3375389) (lf 8117450188125295378468) (lf 3375389) (lf 3375389))) (node (node (lf 1204243) (lf 702645107706527768) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 123159932780608) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 630578721870413832) (lf 1827023) (lf 1827023)) (node (lf 3293511) (lf 882803390479368242) (lf 3293511) (lf 3293511))) (node (node (lf 84122774184073) (lf 1135030261601239064) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 945830694914506760) (lf 532543) (lf 532543)) (node (lf 13429788191944845590604) (lf 666609717912698892) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3416479) (lf 120953527566424) (lf 3416479) (lf 3416479))) (node (node (lf 1269911) (lf 98961147199528) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385855918146) (lf 828752497765449764) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846315707) (lf 6789140490831622602772) (lf 16846315707) (lf 16846315707)) (lf 113260637044780))))) (node (node (node (node (node (lf 155653) (lf 900827139937992756) (lf 155653) (lf 155653)) (node (lf 1826959) (lf 100060658843688) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 1004411579561197604) (lf 129207314800843) (lf 129207314800843)) (node (lf 2072701) (lf 6789167512429386874900) (lf 2072701) (lf 2072701))) (node (node (lf 79791760605869319544422404) (lf 83567178874896) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 136354475212844) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215052822) (lf 122608700555332) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3522845) (lf 891802893152731172) (lf 3522845) (lf 3522845))) (node (node (lf 10403094675) (lf 7895909108658213191704) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418967) (lf 963880277192048712) (lf 135801968418967) (lf 135801968418967)) (node (lf 876647) (lf 6125057697579801018376) (lf 876647) (lf 876647)) (node (lf 3244363) (lf 7748542335944778924082) (lf 3244363) (lf 3244363))) (node (node (lf 101715094446217) (lf 900805692213231644) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806492703664705568800) (lf 1004423672310235144) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990771) (lf 7231862344203410636812) (lf 1990771) (lf 1990771)) (lf 3383707))) (node (node (node (lf 1597579) (lf 927843788759089210) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 981894675969933352) (lf 1351843) (lf 1351843)) (node (lf 59929625468941) (lf 1004411579695415334) (lf 59929625468941) (lf 59929625468941)) (node (lf 1007711) (lf 828743702544842772) (lf 1007711) (lf 1007711))) (node (node (lf 10403029131) (lf 119852807553040) (lf 10403029131) (lf 10403029131)) (node (lf 32439284424723) (lf 123157382529076) (lf 32439284424723) (lf 32439284424723)) (node (lf 1549304248486395928) (lf 108858899685446) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3326247) (lf 7231925408891845099558) (lf 3326247) (lf 3326247))) (node (node (lf 86321931657363) (lf 819738698689380376) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524279136281) (lf 981897974504865868) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990891) (lf 747672311913824264) (lf 1990891) (lf 1990891)) (node (lf 3424599) (lf 891813888269008952) (lf 3424599) (lf 3424599))) (node (node (lf 14698127515) (lf 1134992876326191132) (lf 14698127515) (lf 14698127515)) (node (lf 11953940561512599404548) (lf 891789698409218060) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2072825) (lf 7231889365801174908940) (lf 2072825) (lf 2072825)) (lf 119859854393360))) (node (node (node (lf 10000343173) (lf 963880284506996808) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 123159932780584) (lf 1368103) (lf 1368103)) (node (lf 15034073288) (lf 122606955888682) (lf 15034073288) (lf 15034073288)) (node (lf 3285391) (lf 8117315080136474017828) (lf 3285391) (lf 3285391))) (node (node (lf 42334217707533) (lf 123157516566544) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638464533) (lf 9150485880549023481910) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029609626) (lf 115455701016658) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424565) (lf 91266713714726) (lf 3424565) (lf 3424565))) (node (node (lf 1237015) (lf 9150404799263056248856) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 1008926177660452950) (lf 136351858475188) (lf 136351858475188)) (node (lf 15369543845) (lf 828737105475076104) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 7748542345840383574084) (lf 3514795) (lf 3514795))) (node (node (lf 121506572230805) (lf 8043681221830785957916) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393151111) (lf 747678908379611156) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577880279) (lf 7305793435686459179020) (lf 16577880279) (lf 16577880279)) (lf 1116999920173121560))) (node (node (node (lf 11208302727) (lf 1117005968225271886) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 5100797996) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832787653) (lf 909828286174543928) (lf 14832787653) (lf 14832787653)) (node (lf 3490065) (lf 7231952429390097743908) (lf 3490065) (lf 3490065))) (node (node (lf 1171595) (lf 119852807847952) (lf 1171595) (lf 1171595)) (node (lf 1482917) (lf 1135017065582231616) (lf 1482917) (lf 1482917)) (node (lf 15101304989) (lf 5460866824533992112136) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 7231952437086679138354) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 123155503480856) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126002723126591642) (lf 1004396184519131144) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13282196222757367775272) (lf 990866691792273416) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3482023) (lf 945866979402203210) (lf 3482023) (lf 3482023))) (node (node (lf 778273) (lf 98959536521256) (lf 778273) (lf 778273)) (node (lf 57730333745161) (lf 122605479329812) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056315) (lf 909804097791148044) (lf 2056315) (lf 2056315)) (lf 117660831105064)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123158390014004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 123157785034792) (lf 4362346525) (lf 4362346525)) (node (lf 1053955576127045770) (lf 90166329540644) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 14020102025499227553884) (lf 7305712375291212873748) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 900803497552822404) (lf 85764591550480) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1351104630041640972) (lf 1008908583192444980) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 999917328870719638) (lf 122608700686404) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3490079) (lf 909817291662245924) (lf 3490079) (lf 3490079))) (node (node (lf 14161207443) (lf 810731499300388888) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685179542) (lf 1135017065582264392) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 942187) (lf 7305649318299359805448) (lf 942187) (lf 942187)) (node (lf 3490125) (lf 990889780731117618) (lf 3490125) (lf 3490125))) (node (node (lf 828750302635278484) (lf 981870486713860124) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 581699) (lf 666609717040283660) (lf 581699) (lf 581699)) (node (lf 1990867) (lf 8117306059743079727116) (lf 1990867) (lf 1990867)) (lf 10939072528))) (node (node (node (lf 1089541) (lf 109964249595968) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 113254932774952) (lf 1351717) (lf 1351717)) (node (lf 43435743043599) (lf 122606687289382) (lf 43435743043599) (lf 43435743043599)) (node (lf 115457138689183988937637950) (lf 8117477200926966628372) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13624270987) (lf 109955994976272) (lf 13624270987) (lf 13624270987)) (node (lf 102816619602099) (lf 1008926175378751540) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825608357357961242) (lf 111057050468426) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522857) (lf 7453313359374526644262) (lf 3522857) (lf 3522857))) (node (node (lf 10537312403) (lf 963853888912719896) (lf 10537312403) (lf 10537312403)) (node (lf 31339638497305) (lf 981902372551442508) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990819) (lf 7305676339897124077576) (lf 1990819) (lf 1990819)) (node (lf 3211609) (lf 909828286778523704) (lf 3211609) (lf 3211609))) (node (node (lf 14698111115) (lf 819740898383806492) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 945832893937762316) (lf 1630279) (lf 1630279)) (node (lf 2072805) (lf 765688909446594572) (lf 2072805) (lf 2072805)) (lf 136350381572112))) (node (node (node (lf 11074117765) (lf 1117002671837872200) (lf 11074117765) (lf 11074117765)) (node (lf 10847144904496058220550) (lf 138553498501160) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 63227757748243) (lf 1004411580500721714) (lf 63227757748243) (lf 63227757748243)) (node (lf 3350935) (lf 7231889378995314442276) (lf 3350935) (lf 3350935))) (node (node (lf 85771370446980) (lf 109955995140112) (lf 85771370446980) (lf 85771370446980)) (node (lf 12148170901) (lf 1117015865104990262) (lf 12148170901) (lf 12148170901)) (node (lf 51133398229021) (lf 120952655151192) (lf 51133398229021) (lf 51133398229021)) (node (lf 3506487) (lf 828755795830571050) (lf 3506487) (lf 3506487))) (node (node (lf 5838921751) (lf 963853888912883736) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 1117015867520909402) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 882780300735184904) (lf 6912794663) (lf 6912794663)) (node (lf 3309923) (lf 909834884116725828) (lf 3309923) (lf 3309923))) (node (node (lf 10805813397) (lf 927827290380402716) (lf 10805813397) (lf 10805813397)) (node (lf 8486466154191170060422) (lf 1004400583371014164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577650871) (lf 8117450174931155845132) (lf 16577650871) (lf 16577650871)) (lf 900827138327379996))) (node (node (node (lf 11208417415) (lf 123159665205334) (lf 11208417415) (lf 11208417415)) (node (lf 10920940896786378440712) (lf 109956263641132) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14161584277) (lf 122607895248952) (lf 14161584277) (lf 14161584277)) (node (lf 3293461) (lf 828752497295687716) (lf 3293461) (lf 3293461))) (node (node (lf 1695887) (lf 123159127375888) (lf 1695887) (lf 1695887)) (node (lf 31339772796967) (lf 15033008192) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 6789032397843495747592) (lf 1826911) (lf 1826911)) (node (lf 3260741) (lf 828760193877082162) (lf 3260741) (lf 3260741))) (node (node (lf 31337759285257) (lf 9298086838244058185752) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980025501) (lf 1004403881100640264) (lf 16980025501) (lf 16980025501)) (node (lf 7315742763) (lf 6272559594774731063308) (lf 7315742763) (lf 7315742763)) (node (lf 3449251) (lf 111057922883658) (lf 3449251) (lf 3449251))) (node (node (lf 778263) (lf 5100634152) (lf 778263) (lf 778263)) (node (lf 13490512009) (lf 122605479460884) (lf 13490512009) (lf 13490512009)) (node (lf 8255266875) (lf 76972793987084) (lf 8255266875) (lf 8255266875)) (lf 15033983016)))) (node (node (node (node (lf 1335429) (lf 107214598144054) (lf 1335429) (lf 1335429)) (node (lf 10805813401) (lf 117653516058664) (lf 10805813401) (lf 10805813401)) (node (lf 59928551710789) (lf 90166933577764) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980599005) (lf 801722104780570644) (lf 16980599005) (lf 16980599005))) (node (node (lf 109961364447364) (lf 85767007469584) (lf 109961364447364) (lf 109961364447364)) (node (lf 1400975) (lf 963869282075672628) (lf 1400975) (lf 1400975)) (node (lf 66526426882121) (lf 945864779774967878) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227941) (lf 990882084149723172) (lf 3227941) (lf 3227941))) (node (node (lf 7748434236364146507923) (lf 83567984312344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 9150512912042392404040) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925349) (lf 738665112659066888) (lf 1925349) (lf 1925349)) (node (lf 3539279) (lf 7305793459875714990136) (lf 3539279) (lf 3539279))) (node (node (lf 1269787) (lf 819740897712635932) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 747674510333100044) (lf 1630403) (lf 1630403)) (node (lf 16846315731) (lf 6567788564747913576460) (lf 16846315731) (lf 16846315731)) (lf 109962102112272))) (node (node (node (lf 4630585349) (lf 119859854393408) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 136347495530536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198023) (lf 122606687453222) (lf 13893198023) (lf 13893198023)) (node (lf 16779231454) (lf 81371108933652) (lf 16779231454) (lf 16779231454))) (node (node (lf 7453250302387237781643) (lf 136347495268368) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273753084066) (lf 1008908583326662710) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439131) (lf 111057654505546) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326251) (lf 828753598149492774) (lf 3326251) (lf 3326251))) (node (node (lf 99516071190661) (lf 810731500105793560) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524816023593) (lf 136354475212876) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315726437) (lf 7231925392399170682888) (lf 7315726437) (lf 7315726437)) (node (lf 3359067) (lf 101162318233656) (lf 3359067) (lf 3359067))) (node (node (lf 51129237020685) (lf 85767007764508) (lf 51129237020685) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 990868890211549196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023543) (lf 7748434228663000907788) (lf 2023543) (lf 2023543)) (lf 819744752580083736))) (node (node (node (lf 13221798021) (lf 15033720908) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 98961147199532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512451469747699730) (lf 122607492595762) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 3326217) (lf 8117333094534983532580) (lf 3326217) (lf 3326217))) (node (node (lf 85771370446980) (lf 109956263641104) (lf 85771370446980) (lf 85771370446980)) (node (lf 12148170901) (lf 123157785182266) (lf 12148170901) (lf 12148170901)) (node (lf 1567320846287716380) (lf 7248535640) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3473723) (lf 882798992432857130) (lf 3473723) (lf 3473723))) (node (node (lf 14429659287) (lf 7600959361861928157208) (lf 14429659287) (lf 14429659287)) (node (lf 12550824107) (lf 14966128703) (lf 12550824107) (lf 12550824107)) (node (lf 135255433986214) (lf 891787500258377736) (lf 135255433986214) (lf 135255433986214)) (node (lf 3228009) (lf 990899677141106756) (lf 3228009) (lf 3228009))) (node (node (lf 10537312397) (lf 1116978477548535836) (lf 10537312397) (lf 10537312397)) (node (lf 57729259987013) (lf 1004410478975811604) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500640313) (lf 7748524300655548481548) (lf 66527500640313) (lf 66527500640313)) (lf 981891931620196380))) (node (node (node (lf 1122313) (lf 1135026965952036954) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 113254932774956) (lf 58827831877675) (lf 58827831877675)) (node (lf 1810581) (lf 122607895412792) (lf 1810581) (lf 1810581)) (node (lf 3473689) (lf 7305793448880598712356) (lf 3473689) (lf 3473689))) (node (node (lf 1224996691971784716) (lf 136354475212816) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107957927) (lf 123159127375936) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 630578720528236552) (lf 1843423) (lf 1843423)) (node (lf 3211591) (lf 7748515314347014651954) (lf 3211591) (lf 3211591))) (node (node (lf 84626873552489231146975240) (lf 9150566928849641881624) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16912957596) (lf 1004411577682149384) (lf 16912957596) (lf 16912957596)) (node (lf 15772246187) (lf 7453151215494289850380) (lf 15772246187) (lf 15772246187)) (node (lf 3187075) (lf 990907373722501202) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 819754091852234792) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 1004396186398179364) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980599003) (lf 76973062553612) (lf 16980599003) (lf 16980599003)) (lf 109962102112300)))) (node (node (node (node (lf 1335431) (lf 1116999922186387510) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 138546787123240) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 1004400584578973734) (lf 59928551710733) (lf 59928551710733)) (node (lf 1056879) (lf 7748461254658811691028) (lf 1056879) (lf 1056879))) (node (node (lf 5033287691) (lf 100059182333968) (lf 5033287691) (lf 5033287691)) (node (lf 32439284441139) (lf 1135006070465888308) (lf 32439284441139) (lf 32439284441139)) (node (lf 1549304248486510664) (lf 990900776048754758) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3162407) (lf 990882085223497764) (lf 3162407) (lf 3162407))) (node (node (lf 10182836931263069331474) (lf 123155503185944) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35737953558553) (lf 1008926176720928840) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925351) (lf 7231871349203642138632) (lf 1925351) (lf 1925351)) (node (lf 3277139) (lf 8117450199120411656248) (lf 3277139) (lf 3277139))) (node (node (lf 6107389979) (lf 927827290380140572) (lf 6107389979) (lf 6107389979)) (node (lf 11953940561512800755778) (lf 1004400582834143244) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 2040051) (lf 747674509863337996) (lf 2040051) (lf 2040051)) (lf 113260637044752))) (node (node (node (lf 2483200005) (lf 138551552344128) (lf 2483200005) (lf 2483200005)) (node (lf 125356406513826) (lf 1135020364117164072) (lf 125356406513826) (lf 125356406513826)) (node (lf 15101190345) (lf 1004411579963850794) (lf 15101190345) (lf 15101190345)) (node (lf 3162371) (lf 6789149506826970382372) (lf 3162371) (lf 3162371))) (node (node (lf 24740152582149) (lf 123157382332432) (lf 24740152582149) (lf 24740152582149)) (node (lf 1482805) (lf 123157516648502) (lf 1482805) (lf 1482805)) (node (lf 138003407790235) (lf 115455096979538) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162419) (lf 882796793678037030) (lf 3162419) (lf 3162419))) (node (node (lf 10537312389) (lf 819738699360550936) (lf 10537312389) (lf 10537312389)) (node (lf 136901614297269) (lf 1008923978100293710) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315693605) (lf 7453313342881852227592) (lf 7315693605) (lf 7315693605)) (node (lf 3539291) (lf 7453376426261984362564) (lf 3539291) (lf 3539291))) (node (node (lf 10478164982626875817996) (lf 1134992876326354972) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 118211393167559) (lf 76973062479884) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712130803) (lf 828739303156154380) (lf 16712130803) (lf 16712130803)) (lf 107212584878104))) (node (node (node (lf 4764803079) (lf 963883583041880142) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174537) (lf 123157516566572) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430134419) (lf 882806688410271800) (lf 14430134419) (lf 14430134419)) (node (lf 3375377) (lf 7305712384087305895972) (lf 3375377) (lf 3375377))) (node (node (lf 1140973575) (lf 123158724673552) (lf 1140973575) (lf 1140973575)) (node (lf 101716973625493) (lf 927851479636181056) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353243) (lf 120953527591004) (lf 16980353243) (lf 16980353243)) (node (lf 3440961) (lf 909820590197129258) (lf 3440961) (lf 3440961))) (node (node (lf 14429642887) (lf 9150485864056349065240) (lf 14429642887) (lf 14429642887)) (node (lf 16845856939) (lf 1004384089891045384) (lf 16845856939) (lf 16845856939)) (node (lf 13282196222757368004680) (lf 909801898767892488) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178861) (lf 909835983628353606) (lf 3178861) (lf 3178861))) (node (node (lf 8117288054694580748428) (lf 1008923974744850460) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259986953) (lf 1004413777510744084) (lf 57729259986953) (lf 57729259986953)) (node (lf 113643749955258445145505848) (lf 7748542315054057996300) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 10939105320))) (node (node (node (lf 40134926016521) (lf 702645106632753168) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550758539) (lf 136347495530540) (lf 12550758539) (lf 12550758539)) (node (lf 48934106587207) (lf 1004413780731969604) (lf 48934106587207) (lf 48934106587207)) (node (lf 3391773) (lf 882795693897973796) (lf 3391773) (lf 3391773))) (node (node (lf 3422724115) (lf 6715317487938654404632) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 1135026961187029056) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304993) (lf 6051198663690790535176) (lf 15101304993) (lf 15101304993)) (node (lf 3342663) (lf 882803390747803698) (lf 3342663) (lf 3342663))) (node (node (lf 101715094462613) (lf 85764860084252) (lf 101715094462613) (lf 101715094462613)) (node (lf 516155) (lf 1004418174752014344) (lf 516155) (lf 516155)) (node (lf 13429788191944845590572) (lf 6125057699778824273932) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3441021) (lf 7248609368) (lf 3441021) (lf 3441021))) (node (node (lf 1269903) (lf 123157382332456) (lf 1269903) (lf 1269903)) (node (lf 99739700883462732043010058) (lf 1004403882979688484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250203) (lf 7231862348601457147924) (lf 16846250203) (lf 16846250203)) (lf 117658683621420))))) (node (node (node (node (node (lf 90119) (lf 107214463926324) (lf 90119) (lf 90119)) (node (lf 999887088542466190) (lf 123157516566568) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 120410416439435) (lf 1004413778584485924) (lf 120410416439435) (lf 120410416439435)) (node (lf 14020102025499227553884) (lf 765693307761541140) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 110511187370119) (lf 900803493189845008) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 138553498501164) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804116164807) (lf 990899676537126980) (lf 135804116164807) (lf 135804116164807)) (node (lf 3359007) (lf 891802893421166628) (lf 3359007) (lf 3359007))) (node (node (lf 12013707411) (lf 1008892088638734360) (lf 12013707411) (lf 12013707411)) (node (lf 828762948696850582) (lf 981894675969966152) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 942183) (lf 6272631650169745866760) (lf 942183) (lf 942183)) (node (lf 3260747) (lf 8117477217419641045042) (lf 3260747) (lf 3260747))) (node (node (lf 101715631349897) (lf 85767007567900) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441222253865320480) (lf 74773770788872) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7718199347) (lf 7305649320498383061004) (lf 7718199347) (lf 7718199347)) (lf 3441023))) (node (node (node (lf 1335443) (lf 963877535123947578) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 123158724673576) (lf 1368227) (lf 1368227)) (node (lf 12249124504285601153036) (lf 1004413778718703654) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 974959) (lf 7453367392674450538516) (lf 974959) (lf 974959))) (node (node (lf 11476770955) (lf 15032713232) (lf 11476770955) (lf 11476770955)) (node (lf 63225878470707) (lf 1116991671688069172) (lf 63225878470707) (lf 63225878470707)) (node (lf 1794139) (lf 122608834936902) (lf 1794139) (lf 1794139)) (node (lf 3424553) (lf 801732000385220646) (lf 3424553) (lf 3424553))) (node (node (lf 99516071190675) (lf 83567179038744) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953542185) (lf 123159127375948) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925315) (lf 747672312182259720) (lf 1925315) (lf 1925315)) (node (lf 3490135) (lf 891813888537444408) (lf 3490135) (lf 3490135))) (node (node (lf 12550627475) (lf 810733699129049116) (lf 12550627475) (lf 12550627475)) (node (lf 15369576645) (lf 1004411577950584844) (lf 15369576645) (lf 15369576645)) (node (lf 2040037) (lf 7305676342096147333132) (lf 2040037) (lf 2040037)) (lf 15033720848))) (node (node (node (lf 11074084997) (lf 981894683016511560) (lf 11074084997) (lf 11074084997)) (node (lf 30239321546759) (lf 1117012562409111592) (lf 30239321546759) (lf 30239321546759)) (node (lf 1728595) (lf 1004403883919212594) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 747687705076613156) (lf 3293443) (lf 3293443))) (node (node (lf 42334217805837) (lf 1116992771199516688) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112869908) (lf 123157516746806) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9224371956382669815962) (lf 122609640210514) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359031) (lf 7231925411090868355114) (lf 3359031) (lf 3359031))) (node (node (lf 3691192343) (lf 7379535382582227583000) (lf 3691192343) (lf 3691192343)) (node (lf 1116994424628740248) (lf 9150566962934502342742) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455)) (node (lf 3162467) (lf 909834882774548548) (lf 3162467) (lf 3162467))) (node (node (lf 10537361549) (lf 1008916278163341340) (lf 10537361549) (lf 10537361549)) (node (lf 8486466157489772093634) (lf 1004393986301149204) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577880247) (lf 7453367388276404027404) (lf 16577880247) (lf 16577880247)) (lf 1135014318682636312))) (node (node (node (lf 13355786375) (lf 1117005970372755534) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 15032909868) (lf 57727112224777) (lf 57727112224777)) (node (lf 1810643) (lf 1004413779926663224) (lf 1810643) (lf 1810643)) (node (lf 3178773) (lf 7305739405685070168100) (lf 3178773) (lf 3178773))) (node (node (lf 13892706443) (lf 15033008144) (lf 13892706443) (lf 13892706443)) (node (lf 1482901) (lf 113254932774976) (lf 1482901) (lf 1482901)) (node (lf 139103322218653) (lf 6051162634893771505672) (lf 139103322218653) (lf 139103322218653)) (node (lf 3178821) (lf 7305739413381651562546) (lf 3178821) (lf 3178821))) (node (node (lf 48929945346069) (lf 1116976278525280280) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550840477) (lf 801715506838388744) (lf 12550840477) (lf 12550840477)) (node (lf 13282196222757233557544) (lf 990866692060708872) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3252619) (lf 945866979670638666) (lf 3252619) (lf 3252619))) (node (node (lf 221207) (lf 100059182366760) (lf 221207) (lf 221207)) (node (lf 12101532535098123534344) (lf 990873288258060308) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8389615707) (lf 945832894541742092) (lf 8389615707) (lf 8389615707)) (lf 119857706909736)))) (node (node (node (node (lf 1106053) (lf 1135014320561684532) (lf 1106053) (lf 1106053)) (node (lf 2214797329) (lf 109955995140136) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173196812426) (lf 122606553071652) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1711436586065690716) (lf 7748434233061047418900) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 109960357789828) (lf 85764859985936) (lf 109960357789828) (lf 109960357789828)) (node (lf 1351139264859291660) (lf 900818886352961588) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1108007568553951382) (lf 107759388057668) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3522847) (lf 909817291930681380) (lf 3522847) (lf 3522847))) (node (node (lf 12013756563) (lf 819738698689347608) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 7896134315027861192776) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942115) (lf 7453223270889304653832) (lf 942115) (lf 942115)) (node (lf 3359055) (lf 97863514914866) (lf 3359055) (lf 3359055))) (node (node (lf 828746454143238280) (lf 123155771621404) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 614467) (lf 1004384090159480844) (lf 614467) (lf 614467)) (node (lf 1990835) (lf 738667311682322444) (lf 1990835) (lf 1990835)) (lf 10939105296))) (node (node (node (lf 872488965) (lf 13086851136) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 117653516156968) (lf 29140078370853) (lf 29140078370853)) (node (lf 12322848423038629232654) (lf 1004423674323501094) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2056439) (lf 909808495569223700) (lf 2056439) (lf 2056439))) (node (node (lf 11476885643) (lf 5100634128) (lf 11476885643) (lf 11476885643)) (node (lf 100617462112403) (lf 1117015864970772532) (lf 100617462112403) (lf 100617462112403)) (node (lf 104576584825608357357895706) (lf 122609103208522) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162411) (lf 828753596807315494) (lf 3162411) (lf 3162411))) (node (node (lf 86321931657349) (lf 123155503218712) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279119913) (lf 123159664312396) (lf 66524279119913) (lf 66524279119913)) (node (lf 1597603) (lf 7453250292487068925960) (lf 1597603) (lf 1597603)) (node (lf 3277145) (lf 909828287046959160) (lf 3277145) (lf 3277145))) (node (node (lf 14698373275) (lf 819740899189112860) (lf 14698373275) (lf 14698373275)) (node (lf 47834058006599) (lf 1004418175020449804) (lf 47834058006599) (lf 47834058006599)) (node (lf 2072757) (lf 6789203536828359393292) (lf 2072757) (lf 2072757)) (lf 136352529055760))) (node (node (node (lf 13221601413) (lf 113262784528460) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 1135043453861691432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 63228026183699) (lf 1004413779524010034) (lf 63228026183699) (lf 63228026183699)) (node (lf 3178761) (lf 7305676355290286866468) (lf 3178761) (lf 3178761))) (node (node (lf 85771370446980) (lf 5100797968) (lf 85771370446980) (lf 85771370446980)) (node (lf 1482931) (lf 1135030263614505014) (lf 1482931) (lf 1482931)) (node (lf 68725718605853) (lf 122610311200856) (lf 68725718605853) (lf 68725718605853)) (node (lf 3359035) (lf 8117396148228301717546) (lf 3359035) (lf 3359035))) (node (node (lf 10268893331) (lf 123155503382552) (lf 10268893331) (lf 10268893331)) (node (lf 32439015923739) (lf 1135030266030424154) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781959) (lf 882780301003620360) (lf 16577781959) (lf 16577781959)) (node (lf 3342691) (lf 945863681135755332) (lf 3342691) (lf 3342691))) (node (node (lf 121506840682645) (lf 963856087936237596) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 828743701672427540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150697582724241866934) (lf 882782499758440460) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 107212853313564))) (node (node (node (lf 13355901063) (lf 1135024766928781398) (lf 13355901063) (lf 13355901063)) (node (lf 10920940896786378424328) (lf 963880277192015916) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1728661) (lf 1004423675531460664) (lf 1728661) (lf 1728661)) (node (lf 3326229) (lf 8117396144929766834212) (lf 3326229) (lf 3326229))) (node (node (lf 10035172900632860393480) (lf 981902372551442448) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796951) (lf 136347495530560) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 7231754255613330292744) (lf 778331) (lf 778331)) (node (lf 3293509) (lf 828760195219259442) (lf 3293509) (lf 3293509))) (node (node (lf 48929945329673) (lf 8043744270026546003992) (lf 48929945329673) (lf 48929945329673)) (node (lf 12483723420) (lf 882780300131205128) (lf 12483723420) (lf 12483723420)) (node (lf 7181262891) (lf 6567707499954620760076) (lf 7181262891) (lf 7181262891)) (node (lf 3473785) (lf 990902975675990090) (lf 3473785) (lf 3473785))) (node (node (lf 778255) (lf 15032746024) (lf 778255) (lf 778255)) (node (lf 13490495625) (lf 81371108990996) (lf 13490495625) (lf 13490495625)) (node (lf 8255135803) (lf 76973062422540) (lf 8255135803) (lf 8255135803)) (lf 138549404860456)))) (node (node (node (node (lf 1597573) (lf 927841589735833654) (lf 1597573) (lf 1597573)) (node (lf 15100813469) (lf 119852807749672) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 122606553202724) (lf 42336231399437) (lf 42336231399437)) (node (lf 2072797) (lf 7231952420594004721684) (lf 2072797) (lf 2072797))) (node (node (lf 1138699) (lf 123155771523088) (lf 1138699) (lf 1138699)) (node (lf 1368207) (lf 981883680853590068) (lf 1368207) (lf 1368207)) (node (lf 48934106505241) (lf 1004418178912763974) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260709) (lf 90166933520420) (lf 3260709) (lf 3260709))) (node (node (lf 1220629) (lf 927825091356852248) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 9298086864632337252424) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990885) (lf 738665112927502344) (lf 1990885) (lf 1990885)) (node (lf 3162451) (lf 7453367412465659838520) (lf 3162451) (lf 3162451))) (node (node (lf 3959660571) (lf 85766202294300) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 1004393985764278284) (lf 1663171) (lf 1663171)) (node (lf 16846315699) (lf 6789149493632830849036) (lf 16846315699) (lf 16846315699)) (lf 109964249595920))) (node (node (node (lf 1409392645) (lf 15033720896) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 138546787221544) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893197967) (lf 1004403883382341674) (lf 13893197967) (lf 13893197967)) (node (lf 8658067577) (lf 990873288862040084) (lf 8658067577) (lf 8658067577))) (node (node (lf 1155085) (lf 98960341893136) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 900819985864589366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139083) (lf 122609103339594) (lf 138003542139083) (lf 138003542139083)) (node (lf 3391789) (lf 7305793449980110340134) (lf 3391789) (lf 3391789))) (node (node (lf 10268876933) (lf 7379508360984463310872) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023577) (lf 138553498501196) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258181) (lf 8117369107938839773192) (lf 7047258181) (lf 7047258181)) (node (lf 3391835) (lf 990893080071340088) (lf 3391835) (lf 3391835))) (node (node (lf 10477894764999764770828) (lf 981870486714056732) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217785703672605851654) (lf 1004423672578670604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147479) (lf 7231952416195958210572) (lf 8121147479) (lf 8121147479)) (lf 878301993096364056))) (node (node (node (lf 7231862348606289805445) (lf 15033983052) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 927840484519739436) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512453668770955282) (lf 1004423675128807474) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 3178765) (lf 765702103586127908) (lf 3178765) (lf 3178765))) (node (node (lf 10470137988) (lf 927851479636181008) (lf 10470137988) (lf 10470137988)) (node (lf 12416622757) (lf 1008923976758116410) (lf 12416622757) (lf 12416622757)) (node (lf 15101305051) (lf 14966161496) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 882798992701292586) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 7896107267041817853976) (lf 12282159251) (lf 12282159251)) (node (lf 12550824091) (lf 630578720997998600) (lf 12550824091) (lf 12550824091)) (node (lf 66527500755017) (lf 909801897425715208) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260777) (lf 990899677409542212) (lf 3260777) (lf 3260777))) (node (node (lf 121506572181645) (lf 1134992876326453276) (lf 121506572181645) (lf 121506572181645)) (node (lf 40136939708425) (lf 891794096455729172) (lf 40136939708425) (lf 40136939708425)) (node (lf 13872528070710259417144) (lf 891789697939456012) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 123158389817372))) (node (node (node (lf 40133315338247) (lf 136354475827320) (lf 40133315338247) (lf 40133315338247)) (node (lf 10994736873683535806474) (lf 117653516156972) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1613973) (lf 891820484734795844) (lf 1613973) (lf 1613973)) (node (lf 3490073) (lf 7453367401470543560740) (lf 3490073) (lf 3490073))) (node (node (lf 1224996691971784712) (lf 138553498501136) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101717107957911) (lf 123159664312384) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 8117197971152999383048) (lf 1827035) (lf 1827035)) (node (lf 3227975) (lf 882803389405626418) (lf 3227975) (lf 3227975))) (node (node (lf 84628054252200188107210772) (lf 9298140881439586730008) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138550948823196) (lf 909801897895477256) (lf 138550948823196) (lf 138550948823196)) (node (lf 137454725709994) (lf 666609716570521612) (lf 137454725709994) (lf 137454725709994)) (node (lf 3219847) (lf 115455969525842) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 98960341893160) (lf 1319055) (lf 1319055)) (node (lf 58829174317131) (lf 801730900001177636) (lf 58829174317131) (lf 58829174317131)) (node (lf 16980598971) (lf 6272631656766815633428) (lf 16980598971) (lf 16980598971)) (lf 109964249595948)))) (node (node (node (node (lf 1597575) (lf 1135014320695902262) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 109956263641128) (lf 319523) (lf 319523)) (node (lf 59929625468997) (lf 1004403883113906214) (lf 59929625468997) (lf 59929625468997)) (node (lf 1056863) (lf 828743701202665492) (lf 1056863) (lf 1056863))) (node (node (lf 5033385995) (lf 4295294992) (lf 5033385995) (lf 5033385995)) (node (lf 63225610018867) (lf 1008916279773954100) (lf 63225610018867) (lf 63225610018867)) (node (lf 1549287205854838808) (lf 1004423676470984774) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3211559) (lf 90167202086948) (lf 3211559) (lf 3211559))) (node (node (lf 10182836929063844724740) (lf 1116976278524985368) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524816023607) (lf 1117015866312949832) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990887) (lf 7453232278088559411208) (lf 1990887) (lf 1990887)) (node (lf 3293523) (lf 882806689014251576) (lf 3293523) (lf 3293523))) (node (node (lf 10537361555) (lf 963856087935975452) (lf 10537361555) (lf 10537361555)) (node (lf 11953832472922519257092) (lf 1004403881369075724) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16712097973) (lf 747674510937079820) (lf 16712097973) (lf 16712097973)) (lf 113262784528400))) (node (node (node (lf 4630683653) (lf 109962102145096) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 123159664312360) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695945) (lf 122606955724842) (lf 1695945) (lf 1695945)) (node (lf 3187075) (lf 7231871364596804927524) (lf 3187075) (lf 3187075))) (node (node (lf 42332338626565) (lf 1116991671687872528) (lf 42332338626565) (lf 42332338626565)) (node (lf 31339638579237) (lf 1116992771199598646) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029675210) (lf 122609640079442) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309875) (lf 891803992664358950) (lf 3309875) (lf 3309875))) (node (node (lf 12147990677) (lf 7379517368183718068248) (lf 12147990677) (lf 12147990677)) (node (lf 136901614297241) (lf 9298122896727891165262) (lf 136901614297241) (lf 136901614297241)) (node (lf 6778560549) (lf 828737104132898824) (lf 6778560549) (lf 6778560549)) (node (lf 3178845) (lf 891820484265033796) (lf 3178845) (lf 3178845))) (node (node (lf 10478164982626875768844) (lf 900805692481929244) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 127007486189767) (lf 122604942622732) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712130791) (lf 8117396131735627300876) (lf 16712130791) (lf 16712130791)) (lf 927848735823216664))) (node (node (node (lf 4765048839) (lf 981897979403911246) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 1116992771199516716) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309248211) (lf 1004410481391730744) (lf 16309248211) (lf 16309248211)) (node (lf 3408145) (lf 7453286336677250744356) (lf 3408145) (lf 3408145))) (node (node (lf 5301739535) (lf 1117002666804314128) (lf 5301739535) (lf 5301739535)) (node (lf 12416622757) (lf 981894675969933376) (lf 12416622757) (lf 12416622757)) (node (lf 14832853149) (lf 122610311331932) (lf 14832853149) (lf 14832853149)) (node (lf 3473729) (lf 93465736839210) (lf 3473729) (lf 3473729))) (node (node (lf 14429905047) (lf 9298059816646293913624) (lf 14429905047) (lf 14429905047)) (node (lf 16845856923) (lf 738665112055087112) (lf 16845856923) (lf 16845856923)) (node (lf 13282196222757368004648) (lf 945830694444744712) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244397) (lf 108858631192646) (lf 3244397) (lf 3244397))) (node (node (lf 270363) (lf 1008926173768138780) (lf 270363) (lf 270363)) (node (lf 57730333745221) (lf 945837291984273428) (lf 57730333745221) (lf 57730333745221)) (node (lf 13872528070709319761976) (lf 909804096448970764) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 10939269160))) (node (node (node (lf 40134926082057) (lf 83565568262160) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772115115) (lf 138546787221548) (lf 15772115115) (lf 15772115115)) (node (lf 48934106587159) (lf 945863680263340100) (lf 48934106587159) (lf 48934106587159)) (node (lf 3440925) (lf 882795694166409252) (lf 3440925) (lf 3440925))) (node (node (lf 5570207763) (lf 702645109048705048) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669463) (lf 136354475212864) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709958095008) (lf 6789068426640514777096) (lf 123709958095008) (lf 123709958095008)) (node (lf 3424585) (lf 7453376416366379712562) (lf 3424585) (lf 3424585))) (node (node (lf 101715094462601) (lf 810733698323644444) (lf 101715094462601) (lf 101715094462601)) (node (lf 516151) (lf 74773166751752) (lf 516151) (lf 516151)) (node (lf 13429720636300764741676) (lf 6272631652368769122316) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3473789) (lf 120953527664732) (lf 3473789) (lf 3473789))) (node (node (lf 1826971) (lf 1116991671687872552) (lf 1826971) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 882795693293994020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250171) (lf 738671708655091732) (lf 16846250171) (lf 16846250171)) (lf 15033720876))))))
set_option maxRecDepth 524288 in
private def p28296 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x243a831c337064a2802830c33906460cd449e505f80ca0114045505d8a8a406a504c38b007e047c80e83a2928b28244a2505b89f23e4482585c9092141661cb85750a6102560258094a0af148400f8254a0a313d4828418983e607ec0c45055808e414e032808aa0a3086427f4abf8ada026428882770e9e1ad636b86b494132afc199831d14112afe50d8321157d25164a2891f06362542827d0492095413600d808aa097019412a50498aa218d2154c2230551411e10a8188a08b24fc18d8948a087152402e8563208302143ac86538e86194a81fc57501660a0a81ec6370c15090e112854305a6090a81dc5370ac5128623e84a09ebf088404c82789ea323544df80c114d93cfe7af8f5107ba3cfa7ecc2891fb13d7e1f183d71ebd40e624d8b1a9bcb126424b8b1e9bc337840b9816f1ae137866de816d1aed37366f08de51b9a10546f94de59bc237942098dd0a06f0f8c29b83a29bcb10646f0cde51bc2107c6e350359a5238140b78ecca06701440a150318c5e178a817c155091d3d5e20d84171ead40b601d83a4a05707cc0fd818aa05308840508278a03f089480f43a58a760e927ecc4230a7615b41c58221013200ec7ec46ef8e861bba813c1f303f60642120c54500aa0902812c5430b65408e7e0811e8cdb1d0c336423b809a08ea810c22b02a2042c12a851f056d407e0268242a03b1bc4337c6d70cdd406e02a823e8c07147428f86029f23154c7c850198c720e120c9c22505d2064a80bc53d0ada088404c8fdf04ee3e9c3485015872a13ec27c83cea02705bc08f5011853202b4076840ca01f028413b46bd8eea1af20c9c0510481063e0c781f503254036089846285e30dfc17846518ca21ba2805c03507414026054840aa00f06940d0840a8cfb1dec33e45f182aa064206bc5f30be214c2069c0d30022035a802c0a908193e461138f90a00707a407a5001833212ba7ffc0a9081d3ff62fc845f09853fee026823e9ff317bc0ce83508bff17fc31a4ff789ea139427f4ff589ee180431a4ff38b32044c15b4ff186660c8455c4fef8a7208da7f6c54d00be0ee27f5c6930ca31ddc328430186023cca7f4c043019d3f9e2fb86349fcb18fc34a4fe384ce08d27f0c6f30dcd0e761c5839c9fbf087401c828b04713f762b5857e9fb7010c0684fd187160e927e7c56d051215fa7e6c21503191d7e06681c10396081a381c3a10b021926375863f8ece1d7a180cf351fb618fc32485431cda150478d8041043a3cd4299851b0a2631b47e68239046a0af412d82671d5e34fc032870304aa3b3414b8fcf1c3e0b0c77683011fba15b41c585330a36145c0098043057236f41a68423013209e41d086af9fa21aba7eec51b0a3200ac04582b3031a3f5610a836e9f9f146c28c80450056040c0c0808a9f9b19242a18e6d0a823c6c020821d1e6a14cc28d851505160a1c6de8ecd05060a4c1aa8eaf1dda096c11b82c31c3e012c7d2c1d5019918fe32485431cda150478d80410716087479a85330a36146428a851307a20f541f18fdd1e4634fc70f8067079610ac21a8f29082a3f6c31f8ecd0e0608dc161828306aa3bb2381c25b1f9d18fe2b580a1050e0ffc381863f0eba15fa324c5431cda150478d804107163cd42998fdf0c920e841e88fd48c93150c7368f351f9a025c2a08f1b0082087429986e70dde18fc32486af0d3208d412d8eaf05263e947664fdf882a108c79480a91b793f762a08f1b1e66146c28c851318da0f441ea83e31e4634fc03383cb008a10e40158103030202327edc6990c921bbc2a18e6d0a823c6c020838b0a663f6c794841507493f6e2a18e6d0a823c6c020838b1e6614cc28c851307460f441ea83e31e4634fc21a806707953f6613c86af0c7e1b9c1d24fd78b9a057c1854fd59e66006400883e3011e34fa7e3c0a51f8d3f4e3818fd18eea1b9a7e7c2931d5d3f36143828b1d9a029c6de4fcb836a032a7e4c7030eea1a427e3c0190022028c0468fc5830205ec1034fc38b9a057c2474fc18d2e19ae3b1866a8d1307c439b877b0d113efe38187750cad3ef602783aa9f7719dc3a287709f7317d42614095814e0332049c095001e024a7d9c3971f653ede7db818302853ede081820702fa050a7dac56b083216027d9c575016610327d8c143020b00840664103820a040c1034fa98912173a34ecfa90d3910ee27d843a9f1708ac16a8f8a8d4b054c19d81888c9b19343524faf8d461bee3a186fa9f3b3e743574fad8eea1c0a379c63f0de53eae3798fa98eea1d42385c7650e1539462b6856b1ca13e9e3ba86ae9f4b15b413b471d82aa081a322c6450e391d4e2a483b68c87190c3a946f58c861bd27d1c22505ba08ea7d0c7050ece1c6a7cfc7031f3b1dd43ae469f8eee1a7a7cdc22504753e661c983e9075508fe112823e9f2f1dd434e4663844a090a0aec7650cc5056e0ac815d0055055e0ad815700553e560a8814f00553e4e2fa81a50985109e2bc80c5084d3e460388254870f0dec1c34f8f818203ba7c6cf8d06560c4c1938a089f1b3e3455f831514353e3618c832f14013e2e083858f056d3e2610a815303213e1e0d081a5081d3e167c28f2f08463c5a7c2c41d082e3c827c1c3d507c60f7c6a84235843a08d21cfc38b073d3e067c08f83005e00cc6b54f839f0233f401c8ce49f0300c401b803d19cd) (q (ReplayFast.packedGroup 6 0x16ec17850d38036050a388d0d30e211c5634387148d0303dc34081baa20f196c37851058c861ba2881c045209e00aa880d04f011543fe38081990bce07c423f84aca1fb054c0c650fb8a8608f2257c701095d43e61c390f7837a43d634186e0a1e7037c07a50f1a19a0e8a0cfc19f034200aa877c14702f11a2e0ae868aa1db0eb421947618cb61d82875c63921ad43a63878430a1cf171431a45938b2618d2872c0510cc5438e2b190e18c861a4a86fc03b0195437622c84c30c5e123a83dd07b01e91c7627c871ca1b70e1c30690d98e961b6a86bc213018a42fa86ac12f024a00aa869c7250909434603d80f6a19f04cc0c750cd8d361bc2865c5ef21930fd425750c7870a424c0bc50c58c02131a861c5bb029a1212860c04b019d42fe1c38aaf01e942f63428782a17706742f783529b5336a41458edea1731a0407a50b783ee08040c550b582a60c32859caaf070d42c60a48178a15f18e41c350ad834a1312855c07d01ed42a62a983cca14f066426785e7095d402e80586daa14b3f942c050a38cde1cca850c2150266077284fc1e9213b0a141a95091835e18042624aaf8cca1b8245fd091117e139c557509b89f211647c944e789ce425245fc8bf155d42660238662a12f063c0a983449537037c218493b832e06f206ac0a901a922fe49d88be93ff17d426249ab875e10ca49dc21909fe138c84848bf935627fc49d8a9b117d2a9e31e86e6953701e41048a9b212e1b843328aa6a12f0ccc1c05095842e13fa849c6770dc142468458aaea11f0ebc1f3508da09e023a845cff706f12a9e07c80c3154d41ee387865c8d03057434050778c8a1bb2835c04700a2063a830c20103211a3e35a868ea0b701e406080f8a09f01840318206a087191c3465003a00606f281bc019011540b610a9086a043179c3a2501981be03da80bc0471f35404e3678350a02309c41a9500f8226166415c500b8e9618423afc04b0ebd2afe1108abe8e070e2c3815001844e41ea7f7c3dd20853e3e113904e9eaf0e5c8084945844e416a3c3c03120251e161058f8e8ef713d48354779883a3d5a3bbc42320591dd601a90368edb17cc31a4767a0c225123b2c15320411d8e1bd9018874b0e2c1d247538516405a3a7c38b20151d362b7900e8e8b13bc8004743871a1d4a39dc21d1fdd09e6110827884f7088413d4277844209da201c38f08050ece1c683b287730e341dc42f386fe0bca127c21f049d092e10f824a849b087c12643ff871e0ffa11bc21d046d08e610e82388557088c155438586f60e121c1c37b07050e061bd838087430e2c1d046e5807e0e7a22ac39108a90ed61c683b4876f0e341db43bb871a0eea228c39108a1114e1c88452895713bc25544af89de12ba218c4f308611a1e37286868dc71b9437146ad8dca1ab233cc6e50cf107c63a281f08d071d14341470d8e8a1c32389c7450e251c063a2873a8ccb1d1433246d78e8a1c0233bc7450ced003636b800c8d371b5c34d465b8dae196a32ac6d70ca91b0636b86c08c8f1d0c32347318e861cc232cc7430cb11c7e3a1871e8d731d9435c46a98eca1aa2362c76d0d891c963b687248dff1db437f474b8ef61de239bc77b0e6d1b463bd86d08d871dec36146b78ef61ada325c7850c951cd63c287348e471e14391470f8f0a1c3a367c7850d9d1b1e3c286c68e831d8c3a0472f8ec61cba382c7670e091cb63bb872c8e8f1dd43a3463d8eea18f238bc7750e2d18b63c3862c8a231d2c28847498e9214423a3c7470a211a3e3a785108d1b1d3428841f18d1a07c2345c68b03e11a1e34781f08c971a1c0f8400d8c960032323c64700191906320800c8c7b18f4006435186fa0d421a9c37d06a512b627784ac890713c4241448589e21212217c4f3085d10ce279843287fb0e3c1fe4401871e10021fdc38f07f5115e1c88456a0e713dc83b4fb989ee3ee2825c227209540be27c902ea0b308a482c423b844a08ea814c56f2051401e1cb9006a0130e5c804500d8b3240327ffc3971ffd3f7e29e8fde9fef085c7fb4ff986fa3fe2802c39720093fb61c68fec9f7b0e4c7de4ffd89ee3ff27c9c4e11f253e8e0288fa2847b089411e43ab87260eaa25fc4f7097d10461cb841088170e5c2054409872e102212ac22704a90a0e1148282856f08ac15b44638732118a1e6c3950799124e27c8492892313e4248448f89f2123a15dc22b05750ad611582b4857308ac15c43cf872a0f3a1e5c39507950f1e1ca83c687930e541e4440d872e1032207c397081d122e27c848a891b13e424644ff89ea13fa263c4f7098d130e27b84c2898313dc26044c589ee13127c3c3971f0d41be1ca9072a0af0cfc837503f845240fa297c52f20ad064e2a18192848308941204fc389f23f0a7f9c22b1fe519ce3b68672a1133e441f850878266062a842c03f0745420e0909081a03a0e8a83fc0ff14111a9e3b686a6a0fb01e4684507b82aa416c0c547278e8a1c9a365c76d0d9541e60348206a0ef06b47dc507580ca01c41f8507380e2154c1e740e981d2039401543a387160e8a838c0170a3208fa837c5c320db054c185506b89c613fa822d06b208a244c18e8a02a08b0ccc822506b92922adc1908a0ea0d30894023904b20cf144c11f5065841a065c0dd46858dca1a12831c153060d1dae3b6876aa0c341848318911063e) (ReplayFast.packedGroup 6 0xb6c1b8520d89ea24ba4acc959182e489c5f6922519b607e40ff854319c6407c5dd81dd036a10944814959a44e2fb4912892d243e0b0c62c923b198e25644bad22d1945256627d84f920de30cc66d922717da489490f82c318b248ec66384f70b4a48e41e4923700ce32dc5c484a904b225d49068958a47713e427b91fca473489c1f48478a46f13e427b84fb078e0f2428e8019082148b623e8cd2a44f489466d892d09ee13ec9168193182e11bc23b8ce319a6331c646853d08fa107c0208fd119461b9c9138717246b008400d8107202a316428e8457082212a465b5233988648c61aa836e8b2f01042cb8fd0a45b48b4917c193182d48b60ea8bbb09ea338c145892ea457163c15c522988423f42913c4fb09f241bc61981432066003c0258045182e0f245dd8b8907a2108412c9136a44b0b6c872497b920e25cc267897aa1cb439490f8c73040618cc167830b09ea253c4a1831f0b5625e290fc4f5127143966398cdb09ea0af4872921f182e0b1415f8bed18b207542c7810717760ae41aa8c43050a24ba90fccdb21ca0af46398543243e0af48ac50e5857a24b427a8907244a305c2a1901f177606d48728beca44b31cc10184f90c6613ec16282bf17da31647c58cd308de0c348378cc708fa328a90fc1f903fe2fb40ee901f243d488e90a8cb6a4431054597521f858a305a90ec41b036a273a90dc4f509f6111290cc0470485485e80e811aa427127c39686e8a10f13e427a8b2e925b24b410184f509f207e427b84fb088a484c59e8b45165e0fd465b9009242a2eec64680c307de421c4ee41d783ae034a90ac4f709f640245dd842319c5484e27a84f911e124b627c892d09f613e44b484f712de258c90983f51776338c65b82891f66310a909c4fb09f225a427b896f2012258c1fa8cb6a4231d8c907d0d90c15483627a84f92412482e24a8a3ea4130f4427c84fb19a62e041f183dd190a326c1e483c7001e144c1d5520780ca01140c2808aa40b0bd41a1520385862e72900c4f509f2047c8ffc499155547f61cc900ca3f70bac15451f985ae08f28fbcba720de2e5a8fac067079147ce2db81490c760cdc1c286dd0ce61c943b58179090a0f742ee51f18a020e8a86dc6390bce436a8f7c56b235b14ec8d650a980e242a28f6c39d23d744142b051e987be14dc8f3c5d504be158a8bbd17711e9479602f824ca33f026c20d919e8da31b441a851e3850a34ca8f0c355207d477e38f86bea3bb115400483b8a3b745e422851d98bea12fa8ebc575081d475604d841d0191474e1aa82b887ff026c2b583fea3a315241ee805d076d473e2b682891ebd473617a8254a397152c88c469f8d3e19021ffc41d07fd472617a82b6a047408c7ef51c788460e82249c5cd0925471628a8513086a0f2c8e1c019081946de020823884eb00e40198cee84e746dc1b7424984ea09cc123c21f048e092482150f9841a43e222bc1010b0e115a8e0c16f010946fe3718772a37b18ec2ec87730dc60e128ddc63b070946e620f83a4a36f16bc1ba51b59f2e09328d9c013004203428d8c56d0afd46be00c80d0a35b3f44324857ea3570e8c83b8454a35313c422a51a7836603328d2c01300360232082c0130209468e3658660a3430a2c11a519f895210027f2cfe50afd467606584cf1f69466e2a28ffaa33315242b050cd846e43341d05197806a0e8c3288082a32b058c50451938de6464637383a2a31f09a401a86f10dd219543218085064a40ea8c6c65501091abe35783a09f773eec0bb5147a28e27d2870c5250b65157e870855ea31701048c4d0f1046d461e8788234a30b43842b051838ada1d1a8c0cb2f22ff2cd424c8964a2fb1474206517b8772141c22a51798c8a1be2871c53921c61cea8bbc49911e13f0607e82c31f8145d62c38746a2e70064067517181361a6432c80caa2df10d47d9516d8a920eca8b5c067079945a604d80caa2cf15048b2c04907de0eaa8b1c04907554586026915f8a8608fa8aec515002208fa8adc099019545660288f9aa2af0f841d14fc1823e3f0439d515587ba152402e83b8a2a700f408f8fc1046d45461ea85492075453e02082aea29b161c0808454a29705c408f514983660dca8a3d14706360c8449a5147921a0c744fb512d893244b28a2c14d0b760a7418982f10ec6450e36386d8a17f084c85f514180820e742cbd0cd0469164e2cb8592a27f030c10581bca27b15047de45118c8a144289dc155031544e61ef903aa26f016c01a80850ca20e7a89ac1af0c02130a557caaf070944ce0cb85e906a144c62e5830ea25f16ec0a682f2a25b05242db8482a2571b2c36942af8a7e0e8a0abc15700560abc18551298b720c942eb51279a8a05bc7125039864a051c2dc82f29ee33dc44bc895b092a25c27b8cde520722d227b6ca8514e2126c497449382be124a7a4c5b70bb104466e687791e92108c7b8410d822204341034f539eda37bc20b8f52a24b084431c83290709448e31c85e70996436a890c1a3040d43be03d90eea2130534884511f85a2439288ec6d10db5400e10586650d06400a094c129026e00aa345c68b01e9446e22c848ea233016c127511780f605e288ac5730505444e08c8209037518362f3860c93c327842688b34a22301140464ff9853a3fe2887c15f092144361cc83970981442e0f580f6a213))) (q (q (ReplayFast.packedGroup 6 0x3eb432d863f080224b4145915f17851c262b5838f000612a48cf87090e0e3eb435a86450dce1d7422b8777179a2f542a08bbb17922e24145901b17852e2629a8fb50c0a0d545c44bbb800614d414491cf1f6a0d343028b89859e0dca4acc58f020e0b5415c468988de11dc27a84f70d1225646408c7d191212a43bc8b3292b3000c4ac8b890326304a5c4ccb308460e2c3bb856b0dd618fc29a828b0afd25661c587770dd618fc378865b0dce3eb4211803b000614d427c84fb12b232ac65783df1712064c603914104b6309c8378a7708fa324a5c4c28b0326301a4acc09b0ad6467c200892d0516064c605492d81364672344c4f509ee32ec66f8ccb1922105c2548b3281930f7c667400392b22eec496800317da064c62c40038d1203244ac84f503f207fc27b8117000607744ef4003986632340018b8919a614cc29f817102de474c60b4689925a25645dd868918b3305c1458ce2925b03246198c8d12b22eec01d800302c6487c60b853f194606cc8198bed08de11d46638cdb19a6488c91490e522821b9c37882e70e2e1a6c22b91b718b20cb47c5810718e60bd44968142a067328c6198c8d243e305c29f8959177600ec001811902ce1a6466986ef21ca0e8a651cc33191a487c60b853f20662fb48268b89819230cc6468959177600ec00184f509ee119c6638cd301fe43940b783a317121b9c38b845308fa2c741f68ca2a43f000c2a1868920662fb4669817102de474e6398b8905be4262826c0c909ee25640fc903303fe077427a89dea06703246198c8d12b22eec01d847519b6334c91190e5073e32de3768c438e82134a344c0c9186632344ac8bbb0076000c0b181b30d122fb4237847505d240cc6638cdb19a6041c91190e518b20e7c5aad07708ad1a26064800309ea13dc08c82e51559059e29f91b68193059c66d8cd3000611d45f6817118e6032416d8617247d03260b38cdb19a6000c23a8bed02de2e242338cc701fe30cc6468959177600ec91980c9082e0e7c378865b0cde026c09080cb057a1a245aa9017182d2d5615e847517da25645dd82c3050a3164621858f23a51a26669800308ea2fb40b78b8902c605ae009904c82cf30cc6468959177600ec91980c9082e0e7c378866f09f213dc2548cc707324034237858d18b22fb423180fd036a004c09082bd249d032665b921f12b22eec65b8975188602641108c33191a00ec1c5800316aa13b49218cdb08ea2fb4669816b02ce03fc6718423074a1b9c378863d0cb6026401d82891fb2032c064819d0bde1d1406e8688a48725645dd8975188602649198c33191a00ec911839f0de2196c671853b051215b406584cf0e0548d61738142a46730cc9228c8c92b32564669497b89ee13ec804462d8ed618b24acc95919b6076c4bd52158de61c5c22a84530a0e0fd41d9497b98663234001816309ea338c90a85a512f645fc843521592b2485466d49598006058c27b84fb2446490c373871712b24944919846f0096331c23e82e7194648d40a152518006488c92186f10cde13246198c8d09f213dc0d981d517da11e401f817102de0e648068c731712316416d804301fa0484927c2c31f36305a4acd22324861b9c38b800302c648cc025895905ce49360ea814292b311bc66380fb020e2562921cc33191a43941ce853b19c5488e6198c8d0826488a919c4f7099230cc23c84f90b1a118c00d800317da05bc5c48043245f058c0454c3399a6000c23b8bed02de459c5c443b780be15341db495998b2161c22a492d986601149178b888b030a248ad400392b2331c4968cdb0b0232dc2549243191a338c001845718b248cc5f682d5249e493460b4003882a15ac38d86450e0a1bb420080030749493e919819317d949369198bed248632344968cdb12b2331c2c08cb70952338c20a856b00820e943738fad0e2e100422b80a118b2310c2c7810723a548ce9218c8d125a336c4ac8cc70b0232dc2548ce3082a15ac01f80ff074a1b9c3788fad0e2e19bc20084570236047c0508c5903660af49194959925a336c6718581196e490c646841509f213dc1cc900d18b211bc5f6803f01fa0e94378866f0236047c0da82bd05862eec11d8c16925b256410181f908ea119c6638cd3031624b427c84fb08fa328c925c3ed23e949260339014a48f15ac20c84a907f548be12c922ea48313e427d9240a48b334c872d0e507a6328a921c959125a080c27c81f909f611ac23b8cc719a6062c23e8ca32483019c1f583c8a47f06cc1bc523d882e3f4291cc60506f148b628f82b6a44f015433145818b02487e663920d89f213dc27d840b0812008429284628b0313dc27d858120122eea2c0d20d17da064c2c0521589ea13dc2754581982e48345f68ce30b0210942118cdb08e632322c0c959241a2fb409989750b02310a4bac4f709f602cc2ba84108b03338c49684f509f61604646844507d225d22c0c3910ada0a2c29e87771fb21bc4375834d0d3618fc7ef8581057a18141b9520d822e2564496820303f2334c0c5847d19460fb491b50e589f213ec1e883e10792019c5c4495989ea25944ac8ce312f611c46464f9980aa15147cc497ba42a105465b4959a41a336c27a84f712b225ec87282db243e4894671922703aa2fb411d8c17050e0b0c621835518b1489e0fc81ff17760774145922ea44b) (ReplayFast.packedGroup 6 0x13d44bc4c9789f213ec614906f192d460e27c84fb078e40541e880590109447e27c84fb16ea41bc5b14fa58096405400c8fa4983f13e427d8c6320de307a883c0a71f49439627c84fb23ed413612d826716c5336e025924c97a313e427d90e4979b13e427d91f49793012c1018633020e3e2c186818524992f0e32a86fc96bb13d427c8b47a3fe24e2224c4f909ee175423e8b46853f11dc125cbf107622f0c1718b8f0006112412585b1053e2f54027847112f62fa45ee841908d6447c5f0429f889214e427b84fb00820a7c34c86ef074210548048bdc853f0af429c823704ca0b6c5e8424b99b6000c1d88bc30a72087467182e3171e2d7428a854117aa0e2c020902917ba10541d086e70de23e9c7cb87470d3641345e48293178e096c11b80a705060d545e6829f0495413610e904ca05313dc27d80a90821336e2b5856d17ba25d45e4444988922f5466d8be496bb000c1d88bc305c62e3c27c84f716ba2f841cc900d08ce11ac5e68bd5220e14e45f4841f073a1b9c7d3821d19c60e2c3a386f10d3640a45e486e90c86158412d8293178d40a61439029054646da5aec3b117860b8c5c7800316ba2f54027847117d225ec5ee8419223f12a427c84f707562cb45f2847d07d22f625aecb5d220f25ec5ee4b5d80820e4429c821d19c610541d086e70de23e9c3a3869b0b0a161c5e68b5d17122f24826c2870e992e2605380d096bb004c02182b916ba3f8c1438b889fb30f641ea8c8497332e644ba8baa988b088429a91828763064c1d847038952319a346ccbb0952332a1fcc2d71f350ec61719161171d0b8e3818be507f21c0c00182e3076225d45e4856d0512026429a847117aa00ec211844916c90ec61d887031786150c27c84f70d1a2f842c68463002608fa346c2e30e062fa421283b11786150c223847900aa13d427c83ab07d21a345ec470385c60ec41fc89750006064c5fa8c4518261c0c23b8c008e07303c01d84250ada0a2404c853507be1c0c1d08fd90dce1bc41a687170cb625640658bf9099e115c2378c0a988b25d45fa856d0512026429a8473180200ec2118c0f07be2d963818605220d29de2a5854918b1112e1ef9139220a0e82171c00317e20b8c29b847719210b8e00183f917e20ec460c846f199625d4622844b1ebe13dc27d84090ad214541718c91007646441c882210e8e161c88f8c5a85c70b8c12043b187f2000c5b283b117e23d7c53b920d19953d7e27c84fb0a9615248c74a779ebe25d490f8539043a13dc27d8a770ad210227afc975243e00e429c8691046a3f8c132825b171631d49038c3494f300840a14a7787223e9c3a38f5f0b0e0d344ac8c5a88970f4491b8ca707b2335a1d8cb6507f225d490f800323ba112c27d84f919c62f8453c8bc720de2f642b68099007214e410e84f514ee099c5ae83b1088a108c1f78bd494ef15b429c8a7694f315b404c80390a72096c53bc23524461a42225d20d07f1112682683d517b10ec61c884f909ee13ec53c8a7514ee112c1d88449208547765b2856d07f225d490f80030a7213dc27d920d0816102400c851d202a4774914d2290afd47762118477007214e410e8c79191a32041c692330d2246847f1826504b64772919c56d1f4e1d1c8e78587069a2564625522981321d74911cfa704ed2d961fc8975179225d46228003243e488c91980390a7248fc6208b650d321bbc9148477187548fe001853912ea13d427b84fb081213ac2b484730c0a30ec61f83df0e0548ce2128423188211cc61d4b65807214e48d0826516ca30da911c0390a7225d427b84fb036607649198c41186e10941329223046948ce0d9803912ea13dc27d81d9188210945b292238d321964065809708152d9601c853923423f8c12d8b65240e306a90fc28b050a31128f7d1050745441e27a84f709d606cc7e89107019524b649686e88d03082c34051dd96e2317c9038c22a3a7152c02d919f84c209327f1c5391fc5467627c84fb00ba016c8c7cca720de30d2344c3e3231d0fe6344847507f1457e1718f9aa1cb152c2a48fb597e641bc6024f99a20e0e821fcc68917ba0fe45f2847117aa105c27a84f908ce2f84346c47d165d0fe65ee868900062f647da83f917aa2fc427d84f920de2f1c9208b5d00b60984017846517c2087c04d838f19c614d42b5868d0d2246847cc8bc28d1b18f4227874687f3000c5ee8417007614dc7e883f90c0a2fc4375863f082e14dc2b5857a87f32f7434483f917e22f745ec80030d1a413627c84fb07a20f8c1e4806716b91a3627d84f917b241bc5e3821f19c6105c01d85371fa21bbc1c7868d0b0a1ba432191ef0aba158414585d104be2f0c5e8903385b640921fcc4171f6a0fe427a84fb164d3ed627a84f708e22f5420b8b3299c713e427d854b0a922f1c8378bd899b70f941ec8b5d24822f62669c4f909f6152c2a48c2720de324a38ac7150861331e286850523b9328e22583b10c79323627c84fb0a961524639cc2320de31e262cc4f909f630b48378c9a986713e427d854b0a92305e617906f193d2fb602c84f909f641bc1e48c2f07da016c5c247098932158a344c0b703f207fc3448be917ba07743848bf0977712a422b4b8986aa2f22496c6430ab91c2604d841b000613e427b85350ad61c245f0846b0b1a2f54231803b1fa2004c37386f10dd6)) (q (ReplayFast.packedGroup 6 0xa2404c82e3006e308c2118b648cdb25ec5cb82e3185e25d460d809507b20eb43368c2307e214dc01f83a312f61bc45cb865b084206d48ad8285189a2fca336c117185e080c27a81f903fe25ec5cb81dd036a0fbc5b1818b0a6705bc48344a188e202541ec811709f207e40ff8c2f094211ac5cb81dd185206d423e89c2894325ec61384f909ee11c461783ef08d630a423e84a9163109ee16182c5057a025427b84fb0a660f648b38c2318be312c03282f5239a48ec2c782b7056a14746408021069a0d542089205187631f40b180a10ade09ec1a286b30ba21cc4250453385860b1415e803d09ee13ec6368c2d18aa019491d858f05ea473465f82b7056a147407f8021069a0d542088c3f195e15bc0508559068609ec0b186b30cda48cc08d429f8df61a6204ac29f0a6e2dd429980952036142214fc0950a1241745ba829f223e0f8c04a85090762291c62c816f14120af404a90fb0a1313e427d8fb4812b1424125809508de325a04ac3910a12092c04a847716e9025628482e321ca092c14f911f006613e427d87750de21a6c7f18c1f20de329c14381d50129307e284824b05c643940258c35050e441c60d4b7589f213ec63945098a123162523c0ff01fa2dd464b85992321156617a83448a130a7c88f816f04ce045c0fc8203031613d448e429f89ee13ec14f851d0a3e1afc6128509180a087429c921b07a20fbc63c8c59008215645ba83a30dce1bc43748fa70cde1a6c3218a4704ca307c16d8c8d04720b0c8c882f5056a0adc1aa8021187a10443a68c92991b14e4090822f24021572523c6bf0a12301490d83ef18f201041e8853907461ba432181210ac1156635f8c2518b21424602829f0a3a18cc27b82e304961564872846f08ea481c8148c97193e307c2f18c93095217545234c4d85ca405a5bac4f909ee03ec07f8463192d1afe1f68bcc8ab3092c612826516e9142614f85130897011c11f429fa49214248c8829f2432301214fc50923221afc60f9249184a048429c8265053e1564125847708ea31e464f8ca70082107c62c85d508950a7e9248c8d18f2313414f4c8d8a12464435f8c1f04ca14e402082370d26190c28491910d7e307c1328539024213d427d844507a21582626c509232248ec64b86bf183e00f41328539046e1a643368c5917a303fc8a54509a492309403282030c660a6c284830b04a914269248c25209614246028a7785be405a284c5090a720b0c53b8c2500ca0a4c61e8bd121ca30ce021808e97a300f45e84a778a1200f41618539184a29dc8728293187a2f46142809904721a447d386bd04ee14346264a7787a20b0c29c80fd184a019402183ef18f246540454509984a481c12541218a8e152c2a48509223e49246128121049629dc8c88cd316eb481c60f4a778a8e152c2a48509223e492409083b117a2092c28086bf183e099423b847512b231646468c3306aa0f7c7af8c3d083e0a1c8a046bfa4922dd2090c54b0a92142488f8121057a151c6128559202e2f422acc2c3058a464435f8c1e8a13048415e85490a96151c318820303f207fc03a8a7707ca142413382690ab22f4460f83b10482045c0b7818b19c640548ee8c2507e2257414985a506ca0dc2671c00f1f35142609082bd0a92152c2a385092322338c6129015001e3e941618f9b17a13e962a3854b0a92338c61282e304963e948724ce38a961524284919114ee0f9409082bd0a0213e427d906f19c62f4416182e3049643947af81d508ea30cc23b8c8d083e45041438095812a30f2671c4fb09f241bc03a820303f20ec408b816f0482062c1f8891299a7048415f82c119c5142653b80750a92152c10184f503f218cc2848c1f0322178c0b985d512f1142e00d82b68a13163c2a585492476325c8fb80ff14ee05bc0188121057a1424285854709f213ec8ff906f202a460c66980590036193c872863d057202641aa8c1aa3ff309417a82b700364732669c54b0a9248ec64b80ff14ee05bc0188121057a1424285854709f213ec83790152306016400d864f0c7a0ae41aa8c1b014225ec66951f78a92152c2a382e3049643947c582f51f4a30928eed015239a30928c8c4f909f64642090c5490a96048462c518f85ae09028c4c267046d313617582f5189a03f41544ce387622f425bacc250d7f01948e641218a92152c28085070a8e13e427b8121192e0e64806846f08d616346718c8d08c600fc1ef80fb00360e8c50490150dce05bc6128b75189a1af48ee4121a31215242a585070a8e463c2a091f723fe489c5e8829f02c62d7445f80ff007a05bc88f9241184a412c17582f5189a0aa435f866d024248ce0d992238b4a0de28ffd1f7231e150491191ff244e2f428ffc54b0a92447c1f285010066099c11b86990cda194c042800923fd488e8c485490a96141c2a39241184a412c03291cd05d609046268bd102020aa435f866d23ff0a7c8fdc03d023d47de16d9188a3bb47ec825518fa31214042838c8d07be463c23a8ce301fe00fc50483a30dce1bc438b866f08aa048424c81b305b613d427b88bf236f1694275518f991a111c8c484f5186611e41708f5f083e2a928c4c54b0a92307c8c783b117a209941258c590a02462423b8c8ca31301041ef9188a32331348378c1ca31f080c0fc8117031a15242a58c59183e05c431985e30baa) (ReplayFast.packedGroup 6 0x109406589d1139a328c32b45338952106c4e844a184f611ac250853308e2330a299c09508fa048404a827b08920f642508541040613e40fc81ff08e211dc12581dd120e14cc8b2818b170a05bc48249078496080c27c81f922ca062c5c2816f12c514ce5db8037018614cc8b28b848a6701740b783b917860202250c095089209ec27a84f903f207fc27b84c9094211f423b81dd0a222cbc2668b448a2313d427c89dc89431324224827b08d615040fc81ff175e0b8c08b81dd022e06d410184f503f245940c5853316f9112613d854122ca09ec2358449012a11dc288824b040613d40fc818b16fa05bc4b2827b012a11ac238844908ee14442a084a112f632ac20c8cca8a231504235847108ee1284125897b08fa459423b820309ea13e40fc818b0a222de42acc16f12e1144627a84f909ee12a45a244a1849625ec10184f903f213dc27d8cc3196611f48b2818b170a05bc4b1896f07ea25a2224c27b08e2333c2358cbf19ae25ec6578419095213d427b8b3284f702541c6812109ee13ec7ec827b0a6e156417183b1049611bc22484a11766303c66b8cbf18aa087402085870a221d1c37383a1082a402465745118ad215ac8148cae894311242ac824b08de0ec4171827b0a6e02547ec84a1173a2ebc5c98587020211f402091aa894311242ac824b08de02547ec83b104f614dc250838d075a048490d83f112f6144410e804107461b9c37487170c86481c483826518d2319c6238c750ad645d2483c46f024244e42ea847518d2319c6238bbb18dd14461c68bf918163064603822308fa161c080856b0a2111262ac824b012a3f641d882e304f612847c5895905ea241c224853702422e4c5cf804104ca17545cb4449812a3f6413d855905c60ec4125895909423e2c17a846f120e14dc090897b08922ff46348c7518ce010423e856b082a0e8c37386f31f5a0ee40038401095211d46374449812a09ec2ac82e30762092c7ec846f09423e2c17a897b12b2241c31985e3183e302c6038449095211d46094c1f8baa14dc090804104ca2e5e8f79138920f14dc5d98c0f19ae31b44bd804104ca32bc20a83a10de21a6c11a828706aa30fa2acc9070ab1290616582b68ab3307c520827b0a6e02547ec855918aa03f450482bd0586405c6074559983e1284520806504f602547ec8537007e0e8c37486430dce3e9c27b84fb2476163c90c8cbf181e03fc10e8a09057a0b14636855905ea47342e882b7056a14748a8802106aa10441178c3f0e9a32ba483cc1f09422904032827b012a3f6429b803f07461bb439786f10cde045c24f847d184a12942e885d5184e29dc4838b971816314460dc0fd058628225cbc90714ee06cc2338c2301f6008450482bd1fd2306c1618c57036a2e5a613c20303f20634634808b0026308a612c12302360af407d80fd202e308c6288c0b0b1e0adc16282f518d1308e27c84f70b1b16342314c1f84f602547ec8537007e0e8c3748643183e058c090855d0ac2174419c866d18d9307e13d80951fb214dc01f83a30dd2190c0908c1f0932157260fc17102c61284520806504f602547ec8537007e0e8c376872f0dce1bcc09084f509f213dc27d83b3168a12742e88b2f01160fd4008840b0cda319a520c095075a0fc490d427b812a3f641d6820309ea07e46428a41022e09ec5b883f1031605bc4ad427b948213e427b8c1f19021634231827b189a300213dc021002609ec6118c2501a22e8a612c03d01f6408c6484c23894201949174c1f9482321404a8fd909ea13e423e8c4d180209ec60f817118be0b6c5554c1f81fe00f408f86690e5a127a520cc85012a3f6425083ad05c60ec41258ba3180211bc640847d08ea322460f8a4107e1307e27c84f7163212a44bd8c7c94832d8c64284f90c6606142f18c5f0baa09945204c1d8b1e16ca60dcb93036a304a5e4c54305ca08f25cbc55917392dd62a191f896cb0b1411b4b638086414a483c2cb0ab119b616d834a894330b404a820309f207e41ec866d120e308c5b2811709422d8c0c5816f12ae11f42358c2896cb13e427b84fb05c6092c5cb846d12f630a4613847d161e2c641fa8b04920f02541ec81210a6e2d9448382e30762092c5cb8bf3043a2dd42378c2896eb0e3423e83a30dce1bcc38b8cc707721d1c02e858716c6307416a8bc8920f19b404a83d909ea13e44838c2f08ce30a423e8b1a920f02541ec866d09ea13e458d8b65012a0f6429b83a30de219bc33684f509f213dc23e8c290732403460e80fd0b1a118c009801b120e2dd460d8a09057a0b0c11d8bf29837379408c85ab153d2dd607e811b02c605bc0488b62920f132408b84f503f207fc5cb81dd036a271a336c09507b20eb427c84f7120e308c1f885370cda0e648068c1d16ca0e8c378866f08de092c233858d185e118c00980fd00362dd45cb81b5245e046a5bac4f70cda13e41cc900d183a02541ec8907184614dc5b283a308de092c2c68463003603f41d683f10042004c378866f245e469c08d4b65807e01041d88bf2948f00041d1466d9852241c611866d184e291c20a8c34948f025423e9086920f241c2388c2e920f19b461383ef08ee2d8c04a820309f207e427b824b031605bc2358c2908fa12a44b7466d812a0f643368c350a6a11c448345118a221152483c975183630d42b6897b172e)))) (q (q (q (ReplayFast.packedGroup 6 0x283c514833712253b2e2b5856d1d95394e6758e531dbe3a82674ccf904be33a2941c91514220c74502528193d227c418f89e6a4ff28d4508831f140949f64f4890b066e27c2768ce731b860a147684e538516394a92fcd611a42096c6884edf851249ca675cedf19d5394e12c925e9b5336a472982891b153b7e144828b1a0d37be76f8def050a3a62723ce471d8a3a7c12c8d689c8f391c68b825b1a4d391e1338e46a4f72bfc1918abca4f32864503831f1495348e67883d519f1331e1088cc69a27348c689825b1ac949de6c782591b3d410e02f9042a4eb33a412d8cf8a4e7363c1308d7ca1e33a6c1308e4482cf059c29f804121e13a3648a8a35066e2842720ce8d04c23902723ce4904c23a7a692c3350646296a682ce471a363454682825f1a11346e68d826504ae349268dcd1b1a85391e939826904ba098c7235273a4e238f41308e70a4e3099c12c8eb2a4df14ec29b8e9ea4db14e429e853f1eb1346e12d8d1aa1c7096c871526b9cfa38fc1308d0a9a3334c412d8d18a4d334fc73682591d5d499e19a8adaa417482c525526595b60ccc4a952639d5e3ccc1308d3ea4c3247424d8a4a9d433a8413082671c753a8672b82591d4133ae675828719cd497e1438d929dc70a1477151e399f6478c68b4da9850e36a292ecdff02da39b28dfc28b214934a669482871a11373676482871cc9242679d828b1ce123f647e8908928718ec8df838491fb0cdc47e44498892373419b8942a28314fc8a0525b863e0cdc4a0525987ae3762484c9b1063a24227a6d11b09d537362248acc816b07ec10080b51f291b463688bba8ef3079c1a8470d834a4282088cdcd02221de421284211e9910a63868428a37f46fc2ed50cba37e432a64bc49b192d093e02f824e8da31b44364524f8c76493a0dfc119037d489e9138af0a4af18dc109832b0ec63d268df8f48a30708441048890878b017c8c1408d80860232039c3c500e54956807895908f1494e6eb83dd1bd949461ea919891fb23fc18f88fca49f18dc580524d9e463ccc1ea8f1a9e2338dc74d82c31e21491679d8dc108463c7a921c4171c5548fe2c782b6957716dc55d50f597863dc2561c6c30db5051e0a48147158542f6884829d15a106fe85e90f5037d48f626884cf1665020e29d8082836f083485e90f5036d40962c79024a46f02940518206a4670a74884522f87c633d281ec5e7099e066481e5227899e2baa902c4df08bd1e463c883250f111fd63fb87f50a61480600e83caa17b08341c2503d837642f481e51ff865222fa8fbc04b028544a636e86c5058d117e22f8b968ed31da489451f39e6a3c6c2118dbca3df0e641ca848a90031ffc40085309f6b0c7c7da461b950a125454145df9d0a0f5c73e45bb81be16ea2edc5df0c36176a8f4c5b70bb9402e0d281dc8b7705342dd47118c6e084480583370ec516ee1d785bb0e2147968f283370656248a8f2c9270662294a8eec4e121593eee7dd85d8a39b030c4cc51cb82be0c3a8dac20f114d46ae08c81768d471a8c89c51a783e6130a388c711086543260cc90c88ed31d2c3b450d989b2131279fc6cb05e5352e79f8d4a8c1b1d8c86c860ca3430f8c1ee8e74a32b3ecc8c8cf851b8636dc20a8dbaa31335a46ad841d19f1460e2a683ba874b10541d251758ea245ce7cb9138a2a3057c186514ba36a1a427b1cd691eb20f5c7b151398a9a4792842d0851509448e7b98df5082e3d621abc10f06ad447e10687628e6f1cdc36d4175823205d27e4cfc90801443e01e8234a20b44141ce50c78c76431a883c06d04a9431e10890c6819b02940664e8f9cfe364420b8e8ea1df06bc1b24e8b9d163a3c73f84131d39416e036905aa1cb406c84a80d28d3b152c8e9869d0ac13e0e1c291bf0bb9352e6b08f831a950d5e1ab82b88cff1b1433f50cb8c6e1762048c01100320242858c00f22e5421e19489e8a10b126454140cd838e033283cc4150e9d3ec60258fb08d471a8c37d8feca0b70bec12a5029893242c2811c35b050512161d78484a037076c069500d8206050a7f1c3dd07c63d0a7d8c1d51f613f0608684629f6b16e42ee4e8b9d1639ec20c8e769d17105420f8e8a810700d404186510e9d18b631685dc9f4b3e9473b841d1b093e9621184151b113e4e03383ca9ebf47ac1d044a18c7212826f2c0392045338e105905a957f0a2455f4cd3807e48f2663c49523e5328e01e8fc0992f083c8774905821e2412646c539231131ce01c91a096cb00f45b24c6f807648f213dc53704f531662a591e8987f06748654c278a7e309a13bc28904ed30f60198fe2987709848e54275808209d261ac20d215d30be10c85f08eef0e2c3bb477587161dd23a6c2210e9930b608b83b0985313dc7c94c2780820e82612c371183f0de40d1836484ef02642b6827697f312c42074bc38b9a443a5cec4df17392eee2dc82f0973b11645cbc1a509852df603783c893a307ec0fa81dc92e301ac1034907a09209540a89078920b07fc2c982b890fb0834109821110f9195e2e891808a670a7416344af816212e420744a18996179c30691230f02077c2574449863e0c744bc43f78de61d1c1fb91d084f70f5484240cb812a0e340fc81ff09ee13ec13d846b089212845d98cbf05c600dc08b847103ba333c0da85110a6632bc4ba840b187e025c66b82210512) (ReplayFast.packedGroup 6 0x46c061808097db1bcc8e84be9840207dc044813703152ede2e192a8970b084c06090b296a74aac1569056873f13e487341e38b260aea084c417073d03e6022810881e703cc0f180f8967318e40cc84cf21f12a9e1f1919692f71a9c13747bd8b86178a3ddc7bd0f7600aa4b7c6390c762ce24b1c1012585241629f85391e3d12861fa84a08d3f08a494b463d9b4a3b5c73f82851ba1015602a85450755093634f824c8717096c65141658a7a3f9463940c98422084c445409f82a617348a88635061e0cec1b0890480030594644800301920594644800118260ec401f80030a6e0e8c04f86e7250a059464484f709f60e2c04b840b1966105466f409f813e258c5c2438b82ca32240008c13076200fc62b838b043e18f45f6805f193d258e0008c4d1825027e04f81651912000c29b800118260ec401f83a10dce3e5c090919f2509090610f904282cb000482e8c1281070af41204001800214f466f4001a5ea13b400181651912020c09085610ea21d6c379869b046a30f4000803d170a2fa4920846d193e330c1dc847d199d13b627a84fb07a211120b2c165170a25bc29f808300064bd409091851879059629f80410106000c97a8121046a1a4c321856107a20f545e68c9e813f13e427d805b00ba305a04ec47d22a9020e10e896319120e2c020853f12f645cc5c28c411966020c5db82e30136105c62b874f24962a9a041cc41196645cc5c2897b12c6322429f8041071608745a984ed016e337c83c84150dce1bc432a924b25f243340428083057a058c1078fb117d2315c0b2863d013e027434552f9a2e62e1412c9284a497016c9424c4192ea31028b9c4fb22e6327c27c924aa2e73104942800304b625ec4b18c8925f2309c8b986e6a5f325d46598417176e4bde0538fda92f7258c64483d112de2e145e68c9f07a6333a4b7c3e30005258e4b18bb70516337a4b1c46b1986150410184f903f213dc4bd804f1966333c1d5916508ee0fa45c28be90316327c0b792f708fa25bc1fa8962a5ef2e142358cc3199e045c10184f903f213ec0b7847d031625a2620cc41050e337a62bc0ff01fa315a97ac00304b64a1262bcc572476330a979c041007e37e295ecef11dea0f6c95e514ba29608d2978c21903194bbe2e0848a8b3b169c2ce8530a5db0b9c16d818c835b0b3c7eb41a9835a06a296ac04325a94bae0aa92e9842a062a304d2e70c11162e37983b2898b17e429884050989117e2c5845ea5cf1e0c3718386837f0ca40df41a9835200aa972c341031d4a8e9518530a5c707f426350c5835e43122fcc5f90bfa14c2970c45916654b7e8bc83b498870ff40da8c430e0d1cce34d87328adf116459240a189e613bc050856f08054b7627984ef09e22d141de8b40a5b702a47ed47578e5e1d5a96cc29f22d94b5e05480d087fb13cc27783fca0ef41dc1d152d5815200aa969c645258d4b46278816f093e4b1c38b872aa59f45e496343fb89e613bc2b583faa2db13cc278916ca59b1cbc24f4b6584ca2d921fec09b07f94b2e83b92c6a59306d426952c789de13c407f84528e7f0ff47d6873e8213042401552c580ba0ed2961c587055110062b58400a5831bcc88cc75123311a262a5805b0dce1a247cb91188d1f088434751d7808e019404751cd8b8618d28d0c0b323ad154e03885529dab005401180d09da73b4c76a83dd1a55375e6e58dd707aa37b2686c0c52399177e68691a10bbd154e2a983ca9a1b345468583d51a19220e03f807d110544561ae9114a57f164c15a52bd88fa1a8a480c98500f224022cace391c56104c71845918b2a164431a52bb92a6235403c8a1ea573162c2c48634a56f084c7a4c63b1e920e1295ac20b018206f2959c5f706c942ae10990aa825b04b409e80e898db31b410352b18cfa1b6c1c052af8b7e16f429852ad870a07ac36e8673222d2abe1098aaea557054c10c9057067e25640c652a9867e42d2953c21300f22abe55780f6a22f083c88b4407880e10ea952c3ed25194a8e011840ea54308bc148529f8b82124294eca63066a29ca94dc54f0c6940ae81581dca53304bc09280e9040e068486a5297844e0a6294ad03f053116362c68478a527084c1c35291955e03d24a1c213128548062919200a16742cc07c528f96fa062a946c067011d449631c920f22491de62b8840885e31b7436c86cb0d9e1de417852858196000a091c53f01fe454a08ec123000a0472937c0ff01fa3bd28abc03122ad460e29f926ea04b083c8c142d385a6409286cc5f521b149fe10c877a991b00cc6464c738a7a31ca902c5f9240947762fa91dca2a317348a850ff89de43fa38ac4f30e292b1693f9285158a2bba942c31b066a2b22562c32315712ade9428ac506460cd455b528ba416289a944cf331cda096c7574ac5958a0c6c5715085a10a099412f8e42a10b3a5c12b8ec09d1b42144974e4d9d1a4a247268aeea5130cd419c894a9c970a2c7254e4584be09947224eb19d623cdc12d8e6e9c9b0ccc4b340d5808603526d2cda505160a247264da59b4a0a1c6c24ee39d3e3b8c6fa5287949628fc24c891ca12705e48498380a4c307ec26150cd8a7e01048664defa4c2289a6d4cda91bdd49ee19a8978a1e349ec18d83351599344e68990f104ce09647615143a25e450c1c0468f8ade1a3c3a65285941e28a418f8a029dbf)) (q (ReplayFast.packedGroup 6 0x3e947474cb3842a402a651c013002207240d84bf9953e126c49c4abf88823e4a500c30d1253153c2e6916a913b22746c4803b1ced227601c80411b8d22062a785c122d50c5e194831714011de619889f68e3f14fc38f47498a2a43823a1c0bf02263f0a2d1d26d230639fc29a8e7c8b37166c2d185308e3f01048c34709842a4a640c646fb81ca02c410346b58a9e17041e746b3913e0c7c44e46b18a7e462a323c1550c831704247457d86462a22244c153220d113e840811c84430884227889b00fe2202227c07d00f6242a110c9eb115a01e449440bf8b9a472a048c29d1ff244ac884408181220f442118081083a3bcc77d80bf1a6a0fb477b8ef10a92113c77a847d0afa08841dc83b3001210ac20484a709121c84229448981220f440408423017e34d41f68ef11df6152477b844f1dea11f411083b30d6a32ca110c0810846088475286fd0d6a330a110c4890442108c0408c4b083a3bcc32380ad040e004404880bf1a6a0fb47788ef7089e3bd423e83d10c81191e048808108461074779857d087e10322bec081084602441e880bf1a6a3bdc77d83ed1de2113c77a847d0a92107477985751d8e15f425382770d661bec38f83b90012114a2bec41d08460204779851d044202fc69a8c4b0912413c04883ed1de23bdc2278ef508fa0f4462082070afa102c00886471d4a19067f68fab0c81191e8258153011519062118081044202fc69a8c4b0912413c77d809107da3bc42a48ef70a6a0f448f38ee502fe022a2bec43f0121122604084230122109477c841d1de612e4058843f0815113e2118081084a119c77c42dda3b64552110c091087e020421182dd1d4a024405f8d351df60fb47788ef7084a3be41e8841d1de63ecc76382890ada08842a48535189611f47f692b90dee1bcc31f87510afa46642ae860504b6097c2e88e5b20663b9216ec081084602fc69a809107da3bc477d85490a6a3bdc1e88cc30d623e9c32186910aba17442ea8ee514ee061c1a58e5b057a3f7a110c4671de902fe017807501220f4421180811896109477c841d1de610fc77d8fb30a6a3b1c14480bf1de23bdc1108ea520de42242e68fc30c6a12c43bc42218a96016c13085610ea21d643ad8f970ca61a6c61d8085187a0bac0b1817302de396c7728e0b05ba0d0a05fc081012201d41d683f08123108c04084251df210747798ca30a6a02fc00880b31d8e0a241108ef7089e13f42448ef107b2111421580911a6a474437e86f30d361d4461e85611cb609a41fc8ee48123108c04084251df2113c6518ef7083a3bcc05f84891de20f640598ec70512024410a84af9a1a22b2244c4fd086a1112227c0810846107477980bf015a02c400c8c4b084a3be4103844f1de210d422683cb0912147420484b70c69113e04084230c823a942578d351dee328c2128ef9075a119c22746418102108c77b8ca3095e34d41f2841d1de602fc05880ad1896081c0088c891de2190472d864704d23b94833905a8c8f020421184af1a6a10747798c891de2017477b8ca307ca00bc110853519861acc35886fb0ca6190c8aa87090109190629a8267258244648e88fa7196512be0408423083a3bcc05f80b118960044846444d886a2df2048c091017d08862a585491d4a322477840bf8102108c05f8d3519463bdc1f282211d4a098420e8ef3084a3be42268ec7051227aa227c4230102098495e40bf8102108c2128ef9083a3bcc05f840b09ae111205fc4230102107477984251df2328c1108ea5085610d4778805f08ce191c257841d0846020477984251df212e40fd8ef504423a94778805f071a328c2268ec70ada02642a5821f0a6a1bd43a48ef7091a0f6423e8b1911b2113c05f86408c8f020421182211d4a107477984351de2017c21b842b084a3be4651844d1d8e026410f8093071a312c7e28e0b006e49bc32086f5095f1d0c1ec8ef6889b15d47d9916f17f210ac7788ef5089a34d477b83d908fa1a8c12d8c4d1cb511368e88faf23a508860408423083a3bcc2128ef9193e312c8248ca30102108c20e8ef319123bc42a4838d0a6a312c2128ef919861acc7d38691044234d404991d7052e0a4c72d8ec718e63f7c55f8265057a16147728617030e412c82b81530b661454257820684431bec2a4838d0a6a109421180811df21074779802f00ba47448aa842b1f66102c76384b10442026455f8ef5089a191a659c41d08460204779842b1f6632ca661c08108460a4c659c2771d8d328e21180811df5327e2b884b7081d322621a855298af4b3437c4c41815a10dc2054c13896e1de2040c081084a11dc2388e108a1f471421a83ab001e00448be83ca88ab15041d5408188e2020205cc0190022023a040c081002210942a0846b0756315c78680b91e1102062358081084a11c47844081810210942388f0c8103322462085150a3a107421280b90756003c0408c13079610d42388f06810305bc07f8391006e01741ed8080817305bc07f8391006e0f441f48c1300ba020623e84550a1e141c1dc86fd0cde1954006811b01720202609c4711e0511560b780ff006e017423e845518261c82644c425188214542388c57a2ca34da620c471084a31042358f089883150420e842501fe11c4783840f081a4594253842b086a34dc7818f0d182f01741ed847d25be114a609c66f0caa) (ReplayFast.packedGroup 6 0x218c1fa889d033213bc104837f0712003439e868701be1eaa006c19904461d1425586230202453438a872101c2038c00645218f9238443e184c90f9a1f5c27488790a56146429385211002109c2bc87108f9b362443b47c99c22362422187a10f92126c27287b08f9313943ec47a189ca1f32342c61710de132443684e509ae1f4c428886b1a6e066442e83f520421cf4342913f0f411f1e1ca839707323d9c23e8f5c8f6f3d1423e8f3c8f0713943e746c7a376109a33fc3f5204107661ca83991c22362424987b7103a126c40984431035042608482bd03b2362430b852b0a3216ca0ecc109057a14ac28c81d90ba221120ecc109057a13240148017072e0e643f283110cfe045c0ec8143084e1b1c19f87d90f061b843419065037620ac86288728f07447c43b927f10f51b1e15e801703b200a40a18427022e0c4426486c70fa608349588397073241940dd8827218a21aa363c42709920e5c1cc86c722121f2410683810dc21a0c83281bb1022431440c46c7884e132436686c70d061b643c1880f03761f6c31c83828f07132493f84dd0fae21c40ddc20d033206ea33fc7e50622042415e852b0a32185c2d987c70cfe1e0c407c427101e21ac43a881922121b1c36c911f10e21f5627287d48f0704243f28617057a14ac28c85b30f8e19fc1888427103e1e0c437883322111e0e264880b0efa1e0c36586e32212447c43684e50fa5207e264881f1016206c3c184e50dc6447c3e4483389921b24363874b0db2202c43c84e50fb608341c0480b8bce18e4305467f86220af42649057084e203c33f84e510e2202c43c480f872e0e6486284df06e5202e26484a70bce19fc89284e50f851f1e15e852b0a32185c2d98311099200a41cb8399056e0ae419f90c5084e19fc0e984e5101621c440788788cff20cc3ed87c710ea04640cc82c70cfe444a419c8330bce1f543e081192252447a419c639224a182c3d887830dc6447a407c5e722491f9608487e510130af430b83788fcb1f9408482bd0a5614640ec81d309ca13a42d9880b101221b2405c52b00520adc66f87c290130e541cc8c3f10120b14773847d1dd520261ca83991cc211f472e47e582120af4264852b0a32185c2d987e510123fdc26f8871101e21e2404c2bd02c620cc5e88809101630fe1ca83991c1e11f4706480b872e05c408c880a97a30af429585190c2e16cc01487bd056d20ce014801710651f9608482bd099214ac014839707321f9415c85a5218a21bc435880f8bce449421347e582121f943e98ff710d91f960b182bd0052005c0d981190286382419687e4901736bc77484170f9d20261c9839507323bd423e8ef0900f447489947b3818243e2084c4c90a5600a428c83970732185c23a88090b66203c08482b70572431440585e70f7a0c4419f87b3084e18e410892108213201c084480985b60b3c08448078a5614641c9839707320b6c2d98d8910122f4423e8ef51b6a201c7824bd187260e541cb8eff1de236cc403c417100d04261c983990212396c6d88e0b1dca49bc0b88de51df9042661f8c6f25e60f4c0848df91ade059c1458e1482130f4c1cb80ff19a639646c08e5f17a240740844cd387a614fc1d18a090de205c434d8daf1fbe3bba637c393072a0e5c77f8ef11cba38346d98ee725e614fc669901d17a130fe1c9839507323bd47308f011b6a0f4c0b3828b1e15212e0ff8634908b185c2d9483d851636f2419c1d902850c262e1830890473eb43738c6e8b2f14fc2cb42df85be007c00b808e900b21e426588708a5f3d4c2978f47083a372a3fbc4eb218a0dda3f0c47520a114be20a84231bbd12062b584150afd0b7e1c983951a961fdc41984810a5e208c16f87e11d82097412c88051d2d0b7e3f0826704d2098475782df1c85208e41987e11a42358412d825f1a220b7c69f448190661f8441184811ac209948388d1089030e546a888330732124c4228d5f09021fdc69f833b067a109c3dc90c71099208e41983950732124c42287f720e2208c41e833b067a109c3dc884d04223d2241ec83310461f8473682671e65208e3f0826304d23a5a402c2df1e651fde419883d100a14ac014839707321fdc7448e91187e204c15b8e63053a208c2548e951096138c2728378987f20cc41e87f7187e20146e38427064e1f826e3c83d1cda109c3f08797072a0e64249884500f21ee419f92b7109930fe68887f7906620143f0822f0fed20f628c80170cc520ee29d9078906b14fc11a474f8a760a242bf86490e9d20ce1ca839307e1093e2a6824e8e731ce443c482f85fa0952411c3970732208c8628846905b49cc1339276904304cc23c47f38a5614641c983991cfe11e23e5c0290726005c1cc84790b56050a3c9c3970732476239cc7d7099e21c2213cd3710661e4c1cb8399105e20ec2138821218a20d41fa870b1d4a0e4c1ca83971ba6371c221882d07a6377a385c025002e0342213ce8f10761e4c41784e3107a109c10584e50f95109e2648d371066037c21387cb018642e47634427899234dc4198e77106a0fd461f87390e16109c3f94ec7818624ea752c0c50fe53a3e4178025002e03441c98397022139fe09f85b29cef136c69a4e11872a0e646e8c155091936262e091ee9a6f0e541cb8d0c9a6b06948864d0d81da10ea66fc33f21f9333e10a91209987))) (q (q (ReplayFast.packedGroup 6 0x132c33f468984ba1a22362c0df21551a1e3438d1a8957069c25546c3808220d234fc53916c91a2e05391148a1f0fa428740e9801a007407441bf842206fa343c26324e114b61928c968a5718ec7da45298a7615ea16fcefd010236c2112c1a509be428200ec2df106e3b5429482df044e1e9c109852b10c2037c3f48687003a089411480151ca601d404783ef2032369432e8855082a1c3c29690d68a530b7c11387a704261fa4343852b10c2007411280230a5208a400a8e4700ea023c1f7901902ba103442a8ed50dbe330c771826507011a1e16f87fe8d0b4214944462782aa4a7a30cd2b306dd184631c92928c1f037c557454d9d6a3cec12d8e728a373abc12d8f32861336b41438d8e85df037c29342df8a56008c2948227045210342a6829901b207f40fb820105de0c243c7878d0c22183c063878b05be110c3d6878d0a52008c206801d044a146c114801524020eac3ca808f0bbe156c1428edc85bf1e3400e8225044e106c1fa87a309b6110c16f8d128c1f1e3476a801d002a183a184c529004610341778ed5003a005418487f10fbe0314307c443011e183a184c5290046103410983090fba031487580f50fde19740ae90d90e1e1b7c3f383f5252614b630e843086133b541848611088614b400e851b0a52148c00a808f0c1e031440187f500fa149a308ced50a52008c206801d0a36005422192010756023c29682250a3614a411385230452391c307929f1ca6108c20e87fd0fea0ebc79e430984560074113801506220c6c19983070f6a110c047819085df08ac11382290f3a1fec4188213018a06ec1bd90eb0cba057443486cf0dbe4364959885f104a13bc0ce85ef25261a2c1a8863b07020bbc43283110612205a307c225044e179e416927519cd15362218ed5107e1e6400e82250452005404787e30ff201f40a2453386664a9a295c0ed0d3d149e31d8aae8a43119c8284519808a4a32263c6110c32183a242c3af0e1e1c8c2198627090912ae1598364851f06742f78353051e1ae436a449384c2099c7214427a1520e6649490b4872f16fc2aa4395807e03fc90b83a28727012404743898c72483c1c142df811e012402181108483153412040f1841a082c46840259cda3cd41438ecc802f37041ea8db8801b03c400680250726005c1cb844301a214bc42b42239a5235120ecc5c3067e178a0ddc0c501e9051667591e282130f8c76c40f1801a0b7a071c32d067222fa014c65d01e100361ca839901c612340fa800d09fe05147088d89092600a41c980170f8621dc40d832508f2045c08488790b5e050c406836b10520a745dd86c90d8614ca084c00d07320e4c0718d8908f214ac28c860505ce16ca071c00d07260e640718109044641443eb84790b4a045c43c83890e7221c40dd868303b106ee0dd842687130034071822320a2169443c81090fae16ac4068399072611e408b852b00520e5c86288290572415c40d829d22661b4c3628533062a1fb2111c0e3044600341c98399027211e2111c0e30712088c406438987120424071800d0a5614641c9839908f2088c2d981170fae1fb43c9842710e20cbc10691bb0dc21a0c0dd84cd10ad0e26071887704470034828410981c600341c983991041038e00680e310da425400680290726005c1cc923508f1038e00681090f96038c1118499092e110c42642238f8a125422187b88213003408480e309ce1fca084c427001a34d47fb85ab0b4a1f0c438880d10f2179c892880510ad038e3e1849910ed0036385800c81c307ec0c6400da0e2003200fc639155d003600f80e10019007e42b8443003d03861c983950732038c0708389083a12ac6e440e3872a0e6411187c7082e37a423e8dda803f003400f810901c6138c14d8841092a132427284d70f9e2164429885b20ae20543cd84c71a6e213a263c20b06fe037c87f81d98f02202c21340e3801a038c0ec44ab88fa37121c4c393072a0e5c1cc87b681c3108c20a80e084470e4c1ca83991e9e11f47a141d987260e541cb84410f2e1e7c1d784d70f4a0fd411180e081c70764071844109ca1f42071c1d9001a0e4c1ca80c301c20e24255847d01c512ae1c98395073237541e98dc8871334dc42141d989ae00340ec87d507ea03841c98395072e1e841d782239e7a108c3e341d987260e5406180e107ea211c1d780e39b8a10546ed401f872a0e5c220844309ca135c00f80e3092e1ec43e087bf0f120ebc1fa80c31ba5038e221801f09ae110442387a110861e5c1fa80c301c1007e014801f004a005c42084970f7503861ca83970732374c23e8ddc801b1a1400680e10f06215a070c39523de0e5c1cc848d03f618bc26381b301c213ac7088029003e009400b87bb1b12216424d8443108103862718856801b0e5434291ef072e0e642468201087607ec31784c703b20dfc0a28e111b12124c08484c90a4203843e087bf0f12082c00640e18d0a0e541cc848d01c2110c084852103b20dfc0a28e111b12124c264820901c600341ca8399091a07ec1cb91ef0c5e131c6c488730936211a006c393072e0fd444e800c81c70e541cb8399091a080421d8d891086126c433400d833213bc1c4800d0e7a1b8c34380df0f5e1e4436340e182121a14290839523de0e5c1cc848d040210ec0fd862f098e076470884c90f8605141c9839710e2) (ReplayFast.packedGroup 6 0xc329928504b614e40908617057a30742e885630eb61a6c6398c908ca70fdc00083d108e21d62318c003073618c41e88fd907be194a318d2850006147e12d85390242142401e91eb074514461fb800103b6202227dc3f708e2000227bc3f7000211c464242c18066016c12c8084856b0fdc233800084870b040658c47057a0fdc000820309f218cc27b84fb0b1e000c9428245061a0ad415b80210036090c5fe861706aa096c61b85110a2614542a083cf0822317c63a8c6318ce105414383d52281144631985e31839090e16080cb188e163c15e863304064a14122830d0485092e23a824a81971424288800305820fdc000846718d20b0c5fe8205040607e40ff80cb0a3e318c3448c6c8a3f0b048b08b9f006e150c06582c107ee000430b8117057a081410184f509f207e40ff863309f6063463685e30b6611c47b8851f18be0f4492483cf0a6e0e8c5b6863100b21bc4130918c8a231424161829b07ee00040018b7508ce4a142888c0b0d121f045b0855900b60f943ca86550de21dd42388c008f831afc602468987b21f12284c7c704950b4e00790d285834a1418886330a120ec41608003057a0fdc00085e308e2185c80b82d316d2312c34487748a131f1c3e087c707ee000423387cd0f921f3c28482c509f213ec3e5906f17c211f45ec47cf84be000a3e6c7c9064e0cb4188820309f207e43e3818d12991426605847d0a111f2e5e382c517e51f263e387c9058a092a3e4c7c7062218cc1018c0f03f2063427a84f90bc64a1a3e3c3f708ea0002121c2b70026090a3e2c47d0e0645e48a647c1981e0b145f24143808a050a3accfd909f213ec6428c7907ca47d45b8444f807e113a381c47d1fd91a3627c84f718b647f466546578a6e00fc7e84653979a326a318c16f02e22db22acc245209a09845b044a9807a438a1fbc4f507ee12a4552855915da48ec102820309ea13e40fc81ff0c6616ac16d8b3506164bb432b925b18d915662ac84f507ee12a42d78aa48ab313d41fb84a9154a13dc59984c9040607e40ff863309f6156409f81dd15da402416785ab05b62cd41858ac7063e1c0c63444a989ea13dc1fb8b33099213e427d82bd095247f431881930476090c3ac801113a6102c3e487c48c6313dc27c84a923fa13d41fb8b3314f613ec34690090ca512a626481f903fe18c4254846f184646cc0ee44a989920af4318875909ea13dc1fb8b3314f612a4346c7c70d1a25d490f8c1905122fd2346c68d05161f02254c4c9057a18c43ac84f509ee0fdc59984fb20121f043e584a918a207541618be08f97313c0ea82c317b91f1e5df8b93175e0a1c2548b988c630af427a84f707ee2ccc27d855913a616b431881930476198c3e480110026102c61187c5975612a45d746318c620af40ff87c70f8a25d41b2836e8f8f0fdc27a89d308de308c08287c90f8e2e4a3e4c1b504951f1e9018b8e8f8b13d427b83f7166629ec329c6530f83301c2548c0a8eb307e40ff823b185a07723a8c043235e023a329c22f146515661fb84f509ee2cdc59984cf13a5144662a82c3181d0fde27a84f709f6144420483f70006156465d87c10a6a11141e883e907de32bc6498b790ca6099c8cd8c068ca7017400181210ac21d443ac86f30ca602743ca87c51955168602d805d01290fde90d84fb09ee14442048003082610642ac8c9107de2e2c1fb8267233630621fbc41909f613dc2888409082632441f48ca707de2e2c2ac801d0c6218cc1fb87990aa90fde00183f71832151480f85a10a610fde09083d107ee16141d385308f8b11b412543f7871e087429c856107ee1d423e1c00f235d1ed602e87b48a2318c428885770ab21efc3e08cbb082632423e0c41f083231f23dfc04f171115662ac8bbf083632ea2acc42508322eaa288c5150a3a13dc27d920d2012102c00c90150f7e13240fc81ff08ee07742ac8cd717e2332c5df8ca708fa06d4288455983f2080c27a84f9084a2e9c5d98b8f175e459423e818b0ab22d623dfc7bf192210945d147bf883e10845df4029841e00a23ddc26504c646220d6c2db03591ee602191008f6f04e497241bf8c72134406181be8b3f16a42cf85308f6b11f40b780ff093e1cac379871722f503ae07380eb025117162e2815909191ec655284cb15591ebe10a90a1026603823d6c45909191eae1e98dd88f4f1e0c0c547a580de25c23d1c0c320051e8606090be8f3f067c0ee479d81be084c06290d707ea03d430e90e90cb91e6e84b902c8f33091494290488f2f0cec87e460d8c7215e430645c589162f0c2e282b6813f07fc04f437386be0dca014c0df029201ec24280288acf135c27f81f5223515962b385010ac91e5601891c08e130cac8658762801b0034384459b801a166a07cc00d01f11676006859c8f27003496a4791801a4a8a262c00d098917e600685f8835300340d4412d801a04b20cfc00d033d1e3e00692ae8f1b003494c40b5801a02d20abc00d02ad1e2e00690d4825300340944789801a440a06bc00d01ad1e0e0068f9482b700340ad402b801a00aa298c00d0a611e06746822f168e22fa39ec41d08463ae239ccfb906e51c8e711825b1bf51c56143828b1b251c2e6be870b1c911c466be870b851238ea371cea3050a368236acea11a32341a108c21121251b262e085e28d8f365c12d8dc08cff)) (q (ReplayFast.packedGroup 6 0x202610081f7031920164048804906702bc8114831911a01ec4c2482f915201ec514430f84fe0d542e3830e905b15dc298482b88ba1232414c821095505b650685e91499048e0b68122904f080c2fdc2370bf5198e317866286bf0d7c25d8ca2904b0b6c2d946638aee171a2d0c60121dd05860e88160819b010c06685a08a2f152c2a48eaa8a17142c331800f002648b41e5450b8a26145c28583ca904318bc1ac830e8c2b1854101430b8c5e0d6418548199032348c1f19258903f0c3418782c906951fce73987f31c491f5e7cd823d001e1f5a40ec10523ed206e19d906c8f331e6412a48199b8a373c1ee8cee902f0bf410145c59fe617122fdc5fb0a610e7e1cf85c90a611e263c48afe8f571eac6e283d91b9d1eae1ef87aa902b205473a83d91cf920561ef83d31d09204e9298cf4902301345c447e5957a1f9457f480f887e41ba406c2830fe314743f847d38fa6340c0b88d6290133784672817119e920166f08cec9007490c71848019ae635ec20a8d748fff164c1e545c78b96171c29847fd803a09f41ad878303fd1fee8bb888a82c346cc06881610a111fe62b882028feb0b6c1bc47f385863bba3f8c5250b9d1fbe2f082028fdb3a5c73c83d51d011fa61f283d919e11f9e1ad836e8fcb0c944a747e39ec63f8c6a783d51aa9042676987e3021234b23f1c3d507ae34c23efc3d51e4d1f7606380c511251f6e6f6922f1b951f667d9852e8faf144c12a47d58aa220ba3e9c17302da38d20abc5cd02be14240ab47d1842a1c723e7c04f01a11f3629b8f5e8f97061c0bf85088f93061c0bf81fe8f8f142406847c5833e07fa083c10700551f063e08d910a6a363a3e0c5390a7a37d208ac1fd040204523dcc5ab24451e963c18fcc8f1b11ac246478986322af23b6cbf9117d1d7e2b58fc88eb302c405684f4882312f420846bf8d7e1d646ed82851db51d66143828b1b4d10462b884108e070b6c1a2436386c60a0a37dc2c3058a3bb235fcd871d0e0a24727461b9caa36341448e9c8357186c53841a78356069c015468d809605ec0c085090d1a033c0e082e2826b054c0ff4127824e04d407446b1880a17f4971843a8d270d54807468d803a1424025878b019d1a2626c84fe8b3305540c6406d81d20a62034c06d00d207fa089c1130b32472215ac06300c20ad2329c53f183519460e081fe827b056c09e89d08c6b10342058571098518c631886338c6605cc0b78dfa8c6734240b88cfc8c63497468845ff9f1a27d445f831f13ed000600087a48b4300043dc459380024a6a2c8c001257d158e00086fa8a3f0004667400d800200320f1c00103c51446000878c8a13000491b44fb80024ae227cc001211913de00091cc89eb00047e244ed8002241a254c0011fcd0fde0008592821b000408643b180021e22171c001209d0ad6000875e855f00043b6424b80023e3a11bc0010bfd081e0008fc6840b00047db41038002040a101c0010c6907fe000820683f308544e8818c83af00042c88fc0824300040e0900c819700043d283ca812b00e401b8dfa800714dc1d1400189da025411b82af0196081410181f903fe486c1f68c9b0006048429b82b5197e000483f827b0dce1ba47cb8643250a12a46078a7718da097c81d8325049d00061fb800117ca0b8c0eb8bb2812b08dc04a83d3049611f41d8800307ee000423392850952302a1d8c003012a092c23e8237055e0fdc00083b104f61ba43218467250a29dc62c8c68812b08dc157800307be14dc04a84f5095230141d8803f07461ba43218c5914ee318a27ac6bf055d12a628f82368497000c11b83d307ee00049428fed0de61b9c13d824a846f12a411b83f70002080c0fc8475031912a611b816307ee000423384fb19020abc0658a77030a30045ea80ff007a47ec33586970a2108de27c84f509f60abc27b8c850a123dc41e88a7718020fdc000847517aa00f42338c8101fe032c0019285024214e412d84a9046e454c5a3869109320b2c38b914d1895142627d83f7000211d42848bd489ef13dc27d8c5f09ea13e42b18003250a097c94345638b56032c3198b5d0bc622fa288c003250a096c39d450989f63214001851102424a1415780cb0c6617442f184a914ee3002160c3e305810abe15785088ab31a4c32191988a1348245c08bc9181e000c065812104ce32341cac53923090abe15783f7000211c45b8856317922d8406586b11792000c2ac92848557161c15542af872a2f24284816f07ee0004233800301960abc2388c011816142429b907e872b0f9400142c184ce1ac2157c0cb00064a143188c8c848700cc16082ae81970fdc00084670a12032c1ca84fb00064a141218c0b181e300401f853707461b9c37886f30caa1c0c60286bf0ab22d842d0879484872dd4121439587ee000423883950ac7000c288c3d107be1d621cac0cb0486303c6428a77072a000a065c0030ac613ec06583d10eb20f7c1cac3e31701032e2b192850006144428480cb04b614e4329839516b22ecc0b7915705831944160439584b614e4344868d1716335c8ce816f154e0e5406191368d130a2c21191408ca72dc45d18c85192205bc63986319fd60b022b1d2850006096c28883f70002119c318865309f62e8c6408c850ac6144c9248c9118f231cc14f87028ac718c406584fb189614445d183f70002) (ReplayFast.packedGroup 6 0x178c31785bd0b8643ec68285a505262f7400d890682ef11bc7e1413b8de63fb471e40e381c619dc07189ef01c604ec110832d1a7d04ee071813a828f18cc68284690539038e0a380e31bde43ec51387791079038e0a3877921f6051c0718c011ee2119c14e8d04828f05dc602814682ef0cb40a34169853a42a20a3c169060208f441e814682d305dc0b4891d092e1b2451f417782d2038c87d8b651a0a08bc49c849702ee2aaa0b4d0fb02d105de233829c81c705dc07186779eda24c444140e382ee1de4071817721f620f46f7876d045e2d92071c1770cee249c071895d065e24da33bd0fb02ee19dc6008a268cef3dc46f7876d045e341414e846f0c62256a14ecfc31f22122c2468551220d05de3438a710d0e21140a3d0fb02d234fc73689f71e66244c29c91b50d3a051a0b4c5e30b6a40c427b8a27153e3414117824515c2342414e80c9070201e40b486dd1e7e230a0a3ceaf13f240c42f184f70b82280c5118147225e2f74366801b0cee48fc37d8176853b24dc81885e309f613dc5ee85c1127e3e4400d89570526399c91f847d1cb239ac14e84630b42251a343c8450d0e220c09dc6c90275220e1108d3e8d0f211487d903109ee20f45b28c07045e1a1c4418f911a860f6469d483d860234fc7368f3307c63c6c79a8fbd1079301e45385a7180e01ec48e4c079a82350c1ef83d91a7234ec2878fbd1a7a33b420d8a32908b3014196c845064e0cb44a74c0593fa24741948a1898030c0411e89f696cb2d941f283e11ce2417478f4b659a12350c82e83df1a71249e5b28a289247042c15c482b9246249c4154b6d96da2c224bac66d01260fb400e85e10b560d0c5f28975046f0dc411b859c97fb3c3471982c31d292fce5f983cc97f30f0c2c6495186ca12ac4a841a983522d1a5fac51d20960a623c8c35d06e10efe3fc8791077e2f825f9c6030b25074e0e981c903fd2fc60e881c703fd205601f90828fdb20543f6490f921e0c4c4884bd197b216725b2c9f90662244a401cbd116c90c5e196831690032004401841d0846389a5f2c253072d2f863fc84089247294c491833313c9043e91f810b821e042c0ff4b8f8ff2103a493c32d064e249a49ec32d064e0c5449e4845971e2a62415d08712151de641588450ef20cdc8ff47798ef2286a5eec4f70f312f662b987ee97ab13dc1a14bd197a23c7c1e98f2497a30f641ef8f14976f01045db40819b2a0204753473d8e7a36625e6c43522fa3e4a5e3c1f708752606206840b0bfa1fba492c92513012efe50f8a35093624525b6cb6d12c924964928a5b0642249a439c03b10e52ede01c803d1ae52ece7f083b692832504941486390c63b7a5d7c6390c1d2afe90a8666925b14dc49683a2856b006415a460d89961832520c443157d1a3e211868e8a230854288474f8a9e3ea2126c58f1481087e10f824c8d1f15b43a74165851605921c7c38f0d1d2eae10a902a8d3b098434e4ba7802240da4fac9f524f92e8e33286aa905b00744164b9f815602bc27a49419fe225025ccc19722252e3e5c78329064e24725c7c939066627f24b1c45723be258a19cc339171d2e4e5c98b99065619c451a4b9994220cbc5774b9393f619c4548485b929204644d9433990b60ccc19c8afe971f2864525833712391f9625891fc8e3f39b438f8f1a889311243f24b8b882a3caa3b0d1d50ec23f724a0c94b063625025c0c9bb064626b25bccd39084635125b8cd8b083a3a225b6c497165d2da65488a9d0cfe2a5a0adc15b091d29a65348cf3082a33ea534c423082e3572086c479021a1632498d1e5126247fc5344b659e663c8c180924d07ba2d868b28d3e96bb24bc542833714cd0e7e1cf820296b30cbc3388a68968f02c42054ac786b20b249154ac1978604ee538813b125d2496199831b124919c61938335117d04ee24b8a82825704ac09d802a8927497c2498ec104b23a5a0bcc14902f212143384aa78c760e0a30cc61906f1297e6928a690636297a4fbce6d1e66099c69f49f593ea29a4199893093eb0cd419c8926930327a4485831d13cd25d630984f692e3137c2054951816200aa431c86312920cd44ae494d9d52098469c490d9a823cdc1338e6e8abf157c39d4907856e309240dc37906ea0ab440d489d899a2c22436ca45099a263a185c37906ea0c2c436487b89a2263a43cc0411b05219629b886490e700fc6b5482b81c620ac193832f12a120ae43988be82b3056441548779d52399412d8f1e90eb097c1328e3e90e70ce419a89348d8f1b1c6c1457d9f1a15f2438c99113020c7c4c146e38dc63922437c37506f221b6156836490d301042a5886890d70a1c1458dac90d3096c3e648679c82343a432d1050ab9218e19c833315c521861bc837505921682081c7830056040c0c6485f943e2b6c932831b176e2b0242ecf211b6e0a24764438d9616499c50f4241871a090242dd27b129d21661458f2090af16ac87d485593f2283c1898a0290a709a41318ee310a3363c1448e568fc7206408482890fc5014602881391f35213e11e8f9b0a2a0044206484d881245742054847817e154c5e14845921a2444195891e908734441458cf48bff3a5c1348d108afb17fc45f83350af9210676888410512392a420cd83050e368a41fcf35107a39b241bd191143d20d62ef87e305162062250c5790941))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88e028822308da05dc41f844308823fdc726876710c60a4c301830d102509764848dc0844705dc028844308823fdc09b8293177e180c11187c104ba1de43b3847109fe07d4167830684bb37046768d9707ca1a72111c177026e2efc1498fb3232204443b3830d02ee09741308475044509861308cc30f76244c301881884c3254c44489030182206212ec80323223d440a08a1e82ef439402841578aa60c3209bc1571a09035e1f28d4680e704e409b87fd06ed014606b818f0266035c0c7902700a201cc818832e80e7014406b848705a205dc14c89ef01ae063c0c9867105a209848548f91053a3f5c2e6881b027212a48074051803a035c0c780510bc616fc173828080a3035c0bb82930ce20b440c78193059a418c4f7805125160972028c0d7090e0144149815500e6063c00e859a82ef10fc028c0d7031e04cc3dc80d7031e04cc06b818f00a2035c24386b3053219c416881770aa627bc130cda9108218cc9458bc3156d05de35982d113de035c24382990ce2063c420826108ee05da12ec25d107d1ace14980d7031e0b348318fb30ce20b4406b818f08ee09848c88a328d1f3dec74a828b1bd51a1e06f87a08ce3035c0c7813301a518ce6d4814507b61afa2e9c62f0b7a20b22cdc139026604a413e836e863328a4501831913f1121e0fb906088b71acc45442d181ae433c06b818f05a2064c68282932062409c197c4f71f160d94173836e85a3035c0c7805105a10cb63388ae3065e2a3a168c46d08b60b4406b818f065a1a1c0d5432d81ae063c099845b0526034c23442cd859a48c2168c0d7031e0b440c98d050d9211dc27d42d188b6035c0c7832d20ba456416885d2865b116c243829301ae063c319846902ee29ec09c847314b22d64196859b028105de0c7817709f518ce7c480d28b371094486448788b6035c7c8848707e105060a08cec890f11dc0c7445b81ae063c0288d04877f19c45ac8a5285030dbc1bc827f0b35098609c857c84bb0b9c2be416185020a620a0cdc104ce360a071cd0d01da4a5206bc0e30b56050406b89f51a7e0c0411083d10e9e11b412e905d1ff60a4c78d8dbd1d9a1a3c79a414181c616ac06b89f51eda29ec4f78e8d087e050482e8161053a458422c884d2321058682e8161248a0e9c4a68b790846098475a414181ae3a344f78d05053a11ac06b8e8d13de341414e845908b63db407185b113ea29ec1e888b3057a0fc483a8f91090e0efc8c8892f028218cc03c81671a711d3e06b89ee861b45441e38b7d0a9e0c32301c0c7018a223212ed26304ba180c69040d781c616ac06b46fb8b820f3206bc0e305ca035a2e9c5d309f5097612f825d1ac1180e134825d1d8117fe25b860288db27dc2ff82650df5035e236829301ae0ce4012446d81ae11b43a7833910791d3e2498a268c6303b414c446d81ae038c15e833907a234fc7368eaf24d23ccc29c8c8d0a9646121d3c76d19d209a412e8d9e81af18c406b4161809a20440a3c74f01a1035e0a3846d250e341406b8157852611a206bc14708da3dc49438d0509f6034c07187cf087e04fc0548293074e460400e816104a6198c10180d70bf20ce43fd832d02ae15e458089770f3a25b20b0c14708da3dc49438d0509f6034c3e78019009e058227dc80f07e111b627d885311160a74149846908da2012445c88b08ee214a445cd0509f6201648e8223900a088c145863290a7214c27d814711160a4c7c883f11bde11a62348840911734148a88def07e20ef444587671081222e5198fb30ece464227dc4fb111611ac14e488b809e1f3c441cb890e9f028c14c44fb89f60a74237874f10a706b4071474f89f6051c7c882930ece0fc4401815712b513ee0a3801d01c634148a88def07e20f042d880d3027e13ec3b385310e9e055c48e474f852a15cc101874f17e1211603c88e682af088c81a82870c65050600e813f0282086c0ab47d3944e247424b8a3e8f7f14dc29d8f3a8f03389470282891ae11db66e08ced04c2365a351c1d501a519de08582ba8c630b9407145d387e23f5c7c8432d9e7635141338e7284471f4c89341478b56038e19681471262038c600814713dd038e071843f065a051c4f78931150a24bc4598a8100f2037c6a185d30a66299a0a3c32d0446051c3bc8c00828f051c48e4223865a1de4196814701c610fc4bc891d1272222c4b580df21f6222c4b280c5045e39c42e990bf129d051e1968779028e038c1e886771e6610fc79a828b050e36f4766901b1f661efc7988f291e36106414988691d5d051e196877921f6051c196876d1a0a0a7431880790526088a318c8bd045e11bc3184147828e126419680e3250e46d4453843f146628e406280df01ea198432e815d0d961c3c36f878107a20eb45e18a070d4640e23c0c8a701be10cc30e83851431051e19680e3117e1e04117814720ba3e6c11d823d0022145421f840d23222cd20a3c32d01c61db46828d090c620a7403c846d07e20ef4243814708b22f8474588e88f030cb4525476da50e1fec3c0907c8df7098c6b0468788de0a7233bc301047a39b2196c32d13fa0cb42f185c3062e0cb42d286c9149a00742f185bf0b3a170c8188a1901920e0436e86cb140e28fc88491450536283413f8c1e862f0c5c4874321927a0c8449a831b12650c861998321151111a64298144865b) (ReplayFast.packedGroup 6 0x28c233ac675134105e606f81788ceb223c4cb899b133e05244be83330886266424b91170cea05743628a6894bf055c5e1499b94be268c2e08163111e083c221899900f611044ce80df0406266c27f899703ea4a7c1d690190cba1c3c219861d0a6625f24cdc0d3133611042218c1308e2024c22e4a5f94be110c4cc4a5f94be223a534c4411339297e4cb8a5b841e01ec24d863b066e4ab45574a31933201f44be448581be4064242865c945301d402848599cca21646db4a23a22a080a13cc56d04f1282e01d8f9921bd280e14e829893f335b46bd82871ad521ce5db8872900f201c61a49f7884610546e949e3812601422b3c4d708b2159c27f862f234d164610182f90b21278601c8234937b004c00d808e93770f0c24847dd87c226ea0e6c1cd0fb926ee1e98d528373082c06181b887530a4c24940578752015a4dbc45d04ce330a4d8c71708a5241e0ed8906935b21441f2814492f3371479e841d1e85171e2e3866292ef1e2c0c640af815e2f64141496d8a7a46fc63943cd8b260f324b5c3e107be345205fc0bf22620f3a4aec17d12b91176534845c909710ec207c0b1081e212a385cf751bce10947bb42279082214412f82650e1501c61138071005512f67678e6f050e3ce2207c4bd081d0c56193831514b5257602b80b48b2f107c2cb49578d7e36a41e9863c8bbf095c75d41098bbe04241428818897312e45a343bf877e10747a5494f9a160f9473e48118c7a21440a286bf10221dd24a6c94d1b9e37d420f8df0929b25347ac84211efd253621284231ea9251e3c18129031924e649c8eb0927f47d47c985c9205d1ce689a8738927b102405a486b868227f22fed135207e0a0c2fe84be90a33b8c428886b1dc524e674d82571d85062e0a9818a926f3a7471c82c31e2524ce09a8344924b0324492820f11a11fc60d08f870fe22e3a498cac30701249e14a87fc924b03244a7492391822c02487cbe10816102417e8160921b344c2f384251c8d242e20f84151c5911766a78d49083a33ba0adc02108ba056a2e2cbc30b8918ce069804b0c65242631a84c0920f218427548ff8b96080a47ec5a105f23fd243ec87d11fd0c960da8324918713c42798b3c8f4f021c3d348c195f6132c57648bd90f629321b0c36113a6278c26589de911723cc47384cb11ed21c64f08b508e772e7c094412783ee0804093818c822b0a6408a806c872b0e5439d485787da2f32014c49700510c5e26f831682c303940b0441181621042429c4c90221041e115810682f3125c0bc430f84520c3a090c1f3024121368789278907b004453c4835818e031444b482d818627b2408cbed0dcd203e044808700550c8e19a832311810d8691e83608fbb489c4da41cd8fba07344de480580ca0e4a3fdcf911a191f7626684d115f9073626589b6838707340e182e2812328c45178a05141602444fd47db85f20d64101466f8cde04721b0cb37099a2d3a17bc2f705f20d8442581fe8f77096c68e47b19f163fcc23c47898216078a0e7c5b9157507160e781c503fd1db62a5914a86c307fc1b089228e9f191c7e183448df71ec455846b3818603ca127cfaf049d1a761a08974873f18bc1cf468b82160ada338c133208d0efe20b84231ee50cae1df832a8c67072c3e3432f865e15fa1b1c0af06c50c26319887080b7016c2a583088c93260c061889e8c672e0419a831b1361182645980c31341180e47380c113a5171e20285c68ba72cd424a8b2e865727a44f8832b13c9032e00081ff0196039c015459b8f120c4c1958acc895f12bc7a843c7878e0f2428e91c28ac31f6c2b08cf907be33ba2b0c3e107ca373a257c7dd095d0bbe5858b0305de2b6a291cf9d1f9d12662df86fa88d318e430444618b7e174a226c603130e0304451437788460dda192c8fd135a23fc19289ba86ef00ec8d6432f8c920e82196c68b053104b60fb812d03b90b361668321864210842118f388643370c20f8dbe863317dc1b742d186320b4420f8b8a86333c8479c84131e5d0c5e2308b9682771b9c09d8e66861b37347904309a0821582168cf1d08323c5a166cf211e3a10946db42819452244c24c8a2284c314f47f2823882ef0cd458f4137865a283c4fc832b145101ce1908317228d014e5258a19065627f2028c07300a6014409b87bd0bc616fc2e0812f227a11c42209051078e08844928d3f1a8a35046768d3b1a8610941ec8a6c826f04bc039805300a2110413089f5044234fc09b805100e6098482e8d050aa605da130c18f0447086423984fe82ef01cc82e846d00a601444fa82211a8634ec7fb83d901a6266453688ad0186050209bc9eb1216126c4f8413194be4a02039c051026201442218053044204dc3de892500e504de0298051088608844fa8073a1ca350c69c8d3f19da0f7c5bc8a6c80a70144029807308e242543dc407380e60144098c7e1031d01ce029885702ee014c02885e30b8216fc3de812f08820f1c41a9045026e21048ca8a1e80a701440bb8223090e08640c88151204e04d40c78193185e01cc0a288411b5204bc23481310c660f841e6844d0c7a148c02980b4826304e418c412f88860142039c0510446121c0c780730432139c09781310ffa0dc2039c21924fe01ca111cbc902ee01441118469028a21046d48173123e175477189150af2248427386030611)) (q (ReplayFast.packedGroup 6 0x304c3ff4ab189e6110c21f8a809557019c1f687ca94d70ffc7cf8480948b14ec8e3405d89e613c402e83d707690fee20a83fa853f152427984f104b6017c11a829f077512b638787350866188c2564a3195da13c457484ef0ace2baa50ec089010e1e2c3d2494186223934485c7bd12810cce4af833315c91e9e73284231ce5049610a81251215006600780190f4d27ce1099290901b2034511497796062b6c58688d501be18e485f41c5803a003c00c8151038a1e92073c215003a080403080e712ed26560998baa8fbb352c06bc0d707be1f7206bc0d707b60f646a640d781ae3d024b6c96d07ed21ce0aa821510e626542f8478784261e1a43bc2030bea2f82363c53d214a08d2144c9f905120a2c6fb43519c6a35dc1458dfe832f065c1a845df93321b1a1fbc87707ee177a4ddc9f304ae099476249999376095c1328d9e92db26644b689bb084627ce74f825f1c9126ee6c7825f1af926662a684230d8d25b612b82651b3e108c7624937a2361164930492387de0142483c2bf058a384c70583d51c19240610790d09137043c1b84885a0a2086423a8cde8bf718bc2fd487d929601e450848439086358a3b6c5390ed921d6105820d119d21ce10a87c4908b054c00646a584321a921e3c435078d046e024811a81570acc0558344905b211451947b5809e4b5a357c53b082a1abc3a6467ba2ea19ea3cac60314f51e1e2ad8a308e8b0b641a5448d891a409443e47238b4a0dc2385c18512e91a8e2b6832e82831b1c82581408ca3309c1d085371ce1193e3918e028a63359c7bf83e51ef501fe95d807d00fe2222232c43520090efe10985b91461058610691ba823f2404449411b80ce0fac04740ff8b9a0aba02ac05508ee35e202ac0310a1e3764238854108d61c2c8b28ded0ca233e2018c161082a107402a8dcf08e200c2041c2cf2455015680d803182c210647bc8161083200c420e86a31be100c602a8161083238dc01e841d1be210547aa822d0a8244f4235916507a20fa47ba8d651ec203fc23e816f0062017490a82bd1e220b1432786670b1e3cdc3ca811b1a2606cc08291c880ab058420a841900aa3d5482e8e9a80ab01540b08415083a406c6e7405582c2107480d8054806303fc018816f08fa2afc08f40559b1e0154298846508e60f441f48cf91bce35e46f68dd901fe11f490a866701061e1a0b0c1611bc610947b78471077d058606981611e96107c0ed8f6e82c3058423b8e2e82c3150489e846b1ed645941f48f651ab619447ad402380460582267c53d099d120629d84808cf714dc928415b8026056a328c3db0f6917262e489ba88630e6c439440781ce101a1dbc1cb0ca10cbe29d832e849f093c1db43f58432135c27f4261807209820dcc0df03320fd40dc867b0e1e1cd421886230e89206e2268675105a226a246c2090416083444243cb891e12342a783ca902308543cf479d8826195a3b0cb1f0c762b822efc5df1cf91d7e7fe84c4899f107404d8c730ebe15ac20e828b1332133c4b646fb8a723eb43ae8fdc84d309a42ea81731fdd182e20e87608a8b139c06945318a8a4592026c0a9009a034228fcb2109a2271a276c3c325dd0e562a5839486bb07f40fb81dc8477034c09f823a83af3c642338f1c822b085400e8089010e05fc0e9879e821f08540998cdf003a02ac0c690310402043c2f185bf04fe1672087c1a306ce043a084c3ef072502ae0eb8215026604240bf851f034617841ae81dd0156119c076888f052e022408a40ab8156288a1aec109042a05fc319851e83af0d643f7410986d613b4084813325d2053c97590b706820c4410a8cdf034609341ae83650b4217940eb8ff70b4e0a6430585310992222c23c81dd103602dc21f892304260e04370866501ea037c5a18b2709962d02298c245062214c41c488f7159e2d2c10991428a633e4412686fb14d62be4117853108e22ff4749847d1d051bee1268a6715da14c42bc8471126d182e37d8a9907122ac2298cf91211216344478907085620421aec35d0fdd13b61a090fa82130d0487d831106d604244f4889b13e6084c31c87630db61d2c3f789f30bca182c264905113dd0426099821519be4ba40a7824d06d64bac0d1879d20b613b428986011fee0a4c0848471103610fc298886b948a29342658a328a6321ac4538a330a6224da084cf910b1a42244838109144d1e7609990b70bc2080c1ae82988a6315e451e8a490f3a2872087c10f06c90fde43a887685ef0fdc17b416182c214c253ccff713f929a617c923e946318ec19a8f828f8f40c45ee4633840218cc3e38043216d098e1cf848a8247098c162812285a70b4c7ed49a580ca30ca2acc53904ce30f41ee8558934714e42ac910e9343049408247cb808e023a169c7cb174d04861698061001e04840e582e2933f386c77482c31cd1267603d88a292170074009801b23661e7a2cac595121638a420c8e26933713c42778b2c933300e48b889e0932f40245a381dc932b01140c649399d62391449c497d925210ea288c0450a22022a345c4d1150d14460bd851085ef0bdc345493f808e4a3247dc93f1ba1223e7fb844490373ef48b18baa8ceb25f433a888f134119d64cb867511f60c6c4ca881b066a268a40dc5c30b4a206a447c997133219d447d888f24fe11044d28baf133926664d0888f0886) (ReplayFast.packedGroup 6 0x110484a896915e62c8c59f88eb155206fc4ec445789de13c45a288c3080a12fa151c64103f624dc2fc84ed121107d62d5847108d613fc84a81f303ea123c39c82a285d333342128cd485bb322c64782e9190e020c1e8805d09de13c4212845f0c8a1d0426981b3036a2f4c23782e718fe320c229845707ca0f6407d8c4916de31dc3d882dd0286322449481852169117e04183d100ba13cc34b870707fe31ec22f8bff18e6096c6108c8319120f6463b445f80ba13cc38383ff18f6020c6268b6f0d421a5c1e883dd167a31dc5ff84351912150c1728c2118760bac8fc850b08be317216ec05d191e0b746268bfe88bf0bb462442e9991e020c02e845f05d22dbc1e884a318ee322c1ec8c8285d30ba464544a3886a019c55d445f85ba2f245ff42dd98f62d6416e42e987ca320a16ec4f307fe3eb43ae853d05163f72151c4ef09e2276c4cd80c311dd020e02e8ab1010509e6062867484d3031c3044217818623c204cc9d91646030c47540838132017427784f101062c6458d8b0511b2030c4e184db034a085c0ee40838132020c5e9805d09e609a413c8c87036a270422089c684f309a402e827909de135c4e28b070186236a13cc26900ba271c58480c311b909a6277826909ca137c58e4269810601742798c8704d209e4589843518f6106c58442798106321c04c805d09e613bc10b81dd034a2c4421a8b07083631ea134c09909e613bc134821703ba06942208b1084d3020c63b809913a2017427984ef03de187c58e8b131092117c0d28cb312b62374570853304d2150c6478c8b17fe4b6463942698b921312041c09909e613bc2788541010609a426482a305ba09e458e8b131636212422f81a5098a07741e18bc684f313244e883e904f10b767fb80828547020c26489d109de13c428782a3042e077480381a5087a1e3458c42a38a1e020c26489d109de13c41518b1d0f5a2c6a151c50f0992274413cc78d087e230a134c09908e2020c0d9805d17ce09a482e8c1084d300dc13482791962107466e42798a8245945c1850f193a11ac14f426984f215048b28b8304d232c42878c9d16fa1bf434d8c3d19b109e61458cdc84d30ff47df91688107150402e916504f20fa4041847108d609a45ad8b7316f64b3c5aa426984d20a7c64c82a1a5a2325214fcb7d17161be49698cbc84d300bc2a084ef09e22f8c5eb8beb17ce2f7c5be82dd05421be4281858517961cbc3a08269093a13545e785d10c0a0b2c2d9408380ba09e4238854122ca01741f484f309de13c4235829f16b62f9c5ef8be317ae0a8460b8bcb01f60b3c04185c5226a2d1421e8b3a84f315048b284ef09e211c41d5846b002609e414f8b5b17ce2f7c5f182a117960b3c2c78083056e44d47e18b18854313cc277810108ae305c38d8bd70e0a143c5ed841b07f90a7e0da8ccd17064b44660427989de13c44e389c30ace271204cc4750132017423b8c87191e10940c98bff051629b204cc05d053e11dc1f68b4719062dbc174809903262ffc59e8c8e813311dc4f084770d223eb45ab8c7b086a128c38b8fa722de30e404c8279239e323a13cc34d12b2312415182a12352119c63f409988ee1a447d68b5718f645bc61c828501322d1c1f68b6f04ce1a6432c8fa7005e321c64784250ada09e4363915b069a18148a444a389e622ec55180c514ad0ba627882bd05c20ba462e8bff0baa05cc646873309450a7e14f8b6588ee31da14fc477191645b437e869b191e0a7c5b78b3d13c3064c5ff429f991645b437e869b0a6a064c5ff803905160a7c4f08c2104ca481c62e4b5789e60ffc6474b55a2da2df45c3405d96ca2e3402e8477174101765b28b8d09de2ed45d68bb900ba0ba416a8b9117362d548a7405d80ba2e945d78bb9176a2eb41cd8b65171a13cc27784f1177a2e448a786e71f5a1c5c22b845108a62e6c286800b12b21ec420191351f862ea421a8b3a80bb017437986e70df219145d883d316ca2e3427784f108de2eb422884530a0600141d1405d977e2d945c683c500ba2e5482f8b568b172bf424f85010b161caa5dfcbb102c613c45dc849f0e5e1bb48a78b91177b2d940c98b8c97732ec41ef8bb8976b2d942378b8c975f2d9423a8b8c971f161c08091a896cb2e3c5d081ef0c3e2ebc5d48bbf176a2f343738717258e2eb45d88bbd083e2d942b7843d086a28c45d290bf07a623525e6cb8f174200fc5df8bb523722ef25dfcb8f174200fc2338bad17624b1c32286ed1772000e1ef8002975f2e3c5d0803f16ee2ef25cfc3df0a6e41dc9634b8f89e611c42358bb5175a4b1c38d8705171e2ea49238bbc971f2ec42a0850f22ca2d5c5c58ba4959f0f5413dcacf04f52e2e278816f07b6315c5be4b81819e05f40c1850896fb13cc27892c4876f018c03083b6814302a405380a096f300d401f8b5a95fb13cc27883d3093e1cac39786f30dda2bf25bbc3fb1fa60e92349c69318912d9627784f125c22cba1e2c4f309e20f125acc41d084631ea39fc09b09e613bc20d873f15f12d2e22c8b10968f0fa46454b3d851630f22b7c4f309de13c42b78b22966f11644614ab189e62ac421f8443164e031447640a19872028463d4b2d818a2cd257eca4707692be6277841b25912b8e2778b771706106c6214823882e208c1fe4acf9fc245b2561d0a302392afe1ea916c9577))) (q (q (ReplayFast.packedGroup 6 0x1bc00d804b0382072c0654217802a081e103868d1fd20edc88841fb824207962789213229d02662788099093d048604181931829026627784f10e561cbc38b86ed08a2140c1d1408381060b9c04c408381061a3400a40998106005402581210115020e1ef808316f6064c5af914f0dce1c5c5c7809916cd020e1ef853709e200d41d186e70dda1c5c397849f02c605cc083819309de13c46048bfb08a62e3c07d8bf712b2020c126410785820af4083415988a603ec66d41079f62005202ec3ad00ba041c0f281590fba2d5437986e703f62dec3ba8cc483f711bc0ac81e516f2041c1d687dd16aa1bcc37383a30a6e33445f58b8b170d056602e815903f633142378bea83f7079455f86f30dce07ec1e9815900ba005410b8bdf0476453c604421783ca07ec1e98abf0de61b9c37c872f02b213c4237914f093a2f042ea8a77179d07ee0ac805d197a07d62378be282b307940ac81e509e613c41e98acf03ea305453b8c7102e2162a0fac1e5159e0f4c00a853f229e2bf437381630de60f145b18c3083cb041c641805d18fe07940838c8319160f648b680150dee1c140508fda83cb2dbc2378b8b17a504f609e8bdf08ce2f9a09ec47508de3302083c1070a823ef400a410787de017423b846b17be32f45c58b7a80bb0054223810700ba150423b8fbd17c645941e8829f16fd0176083805d1905041e02e81070e321bd41e2813d020e1c6437a80150a823ef48b283d116a904f6610813d22da322a09ec01507a20f6c4d28b6e820f017427984ef09e24b1c5c7845308a2002407d85070b0a0eec37e86f90dee19343978705027a0f645f5801500960f6c23b8c490142041c5b7413d89e2127409e8bd3179615045f591650baa2d6c5e7824d0596472417581bf98762f1209ec477189202667c5808312b1017627984ef09e201741e9809908a6114400281f4813313cc27887190c8a1bd437683b3076a1404523405d81321b9c379805c813313bc2788099258e2e3c2298451000a140c1d183d107ae00545f18b7f18a6012c103810785aa1a34090810681331c6437a805d957e334200ac015013204f40f2805d17c605665678cd080bb056409e81e500ba005401d84f309de13c41e981bf08a611440fac0090a06464c1da41bf802a04f40f283d300ba00ec27984f10e32191437a86ed23e20eca0acc13d03ca06fc2338099002a2f7c5678cc4827b04f40df815909fa10d425c8c130002110c3ff41e5837e119c04c805d002a00ec5eb8c99192a2e7c65041bf80ba00540df842302b2110404c8015073615bc23c41bf80ba005401d84ef037e337466a8ce103ca32dc001413d80ba07d409e821707fa1c1c3a081fa842f07d409e8099002a01742778cb117b606d426987410dda195c65a41fb802a017441185370132336457c8bea83eb056426b805d002a07d420b8423197107d60ac84f309de1104592415983ea05643ca805c83eb07d40ac826900b907d60ac889700ba05644e980c50c1107be3048a7a83cb026402e8bef036a33720acc159013213bc0f281ef0c3e07d40df8b33196625944738a31070e1b843328901087e2c220fac15903ea137c00a805d09de2ccc58e8417084632e421a8ca507a633520fac099002a017427784df16664b742118bef194a13a496e84ef09e22d141e884c90c4a187c5a784671f864bbc6e8860704f62b2c5a6876912e505662228ab100b902660fa8159013213c423a846f027a12fc260862f03f6446c59741f582b202642778475027a2cca0f6cfa1171d0566220809908ea04f427984f102b2159c5914159813211d409e84f309de2c9209ec01500ba105c2108cb0813311d40df84f1027a0264597413d88ea06fc27984ef027a11042b38b24827b00742378475037e00541cd84f309de2c9c5998435080e10fc2028dd10f5a098c0ac813d161216c40a187dc8133017427984f10882425404c41bf802a0174211842119b9020e27984ef09e211d423791351f862d1459d843d1631005616e854101060f4423b805d08d6458c23881bf03da00540c781f51ee23f0c10b844918e1085e23b83e507b22d6c5b9850f15c507d604183d105ba11dc2a09163002a063c02e81ed037e11c4235821703ea3f0c15183e517062d6c1928b6a854733645f5832518e1085e16e84712129005602e808305ba07b40df8471002a42541e8854108e2458c235847703ea3f0c27f821905b60d1a0fac3d109e207d45c38cd917d60f6c90e8ca1078e32d20fac3d107ca0f645ad8b73078e2b8a0f6c54107a211c48b1847717c62dfc6668cd10e7e0f74656850f193100560df82dd0a8211ac02e84ef09e200545a28b2f03da085c4ee41eda40a30a44124015862206fc16e854101060f441d58015001e11c48b1846b08ee017427781ed0c5e0e7c1518b33169a07d4975897309360ba2151c4c3097e07ec20283ca83eb13bc22f41ed837e0b742a0808307a20eac00a801108e211ac23b805d0c5213bc0f281ed0c3e40bc247848b03f627440fa8b4d12e6277c24d8fbb036a33320fac4c312120f0c2fc41bf85ba150404183d107560054008847108d611dc02e84ef037e17840fa84570c820a8c4e8845f9666277c06188f288af017427888f1165e031454141bf8a8216942d583ab002a11c48b1846b08ee13cc278818f2062178c2e0878f08ae) (ReplayFast.packedGroup 6 0x5542f8902f031a019c05c80f880bb084c8de404b9c8e0a1c36a40098b56012c00e8009014e01747ed80508013169c00485e108c24b6c02840098b4e16948d980d30bc6080c44d8ac70012042a067c44501723fdc7f440a58c7627ca037c0d307d20294037843f07da012c06792eb0cd9033e3e184fb079e153c2c980cf25d2207c1a440cf84020cb2052c3ed00a101be1f6812300a1012e10b804b00de10fc10d90b1020a033c35a80a3014a178c17082048437075410b406f842e01bc2f1812385c20754091406f803a16fc24c806f2161085e10d913d0436007410b85e10b4a16ac2d3901b06e2034c8d988271fea2fe4447421b84360fb400e80510bc216942d5823684370fa42df83c10b4a16ac80d91b306e23fd42c642178bc6220402841fb87be0f943dd41f583ea0f841ef8d6883eb3d641f28d4e83e325ac4a741ed8fd237641ed8cf883cb36dc1ef8dc083b3018421d41cb8ba62c220e0d24f0bb906fe5b88e988247012c5c0881c82331814294410b803a0dc42fd8c24804748ac14a810a8027004c1678617004604643d840138026014208cc2f90141004e30b82cf037e008c3d8925505660d542d690990246004c2d2829b01421f6c181829900da2fa42468779059a210408c41bf8b4a0b3c0df861700461ec20dfc0230246185c167925506aa0284181830505f2044c4f181bf00a249fc5008173100621044568a6f14c629cc0d592b6837f150c167823c82e7020c4ab8136823319d44958a5514ca046449882c682df49fc2224023859e008c009836e82b3106c2128d5c80470b3c01182b30a8216948b2834500a1008e2c782cf056e008c1aa854106ae185c009822b01421f6c23b846b060a198c7dc8c41081645940ff8441031e086a011c02306060282011c58f0a82184c47f80228247034c009c36d06d6184c2c8858f06da0dac15c91b306d625642c7836d0c2e0ae4009801b045620440b58050824307f430b81dc822717340504005800a18b2083c00503e1032e002864a8143184c101409994b6299a046c61713a102160319110810720ac195808303b20c544f4831313cd01a6034825481072794529882b06560c6c0ec8a5080e31e840f487b280bb17845e882930aa900561e583c88017099c67f400997ca0d0a002c00500ba3264038809902b20014041808d19a231ac6068cbd02462f8c0048475199900260028cbd18d6048c5f18075002a132400480a9086a041c81386348013099c1f1803509e613bc27880a10eea0b0437386f10dd23eb438b86550c86114c228800b001214342838085080640ec1988c64814332a40908cc8811b05640028c0d013201c403a8159000a11b4046846719990236038800518d6020c04c800519a20f8c04690cd058a07d2046c005083e3352038c083013205640028cd1181a028400a8005197a02345f1804b07c6041c0b1818302fa2684121850900e230aa050c00503ea00143ba82c10dce0af41618f9718a63fcc08982eb187630aa04cc00516fe0264002805d1931020e0028c830a82020a046d2cb0ee9020e002805d002a32640658c82800b02840028083007e13c404683e102de127c39786ed074614ec670408d814202345c340a1811a0014041803f09e20f7c00181bf0dda058c0b781710e5e2dac24e85d10cd902360b98015014202340b181bf22c230520dfc005010600fc27883df2426000a0b9c0a1002a05cc054885682e700540508005010600fc046816303ca0f7c65a8b7719c10286041805d01420f7c65040a180ba02845b980050106056460181e502c605c44ba8c6082b3458400a40a180ba001404184f107c205bc24f872f0dda1dd46504083800a017400a808318ee15047de916507a22dcc23582a08107028400a815901062dba0acc0a11916028400a8159014200141f292d118fe06fc0b98c8e837f00140b784f10d321cc424f4173827a323461c82bd05861a4a0acd16117fd04f61438c3c814304f400a400580ba005400280a117a62f5c09ec54101970fa47de40a1802a02840e580d2814300140658015027a00740508159038200043c54159800a04f400a90c10143005405180a9014a04d438e8f8b08de056423880a118fe07b4624415989e613bc27884c1167611045a2413d802a04f40ea82e7107904f609e847708de056463f82bd05aa0b846248c5d0196005402581010b0e2e3c39086c105520bb408280711841056640e8014827b075400a40cb80ba2d92002c00508de001423380cb027a2fbc21e800517ce107c2b7413d81962fbc02e8bd725ba001459b805d17ae13c421a83bd24422f6a090c83b1fa60fea065c0cb16b60f8402e8bd7000a111c27984f102422c3c21a8bdb027a2c12090c0cb16b60f8400284f309de2d2c0658b5b07c201745eb8005088e13bc21a8bdb02422c1c09ec4130279048622c8004819701745eb8099802a020e02192a4800b017400a84ef09e2020c5ef8bd7019602340b18beb07be026424f800513621caa065c08317d6020c5ad8b7917be0f7c04c80cb02e62f3a046c3ed00ce0232065c4ef09e21dd43738f970e2e114c5c780fb1796093417582f5037d020e06581fb02e60f840b181210106005427784f1198a31c4170914f0dce1c5c0ac41fb810601740fd8ca107da085a0fdc083170d032e04181fb07a20f8410b8b8680df)) (q (ReplayFast.packedGroup 6 0x4044318428793de156c54241838c36060c143828b1b550a36317828c842f125c10b412183ee0482073c0e7090d0e7e2df85e286370044441431585ae0c6a134c4310629056e1f58268804f009c0ad438782fe25721bfc1fd10950df60d287f0837313340dc437b937615321b2c1f70c650d6612d876c83db07b440943578ff2103a114c2290e750ab61568306869f09948c2869e834f00740d38089124e0d921a3c9070fd90cc613c88b5018e2262196ca4b065a3fdc4c8432d93e2286c0d980d3146a0cb452788a90182292c271927f123e110c049882f170a03cc67b861d0cba11043878cfb1476106454d432d915228d410990af0dc2030426890028657069c81340dd855e0a0a03bc07701ba2aba115c22b06950c962d7834a863b3fd41b8422392ca22244a58213063a259c48a8e4d23761b843328222863b11044b08443063a252c444807f04260c8e80c831f82ba1b7c1c0431d8622242a111c44312a61b14220896080c7110c084809300c6088c97842a992461504154418b86960d1410c818a851b29a461241078ea20142077d10906da2a348978245026613a400e831d063e296410983810dc21b6436d86cf0d6e03bc04e8cb305322ab413890ba81df09140a6847b06fe0bac05b80ef01b20a6405385a5101903be332810701de0d3c12c828c863b139c18e431fa17a2a6218eca0d246627f2000c435088a12e460984fd00021ffa18dc04700a10c4e3d58dd684eb184c40b8798830737cc1428ee082fb27ec5088313140905ee3af858c806b05f40c181fe805f00d413a8d0b005e3612042c17b01090c565db8d85006e37f2182cbc910810c0631c92e710150bb61f2852e83b3019c0ec42e9a0d6063c07084f885cf06ac09c859885970554082849082531d6409441a7810e02240d34279818609e2163c0f1137101062d0840a804b28a469f82cb00ca04241808a291a7e0b2c2258065058e3ccc3e38025008620fc16e804105c329b42ad8a7c8083110c1704025859628a469f80650602112c79a8f1b1cda0104952808f1006110c170829325ae00947658f29082a0cba170c301145234fc225883f05ba29ea163ca291a7e39b4170804305d20b1c17380d085d328a469f89a505950b8679a82cb1b7a0b740b2856d05263b32165c2cb060228a45b042cb85d20b84736851b1e6a3c6c36186990dde0b2c3bb8dbc85970ba41708e6d145234fc28d8f1b0d861a6437780411e6a010c96b82ca85d30b845148d3f05ce3f6c41f42e7907e029c01242e1945234fc180844a85bb28a469f830122ca47ca165c3a51e510b1e1e8871e8583086489d407fa57601fc4ce891485730854099913a856f055486e42a9a2c60142144c28913f238041428e06802b10e400a412b82560772151c5b70f0d0a860188f7e853f080c1ac922a84f710ac2224269a2c6144c8b5426397aa0d2a026c45b06460132126c0d913e5090e0538298827b0dfc1bd837d156504b62ae8757094902760fe812c81371c54371404d9152234c18d88c68017002c02684711c2d0136712804d1ae2406c005404d9452388c05b8cff009a09a43c0827b05260932026ccff1c46108c01d853b0016013470d80951c320f5452286eb0c7e3f3c5368e050526090a04ac3ed0945013667f8e230846002c264856b009a38641f68aab1bf602541ff842b0aa6193c0b2409588461bea026c09b084600ec29d83d5148a282c37386f11f5a196c20083ff23aa0664216868080170144626809d1c3238840268d710016385c2108269027a02547128e2304c637ec8a0832f0c9e15ac6448e1a813b002c70b809d07a6387a04ec04d1ae209a40058e211c2e10846fd8e25053e14fc61386eb0c7e0274327429f8b2e3882005c04d1ae209a46fd8e211c4a002c2678e1b0a1e386471191670ab233fa005ce2322ce002a134cdfb0516389209ec05107a201346b880951bf60fbc1218e17059a49b432886eb0c7e0276712804d1ae23f3c134404d827a01bc70c809d1c2e3884712841f1c46152429d83d1009a47b48b08dfb0c9e0a1c134427b87c60f5467f8aab1c3104f6514875119fd013629d839d0dd618fc2bf84812362141470d8e0523da0134149864e813b44f47128e2307d2386470f83ef19fe04f404e846b1c3904f60278b891c0a388c1f78cff0dfa1a6c09e919b1bf509a61498e0484c70f7c70f424387de385c1e88e2504c638947018e231bf6090c434426387a20fbc70b824d22c235c2126ce031c46108c4348c4d1bf5090e2118d71083e406c710423b91360de211bcbf101a508ae2f080a0806b00ec01a804119cd05c60b8844e843716941b68778842f0524107807b0909081610483312355048e4e98123112a261c1028217139e16dc22189bf0f0e26d2091c217139e081424a8122842f274c10289b5043626fc10b890314b6225210dc44313a508164ea89d3112a110c4df8441139a0814481807b01be16944eb89b5040a240c31c8aaf06220c743de89ae840b261c44a8443088226fc4e6807d136a1b1432e815d0e1e1b7c102831b064e26bc5a989a8840b225410980df070a081430e89ab139d085e44a8441088627344df8217040a01f44c3421786220c7c52f89ae840b084c06f860f2032149c30e865d13aa1c3c87686268247274c22189be81c307cc070410b81421e443f74105803a) (ReplayFast.packedGroup 6 0x1d444fe8aa70239067645380c513dd066e2649050832b262c2b3898c825729242b38a428213289c1408567144900ae0b58ba7009201940154107986a1cdc85340059fee001450c40f5856604aa037c0650531001607a806f020e3fdc46880f5016e01bc570807d01e61984353819515fe156c5338311000a09bc1178a9880df3fdc0ca80f5042a01bc57687c303360d940ff87d1026a2bdc55e884d033a05fc08492db03b60b420cecff714ce065407a80b702660fc43cd839b0f9e013c18d84c909d20914580912f0af210a4366419b838e03d20cac00901e904ae1b88297052a208461240f59fee2bb40ca8aff02560b6c07a41958256053e16d814b821e1c8a095cff711a204cc10a859915ee1ebc26484e909be2c0457d8aed031a20240a9812b11362a645768b010b36299c06285791b8504ae55e83670b56299c56880c50af20a3c26382710efa1b2c14c8245109a44ba07acff714ce23440628a990ba203d458084e9023b3fdc4688133042a07745d581f903fa01d450c8311022a03cc1178ae10cc2156c4bd40f5823a03142bc860506f23fdc54c80f5098e1dfc35c92a1143103d630283791fee2a641b881a30266085431b84c9118207740ca9091226a2bdc22385b7025603d435d8771052217641628e3481eb1c9c332848303d6078407a412ba5b61ed47fb8af7092a2b843a4846507e10476302908b14cd036e26890f7223d02f63b383490049013e00e82150032013c408916101b602f400e804f042a0064408819f06da1e5c7fb81b3057a058c97682db029e055497b8793025621340058025023a19a43968f37016e213400e879305b60f440b184a5249e01d40cd814b11cd066e92780750296222c260846b05a1052e079866102ba1dac36f85d72526073a095c5e30b52118206dc0db025504f62ea832c8257007410a8019017a013c40892ed029e1e4c16d87971fee06cc15e816300122134005811d0cd61bb41f78f2f1e721e7479040db803a013c10a92ed0f06025c00c80bd1022053c3c992f702aa080416d879703660af41e881630532002412a854707de14d408684a701b62b14005811d089e199c78e8f171f5a015a06dc2d11d160d3c2ca40bd85b6063a02bc4190801013e10a87970022022497590b725ca015c1b38bab009e4224406829880af022418a81db00ad006600e8018817723cc47b84a111d9001619d83411fee03bc00289ef050e299c4598a85077e2972002c36701de0cec1888ff70256001431d80bb07061b743b588a7118a156c29540bb800a04ac077833b062201de10991bb0dba1dac36587250c763fdc03b80bb0b7214ac3c38557141a1fac0a580bd00ea0f7486182b9147d02f62dc821323761b8433286dd0d96149c07981eb01b602f410f82f28177084c8dd86d90d9e1b8433286dd0d4e2ad4503855b00fa1e1c293826f01e6188484f4005800a3fdc4688ff700fa2862002c12b01de0cec1888ff714322af42ad85b9000a09b4354876f033900160958ff706762af450c855b15a2001415282c903cd00167fb833b157a286441c8ad111a2001409e8245062204ac2ad81df01de07042dc83d11fee08c42b48247033602ea118c2d7050602e424941e781de3c3a09ecff706762af450c812b0ab62b4446880ef062208542c282a7027a19dc787413d81da04f2002cff706762af450c824506222344095855b03be03bc0e08ad10c62001409ec13d15e9077e05e823101e62e8c13741c18ab608cc13786a90ede176a09ec0df054e17ac09e81c101ee078436841c1a026197209ec1e703be2eec8d19018800b3fdc122833b157a28643188af5025616e42ad883915a204f407783110382066c12385ed0b060db4927800483833fdc50c833b157a2b44095855b01de16e44688311017702ec0cec36d038102ee3b887730ed61b5c33286ad07ce03cc13780bb048217b4142412b86823fdc0958ff715fd04ae196812b00fa23d2095c311025623d2077c33b06820c441d283b302fe03ba0cac1a5056d03be03a8ff701de23d457f812b84260e043708665165a03ca077c07506ce03bc7fb812b14322b4455e855b06da493c5808249032a067457d84df056d09267fb88d1049209bc355866501e6031457642498bd20924142c6610da6427407942498b721dac2eb414b854a052c5dd412b8266085403a836701de400431d821506ce01d47fb836d02562934453816d141a2a9c00f860f0db207a41d18a3882570db41e880b906ce01d400e855b050a1ea446288cb11ee16e455385e90dba1b6417886a70d9e0a94153826f04da08cc118875104920d4c85d819511e60b8c26f812a875703640f483b4850b084c29391bb01b207a436e86e10db207fc35386650d9e069413780f3050a031456a8353217617a45a740ef857a3fdc10a920b075603bc2ad8495075a2bdc56b86dd0dc21b6429386a70cca1b3c06c826f01e607fc14281a521762d12077cff716922bfc5668ad904260e0436e86e10db21b2c33286cf01de44bc07b8b51048a03640f485e9076b404414c43b387a204cc7fb82152276482c0e583ab00fa0314079815d0dbe0eb457f821307010eb624a8af7042646ea1d5c8f5092a23c21d2c3d102663fdc10a81ab20020d9c1b683d11fee06ac15c807511662a1c5338a61003e18442f481e901be1b6454083a38d9e)))) (q (q (q (ReplayFast.packedGroup 6 0x10141b08183127227b209ec06301260e7c3648445003a03844de85a702f5033e0498063088a178c44080cf027a05040ec843b045220220a0d03f021e042209ec5e30b120e7c00481110b4e4162067c5e3110240c41cf809300c6111400e80cf101210ec09e8479028210142ce41418bc6162436489bd08c504f62f1888100c611140498809087604240e287c7053104268db84b1073e00748db86b10b39033e00e80cf0aee1672067c15d086e01ba031c063019d04164288da907b21afa067c44301260864067809d05d1033e221809320a2033c23a80e0819f110c0848441019e0414049813d028208644de80b9003a0ec44048298809b00a40f9804c8283024c10c8065011e1f1c022802901c220244ab8135026104f61498443012611047d98219020a26f40678109027a1ef42d5923f0282217c3f6817d07ee095c1328ebf07a61a120a0c7d9031225b4661885502820f7c15f82de827b00a40cd8b930fb206244b6813c83370af40a08ac520c60b543cb41418fda0c4c01c87d9031225b41ef85d503f20782094cebd1eb23bf41c58e2a824f18f41ef885082130414221809320a23fdc05c80630882033c03a8c4d024e1ef42f18109206216fc257824b1b6e37046dc81410cf6365a093d051043208c48c8840d0252049c0cd423190060bbc46a41058886024c10c8441148247d42a781048253147425c80dd025108ae53388b30c1e2a0210fc52304ed05de4578a6d00fa27b209bc0c321e501c647088c9100e224a014c13710c604e455b8153062200a403a82310ec208cc10f818d042a09045c2822a80530e341198863156e054c1888671048208c43b0821f00e205dc014407180e208aa118cab710c6054c09b8311046109064c28335139108ce55b886302a604dc1888ae1046304e4978422ba53a27aa10fc8a1066a237a10dc3f515bd08161058213136507e62a4854b1d6d07de25b84ea83e72b1418480c30625079e404887283c314e42af41df868208ea0edc85b151d073e1f8844483873a746c684231cf507066c882671be90686116828b028a0a4c93a419d883a35620cdc77b09ae1d242044195936e0626018912281371b8c04d871082f30c140b9c35b207d05b607487c482030404155415da22206040228185003a1d6421b8102828726f427c80b9036104ae03c89ec825315d414c41258f4e360a08ec2d706950426238880281ff37b46c583951b3903be03383cc81bb0a5c09a8068819b0b844f640af8ae60d8a04fc0510112014404387c7003a01b414c802103ee251a04ec04522bd01de8d291110386050a02ac0551be9017626887a280a7132c40540198052132400c805300ee017410d82a9059901de014801906da014c115405d86da0174004834a80bb0744066805080a700a400c836d005208540998019003a1324029805d00ee46844cb80ed0c62027485089d11f0e14542f9823d0b4a0df440b825103120474213839302e60b3204ecfff17e21474244407780520064264805300ba049410a813300ee0274021875101d20fbc086409d826600243cd407780520064264805300ba0494099836b24562eac264801d013a428404f829900ca01dc044819e813f132485081a10266274400e809d06d620cc06e82930a3a145429285a510a6173c8b18115060d0176264821502660dac00e913b0b320b4c850809d022a017403b809f053202bc1a24077900a214a02ecf87234203fc5fa4053a3ba0db40298133044a4b6c2d2879a80a70db484d84e7043617d413180250b4a4a1a00cc0190b5600a400c813f00ba014c19c884d042a1e5a029c05300ba0424513832d0052006443581a51432229c09480d902560854077813506ce01dc4f7412b944e0cb450c8a5b123904a60948a188213014c02e8a19114e10fc51c80df021104a64538109a1d627ba00cc4c90052014c02e886b143218e44538213003a27f408486210bca188c0b690ad062e2e5c5ce83f3088e04a41968709250e4a2c0998215044a1e6c00c8792825328fc50c88a7021e4a4c48e86dd0dc20524392871309061f4c21f8a9b1471042602e8053114e04242bc89ee82132864109846880bb3fdc014405380523fdc526402980a622f40148993099601744c6402980a622f426484d1099a22ac52480c320a200a4490405d93060fd447c805d02120ca42d5897e8213223410984a7032a22342218441130a20c40bc898880bb129c0ca832d0886331c4c24029894e04ac4558441147a00a42218a2a80a71324094810910da014c2d285af13fa0dbc0ae913480a70424264886d114e28642fa85a50b5e0cb41b780530406004c0d790910c3216d402e82b71f6610fc945415d923a116451f8149065a057494387290cf208120aec44708b244b451f4109899204a4266844302ba042444f8a0f0c9249fc2b38911142a00a42208a12821308340ae927f0ace0424489887f1232030c34481f3088227fc48b83f301be0ebc83d842e821349fc2d2832d066e0c94012849b021105764528a25142e49fc48d8a5b0b4a0cb2094c98f0b4a0cb42218985111a49fc47c8a5b130504760c8818d010e04a2077c19b0992174490580ef10da21ec22c82b7149a41cc14e81fd0bfa0a62077c19b0ba2482c0aa84c9205a0674453807501e6057436f85d12416055410a8133031a0c441e889ef01de) (ReplayFast.packedGroup 6 0xa4188809b0696169459080970ec5026e7fb8a2711ba256c03c80c900520c4419e8b1f2376025e370866501e6031453840298052015c4f1402981461744014863b012e278c83680a70536084c8dd86d90d9e026c4e382131612030c4f981e901b62c84254820315a617940cb409b8882026a068c9c70d662c2205dd019160502a609b895500f22882051c0970146178c46f40a3812e028c2f18b1e81473fdc10980a300522c7c220831f0115028e2f180978b86278c0a980a70146025c58f40a782a6025c46e40a38c76278c02b85c30052084c05191bb08821b8458489c70cca030c35989f300ea07a40c78117036d028e4f1809b82a6111404bc21900c60642039c07311c102360b78072811727245858137162901ce515807312be0ccc03c860f162e1104590407380e628ac0458311064e02443db8aa081172c3410983850dc2199459084411fee2c5c09b89ca80e701cc7fb8b2080e72c341098029070a1b8433289cb026e2c5c03984410a3d01ce1098b0d00520e1437087a31395019e1028ff715c1013e1068b39020e107486d402b838233ea010c045056a1a3404540038042018c02780030172019c8b3802b18661f2c166919112da00044018a26805700ac099801d001e1e92010c063009e000c222880500ce26948c8843701720b3464f802b0496054c0e94003804201cc015801d01d6019c02782150266000c50e818d0912144c28e909907de0a4c04d80a920360b42010c02b003a2874010806702662024044804f07de10fc12191911f6601b2033c02b0006052c01582150266000c87e857c809f000c02780670afa01ce01582150266000c087818d001202341b840678056015e10a813321f9013e154802b0266002c10a8163000606cc031801d202e013c02187510f8603448d992db014e028c1e880eb033e025c09a8a7b0176406c3728479097a1b9c3788ff30b1a3eb433787f3133e129c02b404f809e018c53d404f805608540019017026600740118841010e022414a879f0ffa13a41b8402b974e3f6c0278093000610fc1f7802b232225c4166402ba02e024c1f785a307da2e9c7ed802507a2018c0158a7b146645fc552830510b208bc149813b073900ae04983ef07da0f4403185d114f6216412e802b0a2e2192027c003005b1de43de807280572d8c14988408007000c2d5806301ce018c2d5800300560854099802d05ce0092016ca8514ce18ec4598075087e1e5c540884d0c1d00ae0318a8514ce18ec03a809316ba10fc11540038b5600ac031801d0046013c8a8800301d61122001c025027e0074011804f01d62e9c0b5802b22a216ac3b3843f08f60f440d9800b0006022c036805900ce0fbc0688fb3232200b46268858805b008c1e882bd0f7e1b9440a86e701fa1bcc0168eb31fda3c92016c02307a2145c1dc82cf1dcd000e00582bd036600b40218049008e168c42c825d1082000c1b388150de20a0c07e869b0a4a0aec7778daf1fbe3962075c133010e079a05dcf2110ba45846e6404f81d6013c10a81330b56018c3cb884d0049013e01180eb042a04cc0b183d10b560af40d9806300ea013c3cb84e909be10fc002884d00162b0c252924f020a02ec3078213168618345a0410591ce183c59340eb80460fbc03185ab01d6460462680630b5603ac015810512da4a1a082c0431712051a075c0250b56018c19c40e793de2a1419a8a66805700ac10a801d00ca1444031818d108a12242a885e3109a00ac10a801d00ca14440c684890aa2178c1498297108a2fd483488730136269480d804e81370094031801d0f5e21040d58089087e137c49e402b812600fc1e8801d00562d8c82a829300ca144415e81b300c6168c04d89d101ce033c0d6894481cf27d46d4828902e218f204dc03f16c60a5c149809a819f00944208e8c8137018c19c8025060a3a342338a02807f01943e3402381223134011803f00c62132011c0cf0126418c16780cf0126418c1cc82eb0ea2018c011822701361afc073827b049d039e067809307321d44082402386aa3f541aa8022819f0194619880501220a4c8eb803f005202160938da8807f1d4407380630122009401f80cf22ce00940f2830522de4644301403f812602140c08063088a10ac0739167060a00940058803095e36e46db8dc1052600fc0018bb31b2d021604280630122024c01280e1101213e438e813d22ce0c14023928b052625b2042c11b00c61114049801d010a03ac084411b8a32024c9468011008e210488a859901dd039e0498133042a039c08d859902b5046e0738093023621041498063088a024410a8439028204f438e896d25160b720a0c13301c104f638e81cb0049046e49f80e78126018c0738444821307fc0bc843a81cf039c21d8305044a4682067c093019e20240708063023624fc420829302121f44945896d03950426049893f10820a4c1cc811b137a033c0058163095e36dc6c186531b5e0d540f140cf840e024c0c08045026613e409c91590fce2102048d167027a033c04980630012111400e85e30d920e7c2e1888108ea202421d8109021e071410a903f0f1231343e385ab0b3a137c2b48091044e0dec1fb83770bbd024650f8a79068e024209ec13d008a178c2de85c300c6002404987af20620e7c0678445003a092c0c9808f03b216942d3859d20b2)) (q (ReplayFast.packedGroup 6 0x3994639829307ed043615480f31cca3b940288f2101fa241478f810d1fbe0b0c005804508de042c78c8587071d043634a863f1f9d042e2a492a51e2903f642c92f7061903ce626805081d73ab4734825b1e5900de21281b5006e1602065cd5719ea10746b140bd817a33dc679841919f502f60ac819d0a6101e601880550542106c7b9406b91aa0e0437084af200501a60758188804f2bb4034822320a211042648ae7004e0fd4575402782162b6c0138ae9075e233c06f8a1100fa2bb403482231fee048c43a90190cba1c3c219862b0cc21bfc0cc84ad0196053423f8ab9211e22142ad8aee80d32bb47fb81631282048c467806915ce037c508807900d61e14532406b919e009c5748149142201e410786610ce640a40358aef0b5603f2034caed087a2b6c4678aed004e2ba410b80f2804f042c03485cd15da009c5e1844102ae154c423833d0e860a7a013caed119e01a42e6815f02162b6c508802715de02f4079c44115cd02f62ad82231c9a01f406f89010cc21a9c1368245103d009e08580690b9a2bb410c82cb0882080c4238027158d01a65768567017a01a432f867d1fee2bac08788ce80d32bb403480c19fee048a034c10d119e01a406080f3119d02f6086822315da110c56d85a515de126c05e410f824607340cc92b514c90436576856715d63fdc10c927f02462bc443a810d15de043c2cc81172079043e576810d068a04e48288aed0582042c233844111f5043629086468217110c57641098b4a08ea07eca99116e03f449a820f08862a3c03d844115262a4410b9019152a197432f87350cfa04242d286c9153a1fbc7fb89a701862da4268893b0c022a2a084c8b701fa24d42218a8f00f6083c2208a932032197439a86610ce6085c54a8a91117e14b454485cd04063fdc2f289a70212159c54b4109899a432207eca9901fa110454940fd916e2a647fb89a702122a4407e865d0e6a0fd45b44109a4fe2a62083c1330f5e0d740718994820b138438640c181822992081c2790f2903f61058136802b080400a40f98bc2042a055c2b1015503de099879a81c7061408a406b841205d200ac06b002901a643e88ce80a73fdc10a80530392111407b833b06da0d9c07681d30fa2054407c843b01c601a42ff879881f3137c5f940f79fee1114076814f00a6072410a893281e3156c4a1405381ee04cc10a80f10296014c1ae870d068a26548b38113021903de1b68009026608540ee81a3244903c6099821506e2068c00481dc81d70bb422e40bf81e202fc16340e98662048c53e80c111d1039e8c483ef0311034e111812b115d02fe109889680130b4c06981d5001202fc16d879a817f002487287c305a6034c1a583490592039c10080e5052e03b405f87cf039d039e5f882fb05fe0a6418d8a2281b700a41a240d180623df200ec01d101d032600e816c818f007419540bb803a167a05bc01d070d02d600e8950815300740d440a7803a198a051c01d0205027600e8826801b0074006409b803a03e204cc01d0169025e00e8782811b0b6c3a440478126011c046823f0b52405a046c04707f202748eb82e92432417449f821920c6008c098808b900629c2039c331089a09e40638335112101c621f809080cf10fc43b405d80060142029c0d3009e002427381d1038e0db48d98345069604d407680e917d21112027c0510006034a025ca851166026449740298052013c029809308822b7450788cd129201e406f806701ee1984353805d00e20c4456d807301162b9453180c5009615e467d91611a2d022e27389b30b5e076c13181b90bea2b7a025c22d04b6391c0258fb3006101ce5078adb1a4e09ac53185790342151457240718622283c12282fb04d608b45318297052608dc0a2405d8052013c4f180538882233456d8add00ce3fdc4d980c321e6197439a927f1fee26cc572867f0435013e570802980520c44029805d091a013c51388dd12b601e418f80d0809f013c220805300ba1234014831100e20e04370866500e602a403f40738d6602ea038c48d023e0c8c4e0404f80a60174246802911262354027866d110e0c442e1833d11720e04370868304c612a42fa88c911b613345cc404f91aa221c44982eb11c230d426886e1009e1a0c46d80710b860cf445c8b991fea2322038c8db1126238461a86dd0e4a221c1a588df057a159c26b88d9225a111c4b1913500e10176029802906220cfc046844100ba224c46a88d711be0584370870124fe238433f83f511b50176046927f00a60234014831104260e043708441067e1994045863b00e6084c82883f509920c044e2805d160d0236014833f00a60c4446e89c7163e0584370808d16420174584408d80a6271c46e8029067e1d8458f831102c21b8400e808d163a2374584889d0f450236302833b09ba16b404680a10b96171c3f3875e80a7025c7fb802916120cfc58f831111ba084c8dd86e10cca014c0dd8a7080a7025c7fb802901362c240298b2106d62b4c19f8b1f0622237410991bb0db21b3c3708665042a036409a81a5163a29c42f780c5075603cc17e8075055e0dfc15c90a880a73fdc19f8b1f0622237410991bb0db61d2c3b0821500a62c7411281a5016e093409a409b812e3fdc46e8029067e1d840a983111626183c03a902c812f3fdc5848ff7144e23744ad80790192) (ReplayFast.packedGroup 6 0x15242ea855d065a1d544cc82650c7e01144388339030604e407081f710de092a022c0091afe36442b687c10c0a15ec20f86170305009617280158022008400483050ef215f402880210022015c1b783790bee12ac0038089010e007403380b5015a0c0c14c4011804200240088851004a00541f6870b12ea0f4421f83ef0d7e09a40448087030e05fc31e85490152158c49687c9081a1744976808d0026048430c402580420024012843f008a0b6c1a2834b121e23f41b7810506e10116010802505b610fc021c10900770d0c48784f711fa17d41b8402580420024008803b00521c0c16d810906850046010800920ba29dc16b823d1f361454008840d087e10d421b87e300521f5c14c402180423ecc21f903f23421804220916f0526005c3f78007004a014c41a8602804b04741a5834906ce43d4249844c8047113403980e9066a009a010c0211f6610fc0038441004628ca010c0211f6610fc003802380120a4c1d38b750bcd00867d9843f0882289c7d9843f000e45bc004802120ba2062010c007001200ec7d9916f0882229c06281ec802f0144003c0090172011c021804d008a012400a802300420164000800b23220b340928857193e009400b84231e4e001c4d1802904960dea02cc01500c6008c53380150122018c0118a85066a27ba010c043002a048c048806300c100560498043002a1114010805900d60184091406b81da1f242f0835680b3005422280930086016403580ed0d3a220410187c90b4a0dca035c0210086048c00a806180ea017e0138b3511ce18ec5c28a7a80b300546868444809f2cd429388e680430024021804d0092008402288010a5e011c6618111002a11140498163137a062402c83d907be013c21c87c900be06bc25d84b501de3f0c0b481e305be04a41c5873c80bf024c0048043009a01240108015088a10e43e48111001e02e44de84eb036212a41b4897d09320d1202cc0090086013402480210312011c0228801198600542228a270052096c3fd80590126061c00480ed0d3a0bdc54f82c3010100860498015088a10dc3e48043009a003c0b983570faa0a6200ac093008602e42209051002a3ecc20584d910c1005601080930086013402480470b46058c004852f031200542a483d9025a174402cc2db01b500560498043009a01643e480210012012402f84af002a013c4fb8dda802b024c00a905080bf00240c4852f012641441ef804f002b119c00a405980120084021804d009206242978441001e07f402c83d907be013c2a987ff015e0a6202cc09320a2061c021804d017226f4014805906be092a02cc1fd00c20a62027c00912f10086021802708820c4403a8059009e29d445780df0a4e007c01080e8809f010c188809320a21324013812310ea013c0c3804d0092011c05c89bd00be0a543e4806186b60dd434481b080bf0024042405980860c4404990510992009c0918875009e11040bf804d0092003c004831323ea1ffc1e584b307021b843419003037a0664472404f80d6048a026c0590046013c9468455009a020c011808a809b023c0498455009e111494681d900be40fc02c80910046019405c809700120ab4026808a80bf023c030806e80b3013c222808f00c2076403280930f9205cc14c404f8126023c03289bd00da08641fa808f00c2024c3fe81428087024c029800280130024027403d87ca02f201dc9ad1b5100e668a828b19f100de3f0821905824a3a018c471227a01e2012d2451e76035401840218b4a29fa00bc017004a0c1401b80211b4636ec00686af1b8500de01283050bbe27aa012cdc10526177c6cb802522de19ec6dc40258bbe0e6c41b4021852600346d183051b8615b4014832f0642014405c8c9f0495003601d8878800f1f7c79d4001855203cc0288001000e3c5c0128db7008603f473289051e3e0084952800b1e2a00f40068ea900be0d62006c02100ca2d8c1498ec9001600f43a68fa70d2208e415e8765001a004c1bc4025800e0aa402880f31e4203f473289051f0a009414980371d91009600382a901e63e147908f170ad639941fb8164800f0004154805101e6001c7648f2125b636dc73280fd120a1d4c15e8037004a000c33a4025a5b60b3404a8db701863c5401285c5116211f43f28f18806f15b49144007a3c20006154805101e63c8407e8e65120a3c7c772810d25b636dc01c8037008a002c1618fdf0d221a647cb865900b23b241498ea907ee152c8a59139000e3c541f680011e3a0b347e540599cca4b6c6db8f211dca00dc022800b05863f7c3488fa725b636dc13b8f20806f4b6c6db8ee51e4203f473289051e3e028c34886991f4e01dc01b83f7052609dc7644037821602cc32c8f9725b636dc04d800b00b23b2401b81d680b34b6c6db803905263aa48a5913900b23c541f6808e81671af41c88587020231141a6903f1d91026e35e92db1b6e00e43a98ec9052640fc0598ea9069a452c080805901363c6203bd2db1b6e028c3488f971e3e042c7728f211cca241410e82bd0586002c2378f190722161c3a38c450ad23b2414a8833052613d475483f700ee44e41f68f1481473b947908e6518e63f7c1fb82c300ca414c00581810eb20a5c051410d821a0aa40278db6821b0aa402880f31e423c5c07e8e65120a3e140868ec9021e1a5431f8fdc821f))) (q (q (ReplayFast.packedGroup 6 0x35a46ad80391fb9002e2d18003002200241e88007005e035c2b081f103ea0a2c00580151a9a356c535842b006e111200ac00300120f44003856103ea0a2c06b800103f6156c7c8833f14f9002e1f083e500fa182c7a5400580020024002800b000e014c50f881b0ac1002e2218a32800b00041888011001204440058075000e110c453861704760cb423387f701c60364293800480170424008800908ba06245e485a302c601a4017805b00020d1407b80db02a6110c01d801500120044088800109f60bf430a8f4c8007004400480170a5e000416d801700220344000918f004600248b3800304ce006400e800b01ee009c238818b0049009e00b8019001200743f0847300490076000866d0017005c00880d100020024297918f00460074003800304ce006400588a7144e01ec48e805308e2009601d8dea803b005c00880d100020024297918f004614e42e883d107de000c0198267003215943ad869b046a11c4347400b8886001c00b80010022002429780d10006463c0118267003a0064005401d8022005c004801c804700240df401d88e214ba00bc017003a16940ef8000803b007422188e700020c4400b8027003a10fc2218b35164e008c06f8155009e029403a902d0205008e00e8443165e00040138311256d007600b8007007e008c00b8007003a045c0008311004e014c091802510ea25bc1c286dd0ed600fc160802d114623a4471855b23d100b600b8007003a045c0008311004e014c091802510ea25bc1c2803f058211043708665006a0104016925701e228ba01fc8e714662cd4584855b00fa3582012c001002e014c01f8441004a2c2201fc16f002d00b60008017004e014c09188750622007408b8007088a00fc1c286e10cca0b04020802d145a0a8c591402d8002005c0138053024621d418883850dc21994362860f005a05da020c32d0d8a2ca201fc2c10c3a18ec4748b0b16522cc445f85bb0d4a2b2201acb2b0d8a28da00ec001002e002400e803f006a2dd41a84035800200247d18da905b20a543f38034807f00740008017001204cc1a882d714ee03da016ca2d0d0e228a011c4431fee1104257927f12ed007600b8a7b08861f840038177019a340200bc01d002e030200ec223105a009c492822300020c4401f4017800200444ba8017057a0b5c00f80090039005e00b80010686170c0d9820306320de200fc22300fe110c416401783660004004801f07a225d408e834b057a005c6d4874505260ea47c0881b01fd005e000834b057a04744ba801101a6005a00fc07f000e00040088009023a0d2c42182bd002d007642180178012358c67a8d571a2215ac130400d85b61fd407b826280173da46f5841d1ef500060008050800700240654001800e0fbc03a801100120004001800d2322039c297800b0baa019482a87c7065a0994661400d80c600244a08016800700040018063017e0a4c0058027024625041118a7b07021b843328a3319c6239a005c001000e0fbc0018075002200248c880230b5600b2000c00701120fbc00180750022002400f80c70002027c04c800d2322039c29780230baa0cb41328cc3202e002c834400d8006018c0048017158a2e4c005c36906150006003801f018e0fbc0018075002209fc13e8293052a0d5400e84f520c603ec0058023158a0002005c00707da169411d839701750006003808902c60f441f6800300c600440008a7b00161efc50482bd06f23e6c30287bf0012003412e83a10a2e1bac3e6863f06f603ac2b58528804700248c880e70a5e1754196833104be005200fc00304e5005e1828a7a802b366c6d084151b31004600a843f002e008c2d58023002a10fc0088441086a007c1a1805324721694543401f86220cfc11088b3158216944978a8714ce007c0f58210807f0e0437086650422442c4734025824628cc473807d00bd008e00a84410022009402580150882004453d8011002a10fc02980250882008c00489ef03de2a142ad8054804b005421f8441002229c2011c015087e11040088435000e1f74538401b8012243200ac01505b6006a00ac0171246005c097801708860f4400d82bd002a004400180250cea01044f78023007e16bc34540238022005c0118015004a000c00d82bd07a2021c0208fb3013e02240548c130c2e21bc098403f801200fc4a64041801200040b38124807f09940e14025802e110c0088a7a804701440088ba7081a147400b80151f66018c1f680030012010c825803f178627d4067401b8046006c00b4023804a006c02083ef0886008c00a8fb3002200240218a7b059a304c25c820304960c0c30c404393de00240f785de80830044041403b914e030c4c7402580360142011c05d00373ecc00d8f570ae2080c131829901ca102c0fe8023004a0d1417c8618804b3ecc021402380120414612837101560a32010ca19149a28cc00c838880373ecc00d803b0695006e0118345003602c44c0401b80460d147d980250b7e1f542de80210036472430c402597c221dc18e40239f660bf417a82530042080c20886188043401c10a80dc802b03cc16b884e802300240108011060a00540118007000601c404f85a5005a2e9c1ba82cf0081008e0088050802b00440288021002200540048305000e018c00183ed07a20fbc01180250f82214431e86bf1b52) (ReplayFast.packedGroup 4 0x2f240088009005201a42b081f103ea0a2c1bc8ff714f5001e23880030022002401e8030800b0014004800700160de423881068017001c00285410002004400485a50c2e02841a2810705fa0bfc053830f06dd001e00280011792000c003805308aa11ac3fa84710f72003c3a7827524fe4a2c00d81ca800b002400880051792002c0ca8007010e0224000817f030e044430b837904760dc407180c901ea0d12005c00b000e021c044800102fe061c0c28009001a038c0648121052a0a5c11d837110520d12006c0010016061c00387f506de184c00981a6801700340058177088629ea005cbc9000a002c0008011001200540158e47052602dc81687f5095e41d413a4015801a00145e48009002a099c12c828b10a20a4c6cf40159792001400480150c7a0a4c935401580122f2401780050016168c1d086eb0c7e00040088017016e39448168014802f00045e48011052603e443380f70ad6005608c87f4801b00245e4802f000a002c2d18001002200546858d0f1a2e0e842b586eb065e18fc0a285290c0a08ec3c8800c802b002401785a3002e00546a68cef1a9e096c68e8293043e34aa00bc009028a06841498e46802b309c375863f002a096c3738fa70022005c7238d5d05261d34699401780221a8c7ee8d2f0526347a00ac0110012)) (q (ReplayFast.packedGroup 2 0x169400485410006001c1f48be5013a0dc2003c0070051000e00080050686000c1a585a5001211ac7e18471001a2db484a83788013002c2218001000a0d2c13185e50b4a25d45e48311002200240068195004100362218001000a0d2c4ba8bc90012007c53d80f90289002e00080050696000c1a185a512ea) (ReplayFast.packedGroup 0 0x305b60002001c005000225d41a583430b86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28296 : (runProg 6 (evenMask 217) (s28296,get4 s28296 0) p28296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h48 h72 h84 h86 h88 h94 h96 h102 h104 h106 h108 h122
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u87 := (R (R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88) u96 96)
  have u120 := (R (R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88) u96 96)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u23 := (R u87 Z1129 87)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s28296 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4300 u48 48) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R (R Z5236 u84 84) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1896,Z6196,Z1896,Z1896⟩,⟨(R u127 Z3166 127),(R Z7051 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z163,(R (R Z4735 u72 72) u86 86),Z163,Z163⟩,⟨(R u87 Z1065 87),(R (R Z5393 u48 48) u86 86),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2204,Z6548,Z2204,Z2204⟩,⟨Z3455,(R Z7260 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z426 1),Z4911,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,(R (R Z5749 u48 48) u96 96),Z1381,Z1381⟩,⟨(R u49 Z2509 49),(R Z6745 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3658,Z7599,Z3658,Z3658⟩⟩,⟨⟨Z602,(R Z5060 u84 84),Z602,Z602⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6012 u108 108),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2778,Z6904,Z2778,Z2778⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4472 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5269 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1942,Z6255,Z1942,Z1942⟩,⟨(R u63 Z3237 63),Z7114,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4774 u72 72) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1241,Z5550,Z1241,Z1241⟩,⟨(R Z2266 u42 42),(R Z6591 u116 116),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3503,(R Z7304 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z484 u42 42),(R Z4936 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1402,(R Z5785 u48 48),Z1402,Z1402⟩,⟨(R u113 Z2532 113),(R Z6774 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3706,(R Z7650 u118 118),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5084 u48 48) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1735,Z6063,Z1735,Z1735⟩,⟨(R u122 (R u106 Z3001 106) 122),(R Z6930 u118 118),(R u122 (R u106 Z3001 106) 122),(R u122 (R u106 Z3001 106) 122)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4556 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z914 u84 84),(R Z5301 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6336,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3319,Z7180,Z3319,Z3319⟩⟩,⟨⟨Z261,(R (R Z4827 u72 72) u96 96),Z261,Z261⟩,⟨Z1291,(R Z5608 u102 102),Z1291,Z1291⟩,⟨Z2343,Z6659,Z2343,Z2343⟩,⟨Z3561,(R (R Z7389 u108 108) u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u106 Z505 106),(R Z4982 u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1436,(R Z5828 u48 48),Z1436,Z1436⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6825,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3746,(R Z7738 u116 116),Z3746,Z3746⟩⟩,⟨⟨Z702,Z5149,Z702,Z702⟩,⟨Z1799,Z6103,Z1799,Z1799⟩,⟨(R u127 Z3050 127),(R Z6979 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4634 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,(R (R Z5359 u48 48) u86 86),Z980,Z980⟩,⟨(R u106 Z2116 106),Z6459,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3394,Z7221,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z315 15),(R Z4867 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u122 Z1330 122),(R (R Z5713 u48 48) u96 96),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2384,(R (R Z6703 u116 116) u118 118),Z2384,Z2384⟩,⟨Z3618,(R Z7484 u118 118),Z3618,Z3618⟩⟩,⟨⟨Z562,(R Z5021 u102 102),Z562,Z562⟩,⟨Z1492,Z5964,Z1492,Z1492⟩,⟨(R Z2670 u56 56),(R (R Z6875 u108 108) u116 116),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3817,(R Z7791 u116 116),Z3817,Z3817⟩⟩,⟨⟨(R u15 Z727 15),(R Z5188 u48 48),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1833,Z6148,Z1833,Z1833⟩,⟨(R u122 Z3101 122),Z7012,(R u122 Z3101 122),(R u122 Z3101 122)⟩,(R Z4216 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4400,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R Z5245 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1918 u102 102),Z6211,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z3199 u30 30) u58 58),Z7095,(R (R Z3199 u30 30) u58 58),(R (R Z3199 u30 30) u58 58)⟩⟩,⟨⟨Z182,(R (R Z4742 u72 72) u102 102),Z182,Z182⟩,⟨Z1086,(R Z5510 u96 96),Z1086,Z1086⟩,⟨Z2235,Z6556,Z2235,Z2235⟩,⟨Z3462,(R Z7267 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z441 65),Z4919,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1389 u95 95),(R (R Z5757 u48 48) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2516 49),Z6752,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3670,Z7619,Z3670,Z3670⟩⟩,⟨⟨Z612,(R Z5065 u84 84),Z612,Z612⟩,⟨Z1659,(R Z6020 u116 116),Z1659,Z1659⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6909,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4500 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5275 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1950 u40 40),Z6272,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z3242 63),Z7133,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4782 u72 72) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,Z5560,Z1259,Z1259⟩,⟨Z2300,Z6607,Z2300,Z2300⟩,⟨Z3512,Z7333,Z3512,Z3512⟩⟩,⟨⟨(R u106 Z489 106),(R Z4942 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1406,(R Z5794 u102 102),Z1406,Z1406⟩,⟨(R u113 Z2536 113),Z6781,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3724,(R Z7662 u108 108),Z3724,Z3724⟩⟩,⟨⟨(R u79 Z657 79),(R Z5106 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z1753 106),Z6071,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u122 Z3006 122),(R Z6941 u108 108),(R u122 Z3006 122),(R u122 Z3006 122)⟩,(R (R Z4035 u48 48) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4574 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z5306 u84 84),Z926,Z926⟩,⟨Z2095,Z6411,Z2095,Z2095⟩,⟨Z3326,(R Z7186 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z270,(R Z4839 u72 72),Z270,Z270⟩,⟨(R u94 Z1315 94),(R Z5623 u102 102),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2348,(R Z6667 u118 118),Z2348,Z2348⟩,⟨Z3574,Z7424,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z519 15),(R Z5002 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5858 u48 48),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2597 49),Z6840,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3767,Z7744,Z3767,Z3767⟩⟩,⟨⟨(R u94 Z707 94),Z5155,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1813,Z6112,Z1813,Z1813⟩,⟨(R u127 Z3061 127),Z6995,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4646,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,(R (R Z5371 u86 86) u96 96),Z990,Z990⟩,⟨(R u106 Z2169 106),Z6472,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3413,Z7230,Z3413,Z3413⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z4874 u72 72) u102 102),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u122 Z1334 122),(R (R Z5719 u96 96) u102 102),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨(R u106 Z2393 106),Z6715,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3633,Z7570,Z3633,Z3633⟩⟩,⟨⟨Z574,Z5030,Z574,Z574⟩,⟨(R u94 Z1533 94),Z5980,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2700,(R (R Z6881 u116 116) u118 118),Z2700,Z2700⟩,⟨Z3859,(R Z7808 u108 108),Z3859,Z3859⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1845 104),Z6156,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z3128 63),(R Z7025 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4238 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4424,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R (R (R Z5259 u84 84) u96 96) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,Z6219,Z1923,Z1923⟩,⟨(R (R Z3203 u30 30) u58 58),Z7103,(R (R Z3203 u30 30) u58 58),(R (R Z3203 u30 30) u58 58)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4757 u72 72) u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5533 u96 96) u102 102),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2240 u108 108),(R Z6564 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3488,(R Z7278 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4926 u84 84) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z5763,Z1394,Z1394⟩,⟨(R u49 Z2524 49),(R Z6759 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3683,(R Z7627 u116 116),Z3683,Z3683⟩⟩,⟨⟨(R Z616 u108 108),(R Z5071 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6035,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2952 113),(R Z6915 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4522 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z876,(R (R Z5280 u84 84) u102 102),Z876,Z876⟩,⟨(R Z2001 u40 40),(R Z6283 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3255 127),(R Z7150 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4793 u72 72) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1267,(R Z5583 u48 48),Z1267,Z1267⟩,⟨Z2326,Z6615,Z2326,Z2326⟩,⟨Z3519,Z7339,Z3519,Z3519⟩⟩,⟨⟨Z497,(R Z4950 u86 86),Z497,Z497⟩,⟨Z1410,(R Z5805 u102 102),Z1410,Z1410⟩,⟨(R u113 Z2540 113),(R Z6790 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3730,(R Z7678 u108 108),Z3730,Z3730⟩⟩,⟨⟨Z669,Z5125,Z669,Z669⟩,⟨Z1783,(R Z6083 u108 108),Z1783,Z1783⟩,⟨(R u122 (R u106 Z3011 106) 122),Z6961,(R u122 (R u106 Z3011 106) 122),(R u122 (R u106 Z3011 106) 122)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4600 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z960 87),(R Z5327 u86 86),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R Z2104 u42 42),Z6428,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3352,Z7194,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z4855 u48 48) u72 72) u96 96),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1322,(R (R Z5659 u48 48) u96 96),Z1322,Z1322⟩,⟨Z2368,(R (R Z6679 u108 108) u116 116),Z2368,Z2368⟩,⟨Z3591,(R Z7432 u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z543 79),(R Z5010 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1470 u30 30),(R Z5871 u48 48),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2635 113),(R Z6851 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3793,(R (R Z7760 u108 108) u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u94 Z711 94),(R Z5160 u102 102),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1818,Z6124,Z1818,Z1818⟩,⟨Z3071,(R Z6999 u118 118),Z3071,Z3071⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4696 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,(R (R Z5378 u48 48) u86 86),Z1023,Z1023⟩,⟨(R u122 (R u106 Z2179 106) 122),(R Z6483 u116 116),(R u122 (R u106 Z2179 106) 122),(R u122 (R u106 Z2179 106) 122)⟩,⟨Z3432,(R Z7235 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4890 u48 48) u72 72),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1364,(R (R Z5724 u96 96) u102 102),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6722,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3641,Z7588,Z3641,Z3641⟩⟩,⟨⟨Z581,(R Z5043 u48 48),Z581,Z581⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),Z5992,(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u113 Z2743 113),Z6889,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3863,(R Z7813 u118 118),Z3863,Z3863⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5206 u84 84) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6164 u118 118),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u127 Z3151 127),(R Z7031 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4270 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4452,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),(R (R (R Z5264 u48 48) u84 84) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1932,(R Z6228 u118 118),Z1932,Z1932⟩,⟨(R u63 Z3232 63),Z7109,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4766 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z5538 u48 48) u96 96),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z2252,(R Z6583 u108 108),Z2252,Z2252⟩,⟨Z3495,(R (R Z7285 u108 108) u118 118),Z3495,Z3495⟩⟩,⟨⟨Z471,(R Z4931 u84 84),Z471,Z471⟩,⟨Z1398,Z5774,Z1398,Z1398⟩,⟨(R u113 Z2528 113),Z6764,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3699,Z7646,Z3699,Z3699⟩⟩,⟨⟨(R u15 Z622 15),(R Z5078 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6044,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2958 113),Z6922,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4014 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4539 u48 48) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z889,(R (R Z5288 u48 48) u84 84),Z889,Z889⟩,⟨(R u104 Z2010 104),Z6311,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3268 63),(R Z7168 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z249,(R Z4816 u72 72),Z249,Z249⟩,⟨Z1286,(R (R Z5599 u96 96) u102 102),Z1286,Z1286⟩,⟨Z2330,(R Z6623 u118 118),Z2330,Z2330⟩,⟨Z3531,Z7354,Z3531,Z3531⟩⟩,⟨⟨(R u106 Z501 106),(R Z4975 u48 48),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1414,(R Z5816 u102 102),Z1414,Z1414⟩,⟨(R u49 Z2545 49),Z6819,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3738,(R Z7683 u118 118),Z3738,Z3738⟩⟩,⟨⟨Z693,(R (R Z5144 u48 48) u96 96),Z693,Z693⟩,⟨Z1789,(R Z6091 u116 116),Z1789,Z1789⟩,⟨(R u63 Z3025 63),Z6973,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4084⟩⟩,⟨⟨⟨Z88,(R Z4616 u102 102),Z88,Z88⟩,⟨Z973,(R (R Z5336 u48 48) u86 86),Z973,Z973⟩,⟨(R u106 Z2110 106),(R Z6440 u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3378,Z7215,Z3378,Z3378⟩⟩,⟨⟨Z300,(R Z4862 u72 72),Z300,Z300⟩,⟨(R u94 Z1326 94),(R Z5703 u48 48),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2377,(R Z6691 u116 116),Z2377,Z2377⟩,⟨Z3614,(R Z7458 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z551 79),Z5016,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1480 94),Z5956,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2656,Z6859,Z2656,Z2656⟩,⟨Z3799,(R (R Z7766 u116 116) u118 118),Z3799,Z3799⟩⟩,⟨⟨(R u94 Z716 94),Z5166,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1826,Z6136,Z1826,Z1826⟩,⟨(R Z3094 u58 58),(R Z7006 u116 116),(R Z3094 u58 58),(R Z3094 u58 58)⟩,Z4184⟩⟩,⟨⟨⟨Z158,(R Z4720 u48 48),Z158,Z158⟩,⟨Z1048,(R (R Z5385 u86 86) u102 102),Z1048,Z1048⟩,⟨(R (R u106 Z2184 106) u108 108),Z6536,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3439,(R Z7252 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4904 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1371,(R Z5742 u96 96),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6728 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3647,Z7593,Z3647,Z3647⟩⟩,⟨⟨Z590,(R Z5052 u48 48),Z590,Z590⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),Z6000,(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨Z2773,(R Z6898 u116 116),Z2773,Z2773⟩,⟨Z3874,(R (R Z7843 u108 108) u116 116),Z3874,Z3874⟩⟩,⟨⟨(R u79 Z746 79),(R Z5225 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,Z6184,Z1885,Z1885⟩,⟨(R u127 Z3162 127),Z7040,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4278 u86 86) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4306 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R Z5237 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1897,Z6199,Z1897,Z1897⟩,⟨Z3175,Z7056,Z3175,Z3175⟩⟩,⟨⟨Z164,(R Z4737 u72 72),Z164,Z164⟩,⟨(R Z1074 u86 86),(R (R Z5404 u48 48) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2212,(R Z6551 u108 108),Z2212,Z2212⟩,⟨Z3456,Z7261,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z434 65),(R Z4912 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R Z5753 u102 102),Z1382,Z1382⟩,⟨(R u49 Z2511 49),(R Z6746 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3661,Z7601,Z3661,Z3661⟩⟩,⟨⟨Z603,(R (R Z5062 u84 84) u96 96),Z603,Z603⟩,⟨(R (R Z1628 u24 24) u30 30),Z6015,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u63 Z2820 63),Z6905,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4476,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5271 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1943,Z6256,Z1943,Z1943⟩,⟨(R u63 Z3238 63),(R Z7115 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4775 u72 72) u84 84) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1242,(R Z5551 u102 102),Z1242,Z1242⟩,⟨(R Z2267 u48 48),(R Z6592 u116 116),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3505,(R Z7305 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R Z485 u42 42),(R Z4938 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1403,(R Z5790 u102 102),Z1403,Z1403⟩,⟨(R u113 Z2533 113),Z6775,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3716,(R Z7655 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z647 79),(R Z5086 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1736 u42 42),Z6064,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u122 Z3002 122),Z6934,(R u122 Z3002 122),(R u122 Z3002 122)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4560,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u86 86),(R Z5302 u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6340 u116 116),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3320,(R Z7183 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z262,(R Z4828 u72 72),Z262,Z262⟩,⟨Z1296,Z5611,Z1296,Z1296⟩,⟨Z2344,Z6660,Z2344,Z2344⟩,⟨Z3564,(R Z7392 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z506,(R Z4987 u48 48),Z506,Z506⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5834 u48 48),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6826 u116 116),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3756,(R Z7739 u118 118),Z3756,Z3756⟩⟩,⟨⟨(R u94 Z703 94),Z5151,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1808,Z6104,Z1808,Z1808⟩,⟨(R u127 Z3051 127),(R Z6980 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4108 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4636 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z984,(R (R Z5363 u86 86) u96 96),Z984,Z984⟩,⟨Z2135,Z6460,Z2135,Z2135⟩,⟨Z3395,(R Z7222 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4870 u72 72) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 Z1331 94),(R Z5715 u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u106 Z2386 106),(R (R Z6704 u116 116) u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3619,(R (R Z7486 u116 116) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z565,(R Z5023 u102 102),Z565,Z565⟩,⟨Z1493,Z5968,Z1493,Z1493⟩,⟨Z2671,(R (R Z6876 u108 108) u118 118),Z2671,Z2671⟩,⟨Z3823,(R (R Z7794 u116 116) u118 118),Z3823,Z3823⟩⟩,⟨⟨(R u15 Z728 15),(R Z5189 u48 48),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1834,(R Z6151 u108 108),Z1834,Z1834⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z7013 u116 116),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩,(R (R Z4218 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4404,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R (R Z5249 u84 84) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),Z6212,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z3200 u30 30) u58 58),Z7097,(R (R Z3200 u30 30) u58 58),(R (R Z3200 u30 30) u58 58)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4747 u48 48) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1095,(R Z5521 u96 96),Z1095,Z1095⟩,⟨(R Z2236 u108 108),(R Z6559 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3464,Z7268,Z3464,Z3464⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4921 u84 84) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1390 u95 95),(R Z5759 u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2517 49),Z6754,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3675,(R Z7621 u118 118),Z3675,Z3675⟩⟩,⟨⟨(R Z613 u108 108),(R Z5067 u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6024 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6912 u108 108),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4508,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5276 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R Z6275 u108 108),Z1977,Z1977⟩,⟨(R u63 Z3245 63),(R Z7135 u118 118),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4783 u72 72) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1260,(R Z5573 u48 48),Z1260,Z1260⟩,⟨Z2317,Z6608,Z2317,Z2317⟩,⟨Z3514,Z7334,Z3514,Z3514⟩⟩,⟨⟨Z491,(R (R Z4943 u86 86) u102 102),Z491,Z491⟩,⟨Z1407,(R Z5795 u102 102),Z1407,Z1407⟩,⟨(R u113 Z2537 113),Z6783,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3725,Z7663,Z3725,Z3725⟩⟩,⟨⟨(R u79 Z658 79),Z5113,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1761 u102 102),Z6072,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u122 (R u106 Z3007 106) 122),Z6942,(R u122 (R u106 Z3007 106) 122),(R u122 (R u106 Z3007 106) 122)⟩,(R (R Z4036 u48 48) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4576 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z939 u23 23),(R (R Z5308 u48 48) u84 84),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z2096,Z6412,Z2096,Z2096⟩,⟨Z3327,Z7190,Z3327,Z3327⟩⟩,⟨⟨Z272,(R (R Z4845 u48 48) u72 72),Z272,Z272⟩,⟨(R u122 Z1318 122),(R Z5643 u48 48),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2356,(R Z6668 u118 118),Z2356,Z2356⟩,⟨Z3575,Z7426,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5003 u96 96) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5859 u48 48),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u49 Z2598 49),(R Z6843 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3771,(R Z7745 u116 116),Z3771,Z3771⟩⟩,⟨⟨Z708,Z5156,Z708,Z708⟩,⟨Z1814,Z6119,Z1814,Z1814⟩,⟨(R u127 Z3062 127),(R Z6996 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4676,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z991 u24 24),(R (R Z5372 u86 86) u96 96),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u122 (R u106 Z2170 106) 122),(R Z6475 u108 108),(R u122 (R u106 Z2170 106) 122),(R u122 (R u106 Z2170 106) 122)⟩,⟨Z3417,Z7232,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z344 79),(R Z4877 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R (R Z5720 u96 96) u102 102),Z1341,Z1341⟩,⟨(R Z2398 u102 102),Z6716,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3635,Z7572,Z3635,Z3635⟩⟩,⟨⟨Z578,(R Z5032 u48 48),Z578,Z578⟩,⟨(R u94 Z1536 94),Z5983,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2706 49),Z6884,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3860,(R (R Z7809 u108 108) u116 116),Z3860,Z3860⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5198 u84 84) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1848,(R Z6159 u116 116),Z1848,Z1848⟩,⟨(R u63 Z3137 63),(R Z7027 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4239 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R (R Z5260 u84 84) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1929,Z6220,Z1929,Z1929⟩,⟨(R u122 (R u94 Z3210 94) 122),(R Z7104 u116 116),(R u122 (R u94 Z3210 94) 122),(R u122 (R u94 Z3210 94) 122)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4758 u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R Z5534 u96 96),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨Z2241,Z6572,Z2241,Z2241⟩,⟨Z3489,Z7279,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z452 65),(R Z4927 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,(R Z5764 u48 48),Z1395,Z1395⟩,⟨(R u113 Z2525 113),Z6760,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3686,(R Z7628 u118 118),Z3686,Z3686⟩⟩,⟨⟨(R Z617 u108 108),(R Z5072 u84 84),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6036,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2953 113),Z6917,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4008 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4524 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z877,(R (R (R Z5281 u48 48) u84 84) u102 102),Z877,Z877⟩,⟨(R Z2002 u40 40),(R Z6284 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3258 127),(R Z7163 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4795 u48 48) u72 72) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,(R Z5587 u96 96),Z1273,Z1273⟩,⟨Z2327,Z6616,Z2327,Z2327⟩,⟨Z3524,(R Z7340 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u106 Z498 106),Z4966,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1411,(R (R Z5807 u48 48) u102 102),Z1411,Z1411⟩,⟨Z2541,(R Z6791 u118 118),Z2541,Z2541⟩,⟨Z3732,(R (R Z7679 u108 108) u116 116),Z3732,Z3732⟩⟩,⟨⟨Z671,(R Z5138 u96 96),Z671,Z671⟩,⟨Z1786,(R Z6084 u108 108),Z1786,Z1786⟩,⟨(R u122 Z3013 122),Z6962,(R u122 Z3013 122),(R u122 Z3013 122)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4604 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z961 87),(R (R Z5329 u86 86) u96 96),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z2105 u42 42),(R Z6431 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3357,(R Z7197 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z4857 u72 72) u96 96),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u122 Z1323 122),(R Z5668 u48 48),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨(R (R Z2370 u42 42) u48 48),(R (R Z6680 u108 108) u116 116),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3593,Z7444,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z544 79),(R Z5012 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1471 u30 30),Z5938,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2636 113),(R Z6853 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3794,(R (R Z7761 u108 108) u118 118),Z3794,Z3794⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z5161 u48 48) u102 102),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1820,Z6131,Z1820,Z1820⟩,⟨Z3088,Z7001,Z3088,Z3088⟩,Z4168⟩⟩,⟨⟨⟨Z139,Z4704,Z139,Z139⟩,⟨Z1031,(R Z5380 u86 86),Z1031,Z1031⟩,⟨(R u106 Z2180 106),(R Z6484 u116 116),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3434,(R Z7236 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4894 u48 48) u72 72),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,(R Z5726 u96 96),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6723,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3642,Z7589,Z3642,Z3642⟩⟩,⟨⟨Z585,(R Z5047 u48 48),Z585,Z585⟩,⟨(R (R u94 Z1549 94) u96 96),Z5995,(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u113 Z2744 113),Z6891,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3864,(R (R Z7815 u116 116) u118 118),Z3864,Z3864⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5207 u84 84) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6172,Z1871,Z1871⟩,⟨(R u127 Z3152 127),(R Z7032 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4272 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4456 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z5266 u84 84) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1933,Z6236,Z1933,Z1933⟩,⟨(R u63 Z3233 63),Z7110,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4768 u72 72) u84 84) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,(R Z5540 u96 96),Z1235,Z1235⟩,⟨Z2262,(R Z6584 u108 108),Z2262,Z2262⟩,⟨Z3496,(R Z7287 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R Z481 u42 42),(R Z4932 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1399,(R Z5775 u48 48),Z1399,Z1399⟩,⟨(R u113 Z2529 113),Z6767,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3701,(R Z7647 u108 108),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5079 u86 86) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1712,Z6051,Z1712,Z1712⟩,⟨(R u122 Z2992 122),Z6924,(R u122 Z2992 122),(R u122 Z2992 122)⟩,(R (R Z4016 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4540 u48 48) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5290 u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z2029 u119 119),Z6312,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u63 Z3271 63),Z7173,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z250,(R Z4818 u72 72),Z250,Z250⟩,⟨Z1287,(R Z5602 u96 96),Z1287,Z1287⟩,⟨Z2331,(R Z6624 u118 118),Z2331,Z2331⟩,⟨Z3533,(R Z7359 u116 116),Z3533,Z3533⟩⟩,⟨⟨Z502,Z4977,Z502,Z502⟩,⟨Z1423,Z5823,Z1423,Z1423⟩,⟨(R u49 Z2547 49),Z6820,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3739,(R (R Z7685 u116 116) u118 118),Z3739,Z3739⟩⟩,⟨⟨(R Z694 u30 30),(R Z5146 u96 96),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1791,(R Z6092 u116 116),Z1791,Z1791⟩,⟨(R u63 Z3037 63),Z6974,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4620 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z974,(R (R Z5341 u86 86) u96 96),Z974,Z974⟩,⟨(R u106 Z2112 106),(R Z6444 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3380,Z7217,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z302 15),(R Z4863 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u122 (R u94 Z1327 94) 122),(R (R Z5708 u96 96) u102 102),(R u122 (R u94 Z1327 94) 122),(R u122 (R u94 Z1327 94) 122)⟩,⟨Z2378,(R Z6692 u116 116),Z2378,Z2378⟩,⟨Z3615,(R Z7459 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z555 79),(R Z5017 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1481 94),Z5959,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2667,(R Z6860 u116 116),Z2667,Z2667⟩,⟨Z3800,(R Z7773 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u94 Z717 94),Z5178,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1827,Z6139,Z1827,Z1827⟩,⟨(R Z3095 u58 58),(R Z7007 u118 118),(R Z3095 u58 58),(R Z3095 u58 58)⟩,Z4188⟩⟩,⟨⟨⟨Z159,Z4732,Z159,Z159⟩,⟨(R Z1049 u23 23),(R (R (R Z5386 u48 48) u86 86) u102 102),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2189,Z6539,Z2189,Z2189⟩,⟨Z3451,Z7253,Z3451,Z3451⟩⟩,⟨⟨Z406,(R Z4905 u86 86),Z406,Z406⟩,⟨Z1375,(R (R Z5743 u48 48) u96 96),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6729 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3649,(R Z7594 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z593,(R Z5053 u48 48),Z593,Z593⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6007,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2774 u56 56),(R Z6899 u118 118),(R Z2774 u56 56),(R Z2774 u56 56)⟩,⟨Z3875,(R (R Z7844 u108 108) u118 118),Z3875,Z3875⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5226 u84 84) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1892,Z6187,Z1892,Z1892⟩,⟨(R u127 Z3163 127),Z7041,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4282 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4384,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R (R Z5238 u84 84) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,Z6200,Z1911,Z1911⟩,⟨Z3177,Z7070,Z3177,Z3177⟩⟩,⟨⟨Z165,(R (R Z4740 u72 72) u96 96),Z165,Z165⟩,⟨Z1082,(R (R Z5413 u48 48) u86 86),Z1082,Z1082⟩,⟨Z2214,(R Z6552 u108 108),Z2214,Z2214⟩,⟨Z3458,(R Z7262 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z437 65),Z4915,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1383,(R Z5755 u102 102),Z1383,Z1383⟩,⟨(R u49 Z2514 49),Z6748,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3665,Z7606,Z3665,Z3665⟩⟩,⟨⟨Z605,(R Z5063 u84 84),Z605,Z605⟩,⟨(R Z1629 u30 30),Z6016,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2912,Z6907,Z2912,Z2912⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4482,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5272 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1944,Z6260,Z1944,Z1944⟩,⟨(R u63 Z3239 63),(R Z7116 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4779 u72 72) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1247,(R (R Z5555 u48 48) u102 102),Z1247,Z1247⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6595 u118 118),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3506,Z7322,Z3506,Z3506⟩⟩,⟨⟨Z486,(R Z4939 u86 86),Z486,Z486⟩,⟨Z1404,(R Z5791 u102 102),Z1404,Z1404⟩,⟨(R u113 Z2534 113),(R Z6776 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3719,(R Z7657 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z648 79),(R Z5087 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1737 u42 42),Z6067,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u122 (R u106 Z3003 106) 122),Z6936,(R u122 (R u106 Z3003 106) 122),(R u122 (R u106 Z3003 106) 122)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4568,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R (R Z5303 u48 48) u84 84),Z917,Z917⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z6344 u118 118),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨Z3324,Z7184,Z3324,Z3324⟩⟩,⟨⟨Z263,(R (R Z4834 u48 48) u72 72),Z263,Z263⟩,⟨Z1302,Z5615,Z1302,Z1302⟩,⟨Z2345,(R Z6663 u116 116),Z2345,Z2345⟩,⟨Z3566,(R (R Z7395 u116 116) u118 118),Z3566,Z3566⟩⟩,⟨⟨Z512,Z4989,Z512,Z512⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5853 u48 48),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2577 113),(R Z6827 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3763,Z7742,Z3763,Z3763⟩⟩,⟨⟨Z704,Z5152,Z704,Z704⟩,⟨Z1809,Z6107,Z1809,Z1809⟩,⟨(R u127 Z3056 127),Z6992,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4642,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,(R (R (R Z5364 u86 86) u96 96) u102 102),Z985,Z985⟩,⟨(R u106 Z2167 106),Z6463,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3397,Z7228,Z3397,Z3397⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z4871 u72 72) u102 102),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u122 (R u94 Z1332 94) 122),(R Z5716 u96 96),(R u122 (R u94 Z1332 94) 122),(R u122 (R u94 Z1332 94) 122)⟩,⟨(R u106 Z2387 106),Z6713,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3620,Z7568,Z3620,Z3620⟩⟩,⟨⟨Z567,(R (R Z5025 u48 48) u102 102),Z567,Z567⟩,⟨(R Z1499 u95 95),Z5972,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2672 u56 56),(R Z6878 u116 116),(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3830,(R Z7805 u116 116),Z3830,Z3830⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5194 u84 84) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1838,(R Z6152 u108 108),Z1838,Z1838⟩,⟨Z3124,(R Z7014 u118 118),Z3124,Z3124⟩,(R Z4232 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4408 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R (R Z5254 u48 48) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),(R Z6215 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z3201 u30 30),Z7098,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4751 u72 72) u84 84),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5528 u48 48),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z2237 u108 108),(R Z6560 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3465,(R Z7269 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z447 65),(R Z4923 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1392 u95 95),(R Z5760 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2518 49),Z6755,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3677,(R Z7623 u108 108),Z3677,Z3677⟩⟩,⟨⟨(R Z614 u108 108),(R Z5068 u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6031,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6913,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R (R Z3982 u72 72) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4516 u96 96),Z35,Z35⟩,⟨Z864,(R (R Z5277 u84 84) u102 102),Z864,Z864⟩,⟨Z1990,(R Z6276 u108 108),Z1990,Z1990⟩,⟨(R u63 Z3247 63),Z7148,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4789 u72 72) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1262,(R Z5577 u48 48),Z1262,Z1262⟩,⟨Z2318,(R Z6611 u108 108),Z2318,Z2318⟩,⟨Z3515,Z7335,Z3515,Z3515⟩⟩,⟨⟨(R u106 Z492 106),(R Z4946 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1408,(R Z5802 u102 102),Z1408,Z1408⟩,⟨(R u113 Z2538 113),Z6784,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3726,(R Z7664 u116 116),Z3726,Z3726⟩⟩,⟨⟨(R u79 Z659 79),(R Z5116 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,Z6079,Z1765,Z1765⟩,⟨(R u122 (R u106 Z3008 106) 122),(R Z6943 u116 116),(R u122 (R u106 Z3008 106) 122),(R u122 (R u106 Z3008 106) 122)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4584,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u23 23),(R (R Z5309 u48 48) u84 84),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2099,Z6416,Z2099,Z2099⟩,⟨Z3328,Z7192,Z3328,Z3328⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4849 u72 72) u96 96),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u94 Z1320 94),(R Z5648 u48 48),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2357,(R Z6675 u108 108),Z2357,Z2357⟩,⟨Z3578,(R Z7429 u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z531 15),(R Z5006 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,(R Z5864 u48 48),Z1447,Z1447⟩,⟨(R u49 Z2610 49),(R Z6845 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3773,(R Z7746 u118 118),Z3773,Z3773⟩⟩,⟨⟨(R u94 Z709 94),(R Z5157 u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1815,Z6120,Z1815,Z1815⟩,⟨(R u127 Z3063 127),Z6997,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4680 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z995 u24 24),(R (R Z5373 u86 86) u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2171 106),(R Z6476 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3418,(R Z7233 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R Z4879 u48 48) u72 72),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1343,(R (R (R Z5721 u48 48) u96 96) u102 102),Z1343,Z1343⟩,⟨Z2401,Z6719,Z2401,Z2401⟩,⟨Z3637,(R Z7573 u108 108),Z3637,Z3637⟩⟩,⟨⟨Z579,Z5035,Z579,Z579⟩,⟨(R u94 Z1545 94),Z5984,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2707 49),Z6886,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3861,(R (R Z7810 u108 108) u118 118),Z3861,Z3861⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z1851 104),(R Z6160 u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z3139 63),(R (R Z7028 u108 108) u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R (R Z4240 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4436 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z785 79),(R (R Z5262 u84 84) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1930,(R Z6223 u116 116),Z1930,Z1930⟩,⟨(R u94 Z3213 94),(R Z7105 u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4759 u72 72) u102 102),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u88 (R u87 Z1158 87) 88),(R Z5536 u96 96),(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨Z2250,Z6579,Z2250,Z2250⟩,⟨Z3491,(R Z7283 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z455,(R (R Z4928 u84 84) u102 102),Z455,Z455⟩,⟨Z1396,Z5766,Z1396,Z1396⟩,⟨(R u113 Z2526 113),(R Z6761 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3688,Z7643,Z3688,Z3688⟩⟩,⟨⟨Z618,(R Z5075 u86 86),Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6039,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2955 113),Z6919,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4010 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4536 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z887,(R (R Z5283 u84 84) u102 102),Z887,Z887⟩,⟨(R u104 Z2004 104),(R Z6288 u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128),(R (R Z7165 u108 108) u118 118),(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128),(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128)⟩⟩,⟨⟨Z244,(R (R Z4797 u72 72) u86 86),Z244,Z244⟩,⟨Z1283,(R Z5594 u48 48),Z1283,Z1283⟩,⟨Z2328,(R Z6619 u116 116),Z2328,Z2328⟩,⟨Z3525,(R Z7341 u118 118),Z3525,Z3525⟩⟩,⟨⟨Z499,(R Z4968 u96 96),Z499,Z499⟩,⟨Z1412,(R (R Z5812 u48 48) u102 102),Z1412,Z1412⟩,⟨(R u49 Z2542 49),Z6808,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3733,(R (R Z7680 u108 108) u118 118),Z3733,Z3733⟩⟩,⟨⟨Z689,(R (R Z5139 u96 96) u102 102),Z689,Z689⟩,⟨Z1787,Z6087,Z1787,Z1787⟩,⟨Z3018,Z6965,Z3018,Z3018⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4606 u48 48) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R (R Z5331 u86 86) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2107 u42 42),(R Z6432 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3359,Z7198,Z3359,Z3359⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4859 u72 72) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u122 Z1324 122),(R (R Z5676 u48 48) u102 102),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨(R (R Z2371 u42 42) u48 48),(R (R Z6683 u108 108) u118 118),(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨Z3594,(R Z7450 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z545 79),Z5013,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1478 94),(R Z5942 u116 116),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z6854 u118 118),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,⟨Z3795,(R Z7763 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R u94 Z714 94),(R Z5163 u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1821,Z6132,Z1821,Z1821⟩,⟨Z3091,Z7003,Z3091,Z3091⟩,Z4172⟩⟩,⟨⟨⟨Z141,Z4708,Z141,Z141⟩,⟨Z1032,(R (R Z5382 u86 86) u102 102),Z1032,Z1032⟩,⟨(R u122 (R u106 Z2181 106) 122),(R Z6488 u118 118),(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,⟨Z3436,Z7248,Z3436,Z3436⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4899 u48 48) u72 72),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1369,(R (R Z5728 u48 48) u96 96),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6726 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3644,Z7591,Z3644,Z3644⟩⟩,⟨⟨Z586,Z5049,Z586,Z586⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),Z5996,(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2745 113),Z6893,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3866,(R Z7837 u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u79 Z743 79),(R Z5222 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,Z6176,Z1873,Z1873⟩,⟨(R u127 Z3153 127),(R (R Z7034 u116 116) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4274 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4464,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5267 u84 84) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1934,Z6244,Z1934,Z1934⟩,⟨(R u63 Z3234 63),Z7112,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4771 u72 72) u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1236,(R Z5541 u96 96),Z1236,Z1236⟩,⟨(R (R Z2263 u42 42) u48 48),Z6587,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3498,(R Z7288 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4933 u48 48) u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1400,(R Z5779 u48 48),Z1400,Z1400⟩,⟨(R u113 Z2530 113),Z6769,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3703,Z7648,Z3703,Z3703⟩⟩,⟨⟨(R u15 Z634 15),(R Z5080 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1733 u42 42),Z6052,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u122 (R u106 Z2994 106) 122),(R Z6927 u108 108),(R u122 (R u106 Z2994 106) 122),(R u122 (R u106 Z2994 106) 122)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4552 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z5291 u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u104 Z2061 104),Z6316,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3317,Z7176,Z3317,Z3317⟩⟩,⟨⟨Z259,(R (R Z4822 u48 48) u72 72),Z259,Z259⟩,⟨Z1288,(R (R Z5604 u48 48) u96 96),Z1288,Z1288⟩,⟨Z2341,(R Z6655 u108 108),Z2341,Z2341⟩,⟨Z3553,(R Z7360 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u106 Z503 106),(R Z4980 u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1424,(R Z5824 u48 48),Z1424,Z1424⟩,⟨(R u49 Z2548 49),Z6821,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3741,Z7733,Z3741,Z3741⟩⟩,⟨⟨(R Z695 u30 30),(R Z5147 u96 96),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1796,(R Z6095 u118 118),Z1796,Z1796⟩,⟨(R u127 Z3045 127),(R Z6977 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4088 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4628,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z978,(R (R Z5348 u48 48) u86 86),Z978,Z978⟩,⟨(R u106 Z2113 106),Z6455,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3392,Z7218,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4864 u48 48) u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1328,(R Z5709 u96 96),Z1328,Z1328⟩,⟨(R u106 Z2380 106),(R Z6695 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3616,(R Z7465 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z556 79),Z5019,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1482 94),Z5960,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2668 u56 56),(R Z6861 u118 118),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3810,(R Z7774 u118 118),Z3810,Z3810⟩⟩,⟨⟨Z719,(R Z5179 u48 48),Z719,Z719⟩,⟨Z1828,Z6140,Z1828,Z1828⟩,⟨Z3096,Z7010,Z3096,Z3096⟩,(R (R Z4190 u84 84) u86 86)⟩⟩,⟨⟨⟨Z160,(R Z4733 u72 72),Z160,Z160⟩,⟨(R u87 Z1063 87),(R (R Z5388 u86 86) u102 102),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2191,Z6540,Z2191,Z2191⟩,⟨Z3452,(R Z7254 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z414 1),Z4908,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,(R Z5746 u96 96),Z1376,Z1376⟩,⟨(R u104 Z2495 104),Z6731,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3651,(R Z7595 u118 118),Z3651,Z3651⟩⟩,⟨⟨Z594,(R (R Z5057 u84 84) u86 86),Z594,Z594⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6008,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2775 u56 56),Z6901,(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3876,(R (R (R Z7846 u108 108) u116 116) u118 118),Z3876,Z3876⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5231 u48 48) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1893,Z6188,Z1893,Z1893⟩,⟨(R u127 Z3164 127),Z7043,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4290 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4388 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z5243 u48 48) u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1912,Z6204,Z1912,Z1912⟩,⟨(R Z3198 u58 58),(R Z7080 u118 118),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z176,(R Z4741 u72 72),Z176,Z176⟩,⟨Z1083,(R (R Z5414 u48 48) u86 86),Z1083,Z1083⟩,⟨Z2229,Z6555,Z2229,Z2229⟩,⟨Z3460,(R Z7263 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z440 65),(R Z4917 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1388 u95 95),(R Z5756 u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2515 49),Z6749,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3666,Z7608,Z3666,Z3666⟩⟩,⟨⟨Z608,(R (R Z5064 u84 84) u102 102),Z608,Z608⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6019 u116 116),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2932 49),Z6908,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4492,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5273 u48 48) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1948 u40 40),Z6264,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z3241 63),Z7129,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4780 u48 48) u72 72) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1248,(R Z5557 u102 102),Z1248,Z1248⟩,⟨Z2295,(R Z6596 u118 118),Z2295,Z2295⟩,⟨Z3510,(R Z7330 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z488,(R (R Z4941 u86 86) u96 96),Z488,Z488⟩,⟨Z1405,(R (R Z5792 u48 48) u102 102),Z1405,Z1405⟩,⟨(R u113 Z2535 113),(R Z6777 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3722,(R Z7658 u118 118),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z656 79),(R Z5104 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1752 106),Z6068,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u122 (R u106 Z3005 106) 122),Z6937,(R u122 (R u106 Z3005 106) 122),(R u122 (R u106 Z3005 106) 122)⟩,(R (R Z4034 u48 48) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z925,(R Z5305 u84 84),Z925,Z925⟩,⟨Z2083,Z6404,Z2083,Z2083⟩,⟨Z3325,(R Z7185 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z267,(R Z4836 u72 72),Z267,Z267⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5621 u48 48) u102 102),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2347,(R Z6664 u116 116),Z2347,Z2347⟩,⟨Z3572,Z7413,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z518 15),Z4992,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1443 u96 96),Z5855,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2594,Z6839,Z2594,Z2594⟩,⟨Z3765,(R Z7743 u108 108),Z3765,Z3765⟩⟩,⟨⟨(R u94 Z705 94),(R Z5153 u48 48),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1812,Z6108,Z1812,Z1812⟩,⟨(R u127 Z3057 127),Z6993,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4644,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,(R (R (R Z5369 u48 48) u86 86) u96 96),Z986,Z986⟩,⟨(R u122 (R u106 Z2168 106) 122),Z6464,(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,⟨Z3412,Z7229,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4872 u48 48) u72 72) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u122 (R u94 Z1333 94) 122),(R (R Z5717 u96 96) u102 102),(R u122 (R u94 Z1333 94) 122),(R u122 (R u94 Z1333 94) 122)⟩,⟨Z2390,Z6714,Z2390,Z2390⟩,⟨Z3632,Z7569,Z3632,Z3632⟩⟩,⟨⟨Z569,(R Z5027 u102 102),Z569,Z569⟩,⟨(R u94 Z1532 94),Z5979,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2673 u56 56),(R Z6879 u118 118),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3854,(R Z7806 u118 118),Z3854,Z3854⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5195 u84 84) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1843 u40 40),Z6155,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u63 Z3127 63),(R Z7024 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4234 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4420,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R (R Z5258 u84 84) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1922 u102 102),(R Z6216 u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z3202 u30 30) u58 58),Z7101,(R (R Z3202 u30 30) u58 58),(R (R Z3202 u30 30) u58 58)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4752 u72 72) u86 86),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5532 u96 96),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2238 u108 108),(R Z6563 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3467,(R Z7270 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z449 65),(R Z4924 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1393 u95 95),Z5762,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2522 49),Z6756,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3680,(R (R Z7624 u108 108) u116 116),Z3680,Z3680⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z5069 u48 48) u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6032,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6914 u116 116),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,(R (R Z3986 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4520 u96 96) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z875,(R (R Z5279 u84 84) u102 102),Z875,Z875⟩,⟨(R Z1999 u40 40),Z6280,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3253 127),(R Z7149 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4790 u72 72) u86 86) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1264,(R Z5582 u48 48),Z1264,Z1264⟩,⟨Z2319,(R Z6612 u108 108),Z2319,Z2319⟩,⟨Z3517,(R Z7338 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z496,(R (R Z4948 u48 48) u86 86),Z496,Z496⟩,⟨Z1409,(R (R Z5803 u48 48) u102 102),Z1409,Z1409⟩,⟨(R u113 Z2539 113),Z6785,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3729,(R Z7665 u118 118),Z3729,Z3729⟩⟩,⟨⟨(R u79 Z660 79),(R Z5118 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1770,Z6080,Z1770,Z1770⟩,⟨(R u122 (R u106 Z3010 106) 122),Z6959,(R u122 (R u106 Z3010 106) 122),(R u122 (R u106 Z3010 106) 122)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4592 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,(R Z5312 u84 84),Z941,Z941⟩,⟨Z2102,Z6420,Z2102,Z2102⟩,⟨Z3351,Z7193,Z3351,Z3351⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z4850 u72 72) u96 96) u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u122 (R u94 Z1321 94) 122),(R Z5649 u48 48),(R u122 (R u94 Z1321 94) 122),(R u122 (R u94 Z1321 94) 122)⟩,⟨Z2358,(R Z6676 u108 108),Z2358,Z2358⟩,⟨Z3589,Z7430,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5008 u48 48) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1464,(R Z5865 u48 48),Z1464,Z1464⟩,⟨(R u113 Z2634 113),(R Z6846 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3774,(R Z7757 u118 118),Z3774,Z3774⟩⟩,⟨⟨Z710,(R Z5159 u102 102),Z710,Z710⟩,⟨Z1817,Z6123,Z1817,Z1817⟩,⟨Z3068,(R Z6998 u116 116),Z3068,Z3068⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4692,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z996 u24 24),(R Z5376 u86 86),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u122 (R u106 Z2172 106) 122),Z6480,(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨Z3420,Z7234,Z3420,Z3420⟩⟩,⟨⟨(R Z374 u24 24),(R Z4889 u72 72),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1344,(R (R Z5723 u96 96) u102 102),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6721,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3639,(R Z7576 u118 118),Z3639,Z3639⟩⟩,⟨⟨Z580,Z5042,Z580,Z580⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z5991,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u49 Z2719 49),Z6888,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3862,(R Z7812 u116 116),Z3862,Z3862⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5204 u48 48) u84 84) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1857 104),(R Z6163 u118 118),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z3140 63),(R (R Z7029 u108 108) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4250 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4438,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),(R (R Z5263 u84 84) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1931,(R Z6224 u116 116),Z1931,Z1931⟩,⟨(R u122 (R u94 Z3222 94) 122),Z7108,(R u122 (R u94 Z3222 94) 122),(R u122 (R u94 Z3222 94) 122)⟩⟩,⟨⟨Z194,(R (R Z4764 u48 48) u72 72),Z194,Z194⟩,⟨(R u88 (R u87 Z1161 87) 88),(R Z5537 u96 96),(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨Z2251,Z6580,Z2251,Z2251⟩,⟨Z3493,(R (R Z7284 u108 108) u116 116),Z3493,Z3493⟩⟩,⟨⟨Z459,(R Z4929 u84 84),Z459,Z459⟩,⟨Z1397,Z5767,Z1397,Z1397⟩,⟨(R u113 Z2527 113),(R Z6762 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3697,Z7644,Z3697,Z3697⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5077 u86 86) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6040,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2956 113),Z6920,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4538 u48 48) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z888,(R (R Z5284 u84 84) u102 102),Z888,Z888⟩,⟨(R u104 Z2007 104),Z6304,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3265 63),(R Z7167 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z247,(R (R Z4815 u72 72) u96 96),Z247,Z247⟩,⟨Z1285,(R Z5598 u96 96),Z1285,Z1285⟩,⟨Z2329,(R Z6620 u116 116),Z2329,Z2329⟩,⟨Z3528,Z7353,Z3528,Z3528⟩⟩,⟨⟨(R u106 Z500 106),Z4969,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1413,(R (R Z5813 u48 48) u102 102),Z1413,Z1413⟩,⟨(R u49 Z2544 49),Z6814,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3735,(R Z7682 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R Z692 u30 30),(R Z5143 u96 96),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1788,Z6088,Z1788,Z1788⟩,⟨(R u63 Z3024 63),Z6972,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4072⟩⟩,⟨⟨⟨Z87,(R (R Z4608 u48 48) u102 102),Z87,Z87⟩,⟨Z972,(R Z5332 u86 86),Z972,Z972⟩,⟨(R Z2108 u42 42),Z6436,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3372,(R Z7199 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4860 u72 72),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u94 Z1325 94),(R Z5694 u48 48),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u106 Z2375 106),(R (R Z6684 u108 108) u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3613,(R Z7451 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z550 79),Z5015,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1479 94),Z5955,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2655,(R Z6858 u108 108),Z2655,Z2655⟩,⟨Z3797,(R Z7764 u118 118),Z3797,Z3797⟩⟩,⟨⟨Z715,(R Z5164 u102 102),Z715,Z715⟩,⟨Z1822,Z6135,Z1822,Z1822⟩,⟨(R Z3093 u58 58),(R Z7004 u108 108),(R Z3093 u58 58),(R Z3093 u58 58)⟩,(R Z4176 u48 48)⟩⟩,⟨⟨⟨Z148,(R Z4716 u48 48),Z148,Z148⟩,⟨(R Z1046 u23 23),(R (R Z5384 u86 86) u102 102),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u122 (R u106 Z2182 106) 122),Z6535,(R u122 (R u106 Z2182 106) 122),(R u122 (R u106 Z2182 106) 122)⟩,⟨Z3437,Z7249,Z3437,Z3437⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4900 u48 48) u72 72),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1370,(R (R Z5739 u48 48) u96 96),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6727,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3645,(R Z7592 u108 108),Z3645,Z3645⟩⟩,⟨⟨Z588,Z5050,Z588,Z588⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5999,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R (R Z2750 u118 118) u119 119),(R Z6896 u108 108),(R (R Z2750 u118 118) u119 119),(R (R Z2750 u118 118) u119 119)⟩,⟨Z3868,(R (R Z7840 u116 116) u118 118),Z3868,Z3868⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5224 u84 84) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1874,Z6183,Z1874,Z1874⟩,⟨(R u127 Z3154 127),Z7038,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4276 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4468,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5268 u84 84) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1941,Z6248,Z1941,Z1941⟩,⟨(R u63 Z3235 63),(R Z7113 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z4773 u72 72) u84 84) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1239,(R Z5547 u48 48),Z1239,Z1239⟩,⟨(R (R Z2264 u42 42) u48 48),Z6588,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3500,(R (R Z7290 u116 116) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R Z483 u42 42),(R Z4935 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1401,(R Z5784 u48 48),Z1401,Z1401⟩,⟨(R u113 Z2531 113),Z6771,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3704,(R Z7649 u116 116),Z3704,Z3704⟩⟩,⟨⟨(R u79 Z645 79),(R Z5082 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1734 u42 42),Z6056,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u122 Z2995 122),(R Z6929 u116 116),(R u122 Z2995 122),(R u122 Z2995 122)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4554 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5299 u48 48) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6332 u108 108),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3318,Z7178,Z3318,Z3318⟩⟩,⟨⟨Z260,(R Z4824 u72 72),Z260,Z260⟩,⟨Z1290,(R Z5606 u96 96),Z1290,Z1290⟩,⟨Z2342,(R Z6656 u108 108),Z2342,Z2342⟩,⟨Z3560,(R Z7367 u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u106 Z504 106),Z4981,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1430,Z5827,Z1430,Z1430⟩,⟨(R u49 Z2551 49),(R Z6824 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3742,(R Z7736 u108 108),Z3742,Z3742⟩⟩,⟨⟨(R Z697 u30 30),(R Z5148 u102 102),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1797,(R Z6096 u118 118),Z1797,Z1797⟩,⟨(R u127 Z3049 127),Z6978,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4630,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,(R Z5350 u86 86),Z979,Z979⟩,⟨(R u106 Z2115 106),Z6456,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3393,Z7219,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z309 15),(R Z4866 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u122 Z1329 122),(R Z5712 u96 96),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨(R u106 Z2381 106),(R Z6696 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3617,(R (R Z7481 u108 108) u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z557 79),Z5020,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1483 94),Z5963,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2669 u56 56),(R Z6869 u108 108),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3813,(R (R Z7788 u108 108) u116 116),Z3813,Z3813⟩⟩,⟨⟨(R u15 Z726 15),(R Z5183 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1832,Z6147,Z1832,Z1832⟩,⟨(R Z3097 u58 58),(R Z7011 u108 108),(R Z3097 u58 58),(R Z3097 u58 58)⟩,(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨Z161,(R (R Z4734 u72 72) u84 84),Z161,Z161⟩,⟨(R u87 Z1064 87),(R (R Z5389 u86 86) u102 102),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2193,Z6547,Z2193,Z2193⟩,⟨Z3454,(R Z7255 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z415 1),(R Z4910 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1377,(R (R Z5748 u48 48) u96 96),Z1377,Z1377⟩,⟨(R (R Z2503 u108 108) u128 128),Z6736,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3654,Z7597,Z3654,Z3654⟩⟩,⟨⟨Z599,(R Z5059 u84 84),Z599,Z599⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6011 u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2776 u56 56),Z6902,(R Z2776 u56 56),(R Z2776 u56 56)⟩,⟨Z3877,(R (R Z7849 u116 116) u118 118),Z3877,Z3877⟩⟩,⟨⟨(R u79 Z750 79),(R Z5233 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1894,Z6195,Z1894,Z1894⟩,⟨(R u127 Z3165 127),(R Z7048 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4298 u48 48) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28296 ok28296)
