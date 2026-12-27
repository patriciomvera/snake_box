import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s31658 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457321) (lf 7748524305053594992660) (lf 90117)) (node (lf 26940786663461) (lf 1135014321366990912) (lf 26940786663461) (lf 26940786663461)) (node (lf 100948774286038799349235726) (lf 9297978760649094119464) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250187) (lf 860290893927120932) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3490139) (lf 8707773020082839044132) (lf 13624254603)) (node (lf 7583703087) (lf 6862945479326081286160) (lf 7583703087) (lf 7583703087)) (node (lf 134704738771141) (lf 9150512897748741242926) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 129749620613168) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408773) (lf 837748700024881168) (lf 891816085010481200) (lf 14295408773)) (node (lf 2040001) (lf 837761893560287256) (lf 2040001) (lf 2040001)) (node (lf 120410684874907) (lf 9298113881832055013440) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615723) (lf 972892981051457618) (lf 8389615723) (lf 8389615723))) (node (node (lf 1319055) (lf 1080971124227833896) (lf 1098986069003206724) (lf 1319055)) (node (lf 1614019) (lf 7600815248872875294748) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 118760074371160) (lf 7315693637) (lf 7315693637)) (node (lf 9445859000902036996286) (lf 7748434228663000907788) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3359035) (lf 747687701318516772) (lf 1335443)) (node (lf 3959775243) (lf 1117009268907638868) (lf 3959775243) (lf 3959775243)) (node (lf 53331750412305) (lf 9298023796645367906344) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 1004421475165995044) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3441003) (lf 972868784883105830) (lf 1171471)) (node (lf 1466419) (lf 9150368766067990708240) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 9150593962542034059310) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114405) (lf 882808887433527356) (lf 16712114405) (lf 16712114405))) (node (node (lf 1261056275853262868) (lf 95668450738200) (lf 972888576092618800) (lf 1261056275853262868)) (node (lf 102816351084699) (lf 1080959575597105176) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266031145116) (lf 7896161339924160348238) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 2072701) (lf 1062977070374420584) (lf 2072701) (lf 2072701))) (node (node (lf 4362346525) (lf 1008901980485607470) (lf 9002983994349209714758) (lf 4362346525)) (node (lf 963883583311200390) (lf 9297942725255005323292) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892455) (lf 1004410478438940684) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 9002893890470824935436) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 882795691481890852) (lf 13221601413)) (node (lf 2885984269) (lf 1117012562409111619) (lf 2885984269) (lf 2885984269)) (node (lf 118211795902611) (lf 9150566937645734903848) (lf 118211795902611) (lf 118211795902611)) (node (lf 1974385) (lf 1062954526560845862) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398541) (lf 3408249) (lf 891806189405732906) (lf 44533509398541)) (node (lf 1466533) (lf 9298023783451228373008) (lf 1466533) (lf 1466533)) (node (lf 8120901719) (lf 8855392018564662329398) (lf 8120901719) (lf 8120901719)) (node (lf 16577880279) (lf 1044942872669577284) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 138546786885656) (lf 882803388868755506) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 954876376337989656) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248821465) (lf 8043744303011894837332) (lf 17248821465) (lf 17248821465)) (node (lf 17249050869) (lf 6936714439023520940044) (lf 17249050869) (lf 17249050869))) (node (node (lf 319523) (lf 1135007172595253302) (lf 319523) (lf 319523)) (node (lf 1477237858288402502) (lf 9298023790048298139676) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 8121032807) (lf 860280997248581652) (lf 8121032807) (lf 8121032807)) (node (lf 3457297) (lf 7231862348601457147924) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11342585989) (lf 3244369) (lf 7969840206738331500580) (lf 11342585989)) (node (lf 26941189349415) (lf 819734300642705424) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 7600896323561772761134) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753663541484) (lf 1062954526829281322) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161191059) (lf 3408255) (lf 8707746001783609655338) (lf 14161191059)) (node (lf 1499191) (lf 8855446040869469945872) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 8265105217603160948794) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130805) (lf 1062958370959122502) (lf 16712130805) (lf 16712130805))) (node (node (lf 12684861589) (lf 1008895937198424092) (lf 1098981670956695612) (lf 12684861589)) (node (lf 1581247) (lf 1117010363385823256) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 9298167937122211463254) (lf 1990887) (lf 1990887)) (node (lf 909407) (lf 7305676342096147333132) (lf 909407) (lf 909407))) (node (node (lf 56628540153895) (lf 963877535526600768) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663173) (lf 6862972514117985091624) (lf 1663173) (lf 1663173)) (node (lf 1080992019110461608) (lf 972858889748545556) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490077) (lf 1062930883168043028) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 972858889278717972) (lf 1106053)) (node (lf 1333122667058085924) (lf 1008919577168183374) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 113813078204559) (lf 8043618178033072422952) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 882795693293994020) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3408225) (lf 1062939679261327396) (lf 13624369291)) (node (lf 35737416622097) (lf 8264898028930557345808) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295802005) (lf 8855392014166615818286) (lf 14295802005) (lf 14295802005)) (node (lf 68727597867123) (lf 882810542271004722) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1677910023) (lf 927831143100301328) (lf 1062952873400696880) (lf 1677910023)) (node (lf 1531963) (lf 981877083783626776) (lf 1531963) (lf 1531963)) (node (lf 14698586269) (lf 9150548936441364922432) (lf 14698586269) (lf 14698586269)) (node (lf 8255266875) (lf 1044957723190165586) (lf 8255266875) (lf 8255266875))) (node (node (lf 1269903) (lf 878301994572759086) (lf 8560262135479863541828) (lf 1269903)) (node (lf 1613893) (lf 8855193845887406506012) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 666609717040283660) (lf 6778560549) (lf 6778560549)) (node (lf 8658067553) (lf 7453331359479384997900) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 8707610890496253411364) (lf 1409392645)) (node (lf 129205167055019) (lf 1008923977362178134) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965201) (lf 8855364989270316662824) (lf 7583965201) (lf 7583965201)) (node (lf 7449927759) (lf 1062954526426628132) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301723143) (lf 3375473) (lf 8707709970787567370278) (lf 5301723143)) (node (lf 11289920813158002606098) (lf 8264961079325340647440) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798002144061571270) (lf 9298276001523035996206) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547861) (lf 1044957721713770556) (lf 16443547861) (lf 16443547861))) (node (node (lf 3959660571) (lf 107215269134360) (lf 127550328799280) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 1080963973643681816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 8043744299713359953998) (lf 778327) (lf 778327)) (node (lf 14020102025499227619436) (lf 1099008064269221996) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6509830169) (lf 1116988376039227438) (lf 1098993765584617552) (lf 6509830169)) (node (lf 5436399685) (lf 7822257242551085383708) (lf 5436399685) (lf 5436399685)) (node (lf 6912794663) (lf 122604942393356) (lf 6912794663) (lf 6912794663)) (node (lf 17248952513) (lf 972854491232206860) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617368583) (lf 3457353) (lf 945846087204601892) (lf 2617368583)) (node (lf 7315218445) (lf 1080987068958376032) (lf 7315218445) (lf 7315218445)) (node (lf 133605092909203) (lf 9298167911833444024360) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129454063665) (lf 860285396771553322) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956877) (lf 3506553) (lf 1062942977795948586) (lf 9731956877)) (node (lf 12013838485) (lf 9150512881256066826256) (lf 12013838485) (lf 12013838485)) (node (lf 66526963769429) (lf 9150566945342316298294) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577650871) (lf 1062972120760156228) (lf 16577650871) (lf 16577650871))) (node (node (lf 85835946946058649289785356) (lf 756694358065217564) (lf 1098976173398556722) (lf 85835946946058649289785356)) (node (lf 139101174472891) (lf 1080977167783411736) (lf 139101174472891) (lf 139101174472891)) (node (lf 843877) (lf 8855419056655101018196) (lf 843877) (lf 843877)) (node (lf 16980549869) (lf 7748371178268217606156) (lf 16980549869) (lf 16980549869))) (node (node (lf 1400995) (lf 927848738104918074) (lf 1400995) (lf 1400995)) (node (lf 12175328519692063694914) (lf 8265096193911231774748) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528037642281) (lf 882786897200971796) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293461) (lf 9002749779680795328532) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11275387012) (lf 3227987) (lf 7305793448880598712356) (lf 11275387012)) (node (lf 91277957943849737030778894) (lf 1080943082922508304) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135043605) (lf 9297996778346138517550) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 122608163455024) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161240211) (lf 95668450910254) (lf 1062942977796210730) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 9298239956233342550032) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354476007638) (lf 9298167921729048674362) (lf 136354476007638) (lf 136354476007638)) (node (lf 141303956283625) (lf 122609103142986) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 270359) (lf 1116982328255512604) (lf 891820483728162884) (lf 270359)) (node (lf 1581121) (lf 1117012562409111576) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 9298167939321234718810) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 8707628891700623392780) (lf 2105583) (lf 2105583))) (node (node (lf 88859811084653856798556166) (lf 1008911880586788928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663117) (lf 7895990182247599030312) (lf 1663117) (lf 1663117)) (node (lf 1925227) (lf 1062930883168428052) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 9002812830075578630164) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3195187) (lf 7969939277134040809492) (lf 1597573)) (node (lf 1384615) (lf 1117005970372755534) (lf 1384615) (lf 1384615)) (node (lf 999912930287337614) (lf 9297996775047603634216) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104396091627) (lf 1004411579561197604) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140957189) (lf 3514795) (lf 8560262117887677497380) (lf 1140957189)) (node (lf 3288670225) (lf 6715398548333900709904) (lf 3288670225) (lf 3288670225)) (node (lf 48934106587207) (lf 8265105211006091182126) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724918087124272316500) (lf 122607492530226) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159251) (lf 1008895936393117712) (lf 972885277557686320) (lf 12282159251)) (node (lf 32439015923739) (lf 1134999473395925016) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980386005) (lf 9150566950839874437184) (lf 16980386005) (lf 16980386005)) (node (lf 16980599003) (lf 1099000918718709842) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564823) (lf 878307492130979886) (lf 7748542346939895201862) (lf 1564823)) (node (lf 1026937276495052932) (lf 6862972507520915324956) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 860278797688422412) (lf 15638241445) (lf 15638241445)) (node (lf 8658034753) (lf 8560136003903971360780) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 7305676355290286866468) (lf 4630683653)) (node (lf 1053937981793255562) (lf 1135024766928781398) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033618231379) (lf 8043735271623384268840) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194319) (lf 1098968476817285156) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 3482023) (lf 1044926379995037734) (lf 11745239183)) (node (lf 12550824083) (lf 8264979093723850162192) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 7600923349557583544374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147495) (lf 909834883244310596) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361547) (lf 117660831105048) (lf 1044953867785797680) (lf 10537361547)) (node (lf 4362575931) (lf 1116994970222805016) (lf 4362575931) (lf 4362575931)) (node (lf 1827031) (lf 8265123242996786741326) (lf 1827031) (lf 1827031)) (node (lf 14020088513050675347516) (lf 6936642381429482881036) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805813393) (lf 878307492667850806) (lf 1099005860212703312) (lf 10805813393)) (node (lf 7047094343) (lf 9297996768450533867548) (lf 7047094343) (lf 7047094343)) (node (lf 15638257831) (lf 1044957718492545036) (lf 15638257831) (lf 15638257831)) (node (lf 3195139) (lf 8707809035685718540300) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1368199) (lf 3244363) (lf 1098968476816900132) (lf 1368199)) (node (lf 4094042125) (lf 1135030264486920288) (lf 4094042125) (lf 4094042125)) (node (lf 8929206032956583854226) (lf 7084369475098456277038) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 111225898279995991998988336) (lf 882798991828877354) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3422724115) (lf 3375485) (lf 9002812842170206535722) (lf 3422724115)) (node (lf 2007229) (lf 9298113855443775946768) (lf 2007229) (lf 2007229)) (node (lf 66526426865689) (lf 7822284280641524072506) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528306077785) (lf 909835982755938374) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10478020865789331144716) (lf 819744752848519196) (lf 8707746011679214305340) (lf 10478020865789331144716)) (node (lf 16980123837) (lf 981901273039798296) (lf 16980123837) (lf 16980123837)) (node (lf 942187) (lf 9298167936022699835476) (lf 942187) (lf 942187)) (node (lf 1056887) (lf 9002749775282748817420) (lf 1056887) (lf 1056887))) (node (node (lf 6778331173) (lf 1080966176089964602) (lf 6778331173) (lf 6778331173)) (node (lf 99740291233317385788735498) (lf 8855419025868775440412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803303) (lf 1004411578487455764) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424537) (lf 9002758786880050085908) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006739467) (lf 3359063) (lf 7969876235535350530084) (lf 1006739467)) (node (lf 855780147877691534) (lf 6420169578360718196752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916741) (lf 8043645202929371578414) (lf 14295916741) (lf 14295916741)) (node (lf 7718199347) (lf 111057050353712) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944596496389) (lf 756683904920084496) (lf 8707908131370195288106) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 927827290380009496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 8265069192104676802624) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114409) (lf 1062960569982378058) (lf 16712114409) (lf 16712114409))) (node (node (lf 221199) (lf 783718705078321192) (lf 9002902928456405270596) (lf 221199)) (node (lf 12953559201) (lf 1135030259721961496) (lf 12953559201) (lf 12953559201)) (node (lf 1597603) (lf 9150666047623862812768) (lf 1597603) (lf 1597603)) (node (lf 2056431) (lf 891789696731316236) (lf 2056431) (lf 2056431))) (node (node (lf 100617059360903) (lf 1080969474624847936) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906414733) (lf 9297942731852075089960) (lf 15906414733) (lf 15906414733)) (node (lf 7181262891) (lf 860278799299035172) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 9002857866071852417044) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 9002983966861419020308) (lf 1597575)) (node (lf 15637749925) (lf 981901280086278228) (lf 15637749925) (lf 15637749925)) (node (lf 6510223439) (lf 8043645199630836695080) (lf 6510223439) (lf 6510223439)) (node (lf 16175177957) (lf 945860936114782244) (lf 16175177957) (lf 16175177957))) (node (node (lf 86321394720901) (lf 3309923) (lf 9003074047650059616292) (lf 86321394720901)) (node (lf 7583703057) (lf 7822203192758487072784) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215052822) (lf 8855419035764380090414) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114419) (lf 1044932977064927282) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429905047) (lf 1135014318145765392) (lf 108857020432432) (lf 14429905047)) (node (lf 103916399648939) (lf 927837185984806936) (lf 103916399648939) (lf 103916399648939)) (node (lf 2072789) (lf 9298167925027583557696) (lf 2072789) (lf 2072789)) (node (lf 16846250203) (lf 1062972122102333528) (lf 16846250203) (lf 16846250203))) (node (node (lf 8191210140627507527822) (lf 954870335063883822) (lf 1098987168514834502) (lf 8191210140627507527822)) (node (lf 5302181895) (lf 8043564128240474112028) (lf 5302181895) (lf 5302181895)) (node (lf 16443547845) (lf 860285394758287372) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 882782498147827724) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1351813) (lf 3547567) (lf 8707628904894762926116) (lf 1351813)) (node (lf 4094042155) (lf 1080983764853276739) (lf 4094042155) (lf 4094042155)) (node (lf 102158438020455122562727954) (lf 8043744278822639026216) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911055) (lf 1004410480183771174) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 3277173) (lf 8560262118987189125158) (lf 11745222791)) (node (lf 133603213631667) (lf 8043645186436697161744) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882133) (lf 8855301946572114755638) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130803) (lf 1004418178778546244) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 131952334995480) (lf 1099008059235991600) (lf 14698111123)) (node (lf 8389107771) (lf 1008911876090232856) (lf 8389107771) (lf 8389107771)) (node (lf 12986944728738332016672) (lf 9150593980134220103758) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 16980599021) (lf 6125057699778824273932) (lf 16980599021) (lf 16980599021))) (node (node (lf 15100813457) (lf 1008906383028650038) (lf 9003056058540317540434) (lf 15100813457)) (node (lf 7047159877) (lf 8043645193033766928412) (lf 7047159877) (lf 7047159877)) (node (lf 16577781927) (lf 1098983321835044876) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 8707908114877520871436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 7231970443788607258660) (lf 11208417415)) (node (lf 7315365925) (lf 1135043458626453624) (lf 7315365925) (lf 7315365925)) (node (lf 64327403610195) (lf 8855256906177794457646) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303419347177) (lf 972882534281707562) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5570453523) (lf 3506557) (lf 846770193803214890) (lf 5570453523)) (node (lf 12684927125) (lf 8265123208911926280208) (lf 12684927125) (lf 12684927125)) (node (lf 8120901657) (lf 9150449853951027707962) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543863466164312) (lf 972886377539240006) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 103914386186381) (lf 878307490923020316) (lf 8707773033276978577468) (lf 103914386186381)) (node (lf 532543) (lf 1135023662652096536) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 9150566962934502342742) (lf 1990885) (lf 1990885)) (node (lf 1007727) (lf 8707610877302113878028) (lf 1007727) (lf 1007727))) (node (node (lf 1026913085091496068) (lf 927848738507571264) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772377291) (lf 9298167905236374257692) (lf 15772377291) (lf 15772377291)) (node (lf 136904835899561) (lf 122605479264276) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375389) (lf 882786895388868628) (lf 3375389) (lf 3375389)))) (node (node (node (lf 5033517067) (lf 3359067) (lf 891802891542118436) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 8264843985735028801552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 9298023799943902789678) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 118753631862832) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981046450943836164) (lf 878297594512916496) (lf 97861903990832) (lf 10182981046450943836164)) (node (lf 12953510057) (lf 1080949679992307736) (lf 12953510057) (lf 12953510057)) (node (lf 14698569931) (lf 8043735284817523802176) (lf 14698569931) (lf 14698569931)) (node (lf 17249018073) (lf 122610042732624) (lf 17249018073) (lf 17249018073))) (node (node (lf 778255) (lf 1008898686447255592) (lf 945863679390908484) (lf 778255)) (node (lf 565315) (lf 6420223628153316507676) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 105014769737770) (lf 7852597349) (lf 7852597349)) (node (lf 2023647) (lf 1044912086343614476) (lf 2023647) (lf 2023647))) (node (node (lf 8486285992611741450374) (lf 1116999922857476160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139655) (lf 7822239234749645635624) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 105014366699556) (lf 15906726091) (lf 15906726091)) (node (lf 3326245) (lf 7748515297854340235284) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3506473) (lf 9002902902068126203924) (lf 155653)) (node (lf 57727112241189) (lf 954876383787122766) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 7084387486198430908456) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 846766896274964516) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3539291) (lf 945846087204864036) (lf 11476787339)) (node (lf 35737416622121) (lf 7084306408210998558736) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307415701) (lf 9298086850338686091310) (lf 119311307415701) (lf 119311307415701)) (node (lf 16309182643) (lf 129757338239024) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848892909928580) (lf 878304191582781456) (lf 103359462211632) (lf 954848892909928580)) (node (lf 2039977) (lf 864783491727163416) (lf 2039977) (lf 2039977)) (node (lf 9224371956382669815962) (lf 8043744292016778559552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 972892974609006674) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564833) (lf 1134999476013858856) (lf 7969939303522319876164) (lf 1564833)) (node (lf 1630403) (lf 7822176177757792567324) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 127558314950719) (lf 7315693605) (lf 7315693605)) (node (lf 2105473) (lf 8707664920497642422284) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3391803) (lf 6936723459416915230756) (lf 1597587)) (node (lf 7181131819) (lf 1135023667417153620) (lf 7181131819) (lf 7181131819)) (node (lf 62127843434513) (lf 7822347321140702724136) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211023) (lf 1044940127917113380) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3178861) (lf 6936777503711955402790) (lf 3154255887)) (node (lf 32439284424723) (lf 9297942718657935556624) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804250415255) (lf 9298167915131978907694) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114389) (lf 1004411581171810364) (lf 16712114389) (lf 16712114389))) (node (node (lf 1261056276323049494) (lf 107214061027352) (lf 1062960569982206000) (lf 1261056276323049494)) (node (lf 138001260044443) (lf 1116988373152940056) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 8043735292514105196622) (lf 1826911) (lf 1826911)) (node (lf 68727732084845) (lf 1099005865245966440) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6509830173) (lf 1008913530592428078) (lf 9003056051943247773766) (lf 6509830173)) (node (lf 1035941177349128326) (lf 7084369465202851627036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 891789698409218060) (lf 7047274567) (lf 7047274567)) (node (lf 17249018081) (lf 7969885229540465754124) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 891802890870849572) (lf 11074183301)) (node (lf 7315218469) (lf 1117012567442522202) (lf 7315218469) (lf 7315218469)) (node (lf 133605361361107) (lf 9298140890235679752232) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129722695761) (lf 1099000915765919782) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035244966473436872716) (lf 3424633) (lf 93463857463338) (lf 10035244966473436872716)) (node (lf 1466517) (lf 8043708236831480463376) (lf 1466517) (lf 1466517)) (node (lf 5973401625) (lf 8855401025763917086774) (lf 5973401625) (lf 5973401625)) (node (lf 16577880247) (lf 1044957722250641476) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 138549404860440) (lf 7748515314347014651954) (lf 1286173)) (node (lf 8389107741) (lf 963883575726948376) (lf 8389107741) (lf 8389107741)) (node (lf 15101272225) (lf 8265105231896812109908) (lf 15101272225) (lf 15101272225)) (node (lf 17249050861) (lf 7231862344203410636812) (lf 17249050861) (lf 17249050861))) (node (node (lf 417827) (lf 1135014320695902262) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 8043708243428550230044) (lf 1663051) (lf 1663051)) (node (lf 7047274537) (lf 105013292957716) (lf 7047274537) (lf 7047274537)) (node (lf 3522833) (lf 738671708118220820) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92368641507460) (lf 3260753) (lf 8560136017098110894116) (lf 92368641507460)) (node (lf 26941189316623) (lf 864770297587499024) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327403610181) (lf 7822257252446690033710) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753663541480) (lf 1098983323848310826) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013723795) (lf 3441023) (lf 9002893906963499352106) (lf 12013723795)) (node (lf 30239992635415) (lf 9150593946049359642640) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866687700) (lf 8265123232001670463546) (lf 123159866687700) (lf 123159866687700)) (node (lf 136905775456473) (lf 1098987168514752575) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12684861581) (lf 1008913529384468508) (lf 9002956967253887303740) (lf 12684861581)) (node (lf 1564859) (lf 1135024762163740696) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 9150666042126304673878) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 765688907835981836) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 30239724199943) (lf 981890282822516800) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906463941) (lf 7084333443002902364200) (lf 15906463941) (lf 15906463941)) (node (lf 1117020816129425576) (lf 1044940126843371540) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522845) (lf 1098959680723877908) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1044916484390387732) (lf 1138821)) (node (lf 1333122667527872550) (lf 1008919579315667022) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 131405532717199) (lf 8264979106917989695528) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389501035) (lf 1004410480049553444) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624500363) (lf 3440993) (lf 1098968476817162276) (lf 13624500363)) (node (lf 62126769446959) (lf 8855193839290336739344) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443416725) (lf 9150539919346505515054) (lf 16443416725) (lf 16443416725)) (node (lf 68727597867109) (lf 882803389875388466) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691192343) (lf 954870333050617872) (lf 891820483057057840) (lf 3691192343)) (node (lf 33539064487979) (lf 1008898681950502936) (lf 33539064487979) (lf 33539064487979)) (node (lf 2072795) (lf 9298122889031309770816) (lf 2072795) (lf 2072795)) (node (lf 8255135803) (lf 1062964968028889170) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564827) (lf 837765199141748782) (lf 9002983993249698086980) (lf 1564827)) (node (lf 11953940565910645915652) (lf 9150341751067296202780) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 1004384090159480844) (lf 15906709733) (lf 15906709733)) (node (lf 8658067521) (lf 846753701128798220) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 765702099828031524) (lf 2483134469)) (node (lf 129205167022219) (lf 1080981571400237142) (lf 129205167022219) (lf 129205167022219)) (node (lf 62128917192721) (lf 9150512894450206359592) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 1062939679261450276) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 3408241) (lf 9002857875967457067046) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 8855256889685120040976) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191327264458147414166) (lf 7084387493895012302902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298276040563618513108) (lf 1062954528037240892) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6107144219) (lf 113262784528408) (lf 129749620490288) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 1116992771199516696) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 8265105228598277226574) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419772) (lf 1099008059235991647) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4362346513) (lf 1116999921649516590) (lf 1044953867785797712) (lf 4362346513)) (node (lf 5973270597) (lf 8264979100320919928860) (lf 5973270597) (lf 5973270597)) (node (lf 16040927463) (lf 945832893937762316) (lf 16040927463) (lf 16040927463)) (node (lf 17248821441) (lf 1044912086343876620) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3490121) (lf 972867685371478052) (lf 4765048839)) (node (lf 4094042149) (lf 1117015863829921888) (lf 4094042149) (lf 4094042149)) (node (lf 8929206034056162730178) (lf 9150666016837537234984) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991999184976) (lf 860290894329774122) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10805715085) (lf 3539321) (lf 7231925411090868355114) (lf 10805715085)) (node (lf 16443138197) (lf 8043735258429244735504) (lf 16443138197) (lf 16443138197)) (node (lf 53332287332377) (lf 8855446061760190873654) (lf 53332287332377) (lf 53332287332377)) (node (lf 9150697582724241866934) (lf 1098986074036666436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10477894764999764770828) (lf 878294296783290396) (lf 8707809056576439468082) (lf 10477894764999764770828)) (node (lf 12685107357) (lf 1117005965339246616) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 9150566961834990714964) (lf 942181) (lf 942181)) (node (lf 139104664527037) (lf 7969732107153134878732) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1466531) (lf 954870335869190202) (lf 1466531) (lf 1466531)) (node (lf 12175256455500754599946) (lf 8043744272225569259548) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584161833) (lf 1004410478975811604) (lf 7584161833) (lf 7584161833)) (node (lf 3326229) (lf 6936723450620822208532) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11275468934) (lf 3277139) (lf 7453367401470543560740) (lf 11275468934)) (node (lf 96218744414351) (lf 1116971880478343184) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564368595) (lf 7600923345159537033262) (lf 14564368595) (lf 14564368595)) (node (lf 7852679251) (lf 107764957872176) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 116561319460899) (lf 9002956957358282653738) (lf 14161436819)) (node (lf 12282388647) (lf 756690501989793816) (lf 12282388647) (lf 12282388647)) (node (lf 136354476007636) (lf 9298239979323086733370) (lf 136354476007636) (lf 136354476007636)) (node (lf 141303956283609) (lf 972888576562495562) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 270351) (lf 1116999920441557020) (lf 7748524331441874059332) (lf 270351)) (node (lf 11806492703664705601568) (lf 1135026961187029016) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925283) (lf 9150666044325327929434) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 801717702841729036) (lf 2105567) (lf 2105567))) (node (node (lf 100617059377319) (lf 1008911876090257472) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906463885) (lf 8264925063722461151272) (lf 15906463885) (lf 15906463885)) (node (lf 7449976939) (lf 1098983322371915796) (lf 7449976939) (lf 7449976939)) (node (lf 3473695) (lf 7231970434992514236436) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 8560235087493820203028) (lf 1138823)) (node (lf 15637749927) (lf 1135020368882270286) (lf 15637749927) (lf 15637749927)) (node (lf 1071978770998050958) (lf 7600923341861002149928) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175177963) (lf 909817291058266148) (lf 16175177963) (lf 16175177963))) (node (node (lf 1946296333) (lf 3539297) (lf 8707836070477622345764) (lf 1946296333)) (node (lf 7583703081) (lf 6862972500923845558288) (lf 7583703081) (lf 7583703081)) (node (lf 65426915254355) (lf 8855401021365870575662) (lf 65426915254355) (lf 65426915254355)) (node (lf 13724936101522781798484) (lf 1004418177570586674) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429642899) (lf 1008913528579162128) (lf 1044942872669356080) (lf 14429642899)) (node (lf 67623924949035) (lf 819750793317302296) (lf 67623924949035) (lf 67623924949035)) (node (lf 2072801) (lf 9298140903429819285568) (lf 2072801) (lf 2072801)) (node (lf 16980598971) (lf 1044953867785855064) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826967) (lf 927837191689322542) (lf 9002920943954426413126) (lf 1826967)) (node (lf 1630279) (lf 7084333436405832597532) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1004393985764278284) (lf 16443613413) (lf 16443613413)) (node (lf 8657969249) (lf 8707709956493916209164) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 765702101975515172) (lf 4630814725)) (node (lf 1053944578863022218) (lf 1008926174237950042) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020456222141603906) (lf 8265096200508301541416) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194287) (lf 860280998456541222) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 3506545) (lf 1062940778772955174) (lf 13892722831)) (node (lf 16308986035) (lf 7600923328666862616592) (lf 16308986035) (lf 16308986035)) (node (lf 1777753) (lf 7822284278442500816950) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 122608700489796) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 119859854393368) (lf 1062968266563715120) (lf 12550643867)) (node (lf 35738222026781) (lf 927847081589604376) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 9150566958536455831630) (lf 1827023) (lf 1827023)) (node (lf 14020102025498824900668) (lf 7231790286609372577804) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 12953329821) (lf 927848737836482614) (lf 1099008059235991632) (lf 12953329821)) (node (lf 7047159879) (lf 7600923335263932383260) (lf 7047159879) (lf 7047159879)) (node (lf 16040911047) (lf 1062926485121654796) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 8560262104693537964044) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1630343) (lf 3260747) (lf 7231925407792333471780) (lf 1630343)) (node (lf 7315365937) (lf 1117024662070427760) (lf 7315365937) (lf 7315365937)) (node (lf 8929206034056095482002) (lf 7600878309163263246382) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111225898279995991730552880) (lf 891817740988891178) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5570207763) (lf 3391869) (lf 7231970447087142141994) (lf 5570207763)) (node (lf 1351829) (lf 8043744265628499492880) (lf 1351829) (lf 1351829)) (node (lf 8120967257) (lf 7896071256936496496698) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950943320) (lf 122608834707526) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10478020867438799912972) (lf 878301993364799516) (lf 9002893916859104002108) (lf 10478020867438799912972)) (node (lf 139101174472861) (lf 1008922871206674456) (lf 139101174472861) (lf 139101174472861)) (node (lf 106994141370981130044981282) (lf 9150666041026793046100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056879) (lf 6272640659568023879692) (lf 1056879) (lf 1056879))) (node (node (lf 10773348921001831055364) (lf 1080971125435793466) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698537163) (lf 9150566931048665137180) (lf 14698537163) (lf 14698537163)) (node (lf 132506789404841) (lf 909832138022010900) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473689) (lf 8707628896098669903892) (lf 3473689) (lf 3473689)))) (node (node (node (lf 5033271307) (lf 3424599) (lf 8560172045895129923620) (lf 5033271307)) (node (lf 1071961176664260774) (lf 7084252365015470014480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443416787) (lf 8265006131814288850990) (lf 16443416787) (lf 16443416787)) (node (lf 16577896691) (lf 12818448432) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 756694357259911184) (lf 9003074050948594499626) (lf 46731190542357)) (node (lf 1581239) (lf 954848888546885656) (lf 1581239) (lf 1581239)) (node (lf 12765696389844703002698) (lf 8855365002464456196160) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16712114393) (lf 1098989367538212938) (lf 16712114393) (lf 16712114393))) (node (node (lf 778267) (lf 837761900606865448) (lf 909834882237677636) (lf 778267)) (node (lf 17248559293) (lf 1117024657037197336) (lf 17248559293) (lf 17248559293)) (node (lf 8929278100447367282850) (lf 9298240000213807661152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 909804095509233676) (lf 2056415) (lf 2056415))) (node (node (lf 127005875364007) (lf 1080969471201927232) (lf 127005875364007) (lf 127005875364007)) (node (lf 1941645) (lf 6863008542915004121128) (lf 1941645) (lf 1941645)) (node (lf 109412288176133265261412394) (lf 1004393987374891044) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3227941) (lf 7305793440084505690132) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 8707908119275567382548) (lf 1204363)) (node (lf 1908905) (lf 1008922875703066708) (lf 1908905) (lf 1908905)) (node (lf 7583965263) (lf 8265006128515753967656) (lf 7583965263) (lf 7583965263)) (node (lf 16980517101) (lf 945846088077295652) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940485) (lf 3342691) (lf 6936741474914936373286) (lf 9731940485)) (node (lf 62126769446953) (lf 7895990169053459496976) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441748167) (lf 9150566940944269787182) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549875) (lf 1044957721042681906) (lf 16980549875) (lf 16980549875))) (node (node (lf 1261025489527685140) (lf 89620666875928) (lf 972886377069330480) (lf 1261025489527685140)) (node (lf 103916399583387) (lf 954858784151683096) (lf 103916399583387) (lf 103916399583387)) (node (lf 1745053) (lf 9150666030031676768320) (lf 1745053) (lf 1745053)) (node (lf 16846250171) (lf 1098997069152944216) (lf 16846250171) (lf 16846250171))) (node (node (lf 1318945) (lf 963865988708352046) (lf 7969939304621831503942) (lf 1318945)) (node (lf 127008023109831) (lf 8264925057125391384604) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547813) (lf 860290892316508172) (lf 16443547813) (lf 16443547813)) (node (lf 17249050865) (lf 7969876222341210996748) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1613957) (lf 3178821) (lf 9002776810074652622884) (lf 1613957)) (node (lf 3288686605) (lf 1080983770423492698) (lf 3288686605) (lf 3288686605)) (node (lf 102158438020456222074355730) (lf 8855401018067335692328) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911023) (lf 1004411579695415334) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 3309941) (lf 8707908129171172032550) (lf 13892706439)) (node (lf 133603213598867) (lf 8265006115321614434320) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288983) (lf 9150449851752004452406) (lf 6510288983) (lf 6510288983)) (node (lf 16712130791) (lf 972885284470063172) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 131954482479128) (lf 7231970451485188653106) (lf 12550627467)) (node (lf 68723570860061) (lf 1080969471201902616) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450662432) (lf 9298167932724164952142) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139105067180221) (lf 6272631652368769122316) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15101075617) (lf 1008913531129298998) (lf 8707908156658962727000) (lf 15101075617)) (node (lf 7047159889) (lf 8265006121918684200988) (lf 7047159889) (lf 7047159889)) (node (lf 15503777959) (lf 1098955282677751820) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 9003074034455920082956) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 7305757420083579682852) (lf 13355901063)) (node (lf 7315169293) (lf 702640708586242064) (lf 7315169293) (lf 7315169293)) (node (lf 48933972369429) (lf 9150404811357684154414) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011731837160) (lf 972870984376451114) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10134659219) (lf 3539325) (lf 8560136020396645777450) (lf 10134659219)) (node (lf 16443220117) (lf 8855419019271705673744) (lf 16443220117) (lf 16443220117)) (node (lf 123709622509781) (lf 9298023806540972556346) (lf 123709622509781) (lf 123709622509781)) (node (lf 13872528070710259417176) (lf 1004421477447696454) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10805813397) (lf 927848736091652124) (lf 972880879511273532) (lf 10805813397)) (node (lf 516155) (lf 981902372551442456) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 9298140915524447191126) (lf 1876163) (lf 1876163)) (node (lf 1007711) (lf 765688905688498188) (lf 1007711) (lf 1007711))) (node (node (lf 1368103) (lf 954868685058244672) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 9150666010240467468316) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803241) (lf 945860935041040404) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391773) (lf 81369229557780) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597722763) (lf 3391835) (lf 7969885242734605287460) (lf 9597722763)) (node (lf 3288719401) (lf 8855139796094808195088) (lf 3288719401) (lf 3288719401)) (node (lf 14564368581) (lf 7822347324439237607470) (lf 14564368581) (lf 14564368581)) (node (lf 16577880275) (lf 122610042732592) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 878301992559493136) (lf 972875381952888880) (lf 10537312403)) (node (lf 16711688375) (lf 1116978477548142616) (lf 16711688375) (lf 16711688375)) (node (lf 16846119123) (lf 8265096213702441074752) (lf 16846119123) (lf 16846119123)) (node (lf 16712016089) (lf 127558314950736) (lf 16712016089) (lf 16712016089))) (node (node (lf 86441664369572614215221262) (lf 1080956277062172707) (lf 972885277557784644) (lf 86441664369572614215221262)) (node (lf 581699) (lf 6715371533333206204444) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 105015306608690) (lf 7047258181) (lf 7047258181)) (node (lf 2023615) (lf 1062926485121531916) (lf 2023615) (lf 2023615))) (node (node (lf 8486322021408760414342) (lf 1135012667535654947) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028331806795) (lf 8264961092519480180776) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906726059) (lf 122606552743972) (lf 15906726059) (lf 15906726059)) (node (lf 3162407) (lf 7969876226739257507860) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286739) (lf 3359023) (lf 7748542319452104507412) (lf 286739)) (node (lf 57727649128487) (lf 963883583041880142) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929432590) (lf 7600896320263237877800) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 1004406082002976804) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3318163) (lf 972867685371740196) (lf 13624270987)) (node (lf 26941189333009) (lf 7600815242275805528080) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704738771093) (lf 8043735274921919152174) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 134153237332016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 864780748316999696) (lf 972880879511109680) (lf 1237015)) (node (lf 16711688361) (lf 927833887449874456) (lf 16711688361) (lf 16711688361)) (node (lf 1843419) (lf 8265105220901695832128) (lf 1843419) (lf 1843419)) (node (lf 8389615675) (lf 1044950575089516626) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826977) (lf 1135014319756378152) (lf 8560235113882099269700) (lf 1826977)) (node (lf 1663171) (lf 7895963154052764991516) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 127556167467103) (lf 7852564549) (lf 7852564549)) (node (lf 8658067577) (lf 7231970430594467725324) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 747687703466000420) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 981902379597906006) (lf 32438747488267) (lf 32438747488267)) (node (lf 7584096337) (lf 8043708250025619996712) (lf 7584096337) (lf 7584096337)) (node (lf 7584210991) (lf 1044925280483532836) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 3244397) (lf 7231970444888118886438) (lf 5301739535)) (node (lf 63225878470707) (lf 6863008529720864587792) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116164807) (lf 9150666020136072118318) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549861) (lf 945859282216828988) (lf 16980549861) (lf 16980549861))) (node (node (lf 1261056276323049492) (lf 107214597963800) (lf 115454224498736) (lf 1261056276323049492)) (node (lf 7010609527555859234970) (lf 1135002771930857496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 8265096221399022469198) (lf 794719) (lf 794719)) (node (lf 70926889558125) (lf 1099005860212703327) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2214797329) (lf 1080959579020197934) (lf 1044946171204337738) (lf 2214797329)) (node (lf 1035945575395639430) (lf 8855256896282189807644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 1004411577950584844) (lf 7047274535) (lf 7047274535)) (node (lf 17249018049) (lf 8560181039900245147660) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 909817289648767012) (lf 13221666949)) (node (lf 4093992973) (lf 1135026965952036954) (lf 4093992973) (lf 4093992973)) (node (lf 133605361377491) (lf 8855446054063609479208) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722695729) (lf 105014769352746) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035389081661512728588) (lf 3449251) (lf 972870983906361386) (lf 10035389081661512728588)) (node (lf 2007219) (lf 8265069165716397735952) (lf 2007219) (lf 2007219)) (node (lf 66526426882073) (lf 8265123229802647207990) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 1062957277017636932) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 138546787147800) (lf 9002893911361545863218) (lf 15944730714125)) (node (lf 12953559227) (lf 981897974504865816) (lf 12953559227) (lf 12953559227)) (node (lf 17248821409) (lf 9150548947436481200212) (lf 17248821409) (lf 17248821409)) (node (lf 141304224653501) (lf 7305649320498383061004) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1351843) (lf 864793393975787578) (lf 1351843) (lf 1351843)) (node (lf 58829979639883) (lf 8265069172313467502620) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032805) (lf 860285395295158292) (lf 8121032805) (lf 8121032805)) (node (lf 3178773) (lf 7748371182666264117268) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9664774276) (lf 3162451) (lf 8707709969688055742500) (lf 9664774276)) (node (lf 91277957943850287122169894) (lf 981863889643962384) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972254741) (lf 8264979110216524578862) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663525096) (lf 105015306240048) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14161207443) (lf 3506559) (lf 972870983906623530) (lf 14161207443)) (node (lf 65424633258023) (lf 9298167898639304491024) (lf 65424633258023) (lf 65424633258023)) (node (lf 1117015867454570708) (lf 9150566947541339553850) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712130793) (lf 1098987168514957382) (lf 16712130793) (lf 16712130793))) (node (node (lf 6936696433977169445004) (lf 1080953531236483100) (lf 8707908141265799938108) (lf 6936696433977169445004)) (node (lf 1564855) (lf 1008926169741606936) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 8855446081551400173658) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 7969759128750899150860) (lf 2105595) (lf 2105595))) (node (node (lf 56628540203047) (lf 981891934036115520) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713357) (lf 7600842277067709333544) (lf 13624713357) (lf 13624713357)) (node (lf 1117024664621465768) (lf 1044916484390510612) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359007) (lf 7748434233061047418900) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 1062930883168305172) (lf 1204357)) (node (lf 11342766245) (lf 1080977171206242382) (lf 11342766245) (lf 11342766245)) (node (lf 131405532684431) (lf 8855274917277769089064) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389533805) (lf 891817740586237988) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 8560235096289913225252) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 9150341744470226436112) (lf 62125695688721) (lf 62125695688721)) (node (lf 9002984002601856041108) (lf 9298113871936450363438) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867093) (lf 1004411580500721714) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838675991) (lf 963877532305375248) (lf 107757508788272) (lf 5838675991)) (node (lf 67624059232307) (lf 1080956277062172696) (lf 67624059232307) (lf 67624059232307)) (node (lf 1794205) (lf 8265123235300205346880) (lf 1794205) (lf 1794205)) (node (lf 16980599027) (lf 1062972121699680338) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826971) (lf 878304193596047406) (lf 9003056050843736145988) (lf 1826971)) (node (lf 15369674949) (lf 9297915703657241051164) (lf 15369674949) (lf 15369674949)) (node (lf 16443580645) (lf 860277698176778252) (lf 16443580645) (lf 16443580645)) (node (lf 8658034801) (lf 7748479264659274694668) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 6936741473815424745508) (lf 4630618117)) (node (lf 837765199679471754) (lf 1117010366271782998) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396716473473078771728) (lf 9298086847040151207976) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194347) (lf 1062972118612672548) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 3441009) (lf 7748515307749944885286) (lf 9731956875)) (node (lf 12550856883) (lf 7084387473004291375120) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 7822257256844736544822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 891820484734795844) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 116561319460888) (lf 134148203872304) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 864793387331960856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 8855401038958056620110) (lf 1843423) (lf 1843423)) (node (lf 14020102025499227619388) (lf 1099008066416705644) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6509830161) (lf 1135002774548742190) (lf 1062968266563715152) (lf 6509830161)) (node (lf 7047012421) (lf 8855274910680699322396) (lf 7047012421) (lf 7047012421)) (node (lf 16577798375) (lf 972854491702034444) (lf 16577798375) (lf 16577798375)) (node (lf 9482761497348356702400) (lf 1062926485121794060) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1171591) (lf 3162443) (lf 1044925280483147812) (lf 1171591)) (node (lf 3288637453) (lf 1117015865977405536) (lf 3288637453) (lf 3288637453)) (node (lf 8043744303020015894674) (lf 9298239969427482083368) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225898279995991999184944) (lf 1004406082405629994) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 87970662170764) (lf 3187075) (lf 7748434245155675324458) (lf 87970662170764)) (node (lf 1548453) (lf 8265096187314162008080) (lf 1548453) (lf 1548453)) (node (lf 8120901717) (lf 9150666024534118629430) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 1098986069003329604) (lf 2039929) (lf 2039929))) (node (node (lf 10478020867438799962132) (lf 783715955829489692) (lf 9002956961756329164850) (lf 10478020867438799962132)) (node (lf 16980091067) (lf 1135020364117164056) (lf 16980091067) (lf 16980091067)) (node (lf 876647) (lf 8855446078252865290324) (lf 876647) (lf 876647)) (node (lf 16980484285) (lf 8560027917512914272268) (lf 16980484285) (lf 16980484285))) (node (node (lf 1351717) (lf 1008908582051905594) (lf 1351717) (lf 1351717)) (node (lf 12175328513094792527882) (lf 8265105201110486532124) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121032745) (lf 891817739512496148) (lf 8121032745) (lf 8121032745)) (node (lf 3375385) (lf 7231871355800711905300) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11275468932) (lf 3293523) (lf 882795692287361060) (lf 11275468932)) (node (lf 131403384971431) (lf 1134986279256260624) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311307530437) (lf 7822284274044454305838) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852679219) (lf 107758515421232) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 107212047581200) (lf 8560262121186212380714) (lf 7748434236364146507923)) (node (lf 12282290327) (lf 783712100156669976) (lf 12282290327) (lf 12282290327)) (node (lf 1794139) (lf 7822347334334842257472) (lf 1794139) (lf 1794139)) (node (lf 17249018101) (lf 1044946171204460618) (lf 17249018101) (lf 17249018101))) (node (node (lf 778273) (lf 1134996726765027356) (lf 7969885260326791331908) (lf 778273)) (node (lf 96718788228421268288176160) (lf 1080987063388209176) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990851) (lf 9298239996915272777818) (lf 1990851) (lf 1990851)) (node (lf 2105535) (lf 846753699786522636) (lf 2105535) (lf 2105535))) (node (node (lf 96218610196615) (lf 1008913531800387648) (lf 96218610196615) (lf 96218610196615)) (node (lf 1941701) (lf 8855220874082240544808) (lf 1941701) (lf 1941701)) (node (lf 7315742795) (lf 1098959680724262932) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 846758099175309332) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 8707809040083765051412) (lf 1204359)) (node (lf 15637749927) (lf 963886881576763476) (lf 15637749927) (lf 15637749927)) (node (lf 1071978770998018190) (lf 7822284270745919422504) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980484331) (lf 105014366961700) (lf 16980484331) (lf 16980484331))) (node (node (lf 86321394720907) (lf 3162467) (lf 8707908128071660404772) (lf 86321394720907)) (node (lf 4362477585) (lf 7084333429808762830864) (lf 4362477585) (lf 4362477585)) (node (lf 48934106587159) (lf 9150548926545760272430) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936103172250566740) (lf 972875382422962226) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12282159239) (lf 1080953530431176720) (lf 1062957271447273520) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 837765192095219736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843357) (lf 8855446067257749012544) (lf 1843357) (lf 1843357)) (node (lf 16846315739) (lf 1044957723592818776) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564815) (lf 927848737299611694) (lf 972886377069412422) (lf 1564815)) (node (lf 5839118407) (lf 7600842270470639566876) (lf 5839118407) (lf 5839118407)) (node (lf 15906676933) (lf 860280996711710732) (lf 15906676933) (lf 15906676933)) (node (lf 8657969217) (lf 7305793435686459179020) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1155205) (lf 3506497) (lf 7969759141945038684196) (lf 1155205)) (node (lf 8633913991695749628042) (lf 1008926176385433690) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102157552558725185994768402) (lf 8855392010868080934952) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943823) (lf 105014500917286) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 3539313) (lf 1098969576328790054) (lf 11745222795)) (node (lf 16308920467) (lf 7822284257551779889168) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348821) (lf 8043645207327418089526) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 945863686705791044) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 123156241842200) (lf 1098997064119550000) (lf 14698127515)) (node (lf 68723839311931) (lf 963875879145439256) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 9298140911126400680014) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 7969660049559096819724) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15100813469) (lf 954870335600754742) (lf 8560262143176444936274) (lf 15100813469)) (node (lf 5973352517) (lf 7822284264148849655836) (lf 5973352517) (lf 5973352517)) (node (lf 16040911015) (lf 1062954524816015372) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 8707836057283482812428) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 801730898994544676) (lf 11208351879)) (node (lf 7315267597) (lf 1135039060579942512) (lf 7315267597) (lf 7315267597)) (node (lf 1744981) (lf 7822239238048180518958) (lf 1744981) (lf 1744981)) (node (lf 111225898279994892218925104) (lf 105014769614890) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3422773267) (lf 3416479) (lf 7305757423382114566186) (lf 3422773267)) (node (lf 2007205) (lf 8265105194513416765456) (lf 2007205) (lf 2007205)) (node (lf 6510288921) (lf 8265006138411358617658) (lf 6510288921) (lf 6510288921)) (node (lf 13872528070710259515496) (lf 945864779774967878) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 86322065875085) (lf 837759151358033948) (lf 8707755018878469062716) (lf 86322065875085)) (node (lf 16980091037) (lf 1080980466318344216) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 8265123247394833252438) (lf 1892581) (lf 1892581)) (node (lf 1056863) (lf 6936723446222775697420) (lf 1056863) (lf 1056863))) (node (node (lf 11342749829) (lf 1135009371618508858) (lf 11342749829) (lf 11342749829)) (node (lf 15772278987) (lf 9298140883638609985564) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803301) (lf 105013293219860) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490073) (lf 9002776801278559600660) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2885804043) (lf 3473751) (lf 8707745998485074772004) (lf 2885804043)) (node (lf 1071961176664260750) (lf 7822122127965194256400) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916693) (lf 8855301942174068244526) (lf 14295916693) (lf 14295916693)) (node (lf 16846332147) (lf 6375997488) (lf 16846332147) (lf 16846332147))) (node (node (lf 46730922074117) (lf 756683906732064784) (lf 846774590507466800) (lf 46730922074117)) (node (lf 1499305) (lf 981870486713761816) (lf 1499305) (lf 1499305)) (node (lf 12765696389844703002650) (lf 9150512907644345892928) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141303956185305) (lf 115461539381328) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 188431) (lf 878304193193394216) (lf 7748542345840383574084) (lf 188431)) (node (lf 1153027620231151776) (lf 1135039055815114776) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876069) (lf 9298276037806919712880) (lf 1876069) (lf 1876069)) (node (lf 2056383) (lf 76971183046668) (lf 2056383) (lf 2056383))) (node (node (lf 6715398561535624495238) (lf 1080971125838446656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129755929673868) (lf 7084369471799921393704) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040960235) (lf 860280998322323492) (lf 16040960235) (lf 16040960235)) (node (lf 3260709) (lf 7453367392674450538516) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335435) (lf 3473719) (lf 9003056024455457079316) (lf 1335435)) (node (lf 1400875) (lf 1008922877850550356) (lf 1400875) (lf 1400875)) (node (lf 5436465169) (lf 8855301938875533361192) (lf 5436465169) (lf 5436465169)) (node (lf 16980484325) (lf 972882533879054372) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537279629) (lf 3178857) (lf 846767993437683750) (lf 10537279629)) (node (lf 62126769446929) (lf 8264925050528321617936) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441748119) (lf 9298140893534214635566) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662549) (lf 1098983324385181746) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573015638421454868) (lf 107212852920344) (lf 1044943972181000240) (lf 10330573015638421454868)) (node (lf 138001394393259) (lf 963865983540641816) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980287645) (lf 9298239982621621616704) (lf 16980287645) (lf 16980287645)) (node (lf 16846119099) (lf 1098997064119607384) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830105) (lf 981880387217866798) (lf 9002956972751445442630) (lf 2214830105)) (node (lf 118211393151111) (lf 8855220867485170778140) (lf 118211393151111) (lf 118211393151111)) (node (lf 15369543845) (lf 882810539720867852) (lf 15369543845) (lf 15369543845)) (node (lf 17249050849) (lf 8560172032700990390284) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 801730896981262372) (lf 10000375941)) (node (lf 7315267627) (lf 1117012562409111587) (lf 7315267627) (lf 7315267627)) (node (lf 120410953392339) (lf 8265123222106065813544) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040714415) (lf 1004418176765280294) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 3252619) (lf 846770192460939306) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 8855301925681393827856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769431) (lf 9298023804341949300790) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 972885278027612228) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 136350381572120) (lf 846774591849726002) (lf 14698111115)) (node (lf 4362575901) (lf 1116998268757737496) (lf 4362575901) (lf 4362575901)) (node (lf 12987084341976450596896) (lf 9150666037728258162766) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16980598973) (lf 738667307924226060) (lf 16980598973) (lf 16980598973))) (node (node (lf 1008911880453062800) (lf 1080963977066709046) (lf 9003056061838852423768) (lf 1008911880453062800)) (node (lf 1477229061658427460) (lf 8855301932278463594524) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 9076870068535266164902) (lf 860277698713649172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408145) (lf 6272631656766815633428) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 7453331372673524531236) (lf 13356032135)) (node (lf 7315365901) (lf 756683904919994384) (lf 7315365901) (lf 7315365901)) (node (lf 64327135158341) (lf 9297978763947629002798) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731837160) (lf 1044940128319766570) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10403094675) (lf 3359103) (lf 8707709972986590625834) (lf 10403094675)) (node (lf 16443023509) (lf 9150566924451595370512) (lf 16443023509) (lf 16443023509)) (node (lf 136903762043093) (lf 8265069188806141919290) (lf 136903762043093) (lf 136903762043093)) (node (lf 13872528070710125199448) (lf 1044943972181205062) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 103914654638221) (lf 954870333855924252) (lf 1044938474622943292) (lf 103914654638221)) (node (lf 516151) (lf 1008923970718318616) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 8855446079352376918102) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 6936741460621285212172) (lf 974959) (lf 974959))) (node (node (lf 30239724216359) (lf 954870336271843392) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509461643) (lf 9298239962830412316700) (lf 129206509461643) (lf 129206509461643)) (node (lf 1117024664621465828) (lf 945837291984273428) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440925) (lf 945837291111579668) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10403029131) (lf 3440987) (lf 8560181053094384680996) (lf 10403029131)) (node (lf 4362477615) (lf 6420223621556246741008) (lf 4362477615) (lf 4362477615)) (node (lf 16443449557) (lf 8265069182209072152622) (lf 16443449557) (lf 16443449557)) (node (lf 16577880243) (lf 127556167467056) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408787) (lf 837748699420712976) (lf 1062947375842476080) (lf 14295408787)) (node (lf 16711606441) (lf 1134992876326060056) (lf 16711606441) (lf 16711606441)) (node (lf 14698569883) (lf 8855392024062220468288) (lf 14698569883) (lf 14698569883)) (node (lf 9445854497302812360920) (lf 129757338239056) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319067) (lf 1080956280485314600) (lf 1044942872669454404) (lf 1319067)) (node (lf 614467) (lf 6862945485923151052828) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 107764958093380) (lf 7047258149) (lf 7047258149)) (node (lf 1958111) (lf 1098955282677366796) (lf 1958111) (lf 1958111))) (node (node (lf 8486322024707295297670) (lf 1135012670153392192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028197556295) (lf 8855256902879259574312) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 860285396368900132) (lf 16040943819) (lf 16040943819)) (node (lf 3211559) (lf 8560172037099036901396) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 945837291111841812) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 981897981551394894) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405532717255) (lf 7822257249148155150376) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224444023324234301610) (lf 882810541331480612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3375457) (lf 1044925280483409956) (lf 11476885643)) (node (lf 62125695688745) (lf 7822176171160722800656) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443416773) (lf 8265096203806836424750) (lf 16443416773) (lf 16443416773)) (node (lf 2007157) (lf 134148203995184) (lf 2007157) (lf 2007157))) (node (node (lf 1677910035) (lf 878307490117713936) (lf 1044938474622779440) (lf 1677910035)) (node (lf 136352328237224) (lf 954855485616750616) (lf 136352328237224) (lf 136352328237224)) (node (lf 1794261) (lf 8855401031261475225664) (lf 1794261) (lf 1794261)) (node (lf 8255332411) (lf 1044950569250971730) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269911) (lf 819750800632234030) (lf 9002956971651933814852) (lf 1269911)) (node (lf 1728707) (lf 8264898035527627112476) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 860268902083624972) (lf 7852564517) (lf 7852564517)) (node (lf 8658067569) (lf 7305757406889440149516) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3506491) (lf 7969741127546529169444) (lf 1089541)) (node (lf 102816082649227) (lf 1008923975214694486) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510223377) (lf 8265069178910537269288) (lf 6510223377) (lf 6510223377)) (node (lf 7449960527) (lf 1044957720103157796) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301723147) (lf 3285391) (lf 846767994779959334) (lf 5301723147)) (node (lf 11289920815357227327522) (lf 7084369458605781860368) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 118211661586583) (lf 9298239972726016966702) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549845) (lf 972880879981101116) (lf 16980549845) (lf 16980549845))) (node (node (lf 1946378259) (lf 105564055535640) (lf 118753162035248) (lf 1946378259)) (node (lf 9224227824150620029098) (lf 864791188308672536) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 9150539936938691559502) (lf 778331) (lf 778331)) (node (lf 68727329366077) (lf 1099005867393450088) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4362346521) (lf 1080971124630487086) (lf 1098989367538090058) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 7084387479601361141788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798631) (lf 909804096918732812) (lf 7986798631) (lf 7986798631)) (node (lf 17248952545) (lf 8707754992490189996044) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 90165322580004) (lf 13221798021)) (node (lf 7315365931) (lf 1080987066810892384) (lf 7315365931) (lf 7315365931)) (node (lf 120410953375891) (lf 9150593959243499175976) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129722499121) (lf 122606955397162) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 82209907429036952849072140) (lf 3473785) (lf 1044928579018031146) (lf 82209907429036952849072140)) (node (lf 12685041813) (lf 8855364976076177129488) (lf 12685041813) (lf 12685041813)) (node (lf 6510288981) (lf 8855419040162426601526) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 1062957271447494724) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 138551552344088) (lf 1062947375842721842) (lf 33537050976269)) (node (lf 106115557187741) (lf 1008919572671741976) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564909216) (lf 8265123246295321624660) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050813) (lf 738667310071709708) (lf 17249050813) (lf 17249050813))) (node (node (lf 1368227) (lf 878307492936286266) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 8855364982673246896156) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121098345) (lf 882810540257738772) (lf 8121098345) (lf 8121098345)) (node (lf 3277077) (lf 8560027921910960783380) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92368641507460) (lf 3195219) (lf 9002857874867945439268) (lf 92368641507460)) (node (lf 91277957943850287122169870) (lf 1008885487810838544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610133) (lf 9150422825756193669166) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 105015977410608) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 3539327) (lf 1044928579018293290) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 9150666003643397701648) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354006221012) (lf 8855446063959214129210) (lf 136354006221012) (lf 136354006221012)) (node (lf 16712130777) (lf 1099000917913403462) (lf 16712130777) (lf 16712130777))) (node (node (lf 270363) (lf 1080971123422527516) (lf 9003056046445689634876) (lf 270363)) (node (lf 1564847) (lf 1080983764853276696) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 9150593986731289870426) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 8560054939110678544396) (lf 2105591) (lf 2105591))) (node (node (lf 56628540137479) (lf 1008911876090232867) (lf 56628540137479) (lf 56628540137479)) (node (lf 1941707) (lf 7822203205952626606120) (lf 1941707) (lf 1941707)) (node (lf 1117024664621449384) (lf 1044957719029415956) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408159) (lf 8707664924895688933396) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 1098959680724140052) (lf 1335429)) (node (lf 11342766245) (lf 1080977173353726030) (lf 11342766245) (lf 11342766245)) (node (lf 1071978770998051014) (lf 9150422822457658785832) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13429788193594314408036) (lf 891802892548751396) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155085) (lf 3490145) (lf 8707809048879858073636) (lf 1155085)) (node (lf 4362477609) (lf 9297915697060171284496) (lf 4362477609) (lf 4362477609)) (node (lf 1761367) (lf 8043744282121173909550) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250681428) (lf 105015306485810) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5838921751) (lf 981891930814890000) (lf 945863679390810160) (lf 5838921751)) (node (lf 67624059232299) (lf 1116985074618007576) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843413) (lf 8855419045659984740416) (lf 1843413) (lf 1843413)) (node (lf 16980599019) (lf 1098993765584724050) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237135) (lf 864786796906020910) (lf 909835981749305414) (lf 1237135)) (node (lf 15369543813) (lf 6715398554930970476572) (lf 15369543813) (lf 15369543813)) (node (lf 15638241477) (lf 738667311078342668) (lf 15638241477) (lf 15638241477)) (node (lf 8658034785) (lf 7969840193544191967244) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 7231889378995314442276) (lf 2483200005)) (node (lf 1053944579064422562) (lf 1117010368419266646) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1728595) (lf 7896161319033439420456) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 1098983323445657636) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 3457393) (lf 9002893904764476096550) (lf 9731956871)) (node (lf 16308953267) (lf 7600896307069098344464) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 8855274924974350483510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147507) (lf 1004411581708681284) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537361555) (lf 117658683621400) (lf 1098993765584617520) (lf 10537361555)) (node (lf 1548349) (lf 1080966172666970136) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 9150548944137946316878) (lf 1827035) (lf 1827035)) (node (lf 14020102025499227553852) (lf 666609713886167052) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 6510092321) (lf 1135014320159031342) (lf 1062977062656868432) (lf 6510092321)) (node (lf 5973352519) (lf 9150422815860589019164) (lf 5973352519) (lf 5973352519)) (node (lf 15638257863) (lf 1044912086343999500) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 1098955282677628940) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1237127) (lf 3195211) (lf 1062939679261065252) (lf 1237127)) (node (lf 7315267621) (lf 1135030262339436640) (lf 7315267621) (lf 7315267621)) (node (lf 8929188018558074372242) (lf 9298275998224501112872) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225344864161882050265136) (lf 882810541734133802) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1204243) (lf 3219847) (lf 8707664936990316838954) (lf 1204243)) (node (lf 1548437) (lf 8855391997673941401616) (lf 1548437) (lf 1548437)) (node (lf 5973385241) (lf 7600923351756606799930) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393833) (lf 1099000917779185732) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478020867438799962124) (lf 878297595318222876) (lf 8560172059089269456956) (lf 10478020867438799962124)) (node (lf 12953559197) (lf 963886874261880856) (lf 12953559197) (lf 12953559197)) (node (lf 942183) (lf 9150593983432754987092) (lf 942183) (lf 942183)) (node (lf 9445872513900345131196) (lf 8707601870102859120652) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2751766533) (lf 1008913531397734458) (lf 2751766533) (lf 2751766533)) (node (lf 12175328519691862294538) (lf 8265123215508996046876) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 108807751488355205487820840) (lf 891794096455729172) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408153) (lf 7748380189865518874644) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1138699) (lf 3342675) (lf 7748515306650433257508) (lf 1138699)) (node (lf 131403384971407) (lf 6198808649475800924176) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530389) (lf 7896071250339426730030) (lf 119311307530389) (lf 119311307530389)) (node (lf 8255332403) (lf 122608700391472) (lf 8255332403) (lf 8255332403))) (node (node (lf 1220629) (lf 734172510832263184) (lf 8707836073776157229098) (lf 1220629)) (node (lf 16577388711) (lf 864776894657298456) (lf 16577388711) (lf 16577388711)) (node (lf 67626072694859) (lf 8043708263219759530048) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641238745) (lf 1044957722653294666) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 221207) (lf 1135014318951071772) (lf 8560181070686570725444) (lf 221207)) (node (lf 11806492703664705503264) (lf 1117015860944044056) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1990819) (lf 9298276025712291807322) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 882782497342357516) (lf 2056439) (lf 2056439))) (node (node (lf 127005338443943) (lf 1080969471201902627) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613965) (lf 9150368779262130241576) (lf 1613965) (lf 1613965)) (node (lf 7449960523) (lf 1099000914557960212) (lf 7449960523) (lf 7449960523)) (node (lf 3522847) (lf 8560136008302017871892) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3326259) (lf 9002956945263654748180) (lf 1335431)) (node (lf 1384613) (lf 981901277938794580) (lf 1384613) (lf 1384613)) (node (lf 8781650092016033906830) (lf 7896071247040891846696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 122606553006116) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731940491) (lf 3260771) (lf 9003056033251550101540) (lf 9731940491)) (node (lf 7583834161) (lf 7600842263873569800208) (lf 7583834161) (lf 7583834161)) (node (lf 103367511432038939215151126) (lf 8265123225404600696878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028083) (lf 1044940128856637490) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642887) (lf 1080971122617221136) (lf 1098986069003108400) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 864786790262095896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980385949) (lf 9150593972437638709312) (lf 16980385949) (lf 16980385949)) (node (lf 16846315707) (lf 1062968266563772504) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826959) (lf 954858789453594670) (lf 1044943972181082182) (lf 1826959)) (node (lf 6912860231) (lf 7822203199355556839452) (lf 6912860231) (lf 6912860231)) (node (lf 15906676901) (lf 105012756086796) (lf 15906676901) (lf 15906676901)) (node (lf 8657838145) (lf 7453367388276404027404) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1220741) (lf 3522881) (lf 8560054952304818077732) (lf 1220741)) (node (lf 3288686629) (lf 1080983764853276707) (lf 3288686629) (lf 3288686629)) (node (lf 102158438002440724053245970) (lf 9298113868637915480104) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943791) (lf 860290894061338662) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 3178869) (lf 9002956955159259398182) (lf 13892706443)) (node (lf 102816619585683) (lf 7896071233846752313360) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973401685) (lf 8265006136212335362102) (lf 5973401685) (lf 5973401685)) (node (lf 7986667575) (lf 945863680263340100) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 123158389325848) (lf 1062977062656868400) (lf 12550627475)) (node (lf 4094124061) (lf 981890277923356696) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450662480) (lf 8855446074954330406990) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 16980599029) (lf 8707529812508821061644) (lf 16980599029) (lf 16980599029))) (node (node (lf 12953329809) (lf 981891933365026870) (lf 9002984000946279481426) (lf 12953329809)) (node (lf 7047094341) (lf 7896071240443822080028) (lf 7047094341) (lf 7047094341)) (node (lf 16577781959) (lf 1062926485121916940) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 9002983962463372509196) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 8707664933691781955620) (lf 13355835527)) (node (lf 4093943821) (lf 1135043456478969976) (lf 4093943821) (lf 4093943821)) (node (lf 48933972369477) (lf 8264961095818015064110) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192107241) (lf 945860936517435434) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570256915) (lf 3441021) (lf 7453331375972059414570) (lf 5570256915)) (node (lf 2007189) (lf 8855401004873196158992) (lf 2007189) (lf 2007189)) (node (lf 66526963769369) (lf 8855301948771138011194) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872528070710259515480) (lf 1004418178912763974) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10537361557) (lf 864780749122306076) (lf 9002902924058358759484) (lf 10537361557)) (node (lf 1135012671898730652) (lf 1117009263874179096) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 8855419057754612645974) (lf 1925349) (lf 1925349)) (node (lf 1007735) (lf 8560036924712169029644) (lf 1007735) (lf 1007735))) (node (node (lf 15369314469) (lf 1135014320964337722) (lf 15369314469) (lf 15369314469)) (node (lf 13893197963) (lf 8855446047466539712540) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388457) (lf 81370236452884) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522841) (lf 801722100888240148) (lf 3522841) (lf 3522841)))) (node (node (node (lf 5033385995) (lf 3539287) (lf 9002893903664964468772) (lf 5033385995)) (node (lf 1071961176664227982) (lf 8043483056850111528976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 9150449847353957941294) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 115455096930352) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981044251920580612) (lf 783715955024183312) (lf 882803388063301680) (lf 10182981044251920580612)) (node (lf 2039991) (lf 1008892084880637976) (lf 2039991) (lf 2039991)) (node (lf 12765696389844702937114) (lf 9298086860234290741312) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249018089) (lf 122609640030288) (lf 17249018089) (lf 17249018089))) (node (node (lf 778263) (lf 878307491728326696) (lf 9002920942854914785348) (lf 778263)) (node (lf 1597507) (lf 1135043453861691416) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 105013293342740) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 972854491231944716) (lf 2023663) (lf 2023663))) (node (node (lf 8486322024707362447522) (lf 1116998271643877440) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1695823) (lf 7600878305864728363048) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 90164181729316) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 882786896194338836) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 6272640672762163413028) (lf 1597579)) (node (lf 3959808043) (lf 1080980471888609364) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192783) (lf 9150449844055423057960) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399416036) (lf 972867685841567780) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 702640716170477700) (lf 3260777) (lf 91264834207782) (lf 702640716170477700)) (node (lf 91882494649641645491159056) (lf 8855220860888101011472) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804250415303) (lf 8855446057362144362542) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980582645) (lf 882810542942093372) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330573015638421454868) (lf 107213658325016) (lf 1062958370958917680) (lf 10330573015638421454868)) (node (lf 138001394393243) (lf 1008901980485435416) (lf 138001394393243) (lf 138001394393243)) (node (lf 2072733) (lf 9298276011418640646208) (lf 2072733) (lf 2072733)) (node (lf 9298289549712696230074) (lf 1062977062656868447) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2214830097) (lf 1008901984982138926) (lf 8560262136579375169606) (lf 2214830097)) (node (lf 1035945575865442498) (lf 9150368772665060474908) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9003074085041038983332) (lf 882782499154460684) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050817) (lf 8707745985290935238668) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 846766893926055972) (lf 11074117765)) (node (lf 4093992997) (lf 1117012565295038554) (lf 4093992997) (lf 4093992997)) (node (lf 133605092925651) (lf 8855419032465845207080) (lf 133605092925651) (lf 133605092925651)) (node (lf 8855513644349823500462) (lf 1004421475300212774) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 3375481) (lf 882798990016774186) (lf 1187857)) (node (lf 1548467) (lf 9150449830861283524624) (lf 1548467) (lf 1548467)) (node (lf 53332287348761) (lf 8855364996966898057270) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130743) (lf 1004421477313478724) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 136352529055768) (lf 8560136024794692288562) (lf 14698373275)) (node (lf 8389140541) (lf 1135012667535654936) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471083827036192) (lf 9298239990318203011150) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 141304224719085) (lf 6567779557548658819084) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 303139) (lf 1080971125167358006) (lf 9003074085033454960744) (lf 303139)) (node (lf 1477237858288320580) (lf 9150449837458353291292) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 1908841) (lf 738671709124853780) (lf 1908841) (lf 1908841)) (node (lf 3440913) (lf 738671705970737172) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11342585991) (lf 3211601) (lf 846766895268331556) (lf 11342585991)) (node (lf 1433647) (lf 783705503086870544) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 7084387489496965791790) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507124990184) (lf 1044928579018416170) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12013707411) (lf 3383707) (lf 7969876238833885413418) (lf 12013707411)) (node (lf 1098981675118133396) (lf 9298140877041540218896) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 136904298930391) (lf 8265096210403906191418) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554793) (lf 1044957722384859206) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312397) (lf 963877533110681628) (lf 1062952873400860732) (lf 10537312397)) (node (lf 516143) (lf 1080981565829988376) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 9150593984532266614870) (lf 1925351) (lf 1925351)) (node (lf 974943) (lf 7231889365801174908940) (lf 974943) (lf 974943))) (node (node (lf 30239321546759) (lf 963875879145463872) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634058124478159274122) (lf 6715398561528040243240) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052579048063144) (lf 972882532805312532) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473693) (lf 972858889278455828) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11476770955) (lf 3473755) (lf 8707755005684329529380) (lf 11476770955)) (node (lf 3288719377) (lf 6715371526736136437776) (lf 3288719377) (lf 3288719377)) (node (lf 14564368533) (lf 8855364992568851546158) (lf 14564368533) (lf 14564368533)) (node (lf 16846315731) (lf 129755190755376) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312389) (lf 837759150552727568) (lf 882808885621522480) (lf 10537312389)) (node (lf 1581225) (lf 783718697226534936) (lf 1581225) (lf 1581225)) (node (lf 16846119115) (lf 9150539929242110165056) (lf 16846119115) (lf 16846119115)) (node (lf 2056315) (lf 134155384815696) (lf 2056315) (lf 2056315))) (node (node (lf 1319063) (lf 1080956277062393896) (lf 1062957271447371844) (lf 1319063)) (node (lf 680003) (lf 7084306414808068325404) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 115461539487826) (lf 7852630117) (lf 7852630117)) (node (lf 1958079) (lf 7231925394598193938444) (lf 1958079) (lf 1958079))) (node (node (lf 1384489) (lf 1135012667535679552) (lf 1384489) (lf 1384489)) (node (lf 61028197556239) (lf 9150404808059149271080) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943787) (lf 846766894127480868) (lf 16040943787) (lf 16040943787)) (node (lf 3424553) (lf 9002893894868871446548) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p31658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10e61bf84388a77149429d45378a4a14da29cc5250a7142b60d790aca5070d8c941439187020e42937c1c724dd49ee0e4927aa4cb0d8c9325277870e49da91dc58f247548be2dd922ea47f06b491f52a7836e4912229c68308a548261bc9208a3ef0d9c8fb427386ce09ca13cc36704f1105e2998416845b07241164231839208c2117c1c9045d0f7e1c283de882314cc208440f8a66103a20ac53308290bc61b282f088970e1c225432d86c60cb2193c363064d0c961b1832483f7071c0fd41fd838e07f2119c1c9046511361c3844c83eb071c0fa43a587060e92258c531096112be29884ae895b14c425642bd83960af211ac1c904690e8e1c183a2873f0e0c1cf43a187060e82228c38708a112a629884a8895714c425552a58c624772281c52f0a050e9e1c183a6a4f3165c916526d870e49b292fc1c924bd15c62b8927886a706cc1a952038a62480a332c1c70cc94a8e3198662a54301540fc529f823e4a7644587d1918a1f4213ac1f503f616d413a529b84e202e494cc0b100c51f9e3f3817a8fff23143ff481b918a206a8f8d1f105514a5e7e78690a52b18cc32e4fcf908622ea788cfcf1e214a4e0d98374a51f1f2445d43a780ba16ec1d35183817202d401250ad8a4a1e5c29d501185220a4c55e4ffb8f2e132c079924d244e4a3a7fccffb08b2119c2318ff89ff74044230845d1ff5404680884692305113e1c3844e9f9f4a4c7e7846921594a4e230845d1f994a461b380b123ed4a3e0d08333025205328c2c46908c24612946c58b0bc54a2e3c784c9249a068c944c893029a1f8e41c87e2a4fb06bc93e5287852a0a5c5455285825a1c2c21884f4a5071c4c193453f8a4a14fa1c8c03b07214a062d885e28973134426484b916b949fe317862d0ae549a644588c3918a230a926c525034614ea8b1c1a1180e30cc199927ca25f16c42ef50b78b3a49327ffcfff2316116c8c3444f8d06113a857c387070212327e8d269177e0cc45d74f119fa242dc22f90ae9bdf37bc788845f1d9d3fc67f8916308be454a7c6d1171fc6117c897444f81d6113a798cf8d1e62117c7c2527d8a4a1e5c29d922306d949ee1c286050ae549e62b1801903f50ca61b18328a39f014403151c7a39e471c2188d5ea4ef03842285275a4d649ba939c0370206005403152718a6214b4272526f80a207ea936c52f0a62112a935c5b90b6a1e02154c1c3055149a619b833d19b1499e129825d1e7949963898328a43b1e6c90e5263806e01a208ac11500d149861c185af074521ae8b8917707f246020fbc1c70b6207da402c86b10090cae1b1832aa4bf1814045823284ef0d9c13b525ba4b649747ae823d1f2549768e282391ed1496e7ad8f6d048e3dea8e8c25123a1496631d86370ae5495e5e9809315b9495657d809314d5494e3c3872ca4a300b4927c5810715210e44288428f9322143e447cb90561f2a926c04703b1492e2af85610e3d477e2dd91de8e1b162c2d8870ca493132429d44138a5a02cc20952478f5606ec1ba42678c4a0d7c14680a304cd491605880cc86a70d4c921c79f06e949063c5836aa47f14943c9842b0a7948f60db8374a47716442c59074a473203c3e252378e1a1e643c045478f56151a91ac6e50dee1e02407c8cd101d151e29681bb0a8d48ce2bf85812301114e075845285cf0d7417352318b220762917c2eb23bd48b601f81d8a45714c48f18025025e0662914c8df1009489e44487db91aa1f6a386c70f0e1a15ca0ecc1c503b107e60e381f8a3bf071c8ef5225825613da8f7c533017a47ba911c835111f2244447522181b6009290fc3630e3648763168780a43714bc1b1871d0f01486623480d101f1485e2be81d2a42b18cc330521390e2237c3e65211817e0192907c04f009a00240ae831b0331229645e88a482bb0574065809ea41b1c9c349520b8026002c03252098b0a00c4234838aa40f196432b8780a40b118406980f8a4071b2408c84ac8f8f068c0bd853b0fca237c44346e9914e1f1a36fc6df0dd21e02900c10d0d6647fe09186db23fb1f5444888c8a3f718c433051f98bf615cc00f8232a3ef18cc13b51f586ba042c35a82e90db6206446f88be80db01fc04f406b80da002403551f38a5a151a371c6e30dea1e02332c5b104260bb402c81fa8cbf197c3b4866481b7037406d8198a3e3203c46688b6a3df18f420951ed86ce09d28f5c533082522a63b1865311ba21ae46f88a8909b233442647b58f6a21aa409c7b51025228e42888bd10d1215642688cd11451ff646787fc84e30d9c13847b98f7221528f3d1e71e86163c7a647fb919a1fea8f4c3810721479e2c8859d1f39479644687c191621f028f1c113022e0092088c115022200921bac36106e94786330858b0cc5477e02e81faa3bb14bc1e98412a3b7208446f88d086db0d641b651d980be018401251d7a3aa3d6c12d90c8a3ab093c12682371ed1474e79e904f049240aa84cd093209609547a54f51a132414412a8f509efb096c1278f7ca3a3095411d90dca39f132c26484b516c10ae60e38561057207f28e6c76d0eca04cc19451c9a39227d4483828d132147268e489a70512245a8e5d1cb0c8e190c88351cba21219248b251c985160a7447c51c7a38e132425c8d54a38f359c25a8d58a38b097412982471eb5470e123825304b240aa8e0c1af06d5) (ReplayFast.packedGroup 6 0x13549d25099a1324ebc12d824f1eed4ebe899824d1f694eb63068732a757046425852fb83524bea9d4c70324e94e9e0d48122a74b134c25d8b60a7471acc36b53a182164e5a9cfc0e901ca06625b1cb77097a2d8a9cec03b00d14e6e01b8102a733002c0098068a72f1e3c0d484d725f54e568f682710c760bfc179926ea7270d4492153918f5248529c7c5d70cbd4e363819252a7170d8c0998198a71304cc19553878f5247ea8f0c7650e2e1c6c8f08572a66f08c431a9336a70b106c69c5383883234f2564cac91ae22b9c2108d3c95932b2421584231a712b26571841f15914e0631e80bd08294dfe1208df8a6fb40fc7b6824121794d460879350a6f701fc9bcc5fb04614d26118808300fe0332967cd17083233d22f3c1af259d0c5e094870b062e4d240a745e58bca15542f35377814a067c210930b26eb47940635373806a027a3f2c7e50fa2046a9a9c63d26a54dc6138818f05e14dbe3018232a6db1c0c397536b82461f5440f5369a5be054a9b3d34902994d9601b8064a6c709c41138110a6c34924032535f856e460a9aec85b11194d660d49358a6b70464257535989964d5e29d92670e5907b60f692f6a4eb1e2493a5355a30609da9a9c0bd04ed4d4635b82e6a57f47bc92f92b082934afc0a4534f9ffe1f729a6c13903314d2e974814ea6931f8441353478fa21f929a2d2e90e594d0e09584f4a68316ec02e83a4a56302f4958533f87ce198298dc36326354cf601b933ba4920092061c7c101854ce6933853aa66f18148f5529d8346132c079929d24994cd60b7814ea59306bc96453338aae08c2998c0f302954cbe1b6814f265b1f8441a532b87da44aa994c871110e14fa04cc7a92479025604a809924554c1e0949306825f04bc0988024a64f04dc0cc530786764c1a992c10b0245490e0db9242a64714fc94ed29d02494c5631280a3110e223491487c1115e099c98a80c6a643087c85e531f8d821e0298ec62b08054c6e38b83290cfb19f43c0531983664c5e3d48374a62b09243285313906a223c29f53118f721fb2987c05300c94c361a0878b06d94c2e3c4853ca61304a4983c705062d4c162fd822ea60716648f44f63849a3d8a97fc78b25fd4c063d48662a5ff0db439792fd917220ba424c84911194bee29f92f9a53a048a97bc27104ee18dc11952bd86d64af409152f581561012979c71d0a054bc6079811ea5df12ec1ca86b7021e1262976cf471ec608dc7ba42bb8e2e04dc15d832ca5d71f4408f52e98fc6236a973c25b1ec54b967b2825b21dd4b8e02881f8a4eb49d429e52e18b6207e296fd2bf023913de38184f6a5bb02740d892d2a5b70f4c8f752d9813a033232ac0f30299193e32a87530c9d4b5e0d092d58f2a0db2969c0b301994b4605891eca59f1e5c1b65227a44e053a966c61b23f54b2e05892b2a5931e5c1b692c7a44614f2962c129029d20e63cb8838a5871f840a752c18c460e5420248b5906e22d295fc7db0f9d4af63ea8834a5770e541e052b982561c0c21884f4a56f14f495ac88f11654ace31991eca56318f48f652af8b1e16bc2f152ad8f821f7a955c7b510814aa638184f4a50b22e445052758e5e499e45c8888a4bb210c3f6524f912e221a924c04d009e06623dbc7b70fd949062c585dea44b05ec44d47c3818e19443e188b4a43b18c420a5219813e004c0314553914e154a90bc6310cb5483e1e188858e062212900d0410b0a41428fcc45d1fb1471e3198272a38320a4449501191721cca7ffc7d102451f1e29287c691cf004c9074275838e09d225cc4b9238d23960e3927491c7131490048e19ff23ffa46fc25124b923763c7924891ab07248fc48d38b0e4832467c28f2021233629392848e1f1c3c90e48c584b2499a386c1c70e1922f61ac924091630de492748918f521982442c527244906fe0df921682bb00d40ae4881806248621b7c35906dd0f461be83d08a7b149429e42e986ba0ba20f4c1c103d10f361be83cc84d30d7c134426586be09920e9c1bf03a50aae0e182aa854f070c153483986b247021b5c35906d50e2e1bc838a886f0dfc21b443386fe10ca21dc37f087510d61bf843489ef149c27b44038a56100a279c52709e51fa641c87e8906f20e441b4829907220a23ebc8390fad1f0e41c87c282f722440bd47e191221f8242ec89110b9212e44888809057224442547d591221f52003c82b000d2036415880c8ff320ac3fc48179056205a3dbc8850f6d21b6442886c915f22c4457485b9162216a424c8b11091201e4588806900322c44004873918a21ca423c8c5108d22e646a88d290f7235443d482391aa208a44bc8df112d1eee46f87ba90f3237c43c487191be21c242cc8df10b1208646f88209033237c40c48a7914e22e2430c8bd10c1214645e8850901722f4405485f919e217a44ac8cd11291ebe46687ae90cb2334432476391ce1d8a450c8e10ec5226e47287629133238c3b1489791ba1d8a2f9c8a10be5154e44b8552912b22542a947ef9136154a3f6c8990aa505ee3f6817a8fd71fac0bd47e98fde05ea3f2c7e902f51eee3f2817a800f1eec00347b78f6e001a3d9c7b3000d1ec63d880068f5f1ebc003431586b60c5218bc35b062d13d629384f4892f14a424b44998a521262200c52b08011016295840487970df41e543cf86fa0f3a1e4c37d0791)) (q (ReplayFast.packedGroup 6 0x501c44d48d391a6392c11b8e669b6b07dc0e982011ccd363603a8d8d1b2b08fc12c8d9527e236d26c6c075041a36346fa82591d8937d6469823f1c9d36366c682de9b7b0edc7474d8d9b1a36f411f93f31b8136f611f846508be09649f98e611cae39642c986770e921bcc355481783ee074c100823f102d36362c48033175307dc11f8d9103a6080440bd3f31c891dd641b88ca80eb08347038d8d00ea37f440b8dbd0eea0b5c7178e0d0cda1614700830b1bea000c06c8e1900920d8c1b0815f08ea2ea41a08cd09beb0c2c33682ab101e22dc6fa4e0d807a115473e4df58d261c840af8e36902f38046fe80ef05be38340a188171c3a0ed470a48178de611f49f98df5048e38a43a48f008fdf0aac40b87ee9e0300c406888d30b2637d4355830b0cce19dc1558e19102a117ca064e0d9e02115422f84651c32387437984e70936383470a4f019c020d8c1b093f31bea0c2c71b86a717520cf46684e3786c60d8471b8bb1067e2e9a71bc36306c20cf41a18cda80eb08347038dfd1e020d8c1b082cf05a236f471780d1006219b471b88bb0f9203e40a1807506ad38de2c2803106c60d84349872106ae050c374c0f90dd221041c540759c5e19b42c280310e4201263498e371175001e0e080750092001a780c2cf05a236f42348e2e9deb03840814e7d88ba386407094149cbb159c3554e35898610da706c3a91c19084e71b8814841b08341608213058a38ba3bad3f31be9084e10682c11c0e084c6c68775283636f471a8e191cfa0fcc7148e5d1de91dd63ba83f31c511dd62b387751bea3c046de82c7048e3802780ce351c3211743358dd511761a4c3938ef5857e380273ecdd5117539ce42092088427083410985850582381a109c20d058a0b04717420d841a16242c382129cab08046cb4de380663952617c19503060332106ce7d0586083477a8c2e9bab210c9044c2f9baa00cc71a82c5185e3c146f18f22985f00cc0c8876d03061dec10d920d095a12348f98c2f1e363c046f1ce7303a530be2328c2f097630ca6eacde31baa48341da8ddea41b086c1b283610df60c1a77ac1f70402365c0fb820127e6391411f82bf1ccd39f6161820d1c6a07dc75a8dc7005e084c73981d31cd708047354e738cd6118406987f10fee1fd443287c9114e10dc90280f70d221a4c0ce878511c53976230866b24191dd61b183670ee939566c881d2841b0b0c1068e55076e375272ac20d006607dc10181bf1c6a39541db8ef49cab1fdc4218e5388be0e2a6c8ce370fed08366ce81f7040608340df802f1b8e4fcc163941c841b36743fa88a71b2208347624d9191a6393c11b8e6a91a70d8c1b385fb0ee908361068213858a3b2a106ce351d6a19ac15f82c31d3e371c23088d283ef36449ff81f7280239547298e55041a08dc10981f7076e39aa72acd9127fe083472a82371ce5394e1d88e528c0f093c1218e4484270e241068d911cba181c1094e5d9b224ffc106824d04823912109cd9127fe08346ca82430425181e1f883e50c0e084a0fbc1f71b2239f4106823727fe3972711c27f052a31d2106d4231c4608346c84e2383ee388c6c894011c1a0ec470a542580a24d92a11c1f51b21084e6c893ff042639ac73f8e4507e209046cb42139b224ffc1268237284636541f88e6083ef36441b28367042607daa11c23727fe393aa10c6ef0bb94ffe1b1836506ce08bc9ff822ca83f0584081541d9c9e08fc74f541b86c60d9406f82bca83304349d19417a3fa047aa0ac15f0205504e2c987490d551dd603f82348c0f1dd41b1877f06ca0d9ca09855f0c0e07f4009822ca8270d8c1b3824f048608bc722541186c60d9ca07c605011608d2a06c7c901f1502e26b8d54a80b15e4a0254098b0e074aa03c52b015605eaa02c66d1c65500e43687f6a8030d941b385bb00ba07f29ffc55f002607f29fec3e901994fee24d93f980a60e929fbc74d02c60d5a71bc843071538ce36884670d2137c60a1872106ad364671b8df11c6638dc6f893f327e236429fac6770d5538d61b1836501d61a0c15e4e339c6608dc71a53f386c60d9c9f74047808e39062ce91e89c6f38d41668e371c824fc411c8e32a7e30d8c1b393049c8338dc1298e40a7d34fa40e953ef80fe08b29f6c67101b210da9f5c59909020e429f4c691114e1fd26c8ce4104b636429f3c04523d14f962cc8390a7c719b434853e18b1e0e420fac36506ce01440fa53c9898a4f229efc35b0e0a225a9eec81910594f6e81783ad20614f662b083a30d014f5e0e481c704e51a0622484b08cfb1a0433e53d58e0a1cba9e9c1b927a31e9c8f953cf830e140a98ec0ab26394d5e3c49356a79b02b40578024862b04a43828314a7971b1c17853958686087c9844571816215c49ca53c9821a1acc24b53c7904622829e2c2a10d0e0b7a9e1d39f004915c617982ff254e01fc0e480b1036e4f0c1ba87650ed209dc2b8803500a249bc012855f046604dc1588328a7870bfc953807f01620d1497b82330abe49ba9c1c42527052f1e2128419178d4f060d1812b244f489c29d53bf8c1a46ba18bc1a3062d4ef608584d902454eee08586b505d14ee69dc825b04aa41329dccf79049e3d329dbd095226e09347dc53b5898a13446a153b3a7622dbc2608b5ca763130c26c8d5ea75f135426984c716ad4d0e3819342a74b) (ReplayFast.packedGroup 6 0x3c5426284d7276a146c24a8bcc88a73c9c003866b0b0a0f3e94b838a800f0f3c793858507162104453883b101e21140248d830a62148c2978f09070e114c74d80071bce2bc623a8dc6800f19b43e5858506f2220406886930d2206740958dbd05560aa427a833b021621f4441881b10521fa49dd800726110f3e793858507160f3c5788f0895e711bc6e34af19e4e14c4297838708a63a6c3368841114e21143e58585009214b4578872115e611ac78a8691098a502a579c5310a5e0e1c2298e9b0a5a371c2908de702862202578cf270a6214bc1c384531d3619b4349443988fe49c21e7cf270b0a0e2c41d88650cd610e40698de71b1a0b0c74d40018bda21a43da885110820f3c00088b08fd711a422e87eb1bcd2516226926d001a15648f449418de649c2249c0a909251d4e23c8dc68c0f11b41c8449387563b7a024c0491e2a124c22a847f08f611ac23e8de71d863c2479380d3097300c430392088927012478a848b8a5a14c42714049891612e470380491686122c4a0870309721a1c296852f0e4214846c1877d032e14c40c2818d0a4614cc24884931dbe0e9c2188b5316821e244a2875302ca0cbc39688d1112e18ac13b8b1a8ea71df43b583f31df6196c3a9494585ae12e24a0c52d0a5e2d9425a8b508973122c259876b0ef238dc37e8de709721fae6e38f0889172d0c25d848b0ef212cc3b586fd168614b42608b6e892b0b3c1a18ea889172d0c2398f0909223b7c054c5310a66370a024c0491e422d0c3be876b0a5a14cc2458de70152125428f8efb0cb61d4c7068ec307de36c43f58af1168e2d240a384b50c8e3aa493e835116651fae296841908362db23a9c52d0a662d4c5a0841f16a912560248b591df502a62458de700923c845a18d830a5a148c297853308aa146428d8b6b128225145a68b7115fa04ac0d18af3090e11cc23e8ec31e123c5401888b101a6124424a883b01521eec3f5888710b62d6420287530a792d662968b710a662d343be876b083e196c5ba40a9814e02a43d74af38a32122c6f3876b0ef23c9c5798e2f0df92bce2968b710a622d8c7178f1489171dac29685310ef22bcc28c847f09162dc478a86fd16c52bce0248b430a5e371c7848af316d610c45ac4af39b8e3c2425c869f15e512e65a1852d0a6214bc2728f15097238d2579c7730ed61d26167874e80932bcc1f683f31c663b0c6d885190e9200b46e38f271e121614335845d00912bce5798de69c6f3c9c5a1876b0a5a1de478a86fd08ce38d65ab84bd16a538be22a847b08d63b0c78480310b0a034c3358e2e95e70fb41f98ec31b6238cc28c851f0e9a3834754814715e538ce77d83f3032e14b40c28533169a2dc421080cd14d93716298852f1b8938be07b8e1da51e1a4a70cc4e91e29181e30388449c2b138c78a4e0d88d2117c7938e079b9a3c22329d2b50ca537d6695841b1ab934b620c8d2c9bd71df43b5866296871df43b586630a6614c45a1852d16ba2d7c20f8efa9bbf4bf43964ddb8d9a14b429884d72761374e0288068913f229c44f4dc78a6214bc6e34dcd8cee49b26e3c0e1089937161c384529b4b0b841544d939b4a0e9c6c94dc380a60e826e0c7890e6536f63378705055536e6292868d11ba49a436b4db5869a49926cec4770721366e068866d01ee48e41554d998af238ca6cac3090465364602581e88f8b21943e24d8790da2052656c34d04652ea627588d30f421e0209ac1350a05234e27586bd09c5205e17581fa8f631ff43d846078f9603da2a6c76f0ece0836352874e83c31b249d541638fee210c0198589071503e603a816303c203e41068d951b3508362c4803308aa08346c88db4841b16240198455175103e603a816308aa08343038d991b0e153433680d103ee395407c460780ea181c1b1836127ed181e30393f31c0e3982303d3f30c0d07860b1845500ea08347448d9d1b8e078406881f705a23b2c3368e6b01f107866e3802f1d3e078440b85831bea3b120f0ce891b8e034401784550fe21fdc43287c901ee0b7c068845508e611f475a8ebb0ce238d20b1c8d303c2058a276c5870cda074c154880f0fe1058e03a8d9d27e6393c0b1836306c20d5c3a682431d8903e6017858701f2074a0f0c8d300ea08342768d87195a162401981f71b2239540e941df8382077c0f087b6995b11a42a6c2d11b7113b665684ed1b8a11a41688e9c89db32b46de8dc109da11a423282d11e46483478d44ed83ee0b446f584ed0402370a276c4631bbe11746ed8589006607dc0e98e150fe215342d085a9109a373424d839f074a0fdc00a844d09da13e46e9807907a137060fb82030b4a37047068e158b1200cc1bc81f7038219b40e987f1112a17c41f48dd29c1b0b446f54dc188d2058c1688dc09be306849974dc186c20d8c1ab874d04863ca26ded3f31b8211a41688e62995b4fcc6568dc127e639240688589006607dc1688e630cda03e40e982011c8903e61b183610fee1fd43e488a701f237c43494cad995a36f474b8e6503ee0d9c100826104362f9a656ce0d195a0b4411b8e84995b03442c4803306f207dc0e0836306ce19b46c881d3195a077c0f081dd18c6088411187b69c1b08dc6e14cad86c60d941b38cad043e3152703c2371cfd363606c86710871234e03a8d8d1b36234c9f98e4a91a7234c1218eaa9bfb))) (q (q (ReplayFast.packedGroup 6 0xa6498a4e6589aa4e9a729c0311ca536e63c28db89cc74ee49db4e618f0e4eb272cc78926b123960d2932483eb07d44724e078b56381a697c1ad1a5d17a625e85e89caf00bc0e94e55805a0e2a727c35f280d393620d92c091bb149446e4b63867a2d8a6cec5991b391a063608680862b0cec18a4e4b83424c32724c1a32615391e1bc92509c2f00e470b4e438166487271fc2ff06ad38f6125823721b538ee0be8189019938e6125823721b138de1d883b720d138d61dd83b120f538ce007801124fd38be97b822c9c5b0f5c05b84109c4f1b249ad4e218b5616b43c04db9899236e270ec6b505cd386603f807b23d9385e10c923095872b0c213841d1a612b0e56c84191585385601d80649c231ddc3b8868524fd38362b1855b0bb90e8602d83a09c0b005408993d8958b3814562841d085234da562ce05158a106c57045fd8bfa0f7a703c5f50b1615ca702c427084a10645634dfb843601aa6f9c51b0a1a11426f5c5b30745374602b81989b9b10746784dc7842e01aa6d8c3ad076e41e26d2cda5075a0ea48d84da5a3460edc8cc41e98b4a07a2498c53301660662497c92f126215ca516ca2d097e292a6cac1af034e2dba6afc5250a52357a6c9ccef083e343a6c5c6350ae5360e3b891ea9a5f0a34051842b26ea48fa693c60d0f0e19425b1c29725ad2bce03f823295931e6437e48bb8a5e4d3240bc1b901991fae09587788f93068c0a647798346053a154c66d055117a63c781a926524f222d1c05100c9153e3c793c08a93085c034448581a219b48f8940488ef00e4034445b88c21a421d3c80f0386225415585e91b29064e62284191851010e2d185a50b42010c6978d8b1c76063601d8b708087168c2d2819300861154234845f16c637341d340438b4616940218d27031a2d8c37985a30b4a010c5a68d26831b064c01885a30b4a16842988533031a2b241cf8e3b042e114e01c8dd28327168c2d280431a4e16fc2298d8d15922bcc2428033074e2d8c22e818d8a92153c2e085c327d1010e6c9845b0b4616940c68b630da212cc3bc85bf0ed61bf402181931b1a12245ab419388b6168c2d2818d16c61b4425987790b7e1dac37e8043032611c45ab419388b6168c2d2818d16c61b4402185490a9e1a4445d87c9074e034c0c980f7159200a42ce8217245a360a22dc5a30b4a168423b845b015238ec1088051102d11de3bc84b30b7e1dac0c686fd00861fac6c683b9091234ba22dc5a30b4a06345b186d1008615242a78691116e203c2d080a91c763a3456d80d11b4906362d185a5031a0e9c6e684771b25064e01780f6831b364c21785a30b4a16840c9818d05aa0b5c16282d1159203b41c0877d032e02a401d8e3b1d46071c108805125c6095c0128d8300fe47b2021c5a30b4a115422d8b631b9a010c1d384571a5d116e2d185a50b7e116423383a715e23632021c4550b4616942df8dcd074e116c02183ef1b05364e1dc8d2e874f14c42998e3d074e3b5a6c5c5310a660e7a6c1c5310a66364a56dc21124dd2b2629885331b61235603f8230890b1bcc2429270913f01449ce445385a6001c22983ef1b051dce348889f0b9d114e02182d31b150b7606c86710fdd010e021824d1b1a010c16e825b1d050b7622983ed000e2bc46f58dc705ba3ae2229c00708fe0fb421c824d08a510e675f83bb1d650b76737808f032e061475980cd0c920304298852f15b5010e6c68af1000e1df43b587791ba20b7434380431d06197478682c91e321bf4368845907723b242448d530c923bf2164c47f0915010e16e86871b1a2bc404780070efa1dac29687790a5e010c6fd843904a238140b0874d0a4211fc37e8663032e14b40c28533019a2b2470b40438ee606343bc804305b2165c0ec82c906521a1446a8df304a209147234df39cd208ec72648d58efa065c2fd822f11aa07bc13b4de781b20aaa16ecd8d1ba2379c6e383ed1c160b747674dc79b8e001a6f3ce2d05ba3cb26e8cd8d04aa09746fd82d91cd12b6e5678adb08622b5a21cc6cd0da210e47104dcb8bf608ca6e3c3ad076e36f60548ed29b6316942d18df3074e38426c1cd83075a372a6c6c0071bb20ec46c1c0a91ba12516298852f08da2512438c7cd10e21262697c5310a6616942d18e39074e3aba693c5310a6638fc1d38eda9a4300dc5b8c2111ba52d8e29885331c860e9c7734b5980a6498a5a6c52d0a6213a2351c59523d1124e2fd861e88a70ee473d4007800e114c2498f150a5a14c435184e896871b4c5a0c8c31131124e5a084931d852d062298487000d1fae3f5852d0a62351425f8d4e8fd714b429887b389ae4ed2229c00708a64f9476144538a5a14c42498e14809319ac70e9204800f001c76184530ea63c543bc876b0dfa01241f08eee809302a476f80490f663c2424887eb07f23bea3f5c5310a66376c69747b3809214c429984711df60fe469384c51a411d4e296853108f6138a24ac7b50f65114e793852d0a6211542298de708ce3852229c4551e4e14b429887531e12116470a40079e4e001c22a87ea800f001c01880331bce0b4c71340079e4e16141c58841114e001c33586911e4e001c24a845295fb49a436d44958a5a14c402486cd0cd616141c5883b10ca034c21b84c51c31114e79380070cd616141c58841114e012429685311bce114c36686930872) (ReplayFast.packedGroup 6 0x155482e92711e02398c1d883b71d06014c032803b1d0b3a1483a4f01a41600d48518f00a0bb0b343348e230c7a41747319269076225ec741505d9e4e3c06905877f0efa00d40ae93609d0b09547a14e839e8a095483f4a9f953e0a64140829314f9233e78088cf052e3a0a1b8c557041a01ac742905d06e2155431f80b3019a47c4852c03500d2014c85251f1841a0b348f8505da54e00d4058837120b93a16035820d17da02c431e82cd065e4a1c5f680b10cd2398c06692690776066c0dc920d1d094a3e0589287819600d482ecdd320b949c68b391a324d201fc1a39372a4d3422412a8f46a4c3346c65c8d150d6a1e3c57e525d88820092928c46b09612fb65f6829705020a4c5f1523b988a1354586500b827e0cb25f6d00b183a09f45f6523980ba07e2911c2d1243b0fbc2cf4e8583263a12906c28f1fdf33cc20c8d1480b301647f751f185a2167a8f0d093047a40d28d8c77506d53d3e81c823b1e9d468e844916704aa2bcc7a34f1b816a3c6a8bfc255047a3cea7e5c791034e3f2a8b3d089047a40ca8b0c295083a33ca661c10d0216330a5aad16116da13245aa516189ae13446a651538d6a36e2793c1891e4e09c254fd153151609ec54f515384fe0a445f6514f80b612841d25147a28e063c9b151478efe1df43bb819926be0bc289fcd1504fa327a711ce23157a09f454f500b851e09ec63a4e85988a3a1460e4f019e02233c5454645a016191280dc4d70a9d403628c84eaa0171924323901a8c8b4034322900aa27b138c22884b0a27703047a550f3a73208c286cc6b502164892813d091040a409a867c6f30b3d19963328198a157069c26a84191d09429e028804f05e142961f28410a147056404f507989aa4bea833d3df117d4176034877f0efa004c9248feb9fd63a8a7f7c2ed03f53a7674e923a9fdb06bc7424feb86364bda7e9c1bd03313f2e9dd93dd06d53cb6424853e9d731e3475c4f29837247ca74ed093076a4222334ce9d0cd24252793c31b010e4bda791c1fb04e13a763228e9c9e13069c7844f21906e0daa78dc07f04e13c661ca84989e2b06bc2698e849e13135c7424eef816618fa746d0ad244620e2742c797262620e26ffc70b249d169e0ce9368841b08342d38e8c95fb134c57e853e8b4f169c2c6859b04a6418a2d3c2530b4d375635a86da8cd3191c84345a79baa1dc43b4874f20c6419c754821b047a40b403f87690b4e0dd494981b726e5169e3b48eef0b4e31341478d1c8b4f1da4777823d205a155c03f823104da408c0e0863d04aa163c82c83791c0637fc2ba86210c161c9439183e920ba3c241478e85171206841b58835105a1f8444b81530cd2169c786d25d24113c26679905f07f2416c782c05324c13c0614a829118393bbe14b82990c1a0a4c547923d18413b1618085e49bab16442ce855705a60954129823d1f22459c8a78fef21b62bcc1608309227e19b40688dd49d8704cc1944e8d841a3a342c6859b21292d065a086da9d1b083474681d70436425275cc6b50c961b6c46188ac9d4702c41384e8d8ee21da43a7820d1dde156c2ab82391d1a3aa481c807f15e608c47518ec506420ac47808ec3051e3ae2780c23920723aa403f92930ae24dca75cc77f0efa3074467803501964cea751cea90ed20a4c7428ea29d1b08e412885570b223a347dc90f105263ae45794efb911a22bc3254dd58556375440a4eefa2ca16448324ecf852e0a0463b4ecb98960a5c60f4e9d8c9242220b2c1b102c93a363b48e8d1d3a3ae61608ec49d3b1dc43b48e9d1d453a367468c4d06723032746c2971d464a4c6108339180525fe08692fa841b3a341068eb903ae25fa75cc1d71d520edc1f7907492f7014c1d1420d9d1a08344bd897f84a625fc1f78ea892ff0edc82c497b84a61dc43b4859b0e9e0b4c2ce855704aa08f475c897b040a3d541608eca92f708f412a859d0c9225fc4bd8c4d0c163b3c76fc3b71f093b3e169859b0b3a155c2ba82c11d9616941db915321a63fac89d8af30cda034418487ee9d973f2c85290ab2136428c9048af30cda034441d8309101e0aaa75cc59d1d2e22061db90d2841b19243b887691102419411c8ea920723a5c81482051d0a2e241a1820d1899220632485570ee21da42ce859b05a61d3c75c8239058222047628af324be0fd2762c7710ed20ca40be813306ea3b0c1478d1d06862ef2761cc4d067e3072440cfd321e6438486792090cda034441d8845101e1f2c155833711013aee33680d105553ae62ce83b722a13ad631e8dea9d533aa412982511e9d3aa67a0825520c93a5e2ab85551d2d3a8e14b82991d3e0dd40db8a8f068629ba74fcc2106862dfa74ec13305820ca274dc0d105513a367468e9b04a6085c8444e9b842e417a746ce8d1d36094c1288fac9d373e2c12a915e9d2f09b40fc801304613a367478e8d1d2e0c247448e9d04a6429c1028e9a9d3b01fc2ba90b3211216942ce859b22fe46cc16982c106f240348a380d1241219b41d3883a9d3715d4853905f22be07042d2859b0c8a458416982c112fe31347f6913d0c16034433687ee9d2f155c5798e889d1f1dc43b4820c9d1b1554971826d1d133a24129823921d13a268af823d21b13a1604e928725263074741c29915050b761bf82dc809311840244e7d898a506273dc1a9264539ae3b891e09cd3)) (q (ReplayFast.packedGroup 6 0xbf437e84df09660a645598a63154e05ac55b536b849a3ea2325d3691c460104325829914c5192e31e86090c420a6495e8ab30f1a171c26c841b0c9622b446190a4a6d3479443bc0410aae155498a863f10eb02c49914499822611420b5c10b072a1adc24c887510ee216c3eb8e4d02d6048a997c24d1f394c8e1f98816a62b06e405983f301994796140829723ca1094639841b0c7a33c28f2c041052e47941818b390c12188468b85c709b20bd499751e580820c0c3c982970c1218848f28b3d0b8e134c32588ad11861b6c35a82f5164d47963c982970c124c5426a932325f53ee68f28fb8a6c736948c04db19b6241b29a7c4d9021a4d3a9b0c2ad1b694d7e0c382f0a6b7042c70e52c583460cdc96241678b8e06bc0b34a7b867a145c53d535995560a5465c52c78f2e4b1c41c51f5957a32e459d810b277606948fa534f872a4d363598498974b33345948ccb174a0cf47845347917223020a4c19d0292047a7e4cfd5046e3f2299dc5530d254c4e2e38166812b15742ad8094a28f171c26c9146a3cb0a0414b9313262a31ca82ec2ff03d307a47dcc281052e2c5a0f4cb3b04fa2c820b4c4191fd9059e2698efa8083155482e863d0aba07a40208169049e09344bd821b02ce47947dc416784223a8c05881cd0aba156c2ab877f0ee21df4065807f15e6476409b819901c6059c19452238d6a0bd4665505d8aba07a40208169039a092c12782370aae155431f9223049a086c7dc80b3019a3eb40dc83b707763e7c82e8fb4a447086c2ab88d524464372997cd171d7232da994c41b19e14c9604d8110a647042c17a85c719754c560d48621084a135477d5313852e0a042e38c769df71e4c77d853ea61b4d1c08f530b8f2e41e2938c6a924e14a3e0738198a0234044417520d8f26109483c50b389aa1e5c9434fa7824647f436b416983d205a42ab8fa70c7a475471190b3241947d626c936a9f4f07a40b481cd049e09342aa91f50b1e3e7c7d6897b07523e9a8fac5551cc625ec8f2cfa707623eb28a3c78d23e9433e01981d29e03133434686dc82d3010417f804103d2092c1278e230c7a1df41088f0102d22b12780cf0122bd429636d86b505ea2a9a6c8c1ad09a614fc8f280c4917716a46c84169806a0194905804d009e4dcc97b81b52715010602088bb214a05a2859c345045d42960db92b49d9706841a088bc82d322ec0f4816903d22fb412788bb008207a431e80b1049a3b2c40b81931f593b2e12682970c7a304c20d8fac917722ec02081e90ed206dc1ba85570aaa15c431f80b3039a0c0416885e5214a167a74bc6fb219d22ee0f48237049e092c02081cd17da22ec100816721ba3a5c85448bb808222ec0f4824f04963b2c60e808f013a144c5c48505189a068461f878b1e4f04ac9a5936c9d9701040f4824b049e22ec14b8d93811e02742898b7f0a0a143c6108c19182a1e1c9b688d90fc205440798b0291772fb40f48237049e092c020930b261a3b2c793820704020a3c68a8bbd012e032c01a80b10c7a023c45d928f217522ee2ad877f0ee21df43b48e9703ea0144874811105ee009468d8b3b1176135c2a78d929e4f07a40208bed26164c347658b0d188a2fb431e8c29183a092c8554ecb8c7a08dc127824b052e0a4c7658c1b16fe1e4c06581a30162023c2ad877f0ee21df404b809b2166076c79392f7228e06645fa810523c62c0c60b84bf0d6e4f0429f8c19111621cc24b842f07d2140a859d0e91d2e42ca986cbed0c7a08dc127824b21ba3a5c8548201261a064c8af530da2be3b2e14b8ecaa6170274020416785a20fbc947859e82a305440b381529eb34d3c0a74db38c92457a020c1e9008236cc0b4c201049e47541268e971eb1049636e88c90faa0486092816902414b5e0b7814c9e470d3c9494db3a41a4b5c54f863d119e188418082f3068a0d4415f8db318522e246268c4b17fa303411b852b0f0a4c1c1ae86b5261136ce3108f23049e08dc8ea824d05323d3c6db8db31d2e3e0c5478a8114fe1e347ac82e5260e4c2638293c6a5fb04a438290d8a5af48341a788cea41b092c13ac24f049a3e4a020c1e9153e233c2aa87710ed20bcc13a8009001607ec02082d1058a0dd40be818106524bda020c8cf05e62a7c13a8041060207342f2859e9e470a4c14c8a6e84eb155c2aa8275069e483404f8013016a3c8a13ac77f0ed20dd4949818100da027c138801304e93ad691c805d1d693bbe9228eeea4a313ac92884e8a5830a5c14c8ab4a57b0a5c14c8abea3cf04dc8ec517f8f224a1a7a7ca8d0532312a711ce23052e0a641408a949d97304c20f8c1a9d8b34545de854f1a1d2d3e26084cd169d3a76765828f0526346a741c29705261834610420da2fe3d3a0f4c20d03d2086c762420d83d2083416692bd04362fb431e85bf0bca3c1437d8e8321323a741d5825523cd4af60f4821b17da233c106928f84364a3a95ac5570aaa4a9c777ceef01994a5e5af839516914a1e0d392bca0bb0e341b8c30309d507a610682cd250e398c93481e9077642620f4c37120ba155402f820d059a4a1c731926907623a0c1d18e3b0efe453c49881b9060613ac16892708097012c0f45287841a0b349114e35a10a38d48485271871a167a851c07d214541761b8905d04194836579834700d947c657382951a35417616682110aae) (ReplayFast.packedGroup 6 0x18c43108bf3014e09ec7a780f186be309c623852b0f0a2d7c1798345170e2fec91d8c0a814f026431886330aea18846508c7d13421e142958b5f05e60bfc1a28b9b18ae2fac632819d02520d7408586b50e0a4f7c44c889b0ec61f3440d817b10524eec70e80a7260e0a941518223023603c40ef4bf398a609ec7e480411e9e1e2429280990c62188430c865f0b7e2fcc26a841918560bcc1a28bf7180a419e35a90671ba92fce0d4878909aa14fc443882117e62d7c1a28b8b272a303a5f9c1a90f12135429f88871042222c461865f0b7e37545af82f3068a2dec9ca8bf298c346cc127908a98a706a43c485251f92010404c86310c66188426a931508323204179834518a64a5c6305315808218cc7e480990c32197c2c88557068a08bc8d18237049e43a294bc35d252d4c4e7a8823d2077235481d52fd963e09f459c52fba5f60a3c13d8b16a5f72bfc13e8b02a5b309f460d4c1f983e0a3c13d8c76983f2fbc13e8c1e97c72f8c5f28beb067e42aa95ac237049e43ba8b8c5d51ac51c0638081e50fdd42c623684b09b4b36948c683b122e140968129087040242c294bc6b525131c14930c7b7113148ee055819d25f948ae09490d8a04b081c1029024a3ab04a408587c6841b475410651f5835236e434687571cb1458655d827d153944fe52f827d14c53ffe07981509f9301ac0208f4f8bae358a399d3470e653c6ea0b86d69e2b0c641174eb98d6a4f7a747c15125d21cca73dc4d70f1e14fa6b1c6190cbd2a0e944853894fb358c53e828f04f62a5253ecd6314fa09f45414d6385220a5413f8be2999b1e141a1819d1c924e5c57e888902de1d5c3ed927504aa1de2543cb5f14de491c28782cd059e0b441a28a87045e330e079868d1f9132be08c82f099270d447474ba58c3201025afc34f26312ca65f8827f151d29ee0ce878509ae4ce46e049f3964209ec58649ef94d20a4417f8b0c92ff0a4c1408afe90ef0a4c14c8a5c90eb1094269807690e33c6c97b47b782163ffa3d8c29127422aaa357c2931e9d100e625829115cd024611d8f4280ef171c75c4041808202440354041808201dc04881b70aae15542b8863f01664ad401a83eb00d20f1e029841082d70ea48394109884a4c4a048c2ff00ef042403b809102d60a3c5864109812205ac59d410783624b62048c07717da18f446780b102d601042cb859301220a3c9918c29188a064c91d879721564c2c73d832f0662042c0778c0d17fa0ab416f409180ee2fb446780b100824c8c0b5807717da18f46798d15083201042c585930eee1da42ba8595119e02c42aa897b01221bf425982f71972042c9d692fa812330743108e9d0b9a4c8c26c89f313de34540d484190f1e2bf490993970a7e39ec930917d0d5e1ac46838175020e0424443803103c2389c42c84eb080610f468783c5078e1eda03bc30300ee05ac04880958f622cea048c04102d601dc0488077008221d40f440918aaa07a431e897b0b2a165c2c5809123e22b149d8824d012a1ec614a8a68812b2b1468a8cf3157a1e3c0528d90812315540f4863d12f6188459d8b4916e62db43c881af09a6106429f888b110e21cc42c8091252e2d7c20286b302ea3c62048c1af0f22134c31e8b49083214fc44588c30162018402f85950b2e15742ad877f05ea2ca46ea8f1506620cf41258239165e2be49ed8227036248aa03bc30300ee09f40b58041012202541cc887509b247c21ccc4d509b235c204ac4d91949024603b829502d601042ca85970b1615540488e2323e218f44bd8095073245fc08582f515550e6619f8a7b15d1025614a8ac715c22b14855824b27610246020809101624c8c048863d00ee05ac0208777012a0e643d88d712706358c3cb897e8f631ddc020816b00ee024431e8095073215544bd85970b161ec23e9c24b04a23d2a3d8c79105ea330c943824b1c690e662aa897b00c2165c2ae855b095e04148f183991ae24e0c98543998f224a1c125825104223c6c7a540958c7a02c402f84eb09d20bd404a8d7127063334085930a812b0254665810b22fe0cfc19e8d730a3a2f5a04ac77f0efa0bf420c8095197e2f1c085833d22fd0bf6784930b27420cc40828ba5195e06c49c5409180be01dc0d3827d02d601042ca85970aae155431f8ca5262a1e4489f8091074a324c08688e322fe4c2c1258e368123155c2aa863f0166017c13e877f01220bd462c4091821645fc19e8095173901de0b580410b16164c3b4877700ee12cc26c86fd1a3501de0b580410b16164c3b48777275621dc7118abd0c7a33cc03b91f105fa1bf426f8cb9198621c468340779c4618f46798abd22c2097c0ff862105ea2af4052852b034a27cc4f78cb923ea0d7408588e50f9a1f4c40c88590f761f0470e8403080a035403b80c5073222ec04887b090ef21dc9d553b19b62421a9d5c30327554eb63c4861d1a3943b610f90e521be0edc87653ab82d6345468d878f03520bd465c93758216048c9b4c7d1111614ea438c8e5072a1adc4385213821a4d3c8f2d21302452ade1a08e8c82d70a5c0b588cf17da02c431e8ab7008102560d8809501992ade1498c131606106c14991e51d3a2adc3c9907902160bdc5fa51e58526182431085c709b2192c55bd3231835192e20f81a91df505ae14b93691c4618f48f280410b16164c3b487770c96)))) (q (q (q (ReplayFast.packedGroup 6 0x14ac38286b5250a1cb2a13c5610ace18faa11c34d280d4b5e0ce92d706d5501e31687710566501aa0ec0f3034e0d0445e92d7906220d4380c7d10fc24b5a093c6b502160d7c3c2819d10321eec44b93bb1c3a049c380541b82161ad478d5419866a3a32a0ac17f0959503601c81d8a81704cc1a593dca80f4f741939405827608c2a00c18f0199409e81384aea3c310bc8f053ff854248ea9fbc43f09594fa63b4834527ba05f41ba53dd8c5a1dc4194832b03960acc118801f24fd17f62fe83f4a7b706e495a803d102d4f662b4863ea78f070c16e4db9835236e29a3c68d01e64d1a9dcc5f50c3d4ede099834b055a0ca29dac5ff11a94eb60ce853b111622243e887db25af4b5c08f53ab8ee21da41aa874ea72f4f7c382833b11a21cb243dc87b11414e3e9e68198a6cf0c5419d812926cd4d462d585dca68f19042f285c7203939360558e4c9b1718e46c5533989d6480a98ec641153e4c5617f8e22a627106473d52f9898a069490951a389b6468a974c2b306514b663c2868d0dad4ad63bf877d01b6040a94bc4e70c7a1ddc92c8e0523b1043e461810f0d0e4e8a93ac2d50e9d48ee3b88777087e1a7434251e18d0e1a128d9c10b034e4be28d1c43f22e312b425481170745459e1c38383095142e60e583870d0615ca833c08f07e91d4601a8068821f1adc08787710eee21cc40d8750a077132c0d480f3253e4932813c43f09d53f260e481c71d451b7636e90269d3f478c25746dd840e1b723a8c49726a210bc15086848dbb080485c46d98dba1d4436c4c23984631e25fccbf904f609f460a4c0b9816459a5d2d16104fe31ca546c41918d5175e20c8c128237046c148827b1541046e5f7827f1519029e04e850d019a0fd405683de8083029c0208fc9174a046c319865f0bae4e4c97d40a780822e9408d80a70c662c9413d938f16212a0e20c84c703462a0a08dc0411d3e185c9c7811a893312bc24c84a89e9f020c118411b9d3e144c020811b0c663a7c30b8557134213547a785d50b2240348084f4f80823a7c30b865e9d3f046c05380410c6605242eb8ba50cbd05260a4827d04f630820a4cc79051e2fc208dcfc9272601043198fc9014e046c74f93d3096602642ab8ba50cbe175c2c8850f065e09ec61b8b5f05e60d145c68c01045e3044079810b041a04a40a44e9f808245c47e493930236029c02086311d3e3d3c13d8c49083230b2808cc6111aa426274fc0410c32197c2eb85bf014e046c13d8c49189e06a43c78afd0d6a0bcc6004e65a35645ec1d6919497ef140c0c384b082372fdc28780411f922fdc9e984b30c66046c2c8865701320cbc0538557272632345af82f3068a14145d08c5d045e3274079812b021608340a4c08f02912fde020811b0b22175432b8fc9014e18c43198bf71cca14646024e65808218cc3188fc9014e046c32b85d50b222fdc28c8e649817093c6054e65808218cc08d85d5014e32a465193a105e631725fbcbf727263012630d2b523c13016641841919452fde275939317ee46b4127908497ef13546514b0582163992053cfc9008218cc2ab80a727a612cc5828bf704f6046c2df858d0cae17542eb859125f62c3c04c832f0e661a342878b0697ef2c14020863317ee2c1402086310c662c642958fc9014e4f4c25986210132046c2df85d516461e1417983451626419c58a473398c21cca582c0411f92029c9e986330aae2c1408d85bf0b1a195c2ea85d70b22307c602827b04fa3a7c2878c149d3f1e14390868d0a2a14145bf8e9f183206740798f598e0604ac666c72d18a74ba40a64c05983e12cc602850f17f130163c2868d18a63014630c24f2625314e09280f30a2a2e4a618c10d0d6637f2611cc770d1a31b2602c785067e069c808882897f331b41478be6960b01048b880411f92029c9e98099096618c431985570c42046c2df86570bae16445fc8b0497f7143c6454b05865e2d7c1798345045e08340478bfb06be09ec6158b8b17fe303c29580ab16092fee62d8b9f18ce042c0ce81291eb12fe616884b317f609ec3c2832f0a2a143c2828c53049e095411e8c050d1a308c6188b8305e60d14295812b033a2fe4603814f0d6a4f7c3ec4c538f0a0cbc399868d184630c417983450a564db45fc8c071d7223425fdc2d109662fea605d0e9046e42225fdc32f0a2a143c2828bfb049e08f4602868d172e0bcc1a2819d18aa318c3db8825260d301681d8f5097f71e14399868d172e3214179819d26da31543db88d68e671e1439986dc960b0674094810b0fcf4e5441187e6814f010431980a7160a2fde7a792fa97e70cfc7f64b0580823d3c05380410c662c145f1cb0b04f62c7a582c0411f92026419780a70c6218cc2ab811b0cae16445f9827b160a10645af834515d62f8c5804bf3865e2c6420c8b5f068a2bb458a8be3a346068c382824f24e9046e6b18040814f01048b880a7008218cc08d8f4f1343268413d92d8934331cc1478bea8237029c7e480411e9e01043188633183e046c13d827d182609f413d81a90f121c842ab86190cbe16342c785910832318473d868d110e222460a885911724c741e183f511aa027428391671d3e3064127936c823718c4319811a90530cfc45e411b8c32197c2df858d0b222f8c1478c6b08323184666868d1726146c63640a7808245c47e480410132) (ReplayFast.packedGroup 6 0x3cc9c6812b18a526062ff822e92ef259c923803f0a1e145416882cf05fe0a041498be717e24d1c5bc4967807e0a0414b896718f218347dc496785020a4c4b382ff17d5259e17f81a905020a4c3108bf10c1a0422092c4d703524e8c079924d20760944444816f0fb6052a03bc2ff153d00fe0208633007e25dc03b812516762db414a828f14d22c34287863312762602092c07712ee00fc319863d00820a5c59e8b3926a2144c599841b0b8e4ee49df8b3e80ef0494289812500ee25dc01f86331a2a14643198d711a9a0e643c889170a3e2f5a48bc33d01e64b5a173c01301724bda092c9770c6601041738917024a4dc474e850f13010496173850f008218cc4bb807705ce245c092828f09b2296c31985151302259c50f941d14a9296e6268c35283a14545c441258c66347428786331a361e144fa8cfd0d1a04944c0c1b91f9202c43b48817012e4a5c8f9412599fa136460e85cd024a03cc28a8bbc922f0b9c020863300ee25dc31d863d0eee47c446789171302496452d8295034e2b1c5748829106221cc46184d9269e2b5c8d18acf25b21ad417a935894b71ddc319897700ee47c40208981122e4964173863b0c7a33cc55e8a5b23464be46834a5b85ce1454319807712ee33f468e88cf23e22ef417a887519710b9e03b8977007e18cc0208d711ae634543c2833f051e069c622836b1062230c52d881b10e618cc5238a4924b218f469b8d71269e357417a8ccb0d6a042c9ff82e694b735345aa922325b101de03b851300ee146414b803f12ee345c67d84d1008218f4678863326a213ac2e3841b23551c06a0b86da80ef0a5c4bb803f008201dc28a863327723464306851b1a2e18cc67d84d11a2e4d4427585c72375191619c8ec3155901de14b829312ee00fc0208a5b1f9201dc287863d0ee21ddc68b8bbb13da306c6788d190f1a0d0c92c852b0c1a1a7417a8cb70c8a1c143818cd525163432322c6b506ba188444b88d10e5d01de52d80b1008218cc9dc829712ee00fc3808077177e191467f4077808200fc4bb829714b61c040588633277201dc5e08d010c8b03cc9a893db0c8901de020803f12ee0a4c14b8a5b0e0202c431993b90c1a29841978a6d26a201dc34685c705a246fa03bc63d0c4233b426c841b05ea01dc6594a6d8c1a364c40b4a6192ee010431993b9052e183431e8a6106862ecc9a885c7083646ba530c63326a2171c8b247019a2e2eec68c8cfb033a0d0c26880f30d1a398446b870111b1296e14c829712ee00fc95e8abb158229cc52d850f2581296e0ce834301e61a3473088d90fc2053409589ef8a0a2ae24bbc57105fe01aa43ac78510e921de127824d1e6d21d60ce84d101e61a34a0d45e985fe2a2217ec52b27bd01b60ce92f0807f18cc01f806d05fa2dcc201c29716790bf6036803f0c6618f417e8b491676134c20c8fed17e60cf45ba851f15f10bf6036803f00820a4c14b8425160624a4493925905ea2c9c35a85c70f1e188443a8afd0c1218340d18b3f28822bba036c571007e18cc0368b73053229aa036c633007e27bc3c7863d0c6614d4562803f0c420a6443b82f90b8e298435a887515fa18340d18a5a807f18cc29a863d007e4e0c03683991a7a0bf468d90ab17e60cf46ba851f17b501b601f829700da0bf4201451da04e12c2201c6330c7a4e0c3c982f51976042c83c42fd807e0bfc036c633080615c474e403f8c6618f401f851d00da17a417e841919e632fc08590b3067e0cf469f851f178d0bf631980b10efa14d417e45e985ea01b428e803f016218cc29a863d0efa25dc2f482fc92ef14d40c98419051e33ca2f4c041007e3f24319806d12ee496428e80b10eee0abc2f490a703621ec6034803501990bf617e93a1197117a63c785e90f620a3ca1d8f088f63341c5de923b253a33f228ec04100da14740d484251cf6222c461829709ae1e3c31993510a6a188417a85c7021237548d5860d09d6146465e451d8352109426b863326a214d431085c702123a0c28c84eb235501b62b8803f89ae06a4020863326a214d431e8ac51cf6222c3e887b1119e00fc17a935911ca29b455e403f8a6a188414b82990b8e04248d586090c1a093c12a823d09d62b043348fab21ce147401f806c8f630bfc31981a90c7a14d45628e7b22ba222c3e884d705e61ec454588e517f9457631e86330a6a2b140d4804126a20bfc14c82930c42171c084860d04a62a3c1a8915ca8831a6c9d541ed8ade15b415a82b303da0092a1fc23d205950f634d874ea3a3474492d543b867a2e22a1cc7710ed20fcc3a74ec386963b0a9d1d03b02de46ca761c2b31d8532d63b88777196632d4655928b88860acc34251e18d361a122f4c1a91cf6222c46184d70ee21ddc2f491e1274546ce079928a94db135c0d491b31cf5296e536835314b54dc64fc829714a526064c08915052a27c24c0c2970532241248bc98113ea0a5448b4981852e0a64483497792ee27d4147898092ef0a4c14b89768d5f07240e381cb26e1100e3578402a86f1ddc08c943503c20e0c92c81c703960bc2a1ac6370c761ddc1c390b924b2071c178543388624002a18d0b9096150be27093d2a6bb10641ca935d0a7d50b62d585e0a6bb4d7497a5363802e0e8a6d2cda526c550ae0d684210a7d50a60d08341117a1dd496c53978d6a1e143469396a50b)) (q (ReplayFast.packedGroup 6 0x396217ec11b007e0bf432293d30966143c28287b718f232343c889168f6f06743c283430f6e31b46428829025620d441787e1117226340a747b78f0a0674079868d10123d6463847098ade15b4317877105660aec196818902764c8c8ec85e30cbd19160ce8c7319461e444148831106a20b4439884b1012321c0208821133e268c93f863118fa14ac310864518ca4f7c18a86b3054248ec6484645933e268c93f869d05662b5a17ec631007e135c17e8c8318f20cf40b442fd89ae1e3c0ce83430a76222444988b9106e29a44148c710a0e06743c784d70a76224c41b882911121f6c1a18c2318da29ec079825502a1046e01f811b05fa191413f827b05fe2972367d39502a6209c12a87e12589191601f811b14be0a4457f82ff05fb44fc13f8295162d054e1a1939523b64f5208dc03f0e12054c17e811a8a132d7c5cf41538f6e054c13f827d15821e142848abb0a2a29cc1a1819d0a1e2ad4079868d1eb227ba284c04104fe09f44828e23120e49fc560835f0ee206a426b87bd14e619142848ab50d1a4d5c382940b155914263b88041120a388c483927f0c8a1e143188ab30a5629f4310850915721c0c9ab853b1116221c46188970d9e42923dec4d703521e1413e827f068614ec44487db117229a455c8507156a03cc346815104aa37020a9ce230f6e01040a988f9152a23dc551927f034e0cfc414883110e61ef454e851514e21efc54c880989a250723dfce230c622a5c317877723464d3c54d47bd89ae3a320a9ce230f6e010414a8c79131e26443c2927f02a631cc28a8b930686024c3de86090a1e31e46118c6d01e63a3a3dec515172618c463580a5034a18bc3bb865f0b7e107426c80c50f7e1ef442387db257631bc8d18fff18d9054e3db86211c4618c414a8c6b18f21e1426b942b110e22243ed80410a5629f40a98b932816317c9ef86b505ea31420a9c1a50686024c9e0815318e203cc2838c6c8e1300fc02087091c4618c43db880911920a54635898f132249fc2898ba50f1e135ca1588890fb6508c62f851f1726024c96248c9901200fc38487b71c46010447c8a9511ee49fc289916109ae508c54983311d19202601f87090f6e09fc13e88090a262aea404c04104fa09fc4828e23120e49fca118aad1012147c539480982520cdc8d9851915691ede3db8aa1052a31da3dbc27f04fa2afa384c03f0e0e046e17f811a8e0f144c2f442fd85fe00fc2f480770c5a0bf413f827b150e2ca217ec5e90a2a0bfc26c803f00ee18c417980410c42296c9f4819d14da0d6c53087850e0a1c1c35a82fd152e1edc295889885fb0a444728be505fa1f32383ca9105222f7a2f4c0f12726262413f827b0bd21c1c0788989007e0d4c13f827b12e60bcc26b878f03521494318872104fe09ec0208621024a4fa417f8a8511e223d453f8a81043e04a40f2c10b03c91c1e078803f272601da337c5251bfe49320f2c6b506be02ac72788091192226c1348dd50dae1c1c38481e50af24cea078c98904f6188433789750c62261404c82ff01e231224c2c27f04f617a24bac66f131209ec4b382ff188919be4c4827f04f60d7c4b3803f00821da4310852503521e3c26b866f1e4623f49f4897501320bcc17f82bf16f62e344a4894b16fa1ad48a9927f0e0a22645c1923b021e2e124bac7691e4625ce17f8a6e91fb3c8c17f8b888cdf135c3c781a9131209ec1af8967007e01043b486210cde06dc1ba82f305fe0b4415f832f068a049447e863112e626144c18c2d180230dc93f8e110156042c22187c7188525ce3c7827b0a76221c444882111724e545348c0712e625d4604927f1203110c70848fd8f1e14941af8c4d17fa303435a9309272919be03b804127d218c413f827b0c420bcc33782ff151d19be26b878f035214941af853b1116221c40d88c310424e5447e8901154a2abc35a935b0156225c36b866f0d16049a3e3c12b0f8d04163bf877d046202b40cc8105024529a63c7854f131b09549b64989807e26241a9939305fe296c53481250a322632536cbe105222a4a4c6ca9905222f9a4c4c967007e01043108a6d131226345af93e905e62e3c5d08b9b17220d7435a87850a4a06a426b9288958f0274a00498d8ed206dc1ba834f173926263b48a6d036e0dd44b3803f00821884563863105e64fa416882bf1312267c4d18ca318fa315c632927f1c221e14295835d0d6a21d4382842f190e226491d8873279232424c4c19d0f1e135c092898918ba1edc445924c9313135c3c7819d0c4214ec445888710e621e4567898915ae1edc4c349898f1e14944c68eb913112b5e93f8e11247610bc22193c92686323a567c7b718a92b1e0ce8c9f0f1e135c29d82f311161edc62c4a6d92ce00fc3b48a6d158e2d7c17f8a5a958f3c8c5ce4a6d85e60104310819d00ee18c49f48a6d153a328c63e8c5718ca1e14382852b014a0d749154a6d85fe135c3c7819d14da4dd45484a6d85222f945ef8be1014a0d748ea4a69953a0a445f54a6197e20a445514a5b94e20a445bc4977993e3224092c78f0249259e4b38513007e25dc140829714b62e4c28f896694b70a5c140803f12ee31dc3c68c73024a31b428c896692ef259c01f93932639259e01f82810526259c5f782ff1d9d259e4bb8281007e0a5c4b38c790a1e14542828c6d18462e4c638819d0686) (ReplayFast.packedGroup 6 0x478c702938e83cb029c020812106be09f407881490a361e143188bb312ae256493f850f177606a40f28263110e4c4a131c95912ae49fc34e8631176614ac31093df112e2e9c38182b312022ee20f2c6b30d6a2edc5d182af24750526053850f0bd1029e078812104f60d7c08d80a70bd214540a482ff1719052604c86310c4205220b4c65f0b7e1cca0a4c785065e0d1417f82f317062df45c08b7b0d1a4a12053c0f1024209f408d80a7178214540d88d0109a218c467b86210eee3464275878f03524d7420c8d0b1cf6221c42c92f507262b1c25740a781e2048413e827b023600fc02080a7037218b49a493d306be145425987850c621dc43108bb517662dfc4ab89590d1a14ac93f82f517461ad436b88bf112e4f7c3818ba703ca2ee2053c0a70672094411c832f024209f409380f10c5a046c01f8041029206c404e934909d63d920a4c95712b22e9ca03927e824f135c2688cfa814f046c3c280f10c5a18bc318812104fa00fc020877f0ee21df43108777024e14840d8940b013a4d24066818f09d625ec1c884af014e1ecc90390ed19aa333c66981a926b9049e2868bb523ea2eea078c0f10a1e046c07893d3096606e401f862d269204840938099059e0524197827b068a0bfc17982cd186e304460080f3043e042c7de824d0b4d052604c82d1065e067413d878502d20d1417f82cd1986301a093c11b01e24f4c259819d0c62048413e835f007e049c0a48cf71a0214ac05580f305ea32f4085811f0f9a1eec09585051a250796159900a824f048413e8041007e09a40ce811b01e21e140b481b90c5a4d2413d8505024e079408d80f1037200fc31693490286048413e80411c661aac93f81c50042276c0818cc283cb1e140ce89e513ba03cc3468f58824f1c246688875024d05a69ca812902a6209c12a92c2824f300c17a8caa81e3010401f812104fa03c4134863102d2049c67889e913da268493f80ab0a5634640ce835f03ca33549ca8129104e0bd40bd810b196d07962958785033a0d7c31085070566343491d812b0e0630c46824127808200fc090827d04d218c40938a0113fa052467b927f015627ec4ff84d70f1e149422a819d06be18841318cdb043e04a417a81e51979098e28382b31a2648ec3e3810d1a15049e26b878f0a4a067413e827b00821dc4367853b1116221c44488b914d20bf4131812724fd098e0e481cb13c6402c4e2412788aa1a740938cb505ea141c60c41278cce230c40d86210d6a37549ad93bb021e1b5c2bc81c30542098c093923b13bd0bf628389e484d318b4317832f066e0d0c50089fd19b6501c2b94169823603c40ce812104fa00fc02081691a3227a44f68cfb0f0a1a3493f80f31eb2343443a8e7d196e3414222933882d30674316863104fa01043b886210eee1e3c26b816919da276c4ee8d01015649fc3678cd10a76222c44388890fa248a445c8a69056633e409f832d043a0414134817f03b60bc49d3810b196505a626b878f033a03cc92691b3111605bc9754121824200fc4b38169173a329428a8989193e31d417e851f194d0bf619f91f50a3632220b4c2fd0242259c01f81690a32329a17ec12112ce00fc0b48ca70a26259c01f812112ee32920b4c2fd0242259c01f81690a1e322217ec967007e04846528989193e31d426b8ab682d30d0c4b3803f024232943c2819d101203cc3468c751eb217a42828c98824305a409093930235048617e811b02d200fc0208ca90a1226ac4d4927f01320cbc3b887770242322c5fd8ca10f121a7415f842f0d0a110c64d442f935626a493f862127d20bcc15f8c6718b648ec1ad8c95097e1adc3374121833a03cc2178ca127a614142598c9b025605343ee87d1024110be079878909964eb217ec1690bd2144c08d81690bd24f4c2598099065e00fc28785150a0a0bf45d08b9717321e1434687030e5a235c46192d90d6a0bcc5c742fd823605a42f480990a1e0b3c28293d309660b440db803f0c5a4d24197804127d20b3415f87bf05fa10bc4cc899724fd10be02087bd198610bc4d789ad1c211efe0ce832f0c6201043b886210eee4fa417982cd057e0bf4342835b085e1ef46468c7b18aa1e14382852b0d6a49823dec129033a03cc661814d193a1f64385887909e90bf66348cc318c505a601f816905fa31dc3188c810a26328428f8b9f067a42aa17ec1690c6200fc28982fd0f7a135c3df85190c36144c28f8b9509d642ac20c825323591efe28f8b9285fb05a4289803f05fa31cc3c8851909b2245c64342fd89ae0bf419e8e8c85fb186c02087710ed2263c4c8927f0a3231b417e832f28790bf60208991131e49fc8d981292846317a0b4c631023600fc17e8c81195231dc19f87bf173e145428d8ca1275e05a23dfcca918ee0cfc3188c81215632849e9850f0966507464547b782fe500217ec2fd007e1edc28a850f0a0a2e845c98b9717321e140d3833f10521a343818dde8f6f046c17e862d0c6200fc3de84d70f6e320c63c8ba103624d2428d8c0509d605a411c90e48f7b046c3178631007e1ddc6398b9b18fa069c0d8809d0a36033426c84eb12f6063c90984af19211ede17e803f09ae1edc3de833f1d191ef628d8b928f6f135c17e8631007e01043db833f23ea05a463d47b78ee2263c4c88c2318da2e4c93f86451d86317a322c7050672))) (q (q (ReplayFast.packedGroup 6 0x1ddc28982ff0c121884181803f201a27dc13184af095a101c04689fb0e1213640848939126a10940b349fb8ae611248ec49f79eee412c12090c493e71dc43bb91e081e34ebc0788b53099a2dba4f7c3b72221278e3ca836e93bf034427649db8f2a19424d5d1f91fb9201e1d883b722150ace1a689850566072c6c542b3869a0acc4c2426585d2201c132410989b22bbc59c81a302122cea4c6c7950c99262604b9324930b4a0ca02926492ff11fc27541a18b4e069c0d08af692ef25dc19a8341175525de674833317b125d6382812912e7314c39749679c9247049834927a7064e146b849178966245a264c68d09924d5a06ec03701ba040a40ec69b05bd201e403881c922f07541314901834e067453948fd91721ca247cc7bf0049168e01a85a2818b4ab406240eb81d6114247ac4271b9923c601a806491cb06d48f941538cae054a144c8e505120a7447848e591ca2b82144cd150512327a478c28d18e5239654e828b157503c626c80f0919319b46f348478ee21ddc5fb47e7870a0e041fa47dd884a106c5a347bf8efe1df4071928e8f7b04ec8f347b383724b4a399c21105e10f0679683c08e13292c26a893c8c7f15942b5863e8e0f1e441b541278706049a337cbbb19aa0cec68c4127870a049c316c0b3082117a63c787911a29169e0d781a303522bba265c4cb098613642678d4489972d3c5ab84b716c110be2ff823485fb389c13142d98b1a4d420a4c555029109a668e8bbd0676335a131d3a5276507568b38e9e82d32ce40ce8bba82a7162c9a841498aae18fa093c56327b101f63bf877d00f701f403d8198824b2a2420c8a8480af015c1d141218bfe08c208dc0870331043e13d8c6e820b2a3463940af849e4372053c41913b100fe01f80a7015e04144bf89f2820b00fc053905d015f046c08293d30966029c01f80af25f602641688121065e18b4318862116be0d149c982f3059a143c0878b19164a2bb458d8b15162614ac9cb410f84f6043c5838b110c121a340b4410f84f62bac5808b110f0a054a082c03f014e02bc5f181210236043c3c792fb01322d7c1a2939305e604145928aed16362c4c0d19152821f046c053803f015e048497d8099068a4e4c17982bf25f62d7c020878f020a2484491927f2476043c25e8b1c82432c8c13d8b0e821f149402086210f1e04144908923164a2c7458a8b1324fe1acc1ad8705021e2262082c27b15d62c043678b10815f0bfc053803f015e4bf43188125020a18b4317804109a610640a481210a3613ac0938e17085d052601f804105fa186c28c84eb21ca08f48d641218c4200fc05386310c5e0bfc057812125fa049420c810509a618b40208777029213ac217916722e2071493f84450a41048697e81250832041426984e9073e04848ca8395163905263c78149164a2bb455b8b168293010413e8929124e2cfc577927f0d9e48ec1598b2c824f13ac21791ab03aa47a48bd83ad12f64652092cb1904fa2cca057c11b007e18b40dc93490a1e4f4c02084e7015e197c0928e170419049608d93d30a1e139c01f862d03724d24282851505fe18c405380410eee026c04b812704fa24844918124824f025c04d93d30a1e139c2828515037218c43bb8929124e049693f82630e1238140a040af8a0a143c318877726460fcc0c780af1bd601842588149004215bc22841218f1e09f45998aef166a068c269935c820b2c8c13e8b3c814f046c01f876912ce048413d80a7020a2fb462581b706ea23f41a293930bd20b3416782d113023134661850f18690416092851f02360494053812104fa259c01f851b05fe346c68e878503621dc467e84d10d1a145468a81a90c8a14ec66b888b02660d2c9c487d10bfe0412092c0a7024209f417f89671a362ef409382691a3a3454092851919f909a613e8d15024a33f426b878f033a0d0c29d8889117229a42838d0e824f143c13e82ff177a33f409385131a39049e079819d0f0a0d0c3468f590a0a343a053c127014e18c4090827d007e01045af940b19b2260410f85151a2e4b3c26a851b09d64392093c0a70c62048408d803f04d2049c28c812104fa0bfc0538d1f008227dc4fc927f0c6233d45df812705b2143c68b42d984fa067431087890d9e13549ae8cd91a120acc91d4127814e18c4090811b007e049c134c27b183e2e2c615809927260d140ce82f3189e303c5ff93950252042c7278826824f029c318812104fa00fc02082ff177e27e467a89f719fe03cc93f8127284633647e881291506144c68b4127808200fc090827d014e0bfc5df826919fe133c079862d0c62049c27592cf085e402416c915a824f048413e80a702360bfc68f8041177e0674316803f03724d2417a8cbb021618c467a80ab0a5627dc4fc927f06be14143848d1119b204ac3f340f189aa133c6a740a7814e147c053851901e2029c090827d04f600fc0938bf916fe144c09289a085fb18b41178231069a021c9ee412781e2029c090827d05fa049c265861b0432197a284cced083233ea265c62d007e13ac30d90108887006c081442fa10a093411b8fa911aa439217ec513014d05260dc862f0c621ddc40b8e3b031e02b44bd814883cb38e482f823920650526258838704c503c638380a7824209f407880a70292079428d8bc0855f10fc27442638c621dfc3be877724fe) (ReplayFast.packedGroup 6 0x12401584e727262a8e34f869b0d4a0c1c08c943703f22a8a0a4ca73029212160158a7b00761dc43b480490e9e0d443bb8069002a01440278ac7090a2b2253dc5ab0b1e1782242c47b0722144c285855922790526242804902921dc43b4874f06a200ac5f6942d14bf29cc4034749955a2b047d68241211118de00a81412491121601587710ed201243a7834d01622bdc31b82bf0e922a743be939904664bdc10681f505c20bdc2f28a4b14be2a842424a5f8056014415f835114be06e453d4af7806a374c4384aeb88ea118c2328fe295c32b8412d8249205d2b867af82431e8512168998fe1226e43f42429138953328ac51d8431143d26164c2825d048e096479d4985930a3d041218f5c930b096c4c24a97952e45a41d9917c952f0ee41d59196864340941904a6f801e005c03440498056144c3bb804914de075c01f8a970a3203c254bd131224e0ec41db911b22222a1e029939c94e7014c6f549ef87560ee41da919688af23847fc846508ae405a4d5d04b1eee095c8824203a09644c410190a0809301242898a9a809300ac02485978072165a15ad20d26163072024c513009101f64d58f10809300ac3b8874d07da2bac0fc939914de01f425985f50e42187428c851f26f2049c27584e313de0c045f68a8f1c76169c40385b300a62d6424d82b5131a009c543815500922a5a4d5c9ab076e29cc5704a97952e40cc1228f4680932a5c54c83b7211a3f1c7a68049212d2bae058807d102e2baa576c03725692bae31d863d12f61dc43b4802b273201f42fa877d0eee187428c84eb09c60bdc0fa80b125ee38ec3db94311b692ba62d9840712f507e602881f894bf18ec31e897b0ee21df43b481f500b20bdc52f84eb09d248eca1a4ad78b0213a254bc257047e2a5c1018f6695332b5c54c4ae1a372117c80e4ad7847e095c7af4a7ba48a07e2539c45d08d229ec101901293573c4453989ab040646148c64a7b88ba11a47e249ab9f823f341018ffc931b29ec4d58f8c82ab055488345978b2e076203ec51300f90c8682391290406427a0aad03f0406427203ed393005649e401a806900a22a6c027807d17da014c53783f1100d01f6065807d0efe03243be8199006a00ac94d88711fd60c8416f815508fe4ad23fbc7f713192b3e1a880988e931dc43b482d70e912b1e551830695832ab48744aa385ee1dc43b4877713c60bc415f874e93c72a8c18348b5916a278a14dc4bf1a0d0a1e14382830536327a55fc793256e1942534ca6918352aee5868b0305162bfa559cbf517be0a2c5fe4aaf961a12fc61d4aad955a090c9734aad9e8e09248194aa584ae3da2551c2c505e12a868e9824323ad2a763b88769059a49d2341c7710ed21a0a4c2c24904ba40b2341c5ff13020d3434189848fef1fdc81a82491e9526368778fb50482424a45ac8b51319276e4ed92d495371a9c34f84ea93b722d44ed4a99a05e09147a14a9784ae08fc7a949ef801e27ba024c14700912a562c2909695270bac16f4a918b0e44e20fcc5b503f111be2378ef4951f48042c38589222d2a362538502950f2e0c8b18c1495034314121913294ff44d42348fde88eb445c88884671fb100f601e84751de929ee7c6846108d2443a539d06f1f82118483b4a71886203cc80345d78832175c13e8be493f727ec88a49f3848642fa15ac573074a009415a844913e529be2d58a6d8b161782143cd15050e31ca534cc4505162faa530d0c7220e08fc8264a5f860e078427449ef8042072c08182de8b030c1c15f8cae86e30dc426984d5161d0dc658584d9188d075e34f8ac8805700ac1b88303007e146428980f10b02449c84c81d71c2e0e44452c9ef22611fde12192e48b0300ac1b88303007e146428981ff013a026c06480cb01e24ad47ef803f0a3203c489991270e420fbc1f49111224217b42c0904b1c2e0edc89845818062160452e87f70fe6210c45292090c1e0edc89a864105b244c247cc1cb11f11a0e162874e86e3144c28c837081d71a0c0754a5d8b06074a52dd269049e3eb412692688f93411c12d8f74821304243e4911d0756444a3e4c3b30772442a31fc7c90c7d292e352859e93ff41348638243226d27ee85f8243208124e682182432181245e89590c30486411a403c917100e444c1d4911c922f443488c83ad22511f268e190c9047e413a325d0bd049244220d0c245238a43220b4c1a102d118fe85e9109048640fa2d3c34d0655147627590b109d105a62d3816883db3e4c86e824120c9023609587c88057086c015404b9fde1094994402b811a18f431d897b00c23f242898777060600fc0158381003e245c02587b724a20422025c513011a18f4181803f00561ddc7e480610c7625ec00f8917016207b4353804a83db0e0427581088097007ca1c834d04224bda015c303007e023431e863b12f63f2412f861d0a2607fc3bb92590d3607b43db851d04c613a47bb91312236084410b90a12096012c01587fb0fe206fa0f6c06101623f243bf87710efa1ddc04b80cb23b207b49cf86848567276449489f50c9627b2046c51f01190426898911b075a4442046c2170c360fcc02f85130eee049c3db808d284e18fc6f58e07060600fc0848167895e098c89891270762446a084c30300be37ac3bb851324a102361f98e3b0f6e17d430d81270c3a0acc11786390166)) (q (ReplayFast.packedGroup 6 0x36bc03a843481030194013838a80f700042aa85270a523b041d883bb1d5a3af402993f909363adc335807b00d601940ff8027006e00e46e48e0908c210cca0181be80f7000476083b11d5a0eec75e855527f2126c75b866b12f6014c8a7852b0a4a02fc059807b1cda1924040886710be10b2040c5270a5210ec21980cf01a611549cd8dc880f719ac6be855d0ab6149c2918529028606c40cc812f004e00dc6e4846108661f14902407580f6032c478400180021644704858b1d8e093c736403d8c8e39b2000c5910aba156c2ac85750aaa148c1da83a90796000476c8d811c3e3c140298033007a3c0c25380750716482422a8de124ee00dc07084fd004a02dc0cc815b1de901d6029883b109a030412c8eeb1d4e10246c0855d0ab6148c12d8dad006a02040ae93c2807b149c29480748003164429385290002383c019803d1daa01d622e866b079222c201ec033007a096c6d1403d807a22c441d884d01820fa4768403d88d200f46e740018b2215742ad85550a463c149fc914f00a6126c0008d7f1c3601d422a84691bba2d6401b85d900ca13ac05985430f6601ec9104075806615549fc849b00a622c441e885f00ea096c6d54075806a01942958525017e10b43238e768003014c2ae855b0aea149c291852908ba19ac21987b5000221041c592091c8e009c0198dbf1b1e01d470980810812019421ac0250196036a1e5c5910b1615d42aa85270a523b847158f1727f200cc24d8f0b08ba19ac1c583c9a55610ca060c52b0a4e17b41e4407380e60f2a022c0451bda03047668031076e0ed41d48f251e3a3b942d7805327f2126c787845f086a1ed4420838b0b1238c410c847688db11ec8f440c1808a37b401d83ed1e5603046dd88631e3a11b42ce8b5f1c6111b61f68f2b0a56149c8f483e508aa11b47798f0f0bda0f24451843490c703046dd80451bda00ec1f68f2b0a56149c29283bb075e3c947728b5707ca3bcc2f683c910ae213c3fc885f085a02fc56481ff043238c42c18e56818300ec1f68f2b018239045aa40c1808a37b45a9886307da3cac295852501812d4e22a87b5086a11c478744358a4e14a40698434808b2d4c7668b791e4a163c022848923d12de65bc8b531d9a01141dd91e909063c725bccb531d9a16742ca8e311e562d7e1278e8681832d5c060842c96af191c74340c181823a1a5aac25b1c612d4e1db8f2507523b9410d8b58930306bc96346dd9302503c8f546bf86ca1afc3c0405d80ba1b725a7c5d50ba215ca59acf9b1f460eb47d940b58f5218cc05a86628dbb16ec1d142038dba080a596c6c5095d2ca618e936e90c318cc8fb886104e52bfe2af85570bc502d631987a90cc2184c92386330f5219843a6852d06c20bfc1a280b50a0a2bfa332c66523ed02d6923863305e60d1405a823304e647b405c81fa816b004c05a81fb23ed19ee33f867b0f012c9e36087810cfe12c2430c0b5046520fe430883e964b19d433987809647067c1a18093029d2c7633680d90552361c21b4b1b8e061ca258cc7a124292c5e1a0808c962b162c2ee46b98d761ae42b948fd8d7a137437e48ad831e10523acc7a70cc51b6608684c5269906960d281228a7f1e4c29f464d8f1a1b64326875d0eb21b4c47e88c08db322b446186d88a7f06b4215853e894f129c02d83a496271af42574b118bf20f7a583c5b70f012c0671085dc95ff492c7104afda7ae00948c1805104ed09e60e3827880cf003c00b806695d7164c72e861e95cf0a545734a7fa57a346a23acaeb14fe11d257bc56526c5130635984c11e312b5e2aa855f0c3d2b3e033804d00a61052564c05300cd2b1e2e385cb18812a8e2fb861e95431d943304a9d8f4647ca540c5af0bc129a606980d1228516ae2d59420945b0cd45be41278706049a4f1d04d208e26261d8904292ef2dfc610833b1805240619a8bdc8cdf25dc33747f784da07e2143c28714d11c4e1068a80807b057c01e45a78e26169a3f7c1a512011a9636093f68bd31e342f446818c564bd22fec5bb247116d608986808a23070c3f744bd8b6a3ad2093c5b30ae504563c7853a80930124015863303f22b3c3bb81270d4a1a6c34f8e330229049e02481270c6200ac3bb84bd273214443fb81d70a32142c9f085fc8fef049c02486fb0cbd1a0e006801500d118de00c80688a2300ac9cc87710ed2049c3a7834d27561dfc3be8035019601a42858636897b1dc43b481270e9e12f40248633024e1a0c54e802b03f22b3c3bb85110b024f4c13187f6897b0124317802b024e197c2f1855d0ab618cc0fc8acf060e2624563411593c6045418341ed83da28b449e41ed83da24d42628a2683db135c25e892e829326140f641278c360126024802b024e2a8c3b481490056012431e8683153a1dc43a783510c7a2fb4550862d07d22a02560c3a922352a860298069006a2a068e98aa123ae09047bd44859502412a093c02b14de052431e84850d4a1a6c0938d8a890b00ac560803b090a014c0344ac1809205243b887690e9e00ac31e851303f2144437d82bf153a3a5c28c802b0c7a1dc43b4874f06a22fb427188070ee21ddc1c18053093601a4342800f1b1514461a8877715ae160428884e682930524024802b15822a8e9c9869f007e0b1416886a7153a1ddc1838aa3214e132c034803513552b060a486a70d3e) (q (ReplayFast.packedGroup 6 0x356a074c153008a0014259802d09be03a428985270a0a14540408413023a1a345b58bd501e60e3a08ec52702e605b40bb8b6917a603cc08e87cf0fb6495c0a54153808a000400284b3005a136c26f80e90a26149c28a81530a8614140408631086a35ac5b48bd3085203cc56e8de501662bb221ac005008a149c346849d16d5020629585270101054e295852726a2054c3208631007e39c4740857f086a1a342828d328b3b0a849b34549881e47ac24d839b031210b428144a7908e103a219cacb08523522216c7150e3215ca074c4df000a1414074440b8c6247aa1c7c75f02da05dc3aa870081d3136c259852701d10b1e76e83a91d81062e22a84ea811302cc20a40758a4a149c2958d311aca10a456c80b3060a1784a168074807b3b049f38de4805b14ac29385290a4a00b41f483e7007a34a46aa8541010a355c21487b315a5021629385290a5647ec694403d8a5614a4292850507a634aa016c3e1005a0f9c76383e91b3e0b1c2938525010a00f40028ec109be179410c825b1c11021601683e107ce0b1c04284df011200fc73640898a824cfa042c4b3008a14ac29385251a623b1c0bb8755270e34348fd879b1ad21c9c9438b6480eb16bc20a403d807a3592016c2c7071e00140008085005a062404483df00ea137c1d4818b082a10b476e418b8a4e0114163807509b6137c042802d0a2a12cc002849b01ba03a65a8849d1a950376234845d01ba377203ac2c7071e0214016808907be06241c2818b093603a420a86310a4e14946b28a33000a000403a418b8a4e14941638b65071e0214016808907be06240c383850966001400080450816105424f839b03161374253418b8a4a149c519818b0a46351c219846908ba055c6ee4085858e0e1400080450a56149c291852502fe06040c18543146634c4042840b082a127c1cd85491a8e11a422e8ddd02b610ca2a4c525058e150c29384b3000a13fe26e8b65094f359c24ec75f02da05dc3aa91fe8867148491b84ea88171ddc20384b0810b000400282c70a56149c29285431a62060424d84150c6228cc1c28d8b0b6a35947168075875210a476e8ad923b250b2016c2c7071e011429585270a461494016846b093a01d41ef8d311a46002c042851508d23bd46bb819880eb00b424d8075032a1dfc20a4075858e00b4235849d09360e1402285270a4614940cc8931010a102c05d80751466351c23485230752373c070933c80eb11ac29185410cf611440068064805b00b4163838f070a001400080450a56149c291852500ea11747838d7f086628cc69883d907ae0f44258803723c510ce23f838509be145422184a707be0f641e884b1031e1054216c63126a10f462508409033101d623f80ef09661d7c293816d02ee1d542928d4709be2d443808d4a805b01142c283e907a2117403a87b5108248241c5802d1b110f461f383e9071e0b1c21980450b0a000429385251bba36ac78584690062096c70d83d11a8e137c1d48ed50b5e08642f143d189f20e140e283e70a1e146c26e83d1085a18c455044f98a56149c2928d3109b6348a219c005008a3c1c6f2845d00ea1ed473942c7871e00140008045058e152206fc4a707b2478c08184b101be16bc2ce43d18bba4d441ec85af07a110b627c8d7f0a4610b405f843289f3127c1d48ed4886718c41e884330f0110b6320852b0a4a0e2c41f842c858f13fc27c83850a56148c29283e70a0a142c1e985071412349469d846908ba1a347838f0b1afe377469c83d90e4e1bd47528e21058e167634285728a9313fc27c838f070a001400080450a56148c29283e107ce141428583d30a0e3b046be8eb71d8e28246928d3b08c21c9c1ec868d1b923a8469c82c70dea1a147108572894f003c01081028887002c22144338f5212842048fd287b316b4360857287a322b4928438f87b2011429585270a4a0f5469884db09be144c69180819a661a3469a4005871e0f4400283b70866367c04086430a561494060884f10be10b40298035242110ce1c783d1000a0edc029825b000638221c7c38f079700041e543d1871e0edc00083b11d5a0f2e23d8390871f0edc1c783bb1d790e3e1c78005000201141dd8f0307220f8422a8eeb00ea228c060438f87760edc75e80cf800211c41c84005819e00141db8ec6800b0fcc00242a7a3d602cc0324005819e0edc6cf83b11d5a0014153437f87623ab2153c2a71c11033e1f683ef1b6e033c03983e11de1033e06783bb1e2e000402288530f6a01d43038f0a819f000422a839080f314ac29380790be20f42002c053000700e42a44001808a0004001859d0b2a38ac1f78db7049a3a02001c59d0b1e000c71283ef04b636ba001c59d0aea0ec41dd864307c20f2c1c7838d0006384c1f7825b1b4d000e335837f0a4e14a42f680c1086a215c42987b90e4e1fe43da8075087611840028003019e1fb42e18a5d1c06507c6df43cb8b3a15541e5843304b60fbc6d193fb1b5910d62f680c110aa183a219c25b07de36aa1e5ce0f1c3e4fec70d43c9802a040a153c24d1cd902061f48eb08003000402240738a56149c039407b8cda0a9a03ac5270a5219ac21940018aba156c2ba85550a4e148c294800100f60edc1da83a91b0a3c4c76e897b229e014c9fc849b1e0e117433584330f6a210404080b307164824013802d1bca) (ReplayFast.packedGroup 6 0x4022850f02610756996836a82f313641c741318a4e030c50b807c810b14ac293808502fe06040da84af16261ddc20a8d231a662d145e180f309a20e3a042ca9d23e61d9c3b4879d095e22b4061407580ea143c04240dd805a001406e408580ea038401680050002011429180851e524f4c28981b90ed21db43d1939f01861144209856107c2177406ecf13076a3b02042c07501c200b4000852b0a4e148c28a813123e6060c04280dd168a2f0c69184cf01e6378401b8ef481bb18c40bc4085810a01d401681310a2614542938529086603746ab86bd1bf61bf206ec02d0a8e149c2148adf157229dc53284cf2839021603a802d026247cc0c1851301c2000402285270a46030c042842902f218c406e4179870e19ec20a91eb089611441cd83d5004215ca098c0750a26038401680050002011429385230ed21db43d185450f4e030c042939f082a47ac214844d073635242ee813081c300b4022852703022a748f987a70f3a143c06180b3010a10a406ecd491ad61a346b640c38a56149c0408d22810b2b2c56e868d15bd01d61c3802d0002011429585270a4605cc0b681790a5214946aa8d31146602141ce839b094a01d406e8195016602dc20480bd15b2325c2148d650516038400681d50ae61144309870f0a360fd46b48bcf011e09fc59180c30fbd075629385230a4a075433d87a11acd03862928527146614a46aa8387004a11040708d4704fe11d2145c5250a4e28cc2948d55070e00ec92e91e881bb14ac29385251a6201d48f585291aaa0214252839b14660e1c01680050002011429183d507ae15cc21f867f0892351c09880dd03aa359c3d085db0f021afc61e836703ee33140ee8c9683ab149c29285291aaa10fc6a385230d1a13346b48d810f3619ea06ec5250a4e35942f0842901ba2b62098cf1307c2118c76040dd8a4a149c51991d880eb149c29285291aaa02142528a330a5634c41c3802d000a00043b486311b1618f46b2843f192e351c06e935100ea34345b2828b099e39e206ec5270a4a1bf478984cd1acd02162928527146614ac69885291aaa0e1c01680050002021420a87770c62362c6b2843f16ca10a46a384cf15b23c4c716942d00c20752042c5250a4e28cc2958d310a5235540168001031e2cb425787770d82103c03ec3d50ae500b629585270a521494016808501ba3554698807d0936103c316863115b210a46b2407d805a021429585270a4a03746988435000a0004022807d23d602cc56c84291aca04c401e413d827a3adc2348ddc827b11742ce413188aa13ac2ed806a807b1154783845d08c200f203ec52501ba0214293802d0a5235542958d3102720e6c1ce84a1093e47bc5198a35086a115400087710efe18c46c5840d1aca1a142148ad9079624c43df813d179e04bc0988391007200dc8ec92e3187a2a0403e413d8a4e149404280dd0a5634c43188d6508522b6421a814302790f2e0d8813d809211542904139881e10443bb818f096103761e58085005a00042948525027203741c3813d0a16358452785c2827b14a4292840f093604f206ec1390796021401680010a4a13fc253838301ba47ac2a48189149e1c4428140dd805a1dc428181350796021409c84ff094e18c421a80050002011429285f10852142c5728a4f01b917c61e58631010a04e4292850b1ae516762308dc889ff14a4292813d8a16358209cc43508aa0214271802d09fe13840008085086a0f2c2598525094e0e0c09c8549139a24d40a6850d12c104e60008085086a0f2c0228005005a13fc27084a70706127c3b881350b3a140c31884b30a4a10a42f880dd139a25840a6893481bb04e409e838308aa0e448ec80dd15023b022cec6310ee205b42928a4719ce2f5c6c5859d16d917c63b8816d0a4a244453c8ab11b16299c2cec68501e6167227fc001005a021421a83cb08aa14941c384e309361114207862d0c62362c4888429148d13ee207862d0c622b542148d5c879714ac29280850a5234ac02284350a1634ec3468d39168e1af45058a0908aa00b425980050002148c0b9875509fe126c27e844509f60f2c2868bc5029a33741b185f11a6e0b1c37a8e21243615cc2f08e0724b217fc18283f518fa0cac678808f065e0a2c6f845f1a4fe2ea20a6c0f3029913fe2958525010a10d42858d3b168e00b4259850d178a03cc270814d19b9138609f92f2829b05cc0b6817706764b7c0a64435810a14a4292843509fe138404285250e0213742f847018a1635422f8c4ff010a141c27544ff810a12cc00285270a52149427f8d5489c3021425980050a4e149427085f109ff13fc6a345f1810a14ac29285f10a0e34922f8c001005a021427085250be2103c1c185490c1f141c50d45f18a0e18c43b88777000200b404284e10eb61d542928a1b143a35346c58429088a2b3442381350a061a14059839d179205f409e813f054223e466f831501360cec41088d107221766397860907e9170e2228d8a89c302142948525086b350c2948525010a04720a9c5290a4a047629385071aa90216282808481d31fe452e4085823a1e8c27080e9005a1d6c295852702e605b43aa85291a5235045ad91ef191e14542898bcb1ab603cc1808d03068219544b987db0c1220bc042836d0516355a08ec0e9008a141429385291ab2143c2898d410d1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c2b941318002137c16c84550a4e04c41db85c716ce150c28a8aed17a203cc6e4413188aa3b04783845f1bca00dc2a185152569037e31886350002149c2928a331aca049c21485990b36164c2c68ad907ea0274525852080430e1403c814d005a1154000813101be114424d8021082a362c0bcc58d02a5037e000845500f2053409880de829b18e41cd841481bf00b403c80df02f210541cd814c82f30004318840705b2054e16383b706fd0536016814d08aa01e406f80010a4610540a9836502f2078c0da8ec083c7163417a85e282f300b420a849f0a460d943c08601029a115403c80df00020edc2a183d128261cdc76386ab0e3e166c18f832307d226120a9c02d029a01e406f81530a8600b420a849f0a460edc6be87810c0216fc250807908aa000429394130e6e196c763871f0c864e2c5b38d6b17a2331c43a8d6c82a700b40a6845500f2037c000815302f23b020a9c02d082a053422a807901be0004291815302f206d6783845f1bca00dc2a183d101b6055c08141798b1a144c35541539b0a16342ee941323f5053622a802d00f213ac06fc3850002149c29284df1466037c20a839b07aa03d6350857281bf28cc1c286a11b1501e6016800100f21a6429380010cee19e433385230a52037c51e8a4116d2054c592836706ca0d8c0fb94111afe35ec6bc814d1936332467281e301b210ec07a82250929054e29380010ade15b4318840705b235ac2da842915ba0f5c1f091d9158e0b1a0a6c2d71aed037e259845509d603042ac80010ac21d7c29385230a2a2bd434d8b6b28522cdc1b082ff164a0f842f18b09080e173416340c180021a1c3af816d02ee1d547d34079805a47bc8f58631000215642d5807d0cce149c29280df1aca28dc51c84df1ad60edc2e285c100f24fac75885ed2622030203cc0010ab216ac03e83b700f2053203ec0010cee19e4333807c80f3000433b86790cce0edc1f68e8b007e01e206fc0010cee19e4333807d0c860edc324814d07da3a2c03cc07900e7149c2948eb11d6e367c06c843b114601ca03cc5270a52037c1f88eb11d6e394406c843b114601e20a6d3eb1d8d037e9bd8e8080fb149c2948eed1d323c1c06c843b10d22144060807900e63c7c72f937b1b5d00b600085270a521494016807d0eee18d431e80df0cce19e433b8081095a101c0bf91f316ca133c7758f031d2a036421d886910a201e40398e5b11aa36b206fc77722ce18d422a800109320e7406f859923d2003c09340df8002053406f8d8a80fb00b422a80010a4647ac20a804507360e74098814d01be0e1403e414d8a4e14940078a331e520192098c3850b3247a4007807c805b00b48ee4045964a19dc3398191095900b60708001008a19dc3bb91670c6a18e4016857281c300042cc80df8b1a037603a8ebd07763b0203ac3b7076a3c4a022c77701c20202016c771005a061c1e98a8d082100b6318877f0ee21ddc29284ad0a0a291c2148911005a13f4498402d8a4a14142868961039607240be850b065a24d452789cd099e0532000c0750a0a0002002c5610aca0e6c01e400180ea00b40008005008a033a002c00500ea00042d780dd008b141c1c84005800a25ea01ecd8b081e10541ed818f165a15ca002c00500ea00f4222843d070e00b40008045019e47a41e9800f1b16103a067c0cf1d7a0ea476c40cf875e0ed4756404580ea0f4c01e800500ea10f4000839123de00f41cd8005094a01d421e83870002149406e80df076a01148f580b3026217742f080cf1cd904c66be8523026203c206fc0dd23de00f41cd8005094a01d41c3802d0002148c6c0804523d602cc06f8131027b086c2f141318f42176c3c080670859037e29285dd0bc239e4067c30505110116318821b285900f603a83d3008a00f406e85af27f10116294852509f500f6067800580ea0f4c294852501be01d40028001008a13fc0988503031247ac31881531a861a3401e8d5f060650b2098c0750a52149406f8a271452001400080450ee210b420785af007a141c6a14117830e063c6c1850281bf01d4016808101be1ddc070c771080e4f3c25640df80ea037c0c791dc81bf00b40408075095a1dbc8ee8085831210242814081895612a40c78777082901d60228001005a01d404085270a4a02142948d550a5634c400280df1ace0384246803b07c204e41ce82a70a4e14946b3852b1a6218c49a88b6509b23c4a070c5270a4a03bc0bc8b6481bf037c1f085270a4a14a40408d550a5634c403a802d0d7a12a41cd84ad031e00048f587690c6223f410d85e081bf1494040852700ea00b42948d550d7a12b408b80dd091a00dc061c21b00d1021629385251a8e2d942678f0308ba118475e93e71bc10206016852702e605b40bb85290a8e144c0408d031ab602146ac8a9d036a143c5ad8bcb1a82133c079834125be1952042c5290a4e144c0408d5b008a1a342878d408103144c03a802d000a000402280c308aa02141c1813101020e6c070803d0bba4f44318817f036a47ac25683d507ae0f843b783d9027a003c06f4131953a1af4a0a40c3826200b403a84ad02fe47cc3d38769153a063c25485130002011428780c3073647ac2ee83e101b904c6016852b0a4e1d9c3bb91f3030204c48f5850f1a4504c601680750ece47cc0bf84ab07061b1435e86c10a26) (ReplayFast.packedGroup 6 0x1f629385250a52355403986cd000a000432084290b8e1eb456c873f01663c7c0a6858d0bb9011603980050ec2149c0b685290f4e1eac0228d031aae01d42e382971169011602280050f3a1e9c03986cd0042000403e86ab09b6121c06780dd0736177203ec0010d0e1d7c293816d02ee1d5407084b31f4e2d9a022c0050f561e7403986cd00420004343875f0a4e05b40bb8755008a12cc26d86d70d56232c2c9858d106e01f47d38b3680fb05b43aa807506de192478f407580021a1c3af816d0eaa190c32380de808b00143ce80730d9a0084022800080e700f400280010a4e14943768d66807b008400280010f461e7401e804581c2143c355403d8a820012010c005007a1504002803d0f4e1e8c01080450a52149c2ac856116b614a42938d571ab2177426c85c71e250116002803d0f4e1e8c00086770ab215843b48767095a17740c791eb07c2037201ec021000219dc2b7856d0ab200143b687690ece149c29485251aaa00f4256818702fe063c0898b6523d60f5c34e85270a4614946a384cf1e060e4499e8ebd08be378201ec00500021bac000869d09d500860008677000a1da43b283d3001b103c04291ea800b00043ad816d0a4a00840068045000a156433a86770ce601cc8f78139007a04d42708117010a12b48f5847d0e0218c45e48cdf1a9a16ac19d807d0b8e192432185cb1a9e4bfc619830519f500f600085270a4a00f2039c001000a003401085270a4a0f4c01ec69d1a8d0016022800d004200042928073007a001423e8a1b00ea362c1e9854880eb149400680210002001423e80730b26163490b8d4d07a600042c985990d0e1d6c0b9816d0a4a143428583f517923544047834303690016070804500e600f400680210a4614943078004807b0e1c1c28383094d00166c58005007a10b42b983db23d6065403a878080e7011400680210002149c2918525146a351c5198473090e11f4040839b01ba03846c5857301ea1dbc3bd86bd00e62c0207ac4ad031e06448f586010f010306354857280e7184c8fd4045801a14a42928021023a350a006c50f001a008429385290a0a3502006c0210002003423e80c0801b141403991f30a1e05fc05f80210002149c29184330c62144c0228179001a1aaa039c00100e6121c23e8f291bf60372039c0210a4e03d4794807281eb0084060c5050a4e137c6a58b510966030203cc5cd093901ce2828aca805b49ec95840218042144c03940218a5200b401080730a4e14146ad402d80e614140008455005a1b340c586ab00e60084343875f0eb6149c29187550a52145403c80f523e612cc0dd8b250c62355c0988d0305fe30e401f85c90c1a19320ddc75f0a4e14a41b094291a05062e01080010b1a16642aa93f902a504c61a0925311ae230c09840f58a4e14a40dd8d0310122d6a03cc5270a5214145e54073804214a4292818b1ac2149c6aa802d0d9a115400086870ebe1d6c0b6875500f21824a0987290cce19d433b88d711a2230c41080f5179a0f4c1f683f30a0613840c48ce1254a0cec4ba83151aba01cc23281318b8e1b4a07ac5270a4a14a407a4079804214a4292818b1ac2149c6aa845500021a1c3ad817302da01e42cc858d242e35741e9850d07ea2f3404781b5065e0cec670813f09c2113c09841b5a696494a03cc02d0d9a1154000818b004214a42928d610a4e3554343875b02e605b43aa86ab0cee0f4c28684e1179a338419d807916b9062e29385250a5200842858d5482631c7419440f58a1a3552016c021005a357c00085290a4a1a1c3ad816d0eaa1a7c1808d611a0a03d439688db106e22f207ac5290a4a0cfc6b0402d8a0a00b205dc34100f100b601084550a4e14a46ac8b5b099e049c4728f2917962b4c0798429005a37846ab85db24e500b601080010d0e1d6c293817302da1d5429484291aae1454318865b1796186c6ad834300f1008622a80010a4e148c0108181031e0654059802d017603d48f984df15ba10a42898d6b0c622c94a0981310d5503d600085270a46149451a8a3315b2359c35e84291aca18c45928781001a1bbc32d85930bee15cc1cd815307c6103a006c6bd000212b4228800d260618c406e85db159d02ee2938525005a008405980bb15b2115400084291aca18c407a81798b2604c62c6865a81eb065429180010a4e14940598ad9085235943188b250d9a4b3435540bb8d9a115400080bb01ea16641f0851327ea04e207ac021016637ec0a980bb804206048f986cd017602cc0ca84550002148c2068409093e2c943c094130e6e1aac2cc88f107e9037e1b787750da901d63b784a5010900b601680210a1614140ca852300022c9422a80df01e21aac27585990b1a01d475e40df805a0f4c20780210a1606542918001164a1d6c0b9816d0eaa149435e921b0f021c641cd83830a0a1a1c28680df01e900b6010818f08aa00043bb86390c6a103425784b1070e19dc01686ef036a054a016c7770042063c20684b1000219dc22a850b0d5616640bc4021805a00840c581270059037e527893512c2037c4e641278de60002010c5050041037e19d8079a68a1952010c14d005a1154000852700f200848f584110c6a18c41c1849b01be137c0da8131147e2da46b581270852164c56e851507ea144c0dc809b256a2f4c6b780f30c1a37a20dac59923d2)) (q (ReplayFast.packedGroup 6 0xa1c20c804b084a31fc141819287b306e454e43d58bea17dc3c043d187a22fb21e9c4d702164e9a1e8c8cf007e0a2a1e5c26b264e372a1ced13b21090e6e2fa85fb25a10e3e147829718890dfe830824d1f1d0dce342927a84d309a41b98bad068233aa1b9c33312010a9e59483730f010a6e59d829b1a2902de05b82a686df38649b9432394fe4af4573431f863e08141039028863f425410090ba862b1af4256430584ee47dc02093b8855317ec15442db840a3d3216cc66d05550b2e3cd8662858f1d9c3bb86628553372c117808304ed0a9e1ee91ea8523131408691e50db10a2e0588276851302cc2054279812e1eda112c5fb15e5086630d879b25290686197925b11be06820fbc32f03ee092c75441f7918a413c12b8f7a83cf1b2465741e3806e374a0ddc051042a01a20dac1eb04ed065e11680b70db9065610d91aa830b203c0e0866d01a222543d781e7055105de2448442816b02d40bb8b7282ff14c498f40b5816a1e6c30d9214816b061459e80b5052a29aa05ac0b515f605e60588106816b05dc05a8b7282ef061420140b5832a2ddc0c28b3d068202d45b78d9502ee061459e828f161d05de0bf8179016247b410e8277127e24f40f582151656198c32f87670c12065c5b481b51c92259c4458b3102ee21cc1138b4b00ba47649778b61088e12c20dac419254a2d2a0cbc78927524db420c88d91696212c90791ee832b2ddc0c28b3d068202d45b78179016247b410e82771b2a1e241b3893f127a065c5988227052e0a3c5b98b0f23b208540ca8b69019a023c32f86091e4d065e9838129104e1f84066808f0ef10656297939f27fa13820c2c1850ae229aa0c2c2910309062e33e82bc816b062c535829916e602d414a8b3c832302c440b87a707e619820c5c179016209dc40b809b16e105e601f817916de0644289818a832318cc5b9863d08362d2a0c5cb77031602c40bc8b6f0c662dcc991860d2255062e0ca8b3d03160d3c01f8a6b15f6067c31e8b4b014a18cc5b984230c42065c0c88b770f0e49543e14197832a2cf40c583510c662dcc3068b76832b05e45b781950a262dda0cac17916de18cc0ca8b72831718cc5b9817916de062c59e819116ee06560ca851515f50656306833f0f2a2d8c41788b90a0a4db45b4419182f2144c5b7418b82f2491c5b741798322062c5bb803f0c662dcc31e8b4b083e1e4c29a8621065e05e459e8d270c1a22cc455888f1172392457d834727aa2cc20c8c18b16ee00fc3198b730c7a2d2c20f87690c4206443068abe8323068c0d78afb25262cf20c5c18b0a3e2bea0c5c1a3007e18cc5b9863d1696107c3c98621157e14f4449883716c62cf41a886090ee21da449f893d0e9e1a6c6499258830b0bfc587417996de18f45a5863316e6107c964417783722dbc0d88afb036e2cf419e8797033602cc8f583c307a62da4095870309ee220c43c87e3106e23440a78e4b04aa1cba0b9c35d02161fa20b6c71725d1054e02e8e2682632b5c92041278e761e0208dc22d0106046a08ec28d0c4a1e4c29f842b0ca5045e2bd8a948227157c2ab85de80fb01f48b640f58aca15742ef40e1839209e206fc3670f4e18cc3c040dd95c2438483a82411f3d033e2d782190b2217842f180bb8f421982042c1970a5a061429980cd158901ce298853300e5020610a889e80fb468422e919a80f301e47f4845d1fc901e6234845f229901d63d4865c808b17f405e805c807b068c9ab400d86ce18ec3c04005a4fe198a000c5290eaa05dc0b685270a561d7c0008687000a003401e807d1a5213e426f8b451a6601d40228bc280eb14ac03e80050a4e00f400685291a5212cc26f8d33168a01e4612807505fe33ba03ac00d007a14a429380050a5601f469484df0a2e34d4699816d00e901f6282800c80eb037c4658837105101ce2d7839e807b00342828001007a0034002875b0a56149c0b9816d0eaa121c691854719de1a1c28985151a6a2f0c05d8b44801b000403a803d08fa001403985250a5625ec2b0800d0a4e34c4000807d0a161aaa03ec075024e00f203ac00d0722121c0004073801a0004039803d090e0e42039c4b30a4a001429580010d0e1d7c0b681770eaa2d1c0398fa71a7101ce00086ef27d6054a022c0f309a23c6a01ec00501ba3c1406740219e42236a006c0010b1a16642aa800512f6054a002c00d01c2001401e804500421db43b487650002148c29283d30a1a1d0428391eb0d5601cc0c480b30f4a1b7c03e80751ae610a4572407d9a9a10a456640758a4a00f400280810eca0004343875b02e605b43aa807501de0b2c16d8ccd065219ba03ac525007a020403e807481032f5c2148a7880fb00340798de10776379203acb6d0852299a039c7a10f361aaa006c03d008a00143b4876500021bac1e9847d081e003424d84e4808b011403980050a4e149403e80811ad21e7c3cd8d0d00ea3592040c07d00e6037c4658837117e206402280050eca149c0b681770a4a021468680810e0d021600285270a4a1ea43068d6480fb01cc06f88c11172011400280010d0e1d6c29381770eaa14940428d65085201f456c879f1ad24b743958343179d02163cd87a91ad2021468640df80021a1c3af87550dae0eec36a40858eca22fc460881911721cac040c32f06820cd45e78ce3239a4edc1508e1d1989) (ReplayFast.packedGroup 6 0x137c4ee810313ca278407983952865049e1c18385024d0a1e1438445089a15c45008451062a0b6c4fa81cd13b2156c2b48383070a0d5c30f860d0895114618a8287088a11342b88a0105b627d43c389590ab615a41c08385070e13844f2861f0c1a0fd40478f27069306744944315888a1134143857114020d0c4ac42db850e11142268571140225641a1844d088a0a1c2b88959032227b40d192cb043a28041c08385070e0b6c72489671112271c3ed84e113ca4ea43f5860920cd0b6e2228571032227b40e680a6832318cc0c84287889a1114143850b24860d2400f856904664b443be80b125ee06dc1b380230ac605040cc821100b10a1e22689590a2627b40d182870c1207344ec844507020e0c1c3841906d6186c4fa86231df60fcc28c85bf0f6e114473242878a260b6c3f3808f13da11344ac850b13ca04ac0d181cd13b2106418a828711111146271844f91a612c2226c1790889112e8aa915907f2457a224c2ef03f5111e1798924888b0064008806488870e0c1c3810b021a10fe4dd843d83c228a221dc2cd0e2510d647d81e1121910ce26e840a885b254c0f0895e88271d941ba440d91061f8c141440b8d7a459a204c383070e1ad43598403936207844f043db8a1a146c4f289dd0d1a2c6a1dfc9e103c226c4582892886d7135449443159c9214e450084c705b714644ee42a18a26280428289e50e0614544ac812b0a1e27740118381002218241f9834301262c8c3ec87e110f2236427a87310206118422e8f32850f1f6c99889288507195449442098d7a137c8b341cd8c7a07320f1c9c70e0613844f241cd87060e1405e8416831b131c2678936824f18c42074115920e09fc4c840df87060e143108623082e280a060c383070e042c0868044816b0a84156935b136901164da81e114290016054800506ce030414180df008a1e843c0840305b5011602980a9000a0304141806b0162081494891df00d200e41b3805d07ba38ec022819106e20b8495f8403016a123c917832905a2060c84c8f5109362ea422a811504aa3d2458e8f3e822b415c58e908e81bf16dc18a897b23be4d4a05ac00501820b6c02980df050e02d206fc3dd0b7615d42be85890bc609340c68f9c816b0304141800506ce02a48ef831508061e043d4878301be10249cc82e107ba0114320825f1a4248bc12680b50496372c9db81d300d60dc40b487f3017e202c14f836b106a223c3f0853b16162e1c99a9286816b093c12681cd03ee21dc7c98f8301a213b41688fba808b001410283db024e030414183dd008a0d9c05491df062a100c3c087a1016a197c940858d03c607348ef82e1091e296c126824f10ee3e7c7dd8469245e3e0c58e8fb109360ed484c40b5a55e197a022c0c10506049c022805d081600141b380a923be0c54201878123d60f0c3d092810b1a15d470b85bf0f521e6c3c180df08120f740ed83db043a014c1c9806b25a601a40cd8027051e3d44104880310021ffc447882b118e0efc08a80b509aa14ea08ac4d302290efe68c8b3913ce27ac68b84d9077e3c0434486db07161d5c3ae86b11076225430585f288070a0c20486030805102e06083db0cbd100e141840927ae0e0c2014409a38e101e02291ec880716ec9cc8e6b04650f6e00280c107b616ec16d43db800a0f6c06043dd80a61d421edc97b017a0a0c0c14321866a132216dd29100d508169a093531b850306029800500d602c413a91df05ee48bc18a875100ba1ecc95884bd0b7601a401b857114de4e6410280a907064b7471d92db257e4d84060852084eb4d4c6f58276840b014c23b41938e861ce43c0418387ce47aa060c22906ce36d43d6878116521c5c06082de824f001402993531bd609dc058806a800b001403540cf855a0bc2002c0cf030617f409383d10cbe00142fe8183024e0f441f38288800b4e649bc85fd0306049c0c9800500a601a401c8dc3074616dc2c085d703c9049e0c1803f00a61d440678361036e081409385b705b508160db8361000a14d40c1819306e2014c034803927321d4438981f7213208c411684e90942157c4bd8931063609d4754419380a601a401c93990ea2033c2fe820503250c562db86c927f1049e0db80a9062a049c2aa82da862b06dc2af82dba5a625ea093c1272602187a093c79f024e490a102c24d04760954102831e800b014c034803914de4e643a880cf030617f40548383007e0b6c18a83a30aaa157c2b085b704620c8400283d106c21eac9238781041a1cec56b4321807e09ec14989a12602327a18ac0b30f6603340db89a085b7060c01f80530ea2033c18a87b305b50c560c1803f019e0c5416dc2db2602268218ad39900a60e8c2af82310ac215540c18069007229bc3a880cf0bfa0e0c00283d12726187c38940058f4e001216dcc4505022faa067c18300a617942d78f05251a0a0c067875101664e6499b820c856b16dc35e93f8840b4de480f8205206d0a1e01380688327064c10082da83273d5c1038f388307060c0c987a105061bec331419380a6064c0598bed036e1ec20c9c053030617f47828dc300d200e426f8301050e064c1908abb056a042c17b8ab28307060c1808bec8307014c1c187a10506198c33085af1e0a4fe405982890bf2060a141c63114e5060e3d0875114de1edc0668b4f062a060c33f817e8327))) (q (q (ReplayFast.packedGroup 6 0xace1c183850c590956221818d04a9028e221818d014602942318a49024e282c31589a304ab0a1c1a0917e814b02942838a34814b1e140ce844308e60e0c1c385270e0604ac0bd90d9113626ec359843c814702940518456821b1e9c330408d811a10cc0868255089e029c2838a43031a1e240d1853b11161f4417983d3136d09560c68255156e029a12ac255065e1e240c681a30a76222445c87030e5e182409582b3244d09561b4828702561c0c0c68789034614ec44488b9003e15a41a18231244e1cbc12a8249217910d61c1838713660784502428587060e1c21a414b85e6029a046c18d086604343c481a30a7622243ed888f0a4a24fc28389330e0604ac0a588ed050a2c5c0468287014e0cbc491809906be24ec312844711350a161a1818d0f12068c1429226829706343c481a30a7622243ed870302960a1458b80a71116230c0c682f305fe24946ea85cd123d0a16047818d0f12068c29d888911720e041c281470bb1052e0c68789034614ec44487db0256050c9e0814b06820a1c0538923050a34bc3d4893a821b043428d891c821b043428d896a821b06a42198789031a4da41c18387091a078428d818d12be04349d3448d87a6146c4a94433831a251c0d48a590f1e14ec44587d108660e0c1c3848d01de42bc24a81e107a6270a24ac53509d112360c6848583521e3c29d888b0fa2047c08ac383070e0434085811488a31ad408a444f831a2ada223c6b5088d0a16197891d1246051c17f923d123e23b414293771a5e24ac093893a885b0e0c1c386b30d6a10b2225c62b1bf910ce0c6847d0329102e0c6803d26ae06a448e4405875a1b4a1dfc195031b063425d818d077e112a0c6c18d0a1e0efc2198a28831b063422884b30ada156c2b48563080a102c2278a14880b101426683bf145d06360c68a1c88ef0eec8b7447386b20d7c14389a288cb28d427089ce88c7188c3128457941607344d144518a1e130c25b892c877f115c1df850f08a224b21dfc4b30816143c22883be88af12cc205845709aa136452644578966102c49b84d3127d114626784b30816133449f444f899e24ba225c56d0ab615a42b1844a889b14544b5444b89aa24ba222ca2b01322432219c4c3126d103628a891c8813189450744059442136449644038e061e2c39643db852a024c6f843bf89b228821b5cc6109090d261a48f65049a43121a4c23704823dda18ac589219d05460a8907085b70a1c4cc42b3811e1f9a104c1330649065610482a1032a0e0c1d483b70436467a0cac383232a0eb40ca42a1802218da0cfce6507520edc8cf4151a0f60eb4848407d87020e0c1c3807d075a46d422e91bc818b05440cf80c485072a64214890c84130e041c1916d00320044034821b23120ec48bd41e387020e1c7fc918b035b406422f91b6822b270c0f08a30814f06b44f68383022a0e1431689d908320a1c4c880ab0c560dac29280a714020d7c1c381e30a3e25640d18539110e21643dd8405072a10344f041e3814e280428589e50256147c4ac4115822a27b40d6c0a70a26280208ac907050e078c4fa8115035a26443c98e69247d078e0538a0107020e1430d83f5014e2804008801f0a3e027a063c4b308ad029e06380a70c120a844f68381070a04540f18906822b10ac21089f5024e2762063c2a113da1e2414389910412241c05181ad0a7a22343e08115011e031a0f1c1e307e908260f18115814e18243f340c7822a031a0f1c209013a2562053c283054227b43c48525041225640f1828713220d7c1c1838705660f6c4fc80a71116221c3e88897077e1adc17b89b0814f078c15089ed0f120acc394820912b2146c4ee80a707020e1c29b846308b245e2159c20912b2146c4ee80a705060a844f687890a4a078c143899106be2364468888f112e14dc35684b3096a459c4f040a7856627d415089ed024e029a159c64107020e141048959054227b418a809d0a360e0c31689d905b60a1c4c886250f120e1c3db836b12520acc0d485bf26ba399422789e085b70e0c1c2841f05b50c5614389910c4a190448391c9035a10ac55f42a1841214544ac420983c60a1c4c8835f041227e4204878505060a844f683150692228441193948693149c28289e4862b0d240f18387070a271c27089e5025608244fc878508120a1c4c8835f0506149c3b183150fd210cc20189e088670e0c1c3840d83c226c4085892883c70e141c3870503c50a86141820913f21e14204828713220d7c1c283870a4a068c1b5853b110e223c44d93df03c50a0e143899107060e14310862b081e2762104c315041227b43c48283054227941b5843313c20a1c4c8835f0f8e100e0868928862b0a1c4c88383070a028c055890705b718b44ec42a18a0e0a0e10489ed03461e241c2838713ba0a8427089c702520cec16d89e1096a14ec44487db05050b6e1c3838509c2271c09483830d7a211c2588929031e03cc20b8a8313b10a8610481430e421482104c28713220e0c1c282a113ea08244f0850f13ba14144f282db2572241c43f885b0c5a39344ec42db8256067c95c834308190a86143899106be0e041c18385070e049c4ec89290a5602ac0ce82db120e1414150850f13ca0fd44ee812b011e03cc0a587d910f21eec95c810b08050b6e494812713b2050c011801107060e1c9e9942f0a0a) (ReplayFast.packedGroup 6 0x1454528817322d60fe450982b3024e24642158a5482e71a34230817283c715b42ad808d0d560e041c39187032a0e141c1886b046a10c412a8515014b078c0938a13086a282c052892a83c702340f183951415078e1c18385070e0acc09c890d03c628a211ac08d07060e141c38a070a2a0acc0938139146a243c0f1c42b1531065603c856d0ab60234355825507020e0c1c38195230e45ac34683f914260acc0938919085229520cac56d0ab60234355801f07020e0c1c28387032a21ac0f1852109c227244e782b3024e240c21589d283c70e042b6855b011a1aac0ca8385070621ac12a8505034608d42188a070566049c0f1890e846b0e041c2838310d6281415981270505078e2148a9883470e0c1c28387091e04e421a8a1312b621d4495419580f215b42ad808d0d56007c12a802300220e0c1c283870d1a11844eb84e1148a10c451881391426040c22740798ada156c04686ab04aa008c1c08011070a0e1c03c917522ee1a342308ff5020605ce0c6851514a212144a340a58d6a36e203cc383070a0e1c03c845d0752464203cc56d0ab602343558383070a0ea48c9406d8f1e14da01ec385234d007e01e8515003d00f612a806d0f0a00f4046818d12ba10b403c80a7066a24740d391b125b101e604680230022040c01e8369050e253c046895d0ada156c24e86ab00320e042b1838700f2254c0fe8f1103ba0bfc4a54079807a15b42ad808d093a1aac4ae818d03c60e0c1c381e109cd007e052803d04aa01b44b1808d12ba068c143801f061215a411a868d0ada156c24e86ab00460e04008838700f243ac871845f02063f5203cc03d04aa01b44b1808d12ba1a34382856d0ab612743558309031a008c1c0801107060e1c0ca810309ca102c0f0830b057a01e48a240a584aa01b43c2870506b602340c680a5008a2874292941901be0a1c50184991331029628680a504aa01b43468173061a191421f430d861e1494186430f83460a1c1c18385070e0c3c09c849508122652187c1a3014e06cc382830f065e4c5a187c68d0f0a06340a5c72d0296235a0d1c705035e0c820b9c06d04aa1a34382856d0ab6023424e86ab0706028c51a8527025a05cc27b81a31492049c505830d07fa0fec8cc430d8f0a1c141ad818d029622620d1c68d0f0a10ca0b9c0a3031a21f40a5c8c325b1037e0c681cd0566049c4cc890b143e14fc312924e814b02340c684e5032901b624e803d12de04d406f849d007a25bc0368255088e0d6c292878f0182221c44b814b14260734052414b8c5626bc198828681bf127401e896f0a1a127401e896f01be04d628a8a5081bf12745228527007a25bc0368255088e0d6c3c780c1110e224c44b80a5106e20e414340a5814a26ba060c78f031a10f429b406d870a0e1c37f870b026a291201ec56d0ab6023424e86ab061209540c68023003e15a4094803d144601b4528878f034614ec4438893106e030406f8287046a052c15e81732366251a0b9c381070e0c3c18690cb21a21174866414b8296037e24e803d00da29440468a231ff6251a060c78f0a4a111c1ad8897014a26bc14383331071029631586251426049c52a406d84aa0d6c24e803d011a288c094818d014a01b43aa878d0f2229541438127135e284c0558947022a0674079930c814b1c2c2828a4480db09541ad849d007a0234511844707060e141c3806d142607340938505135e295409c80a5148a189424f8a3080db095424e803d011a288c223812900da29542828a45018226bc143819106660f6c48c40c18a5604a41ad8383070e18ac05587631136212c4668a3103c2270c4a3819d02e501b6295825506b6127401e808d1446111c0c686230ec61f5c4a3811500d900f601e808d125a00f4022833b04aa1e14382812906120d6c046801f0ad208cc0608999039a0a1c5018ecb07b614ac416890b112e02c406f92cb143d0306060819d02524e5441387e11c9e2c8c50182b3121500f619d82550f0a1c140a1856d0ab6023424e86ab061206340118569070200441c3868d0e5a00f446b88d1118620840818def1fe20d5c1b08369050e129428287ab0e3e1b5c4c686ad007e1e02252d3951345127e43d88cc808b09540468383070e011224ec51308c912663158897110e106429b40458d661ad402244958c4618ac4d34465811a1192246c42b05321942232c18d09d6065212ac18d04aa0652227c3f9089d118e3c4833f215a499c9b6425584aa115e04684ea88a3403c22e8ff684ab02342b6855b0a261aac12a851512d6049c508808d1442008c1c08011070a24fc08180f3089a113c2288ff707f23fd2228c45d0752403a227c3810706400c22e8ff2889b0e0c1c28387200a401c1fc900084ab144c2268a590686144c52c8505148609542268a530ab615a41c083850c3e18341fa808f1e4e067449f4395883210945074175910e2164445887309820e540ba8400811b1464046444787060e1c3598450887b10f42128a5488870e141c3889727be1c0c232443f8ada156c2b4856307060e1c35986b5125e0784492443d8832049c5094433814611cc0c684630b8e2d0a051c383070e1acc35a843e811b023428780a30a36258a12ac7870f0a294a052c5290a4e2892051c08d0146143c52840a3811a143c49b8a4d0146244c12a89a30566282c055862b0149)) (q (ReplayFast.packedGroup 6 0x3bc07982a50546077a079c1cb21e903be06b80df838e4272060c92101ae0d441a789ad0182253206bc0b51316035c19b894c81af035c05a83391315035e1a989ac818f25c44d481c5134a03d42e49062818b0bfc4b840c181820bcc4c340c1816a262c4d48785033a4ef438281290f9a1f3c41087db11724c1c0a782490e5d028e26c80a2816b072c0e48345064a05f42098326803f04fc00f40a7839607241a69282814b003c00b806481471ad408587d11036230c08f935b0dae03bc9e2408d8b620854937407d89364d0203cc329064a180c46a406d8eee1da437e40458d7616f201ecff911c2031c0d6402380221c5c38d8b4e803f072c0e4871d0659006608c86c924a2389a008c01106060a82008c4650a26006400f896f00da011403c856d0ab602343558023070200444a3810301e61144226401f80fa04d400cc019008a095434680a48033006402282550d1a1e1403e806d0a5601e42b6855b011a1aac00f8383070a0e1c4e784730146138451a8b1b2332234422183fd234d006602282550d1a0064052804504aa1a343c2807d003e06341c28387139e028c2708a350e06052a00cc04504aa1a343c2807d00da14ac03c856d0ab60234355818d07060e1400c847301464b6445f91a723320ff42214019808a095434683bf014e00642b180b5050e07f42b6855b011a1aac03c803d0bda011400f838107060e1c8c09199235248cc85a845f038216a480782c305ba452205ac0a706820954022868d0f0a01e42b6855b011a1aac0c68381070e46048d4840d08be069ca0d851512a5029e1c1838703c20234273407d811a0efc29a84ea80db011412a80a700da1a3450980b514a101b603680a7008a15b42ad808d0d5606341c0812708ae383403e918a816b073412a818d135e0acc093891914aa171c08e406d814e011403c801f04aa06341c283871426272450584e100da281c445888710e6230c43c80b5086a1acc218849702de4aa205ac18d0d6a4b62053c383070a0e1c05a8139014d02d602280790ada156c04686ab003e09541c283871426272434684e12352281c2188a050a2a068a053c04500f2007c12a808d004600441c28387014a1a344eb8a31128e138428a8a45020629c44b740a5808a01e42b6855b011a1aac011838100220e1c8c091a908be114428a8102808b01e400f8255011a0e141c380451396288c27087851432149c38180a5014e280c0e682b3024e26644858a1f051a18942e388a8814f02d403c83850ab6158c1c180a7231e0eb409e91a4814f02d403c8255011a288c3c28387070a007c4e584e114321c0c05380a50a4e0114475856d0ab61aac1bb83c501ae1a2c34480df0a2a257408a86230c5218ac1ff8a1f112a03044cc819110760a1c4858e550682031208ac08d014a0e1c1c2801f1396138450c87030a4e09543c280451136225c42e882d0d022664765828681bf02340528387070a007c4e584e11432149c0228255031a0ff41d68b4081af06341c1919907fa0eb45a140b580f209540468a230f0a0e1c1c2801f1396138450c8703014a149c022856d0ab61aac1c0838301ae0f148b483fd1132206c1cb892d10d60e041c3807922f20234511801f139623ac12a868b05ba02d48a040d787020e148b940a7870a01e41c080a722e6029c03c818d04aa02345118387070a007c4e584e114322874036888710b221e427b817108021c0c27980d70a4e1e1402280a5112e18a4313888b118623ac1bb80df0d161a243f6886d02ea10da06fc255011a288c3c28045031a1012053c08d143a029c4ae818d04aa01e45118387070a007c4e584e1143201b42938785110e1c0c02280a5112e18ac4cc82870c52189c44488b911d615b42ad86ab06ee0e0c1fe83ff022a037c0a1900312fe46820a1c2550f0a023447583770d161a2444a883b1caa36440bc890a822b0e041c1916881bf030419f840281831a2c3448f0c814f02341c38385003e272c27081430a4102961ac835f05b501e600f8255011a0e141c3800100f201144e58a2309c21e1450c8703014a28740608a03014e1482060c1cd01be0d7c4cc40a7870e0e142708a19031a0e04210841f1216287c04e83f50c12118c053834701310296046807914460e0c1c283870182078409c89b5140624b408580a50a2a2572052c08d070e0e1400f89cb09c2286438182550f0a0114000812b033a029420d841d1332287c0c8890a8183023403c8383070a030450181270c5a287c214890a8183023420d841d143e242c27393d2814b0d7c22540798ada156c04686ab02e601e406080a50752117c046802300220e0c0819002814b05cc1c180c10ada156c04686ab0149030603c8173011a008c0088383070e117423483a90206400203cc17304aa145403c868d08d229444a3818d0352045494f88dc814b0e1c052407982e60e0c2b6855b011a1aac1c38079014b0ea48ce40798a1a14540b980790ada156c04686ab04aa117c060823508620292060c51507020e0c1c283f91dc6400c0af816107ea455c30480c1148a28d4210841f121e28ec04c833f014d03061fd800109de10c40ca844714a21e3c92780c0832b00040c68383070e1e1458d88d911a2223c44b86b50146108420f90ad050a029c04c844503c226fa0b9c1950a1a065403c825507020e0c1c381e30d1a) (q (ReplayFast.packedGroup 6 0x3afc104800681ef034c335845510de21943e588b7038203da111c671055501ce0398ed284431b341e7421f833a0a42104c3b9087107b624393e483c711f44a041df8af6394a0eec3b1000d07563778b4c83a30eec0e7c3b31b79073629685310df613a20e0cddb0d2106d62bd80310715058e0b18314835f00241e441ad8cce19ac336926d1d2506ae085917e8347184c30c8102832b1a8434c8102831b17f4713418381a6117c21b417d87563e9202dc05b1ba105d61a280988117022c302823082e70cb40cc826b254105c62fe816fa3de01720a7c3e909c1052e2d98b06802300449aa414980222bf2097c011025d050e00886b8827f004447c413980221ef209ac011279904b6008925882530044735412780224cf208fc0110e19047600892368223004408841178022478a08ac01123b100960088024820700442b940f581ea08dc7b140f5a06608ec7a340ef81de3d42079c24d049e3e7a077c24d049e3eea070c0d10cda144206fc7710cc50376059818281af18cc0da40bd8b12045a05bc07f165102d631a80b6800300046eb40af800239d2053c35d21b1028e3c486ce813f38dc6d84067a7e6239a015c0b323d5003e007851f00cd00767ad823f1e79003e007851300cd003e051802b039607240339283002e087c4e681cb0392019c9418017043e25540e2801d001e029c19e823f048a27149c9809f1e79029e0e481c50c7e072c03392830c3627442129102814700ac11c8237014500ae0e581c900ce4a0c053802b015e2712015c1cb0392019c9418017003a003c05e809f11fe00ac13f8f5a814f019c05a9243039207140538337205a019c00b80d704fa0a0412789f10c36437206bc1c9014e0cdc85e40bda486019a053c0b5002e029c4b28625050202f4198895706020bfc179891b12d225244a881dd02161ad413240bd802e029c4b28281039242f2053c1cb0392019c94180170132029c4ab40b58392019c00b81c5003a003c04f8985016a258447780bd12ca035c30d81c503922a9481c40d780ce07140e4861b029102f6312879304ce201424640b5866e02d2057c1cb0392019c9418017014f09f405790bc81270fcc86e40678392019c0e281c701260fcc05e8067038a0724053902d21ba093c31f40a7802e07140e482610c7d024e05a80678126019c0e581c9067e0d0c053820912ad024e03381cb039227f40498331067a2754104896c8127005c03389fd04fa0724049898301ba07744e080d72642275206ec01700ce27f413e80de8127019c4fe81c505ea0c0c04940a3802e07140e381c9207e40b41309022812727044a18a57034e1e4438380a31061019e06e855d0ad6019c04c861f0125037617f855d0ad6019c04c861f002e07140e4897d04f618fa06bc1cb038e072419383250ede4d7a05ed09b2046090c8544093802e07140e482810c7d019e17f80668057255404988fe804315bc0e5855d0ad6071c2b281e705ee07b200bc0170042035c7e480bd0056108406e891481af008406b801701c2072c0e381c91f924f5c8e3827111e618843b8891503120cb417f88ff038a072448281af052e0cc486190470486276a070c0bf014900ae01581c70392471c50640218042005c0158a0901ae25e406e8a470c4614ac0e581c703923f249eb8271122202f43bb877101420624357832d1372273407082ff13d103861ae81cb038e072414e8795035643e4861909f06220c4c17182e5244903760e381c9238d035e00b81ff038e0724007929a817b008400b802b01ae02f448840d78042005c015842b0846282205ec41f121102be198833d12a9029e4fe8339138900ae05e863d01c1008628a80171f92071c0e491c7003a003c289809f038a0724389801f8aba15ac30f4017838a15740e4800f0056007c05380170c3600841da80dd0a3247a2010c01f002e186c01581c503921d2200bc9a5002e007c21280ee802f005c4c780d7129a26945b18833115e029c010801f005602bc0e281c90a26267c3a48aad09a6131c25d87450e96193c4d48997133616fc47e40a7803e029c077c513133d029e01080a7002e49f44c740d7803e0d540574021803e00ac00b898f038a072414b820d0c36269200fc0a7002e263c00f8021052a23dc96e851513262484855899e804300844ce850d003d00864d68017131e1e2c05380f306da20bc45c88351096007c05784030a2a267c93e80210696262a010c9ad003e04b495484590a36265a00fc017131e029c4d6878b015e0d5c00f899d0e0603cc06b860900421cba06bc02b038a0724389402b81e602bc00b80d7005603bc00f83568057003c00e80d7013e25341f980a7002e263c289899f01ea1f6c41785e716c60a3c4d289710f3600ac33040f581ae144c4cf894d011e029c3f5850b133903ce00b898f034e2482077c9ad133a005c4c7878b011e029c06b894d025607540a740d7802e263c053809d0a2a23dc4cf8295084e4b22057c0a7038a072405a83f30c7e035c11b80ae81af07140e480c7a87e419205ac1c5039202d406080c59e8208ec81640c1846e09347ae40b5838a07249be40a7802e263c198833f1316029c4d64017818a0c040ff80d7002e003c06080b5018e026403140b58182035c0e381c9016a426c10090bc816b073c0e888e9016a262c06b82f3130e03041118221046e) (ReplayFast.packedGroup 6 0x4ac40f283b71c7a0ea478290d480ef06cc129813d00ee04cc7548239207223542af8557276a38a404141b380ee04cc09e8ea920ca08f481688d50abe155c9da8e01010504f6099807703664dec1f881e5027a0ae411c821b000a0ea481842b980ee06cc9bd83f1027a04cc0f2821b000a0cea0d9c1b3026601dc062937905720da49cc41b382660c7c0d9858b043637ec2f0924315ad0c7e09980771d520d1c11c8253207238a418f434780ee3aa40998e0120ca08f4816831fa76a23542af85570c060b260d685dc836704cc10d8bec826701dc18f8ea9036608e412990391c52425404593b511aa01fc116855f068e0b24099434791aa157c9da808b212a0ddc164c02b211225ec1d8907e836701dc18f8ea91c02418c832823d205a022c9da88d500fe08b42af837b068e04ce01a9373036604cc164437b80ee0c7c7549065047a40b446a855f276a022c831837b068f00ac82f897b068d0dee18f83778cbe388a1bac23904a640e218fc31f26f6079403b83f1027a0dd411c83b7206d0dd618f937b03ca01dc1f8813d076e418a19ac34720c50c7e03b8125063e01dc1288f47076e0fb47a1431f80ee417c1db83ed20b10316062823904a23cea09ed059047240ba092d06304a23d32061c3b70762416482d809380764c3a03bc24b046e093c126831f012601dc18f858b018606dc04c924306ea2b5c37b85dc81870c7c10d824b063e01dc061937b046e0fc48698bed03ca0ea419a40c3849603049bc800b0026030a03bc31f049a093c11b824b00ee024e86e8eab1f264ed446a855f0aae020e30181ad027901de18f837700ee4dec0494077a48e093412580c101164de415c80831eaa080403b865706d23e2c8f5812486ef0c7c10d8a7c86d3195c9bc85fb0552021c0fe435f8942370a18fc35f06d20bfc18f436986be093c125837706d2022c9bd93b511aa457c8b2802b0abe0ec44bd915486d30d7c127823704960da486e437786be08dc1258e230cbe4dec1b4c3f103ca220486d435f849609347c8824b049a3e2c1278f93076e0fb47c24093846e093c1258092863f093c125800506be032c04c80c906ea1da420a836901164dec03c915922be455418f83f9239630a21b4c24f046e092c86e81e521b643541f58649040e435c1fc8c2886bf00d454f931924310d6e0db80cc86b31cd439f80f6857316c400793790bf6162c0098087045e040c15c8717065101e601a805100f10d4e9059378869f3e247c383f91f1501e646a807f0abe01e411643478762416a19dc3a920b50cd686a827184e23c12193c05311e10ade63b82811a3507f600785d30b1619640e3810280f3003c01281fd026e0adc03c432580fe08b4007803500be04e403c82b100490c863e9837e862b50342c88d62862701341e34311a0a23df489c430f94b61f24895430d8e760752172d0471eea095c88142e38ba6068a150c01511e102062c7808104364e7402683ef0542004c05d8e1707da1c4a16ec939223d0b6e2c38e568593070c03242b3822e12aa05dc23101762bfa153d2fb09aa268205dd379046204842af80bb0bc10a961a4904b05473d2c11d9034854347dc53d8276853b302c48b40f5a5da023c07a90470482430a011c363004603da146c0cd1c7603b409a4287839a009209dc13b050b04dc01242838cde134c7e84125824a10742138c2684ff2a5c732427187d60a22044c271084a106c5448089184d09c66228a8b083202246144267a4f617ec1fa42658b1e178a0c1c66b0305098625e84070bf9095631891eb23de3d3a094c5b1011a196409481030d8603da110c4d70f1e37548fe83d283eb18cc3d48361036e02c411081f50cc5088696580990c661ea41b0831b010e08846e58233252a1b9457f424984da10ba08fc58b023e2a8a0b9c7770b6e00ac1d14007800e05ca0a5c0070295090e00383ca846b001c1ea4193800e064a110c007054d087e00386e28237001c08d418b800e062a006c007001908260038b2683eb001c33241e3800e2c920eec0070d7d07560038e2083a3001c5d441cf800e19f20e6c007273d049e0038126838f001c98d41c3800e49220e0c00724d506d600381f4835b001c91a411d800e0472033c00700cd0666003921e81b7001c06d40f7800e1e02054c0070331016e003805b074501ce00381c70e6a1cfc30a926b0205010e2a883cc800f010c03985310a660ea41db83b51b863b6c0e6800680e703dc03985310a5a138c02180070a6614c46e183ad0af602a46c6803100e6115423e846b036a3b9c76b883b108a210433580d310ca1f2c45384b90306481410f869081ef02a40398531008614b46ec81d500623bfc2c2846901ee11ac77b866b044213a207bc48b00e502a616480739df2010c1d5807303a2001a042c051042a4b82021c1dd07da1df43b5866103ba010c1f78084808707741f080f703823bfc77e8ee91df215fc2f680a900863bda07bc75303b902a60e081dd1dfe19ac1f78da901523b4c2488459039e001c9f084891bb2034c01480f7086d010e0548ed306f62bc46e2894508e237640d68e911df24f840e180070086154c6cc41dd83ba0fcc0f180851d65078e0f18da10efa1dac73786631c2e093470541e387e6077675980a91d5e3b240ee8e171cde093c70541c183da14b429881e31d7e098c0f186f103da))))) (q (q (q (ReplayFast.packedGroup 6 0x90c09981e48487090c14a839d0a124daa127c4eb01e2426206bc0010162035c948824b83de2b6a121ca75156a2b3455b8ad0847b0abc0e8423984c613a484c423183fe0a7c7468a6715c606ac5544083841e020c13941fd8e36040a0f5c31b02b20d5a0a5c14b0745000600081bb859a01da0d2c32d069a2a8a0a8c6c70d86040a000c303000102e60ae81c311e1000600081bb1cc6054401f821104ee02e4032803b034a03ca0ddc03f1c3200d40a4801502a201920d2c3b714b503ce0798e8482a30c0c01f828b03de07ac56d400185fe0002091c0f5024608dc1268f67076e3d7a091c09f040d035671a824d1f663e8c1d88fa881832cd41268150812b09347d98f9b076e3ea2000c3ed0606084401f807704620d34108803f04e617ec30f85930aea4d4c13b80b915ae0e8c1458323012a13640328037004e01dc1188309014207fc12f82f5069603040dd87ef03fa0d7408581230f9a206470e8da5034a0b6406880d500021f920d2c81110261ff43fa88bb03a6027c83e40c189b203040fe91472776042c55e881f0faa0692118c2a904e5081e81b823b1e9908061a482a283fb2a9c14c8cb883cb421483883b72121030e30a80c2818301dc1978295052e03020f1cfaf049a422a0e7c4a309d1071e12f801706ce08cc08b81c6810f0c6c0438dca838f0c6c05441bb80ee0cbc14a829703562aaa099c24d1f6e3cd42348f9a824b1cec3a280f6823f1b9c37c80f680ef01dc09981250376047c2c89231245a002c05d91d0823f06ec0928077026642dc01c81d90aae4e64118811e8377003c03b8133037601dc0998452837700e40ec8041002209dc00a9298824b01dc0998596823f071c09281bb023d071e11c825321e243840ddc3b71d1106ce02493b882df08d430f8049018504fe04583f48237061c09c811a8267085c03b4125a1b608f48b2411fa1a608f48a840c78b721122061c1330c3d025606182970129030e53182991675020e181803e80ef030c0b780c700fe01dc0e7811f26a6020c9b98515158a06cc8fb40c5802a0522041c077023e4d4c0e780c302de031c03f808301624a444388277008218ec539813f0bc20cd4041816f023e01dc058827700824a4431d80c3018e01fc438813f0bc219a49a98771018a29cc0e78253024a41fc1fc9080823f030c01a81bb02de01dc06181cf0106047c1299063076e0ec40e3411fa12a0edc1d89075023e41fa0e7c16f0106417c1299088838f416408f905a82df0fcc06140c58c0a0f7c06285010c0a497c06290b90651031e0418375018d053e3198e19006a05241b3800f044a090c09b811101c6023419487650cc50496614828f0ae233ca062c07f0c0a497c0a783de8187030c04180c51d5201dc1b3800f024a05bc3198255252105be0418ea9024a162c0618077016203142fd800f0571049606180770162020c754812502de3d1c1db83b11e863d1402982c904e905be041812504a2417c061807701623aa41db905907c647bc1d8905b027b014c02e8274818705bc0618251010604f40408f428313078c0e782de827b020c06182511e8e05bc75480c500ee0d9c007813d0c6609540c4413d801e04f40c4d3531e0a0ea47a2416f8106030c1288f4d1e8e0edc1d88f4301263d12061c083018601dc0b7935320be3c14040905b07524162061c08320c6030c82f416f81060314754807706ce003c136816f04aa04f62c585fb027905be04190630106417c1db80511c2a4162041c077049608dc127824d01063e4c86e807f02de062405881c7252209dc7178041285a04fe3b8800f006a032c02f8139027e0ca20e3c16f049e092c04181e5042a457c00283a922a906260b7824f0496020c1268f9300ee06240e381e5810245420e3d3531e0a45541d4915e831300d410a91ce82df093c125808300ee097c8b282070afa05bc9a990a90b4a06240588277007e1b340e387fb113a36cc2e741c7917629cc8aa41898496020c127824d1f2645948af83b1064e45520b7c24b0106093c8b2823721ba09347c9807704d609b40b7915122be0ec48aa805d07ca47aa0b7c3b722bd047e1f2816e81833f2c555408387e601dc0608633010617ec126824b001e0794948886123ee4d4c7aa8227031206041009317023e162c32c81fd038e040c2d685af24362c441a78a85052a304a0f2c0770182020c0f2863306ce003c12a42c987c605ba12ac58b0bf60854094939904650796060824b049a3e4404185fb1f160edc1d88f851f0e0f8c12a805c818301dc06080b105920c840f2413d827a187a0f2c00f03c90c861648211063f01443a842c980ee030405880830bf6003c08f858b0573187c09e804904ed04f61b3826d0b6204f208fc24d04963e441f68edf1f15030603b80c1023e003c0d981e5860a09dc30e803f025a1a5ca1c41b3817223c209ec5dd0267050c08e411f8b46030604185fb049a092c03b80c126a6047c2c58132823f01dc0609353010617ec126824b023e3e142ca81338c3e3e2c2898ac4823f092c1268f91076e3e2a060c083049a092c03b836704da03047c8858b023e16c416440c1849a092c03b80c11f0a0f8c7c591ef00ba0ec47c340c180ee03040f783890afa081c126824b075a0ee47c38321284a4fec7988de28183093412583ad000a3e1a041c24b046e03041f890d300ee) (ReplayFast.packedGroup 6 0x1dc16682cf057e030402b824e818306e410681c91cc600043db8a5b102e0a341db83bb1e9e03cc84c85570c0d027e30181e480af0004106808b1cc6296c1dd83f508f64262005c077059a027c005801f0a26000403b834d27de05f41a88355011e142c02b409f806a000403b8e232146482c478836102ba070a005c217001500f604b811680170bfc00540178272045c054400b842201dc17a82d1059e0afc0058017013a38fa00bc01f02fa005c06480cb011e00fc03b834b007a015c09c832d0eca47cc1f4802b243a027a00bc01704fa27c204fc363027202a4196876f0e361c5c081835f0b79015e00081e90732035a01ec71d2015002e00080c9019600d401f8077039202dc9f9811b11aa01fc054855f0ace045408b80e50d9603dc09683ef000207a42a0850f007a132c005401f80024c5403b874d003d00460088237049a3d82005c077065e002c6a98cc1035633f200fc2ff00022b5c02f800307e6018403b82bf003e4b741a5851b12f64c143518122803f007c1f9807706ae04e404f859500ad027e24981a480af2b5c01f8057013e054406040578002205c3d980ad00ae4de4091409f8966000456b803f09d6141c0a880d7049a027c9d8816b20f9035e03b832f023e04cc13e80d682a303744bd41378c3a18540a840a1812e02740128357026e028202ac055046e09347af41e5863a08ba0f0c207046e09347b341c19a3209f465141bd86ae06ce15f832c81bf1d9406f417f8a1a1c7a0bec29d0cd2191c324823721e104ce64f8b9d1932329480d8b2081af0adc06b84d31a29047e03b832f052e0a0408f82b718e6153c638412d807e1eb407b411f852e0a045c940d780ee0cbc76282b680170a5c1408c6c8003000400580d7259601aa06bc0010016047c06b806a823f000400588cf25a23a8c3b48771007e0bdc0da40c58f36031439d81b481af4b44751803f0c760bec56d40c7860200fa062c63304be005c1b386110f36185c39d815101ed001e0f9825f002e0d9c18c822706360444003405980260312005c001001615c4035400d857e0bc2005c00d0016197a006c00d0a3e0162041c05105cd016600088cf001a02c400580c724be012413b80590106227c1fa4083919e01dc0248513043a023c05b80830a1601dc19780d7052e0a4c6018b7f18320c5c04840d780ee0cbc06b828f1a1e2ef468d8b3b2036345206bc077065e035a02cc001119e02c40068077009209dc1b380510e7a1d1c02c40d781ae0242063c00d069a01da041c79903b9003600088cf016201dc0068357013a205c00293990d0608cc71782490292157c2b38453007649bc060851b1be60784271406785ee0bb43d681b9015100361b3800d0ed201dc18e8001119e019c08f82cd0016020c73190990776296a041c00d0ed2089c000808280cf02c43b482770f5a205c04d8dd2801b01dc18e822904be005c1b380c7001a054407b82f7007d003603b8229063a031c12f801706ce04cc0a180f7001a065437e82cd00ee0c6418e822904be005c0a1812d0d0a002c0338e6314b6181c1db80f280cf089c00088cf0162097c00b836700ee026c0ae8067050d04ce0008306818f000446780b106ce010407b827705de031a06bcb0d187e2e2480d8c4a818f000446780b1008206d413b4091871e306a031c4b305f901660e081fa801706ec03b8059068a372c009800b0ae2000403140598bf6000412f801706ce01dc02c834d0e8a186c39d861d1b96233c0d98013055203dc0e0815103f5016602c8305016200040354059800201ac048826d00a209ac000805900ee041c1ab8319273a198c3d087650ece000400287590002097c00b836700ee0b4418381f303461a1411e80c081230144136826b000201641b3807715ae233c9378817019a06c41ab831d05ee1eb406380f680b3000403f80590c66020e062875080b301dc1128319016e021c000836715ae233c058830500b2032c0034055812240ba008cf45047640c2000c0010022471c04192b300aa4b2c958806500ba23c401d812281430ac419640758e2e040a008c00104320004319801105f201d42fd80d710c2372c0f780a12415035e008834500ed031600480c481432b6c948401582fe1b1408140118142083c000825f002e18cc01c8011002a4a4403240a18142197c00040a18606035c050813281830304121824d02fa3e541d98f9c8143000431980772416372c1a5836f08aa021c0ff83670eb206f40e1806500760b440508095017a063c1268f9907763e720c7d06d077641ca05ec0bd07720ed46f19086812b02540f240a180ee0bd404383672416372c1a580010c661d640de81c304960b448fb818f01424d4c032803b006e009c0b4836f06320c2412f850716221d64274845509f2123c259920b0c8207fc33187830ece11ac928897b0b4208c4129824d1e663dfc7cb8f9d1f4229a4336940906fa15f41d387f084a741b482990771f8241ac839906f158619b46cd857909e21dcc58e93c709de17bc053423183fe01dc19780bd1bc60e2c41d8845101e2034118829511ea09460f190551192420a099c303026505f61dc817c8487090c83483b320e5090e1dc83ab20f904ce03b80d72416372c1a580010c662ca404383670eb207440de80f10386019401b80010c320e44319836f0eb201dc10882d126a6)) (q (ReplayFast.packedGroup 6 0x3db412d910880cf0c0c03380b70436197c06f83f1013a186c1f5828905fe38fc00081bd02722bdc40340bd95824442033c2cd00c202f405b821b1c76037c08287a7102e198c3a6862f0bea145471f832d03961864033410585fe02dc076821b01be02f4081ce3b0c36146c0de40ed81e213ac15240c5800239149bf8d96817b02dc3898e170cbd02de05e80b726f64a449bd81ef016201fc2fd800100c2085406583f1038e4fe440340bd816e17ec10892911e9e017c10d87b7102e022c144930506123c5404f82cd27e207fc00082cf05a203543b38769018a370c05e83ed01d9007e7f18fd7003e3f72076c0f301d903f60188fbe81e711540e8847481db2a3c03b80e51bc60edc82640e5891e444488b90f70936036e00f910e817b03c422a83ed151e01dc05e80d78776444a06ac66302961ddc06240c79672136468b40c5a4a2059a05fcf6b04b643f205bc21b0cbd026e2c18a90812340f4824801f20a101de8238de32219010606580aa80230754946400180220004035400b88d212e2003c6c904c5000600080770022002c003858b008202445f68367013502462c583610f4a1b9411a80910c3d026e1cd861f0e8a024639d81d50bc101062c58131225e1d141e883610135001e05b8011000202fc058800b008209dc2d8926f05f60d9c0038e17041a001403b93991652077410f87a30122426205fc0070002385c10680b70016004403b8bed013e0d8406d40b78016004406a400b800e0044000807700160d9c0588fc9252218cc05b858b07364a9c0668129018a06c41ab40b780162c64000800b252216c40c88007002207d42f18591060e00140319099007f0064274400b800e000401f8011000a02042c5940d273202ec005403f807e1e8400085d5000e0044330940d27320484106403f807e00044488085017d026e06b813080cf040c15d8134800f01dc0008011018e019c00380e5008202da048ce2701220a3c149829a8123026c04840b786ce4b4405b81ac81cb00fc08992d11c3232b2033c0c70ae2001c06380110002019c02092d080cf01dc00880c7000e019c0008367016e036e02081ac8137026c14b8aae81372c0c25f8c1680cf02c41b3803f07a20c1c96882ef016e07ac03380f6800f031c7e4836700024b2c948863300fe001c2c5839b0252372a003c0c706ce00043198077259602dc0d692910022026c04e9391242a0c1c3cd83570196001a06bc30d2481031e00880c717da0c0406ac5e50001031e1f980d5018e224206ac0110002035405f85b125c5035606a8001002202e437d93d3054e0daa05fc01125f600fc086866113421e0c3b381a9017d0356008800100ee02dc9f988d5276a06b457f40bf80224bec60f80010b7e01dc2c088e3017d0106020942c817f02fc147810e81831744011811d06ad02fe5f4827d182d02e62c8922c8157032406d8114814f0cb438b81fc8147235414e40a1857e0b3c076408989d2143c273407586c603dc0cc8074810f203c43280870cd6007c21b80d31fcd021e80a8ebb2295015607e8024803f23246c393ec802f022c04083f48023086c000400b802201541d480f48003002c035800b0002005c043865f17da0d8406580770d064e643a881c302b20d140a08505002e002c00280c90002021c32f8bed01960c0401f8415037601dc1a293ef02fa302c1a883610ea2070c0ac80bf05e60224493801f04f6173464f822118b1021e1f98017802e002c0008077273206ec106822d010e0d145f64087802e197a02bd379010e4fc405680a8802f002c2cb800500024e649bc80568017005c050807700160c0c01f86630eda00d4851920b01710286005865f002e000410b835301ea078402b83b700a6385402a4095846a065200bc00b000201dc181803f01464f4c04a865f26f6037c33187670eda1e6c00b80a104c602742578e3f030e06ca050c0770016028c04a865f060600fc331876d0f36005c05083f100024dec05340178192032c03083eb013a025c1448e3f1b862bdc00b40a79c6a067c11b90de8143002c181803f012a198c3cd930101be197c000937b00c2017c03b81c501410256005865f0016028c9e9830301561d9c3db80a7095a085c04a80f101820ee41da8fab049a421a060c0c1077611c4997818e818311c40c7824d1f31025610b80a307da0252053c00b01464f4c181800104c6085c100808b0512370c06a40a38016028c1f9865e81470c0c01f800b0596002c32f821709660c0c01f800b000201dc06b808b013e4de404393f10bf64c1414480ad1e2a0c2440b84eb09d2115406086630f061d9c3d487b70e6649442838393093613e416882cf00020c0c005828900ee0cbc05380a304fa3a3407240a780020c0c005828903fe01dc19780a704fa2604072cb1f194206ac62b40a782d200040728b391a2e07040538c7281cb14f442481e307820ef42bc8de304a23f0c84188151086077a060c8170362030405481cf01ed035e181803f001601dc06b8e3f0cc61d9471d81b281af0c0c00580ab01831e9c28d84ea8157002c181803f0cc5028e0b48001020a028c59c8d170382029e65b8cf11776343431580ab02561c0c05340a38a7610644458b3319ea32c43e883d280af078400883b101e9002e181800100164c5200fcaf9165e2c845b680a316e9002e030800b003e) (ReplayFast.packedGroup 6 0x132c90180eb002d02168988f77220a43147ef90fb010a09a418581470b922eba031c1490eee0bc2003ca8f000d00865438062800b165c0028021015700044d54021800a165c18382e101de0b4415f82cf00d6015c1778021009203ca02bc3d10406412c89a90fb00ae3f7a010c7ad06ca0b8411a861f0aea16540008007a09644d487d8fdf222211d401782131d3500161838365004201ac0558005026e01241ac8263060e165c08c801d0b2e0c1c0038d211525001e06782a8800b02ac2cb80ef02060c1c0038263060e02ac0358e2700a6498c7138005023203bc1b287ad046a187c2ca857515ae165c5498475019e044c06081b105060554086411385520072055c06b060e00841b282bf015604dc088c049024902ae183800701de1eb41838365046a187c1318559060e0d947138581002e04443fb80f7063a02aa088d2d1256229ca081c59309260072079c365069a049417783d1055227da077c00d00d503b6077831081cf000416e40738c3a01ca072c00113fd0376000863e818f3f2405240c1801a3bba05ed041222a096c7b740b980023efc7f0825b1e5d02762b3826680ef06c471d8165273201da04cc70909b2134c49a409581ce02a2046c00f02690216042897706820ccc6084085971a28b45bf407d822e12b200ac01501ed01e601d880680b7016c05c80bc80ef1a0c093406789d21b2428e4023825e01f200cc3a10bfa4f2c1cf4017831a079a006c067062a005c30d801700ee195c32c858b011a003404c800f00ce01e49658085012a184c04e801900464a342d68751009e033c1834095811a005c1f8800d000243fc8818113002e09c40464077811a003404c800f002e000401a80df00f20fc403b809d012e0064403832b00a60a1203cc08d0196003400b937b00f24a42046c08d002e003400e85fb018a003c03380950b16030204ac0c7002e003400e85fb0132019c0008e3b01be025400c832921e64a446e982ad0076477c40340c7802e003400e85fb018a003c033861900ee030632c865704aa4a441548023025501de00680012206441c03b8001001a441c8818067076e2a1c87f409582f23d3c08340118dc20252006c00d0602004400687a1002e000406083eb07e20a2452f86628183004400687a12546005c30c806701820e449cc937901be040a060c00d00221e8400080750cc502ae0bf835680bb09fc02e819f22da0ec48c4405d93de0ebc23b4057805e277a006c017001a0fac14483f10022000402b800d006a0044163806714de01ec183405794be4c02006c00d00761edc00882c700ce1a0c5378dd3026a0d6c072400d8f6e0044163806700ae017431981f90019017602b80110f6e0b1c00680170002201c06e805c80af0044000805700eb18c452f405780ce004498083068023004400b86570cb2162c0338057011a0274309807514de008e0a1802280eb0c041ab405ba23244341d5912680af004418080170c2630bc3db8e3b0022174432b86590b16019c9cc8a6f0286068c03a80c11b9606c496e85150a3603d402d8081041202ec27180c6802300441f980168023004400b87b701564a9c0db8057011a05d4079924b0a0a141c07640f3802e019c94640ab811a1edc03380ab25960214008876f01cb00341834011802e019c32c8c2f0021031e1da82a4817700047b79041048242fa05cc3b5075e442a055c7b70156005c0d8817900ad02ae00b858b0bf607240338c2f0cae0d5c09492910255023630d8017802e197a004c00900264ccc0ec408782220c1a03dcdd300f501f609d8356803f15542b086aa802f007c00b87a123f63c1200bc01f0f42019c00b80b9000202043308b19276a0b7414e83a9004d01ee9cc81110019007e00f8067002e02e414e8081004e00041d483dd05b9009e00089fa803f019c57f801711aa0c7c9484019815603cc5d383391781005e0338e170e26005c2ea8b19273202ea00bc01705c2385c05b81f70e2616fc033800115fe04ac9538191242a02c494881f303e208e43c1879b019a076c940826500d24e64127848f033606c42ba858d004e00dc119845506220c2418c80190512390c1e18507011a4264072807d0716007c048883b101e2194043807b0306096c7c0408d86e2082c4018801109620cc1b680c709aa2cfc5778885166d00667828018802f385c389808d2522005a095caff21e5048e0008d971cfe096c6fc411f82a6079a08dc26300c601740f3410583420004325925a81e70cc419f8bb080cf085c03340ab867a0d0c19b8cda80cf0c0c033407787624402033c06700ee02ac10880010cbe4a449bd8a6107e203cc08d83b7217e08fc82040f381e6440a03cc14f00f103ce1db90fe815703cc03b821525224dec0338105015604760008e45047e37e2055c6570cb2032c007809705c602ac0c4411b8002411c11f90c2820b0fc4000910321fe0414782811387524402082c2711c8503ce10a929100ee019c00083250c7d035600082e480ef019c00e805f03fe086c1088076803b0004082801d04ae0914815401d8002007203bd29101be1edc71d8c2f016e17ec04593051e9e0a241948817058a0b0c06a876907da037c0008a8f01e601dc086810f1ede095c820410f876e058c826410da07e378c87f40d581be000406a40c5a7e20312082c00126f902de00081f7207e))) (q (q (ReplayFast.packedGroup 6 0x14001821700be00ec00a80c1074637ac108828b012e30bc010851915ae02da010c51915ae1eb407b809f00f5005601e87b6800b00341c6803b017e00fc36486bd0d8a249c061804b0006017c002832f057e008428d80150a3238fc01180a70456009408b805c804301b404c81aa800b000c10b80bf0d8a017c4bd877b0076003c02480210196032404b8025018a0012010c03b0f6e0e3423680208093120c23c804904f212aa062c03b0902367415940c18a3a12ba05fc00d007e02fc06180c100b6249a060c04b034e0302061c2ff000503062f482910762238a05fcdf5084a34b205ec1ff000502ee88680b182c6411a03cc00100f102ae167800127e6399c722824707e639fa054c483006e1a8c02383ef016d028e01886e880cf103c0338410814319ac22d409d843603ba04dc2110005025601b846e8123085c001401980020244287851907ce0fcc1f680390136003456b8455042e017c01c81ff08d611f4274848f100e02541d191ef260a0c2400c409187e60fb401c800d013a1ecc2898090813b00e4275809b87da0004015408788d2058a036c9b9084a01b203ac0a3061d01a603a82112416371c034935326f2000418181ff005613ac22a809480d302249058dc71b860004247830303fe00ac275849b08aa02546e5830908fa006604382bf00d200641db80d480eb01d428982112416371c17f830303fe2b5c048935326f2388c403802b00a64fe49fd936509b62bac4c6809581ea043c05d409195ae02364bd80898002201a03ac0df058e1e9c07b800100e9015607d80ff00a9021e048816321ee036c88b408591aa0daa041c07f266d01560b0808d00a9020604d904f0aee413203dc43b0209006e00d844100f901e608e8e6680ef000405e4073818a048a033c5ff00cd01b6052800d137901a682090ff04ae3dba033c26f1e9d00563b3801480c747ac20886390749017622080a08073086c001402b807200aa02dc303000500ae893802b2219015e0d7805582b6055c05440158ede1ddc3bd801480a31a542a5868e8093040402a401d81623d3a002c04505bd000e00183ef0092001437d80030ea2000400e400580061d4400080048093000c1f7806b00061d44029800d00021794403404581c6025201cc039114900fe3ee8b4908322db201cc03901ae443201cc3b500570ee4894402188e212aa003c55f0aae0272002c05300b5000e000800500062a1c04090b7000d00261d8911e800f398c18789e307623dc412d911e8007001c36680050006385c37d86f1016e0afc1678475151e02e407680bd2412210445393e3017e40f2001c009003a000a004c005061e398c1db80bc800f00040038005001242dc05b400980d61a0c003800f000a00240108039016d00260358007001e30bc03b87b71c761a0c07785e5000a0c1c01580b700720b4c160800303b2374c09a81e7214e0024028881709d2098c2a6808480570c1c03587b71c76001c01580390006374c0288082805701ac0588817000e003c61780771c7603bc2f2800507ea201c029820515d204f413a814d25a24afc96d922f24ca05b4290927124f5008609a835a800f00040358a6f0d06008401d8135000e0d6c0358a6f00cd008601582cd000a005e09f8712800f001c01d806b14de1a0c09a8dd301de179416782bf05a20b34077881706b60c1c170802100ad001e9cc802b059e0afc16882cd000a1c4c01f82e1002e001c131850f099500fe1838345045900b6045871280570b3c15f82d1059a01ac2b88307005a00ec000802a805b1a0c9cc80c702921ddc03d402b800a03bc2f2859f00d602c49cc87b7102e00ac27486c903ce07cc01f8261093605c4594837280570b84058800704c603c408d86a50c7a0534016802a803b014c40340118936201a002c005002203bc2c5806b285a178461786bb03262b5a008c001000a0bdc0358e3b185e1a0c9cc8a6f0b2e03bc00887990092017414593790b4e062c00e8595150e0114061401d8d3e30bc00e86e7022201b200ec1d7056a201a008c005060201ac71d8c2f14de165c0778ad70022018c2ca83911546124c28d81bd00390046376801080c7001417b80ef15ae49bc035939900c64de4145935314bd018e0778ad700d630bc537800500c61b9c37c816f0ab208d417b83011c761a0c2cb80690ee203040d881bd06560af4036c80716b20b7a034c06b02a2201a031c00501de2b5c035806d02a2042202ec7990e7206d2002c0ef0bca0004002806b272603bc56b81b706c238ec3db81c3126225ec03c806880333de48268257220d001600c806b000a205c0268002800b00641608307000a000c27486c9214d014615683290ede033a00cc051003201ac9cc805d00920a2c9bc801c80bb1a0c9cc8019060e03bc031805c80cf1a0c9cc8307150e00ec0438135102e019a031c00f0bf6124c8798dcb0b260ab4031405d80320072028c30705d6014400c836500ba498c549881d00e501761838051003201ac0778ad725c60e6c30f859324c62a4a00cc2bf0032001418381e701110066183836500d60014177811101de2b5c97180190162205c18382ed05de494200cc4bd02a1001607785e5060e0014075806b0f66205c02680b107da000c05582bf023e006402e406385be00dc690808700c503ae002830700d6205c058850f0a0a) (ReplayFast.packedGroup 5 0x2ea013c091208e161c008912700423f6c00181ff05b61fd4453802f08ce00e489486d1009a0144013910280430b4c0104037802200aa010c011004200e401540278e4e4caa010c3ed0079004605e8021009e008488680371fb61154234912d0de6139c01b8fdb00720084886845f00224492010c0bd006e3f6c0018217208e4fac89682db0fe21fec04d909f004e181c01085570b2a446445d825f00e9009e05e80371fb6000c10b904727d644b416d87f5114e1fc44328039225215f40139124806f00dc022815f0f6e011a022c00305ae44b4022910d03fe0254892845d009d011616780a8806f00dc032847f0089013e8868091016101360df87f5114e4f8c15f90f880870c4c478404194da0c0c58a402d822a0324020402986263852002c093002a00a40018093009e3dcc0488f3d015a205c03781ff1ef617b40838f75000a05dc1fb8f2f079a00bc07488568053024c00a8093015a000c08388170422014c13a806f007202447318713061e00b405b800507ee02d40cb81771e2a0c2405c80290086096c2bb9021208a40f42d2837d0bda03840f690508087000c0ff804d224643f406881bf0fe2203c42680430555013e056881707ae00147ba404d812200048274045809a013c0224069809a105a033c09d0cbd01768878163209100f6895904704b20b3c8814025814a00d490590a302ba00f4150802480af01fc9b9400b80ae002a019c03301fa4102019c033005e3f6202dc0cd0166005a02bc001015d015616a804b85a202da024c3b11ee1008e0118068808f008c02a40458046015a020c023008900fe01181cc807b008c0e1403b89024c0a00dc023001e006c06480cb022a011404882de80634e0404580668047024401183ef00e5009e33580d308c2028421b86cd091e11ec27340238002009c011836306ce399c722930527e639fc12e8d96804f0874011809100f1008e1678023011e02440394023812203e2005c46900620de433680d10046391c00580a30e4a1c8c41d8841033a051440788a71d363aec9f1810b260e1ad441288271046206c0bd88a105d201c42f58184804715fc3498fcf1c8d0086303855527f5006e0558040802f001401c800300be084410b8015000200644038a5f07460a2c2af88d5002d006601383b701c9005602d80190005001600283910aba00ec05f8015017e001402383910aaa006c46986bd01e21b2456d87770aae00ec351828b010a426200dc005072215544bd80bf00b60302002c05b0006085c00280bf0072006c0e48af701821edc1f880e70762039200dc00305fe000c02f80bf000a00ec010802508f6006a010c00d017e)) (q (ReplayFast.packedGroup 4 0x1c28793e4800f00e4003800500360f6400a401b800a1bcc01c8007002b143c00f808c800f144c0038005000200e454d802a800f001435393e4800b00141f78006800b001c000801101220034002805b019a1c4c00e85570a1e0e42002c091001a1c4c0018211000200440dc801726a606040039337000a00c2003c0150122003400d80070e25006e0018097003500560068001012200e40408011000607fc1088033005e00f406580c9004e025c0e980370fe20724717880f022a0c2401f898d00ba058c00a90f6807b00e4000800d012200440178037000f00341fa80010022000c1088007011600749a98817002d00de0728037076e445201bc3b713e500be82683b72081006e167801a803300e400c4029801a019a011c091016d005606c8222801b008c00a809d001a0222011c3f10045003600a800d064e008e0178015800200440148015006e008c5624029806e0054562801507c600a2011c0030436008c1f58042806f00dc28983ed07e62b5c01c87b3011900de1f685130a2a2b5c020800324164dcc011402f813a0fb4006802300d5008604581210041009e0138002805b2b1400840278396032c04b802c8043014c0344011804e004489693e50041009e008912d090e008601c8036802302f401380211fb60244008912708ce) (q (ReplayFast.packedGroup 3 0x1c4c10e80010012000c0ff805501da006c00c80110172021c79e8df70015006e04882bf016d0046000903d04b63daa007c0910002002401c800f1cc60044024825b13110016014800480330b3c0114009807244dc0088019001e002200cd115007244dc1db80108027004c010400b8afe002a002c0050059005e0028056802b0014012400f800a024a003c065000b00340488005009600040088007002e02cc002800300be018400a803b1b3a0f9404b841100c605cc168800f00f900560008011000e005c001821126a602cc0418091001a0062003c007000a000c1088091001a02cc9a987b301060b4406e4007800a) (ReplayFast.packedGroup 1 0x3400180910012037401a80170a2a00040038005002618f402c4009802a000e048800f00ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31658 : (runProg 6 (evenMask 217) (s31658,get4 s31658 0) p31658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h68 h76 h88 h90 h92 h100 h102 h104 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31658 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3512,Z7139,(R u1 Z4 1)⟩,⟨Z971,Z4552,Z971,Z971⟩,⟨Z1999,Z5246,Z1999,Z1999⟩,⟨(R u113 Z2743 113),Z6190,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3739,Z7270,(R u65 Z227 65)⟩,⟨(R u22 Z1186 22),Z4772,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2176,Z5486,Z2176,Z2176⟩,⟨(R u113 Z2956 113),(R Z6395 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z505 90),Z4003,(R Z7513 u88 88),(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z4925 u76 76),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2339,Z5737,Z2339,Z2339⟩,⟨(R u63 Z3126 63),Z6654,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4244,(R Z7753 u104 104),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5065,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),Z5935,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3263 127),Z6965,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R Z7174 u88 88),(R u65 Z31 65)⟩,⟨(R u22 Z1031 22),Z4668,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2039,Z5267,Z2039,Z2039⟩,⟨Z2806,Z6216,Z2806,Z2806⟩⟩,⟨⟨Z300,Z3805,(R Z7315 u88 88),Z300⟩,⟨Z1235,Z4811,Z1235,Z1235⟩,⟨Z2224,Z5504,Z2224,Z2224⟩,⟨(R u90 Z3006 90),Z6495,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z589 u4 4) u28 28),(R Z4062 u76 76),(R Z7541 u88 88),(R (R Z589 u4 4) u28 28)⟩,⟨Z1490,(R Z4963 u76 76),Z1490,Z1490⟩,⟨(R u110 Z2397 110),Z5817,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3177,Z6704,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z761 15),Z4355,Z7790,(R u15 Z761 15)⟩,⟨(R Z1813 u100 100),Z5101,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2594,Z6064,Z2594,Z2594⟩,⟨(R u127 Z3295 127),Z7000,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R Z7205 u88 88),(R u65 Z68 65)⟩,⟨(R u22 Z1082 22),Z4703,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2113,Z5305,Z2113,Z2113⟩,⟨Z2859,Z6286,Z2859,Z2859⟩⟩,⟨⟨Z369,Z3859,(R Z7402 u88 88),Z369⟩,⟨(R u92 (R u90 Z1316 90) 92),Z4858,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u36 Z2250 36),Z5635,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3056 127),Z6559,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,(R Z4117 u76 76),(R Z7590 u104 104),Z669⟩,⟨Z1516,(R Z5029 u76 76),Z1516,Z1516⟩,⟨(R u110 Z2492 110),Z5838,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R u110 Z3215 110),Z6906,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4466,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 (R Z1843 u4 4) 36),Z5147,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u36 Z2655 36),Z6110,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3395,Z7043,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3691,Z7243,(R u68 Z179 68)⟩,⟨Z1130,(R Z4738 u76 76),Z1130,Z1130⟩,⟨Z2146,Z5446,Z2146,Z2146⟩,⟨(R (R Z2909 u88 88) u104 104),Z6342,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,Z7451,(R u65 Z441 65)⟩,⟨Z1341,Z4898,Z1341,Z1341⟩,⟨Z2280,Z5694,Z2280,Z2280⟩,⟨(R u92 Z3101 92),Z6595,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u110 Z716 110),Z4174,(R Z7717 u104 104),(R u110 Z716 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5045 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z5859,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3244 63),Z6937,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z926,Z4532,Z926,Z926⟩,⟨(R u110 (R u102 Z1955 102) 110),Z5210,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R Z2696 u100 100),Z6151,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3456,(R Z7093 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R Z7153 u104 104),(R u65 Z19 65)⟩,⟨(R (R Z994 u4 4) u28 28),Z4634,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z2016,Z5253,Z2016,Z2016⟩,⟨Z2753,Z6195,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3759,(R Z7276 u104 104),(R u65 Z238 65)⟩,⟨Z1190,Z4780,Z1190,Z1190⟩,⟨(R u110 Z2180 110),Z5491,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z2966,Z6410,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z517 15),Z4018,(R Z7520 u88 88),(R u15 Z517 15)⟩,⟨Z1447,(R Z4932 u76 76),Z1447,Z1447⟩,⟨(R u110 Z2381 110),Z5741,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u63 Z3139 63),Z6664,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4320,Z7760,(R u79 Z748 79)⟩,⟨Z1712,Z5070,Z1712,Z1712⟩,⟨(R u49 Z2551 49),Z6031,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3267 63),Z6984,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z7186,(R u1 Z40 1)⟩,⟨Z1064,Z4680,Z1064,Z1064⟩,⟨(R u36 Z2049 36),Z5289,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z2823 63),Z6226,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3826,Z7351,(R u15 Z318 15)⟩,⟨(R Z1259 u26 26),Z4834,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2236,Z5508,Z2236,Z2236⟩,⟨(R u90 Z3011 90),Z6524,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4080 u76 76),(R (R Z7549 u88 88) u104 104),(R u15 Z621 15)⟩,⟨Z1496,(R Z4988 u76 76),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5823,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3198 u46 46),Z6710,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z765 15),Z4362,(R Z7822 u104 104),(R u15 Z765 15)⟩,⟨(R u36 Z1819 36),Z5131,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2610 49),(R Z6076 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3299 127),(R Z7017 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,(R Z7209 u88 88),(R u1 Z100 1)⟩,⟨(R u22 Z1086 22),Z4712,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2125,Z5309,Z2125,Z2125⟩,⟨Z2878,Z6298,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z380 68),Z3863,(R Z7409 u88 88),(R u68 Z380 68)⟩,⟨(R u90 Z1322 90),Z4881,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2254,Z5645,Z2254,Z2254⟩,⟨(R u127 Z3063 127),Z6564,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z692,Z4122,(R Z7617 u104 104),Z692⟩,⟨Z1530,(R Z5033 u76 76),Z1530,Z1530⟩,⟨(R u49 Z2509 49),Z5844,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u110 Z3220 110),Z6911,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4484,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),Z5174,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2665,Z6131,Z2665,Z2665⟩,⟨Z3418,Z7052,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3701,Z7248,(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1155,(R Z4748 u76 76),Z1155,Z1155⟩,⟨Z2156,Z5453,Z2156,Z2156⟩,⟨(R u49 Z2914 49),(R Z6360 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3915,(R Z7472 u104 104),(R u65 Z450 65)⟩,⟨(R Z1366 u28 28),Z4902,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5704,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3108,(R Z6604 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z727 15),Z4182,(R Z7734 u104 104),(R u15 Z727 15)⟩,⟨Z1606,(R Z5049 u76 76),Z1606,Z1606⟩,⟨(R u113 Z2535 113),Z5865,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),Z6944,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z940,Z4538,Z940,Z940⟩,⟨(R u110 (R u102 Z1959 102) 110),Z5216,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z2700,Z6163,Z2700,Z2700⟩,⟨Z3463,Z7106,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3555,Z7158,(R u65 Z23 65)⟩,⟨(R u92 (R u68 Z1004 68) 92),Z4644,(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨(R Z2025 u104 104),Z5257,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2781,Z6200,Z2781,Z2781⟩⟩,⟨⟨(R u22 Z259 22),Z3763,Z7284,(R u22 Z259 22)⟩,⟨(R u22 Z1194 22),Z4800,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2191,Z5495,Z2191,Z2191⟩,⟨(R Z2989 u26 26),(R Z6424 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),Z4034,(R Z7526 u88 88),(R u79 Z550 79)⟩,⟨Z1464,(R Z4936 u76 76),Z1464,Z1464⟩,⟨(R u110 Z2386 110),Z5745,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u127 Z3153 127),Z6672,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4328,Z7770,(R u79 Z752 79)⟩,⟨(R Z1762 u100 100),Z5090,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2571 113),Z6038,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3271 63),Z6989,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,Z7193,(R u1 Z44 1)⟩,⟨(R Z1072 u86 86),Z4692,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2084,Z5293,Z2084,Z2084⟩,⟨(R u127 Z2840 127),Z6231,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3830,(R Z7380 u104 104),(R u79 Z334 79)⟩,⟨(R u90 Z1267 90),Z4845,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2241,Z5600,Z2241,Z2241⟩,⟨(R u63 Z3023 63),Z6539,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4100 u76 76),(R Z7558 u88 88),(R u79 Z646 79)⟩,⟨(R u22 Z1502 22),(R Z5000 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5828,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3202 u46 46),Z6890,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u79 Z786 79),Z4428,(R Z7831 u104 104),(R u79 Z786 79)⟩,⟨(R u36 Z1824 36),Z5137,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2624 113),Z6092,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3319,Z7025,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3665,(R Z7214 u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u22 Z1090 22),Z4720,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2134,Z5432,Z2134,Z2134⟩,⟨Z2883,Z6311,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z414 1),Z3873,Z7422,(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z4888,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2258,Z5656,Z2258,Z2258⟩,⟨Z3085,Z6571,Z3085,Z3085⟩⟩,⟨⟨(R Z696 u46 46),Z4138,Z7695,(R Z696 u46 46)⟩,⟨(R u90 Z1539 90),(R Z5037 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2518 49),Z5849,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3233 63),Z6916,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u22 Z877 22),Z4502,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1897,Z5184,Z1897,Z1897⟩,⟨Z2678,Z6136,Z2678,Z2678⟩,⟨Z3434,Z7067,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3716,Z7252,(R u1 Z195 1)⟩,⟨(R Z1176 u88 88),Z4753,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u110 Z2167 110),Z5459,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u49 Z2932 49),(R Z6371 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z470,Z3981,Z7486,Z470⟩,⟨Z1393,(R Z4913 u76 76),Z1393,Z1393⟩,⟨Z2313,Z5728,Z2313,Z2313⟩,⟨(R u92 Z3112 92),Z6623,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u15 Z732 15),Z4194,Z7740,(R u15 Z732 15)⟩,⟨(R u92 Z1644 92),(R Z5053 u76 76),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2539 113),Z5869,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3254 127),(R Z6950 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z960,Z4542,Z960,Z960⟩,⟨(R u102 Z1969 102),Z5221,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2719 49),Z6170,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,Z7127,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7166,(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),Z4656,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u36 Z2035 36),Z5263,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u102 Z2791 102),Z6210,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z284,Z3773,Z7292,Z284⟩,⟨(R u22 Z1198 22),Z4806,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2214,Z5500,Z2214,Z2214⟩,⟨(R u90 Z2995 90),Z6439,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4048,(R (R Z7532 u88 88) u104 104),(R u79 Z557 79)⟩,⟨Z1478,(R Z4958 u76 76),Z1478,Z1478⟩,⟨(R u110 (R u102 Z2391 102) 110),Z5749,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u127 Z3164 127),Z6684,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4344,(R Z7781 u104 104),(R u79 Z757 79)⟩,⟨(R u36 Z1772 36),Z5097,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2575 113),Z6050,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),(R Z6994 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3620,Z7200,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1078 22),Z4699,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2108,Z5298,Z2108,Z2108⟩,⟨(R u127 Z2849 127),Z6256,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3847,Z7389,(R u79 Z343 79)⟩,⟨Z1274,Z4854,Z1274,Z1274⟩,⟨Z2245,Z5605,Z2245,Z2245⟩,⟨(R u127 Z3045 127),Z6548,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4110 u76 76),(R Z7566 u88 88),(R u79 Z657 79)⟩,⟨(R u22 Z1509 22),(R Z5008 u76 76),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2476 u46 46),Z5833,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u110 Z3211 110),Z6901,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z793 79),Z4454,Z7841,(R u79 Z793 79)⟩,⟨(R u36 Z1832 36),Z5143,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2635 113),Z6098,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,Z7034,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,Z7238,(R u65 Z128 65)⟩,⟨(R u22 Z1094 22),Z4732,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2139,Z5440,Z2139,Z2139⟩,⟨Z2896,Z6330,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z426 1),Z3878,(R Z7437 u104 104),(R u1 Z426 1)⟩,⟨(R u90 Z1331 90),Z4894,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u36 Z2262 36),Z5661,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R Z3095 u28 28),Z6583,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z705,Z4148,Z7710,Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5041 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),Z5855,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3238 63),Z6930,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z913 u86 86),Z4524,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u102 Z1905 102),Z5189,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2688,(R Z6144 u104 104),Z2688,Z2688⟩,⟨Z3451,(R Z7085 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3733,(R Z7258 u104 104),(R u1 Z213 1)⟩,⟨Z1181,Z4764,Z1181,Z1181⟩,⟨Z2171,Z5463,Z2171,Z2171⟩,⟨(R u113 Z2947 113),(R Z6383 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3992,(R (R Z7494 u88 88) u104 104),(R Z484 u26 26)⟩,⟨(R u92 Z1425 92),(R Z4918 u76 76),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u110 Z2326 110),Z5733,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u92 Z3116 92),(R Z6636 u104 104),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u15 Z739 15),Z4238,(R Z7748 u104 104),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5058,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),Z5895,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3258 127),(R Z6956 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z966,Z4548,Z966,Z966⟩,⟨Z1978,Z5240,Z1978,Z1978⟩,⟨(R u113 Z2732 113),(R Z6178 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3496,Z7131,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3514,Z7144,(R u1 Z5 1)⟩,⟨Z974,Z4624,Z974,Z974⟩,⟨Z2001,Z5247,Z2001,Z2001⟩,⟨(R u113 Z2744 113),Z6191,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3741,(R Z7272 u104 104),(R u65 Z232 65)⟩,⟨Z1187,Z4773,Z1187,Z1187⟩,⟨Z2177,Z5487,Z2177,Z2177⟩,⟨(R u113 Z2958 113),(R Z6396 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4004,(R (R Z7515 u88 88) u104 104),(R Z507 u76 76)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z4926 u76 76),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2347,Z5738,Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6655,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4250,Z7754,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5066,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),Z5942,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3264,Z6969,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7177,(R u65 Z32 65)⟩,⟨(R u22 Z1032 22),Z4672,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2040,Z5285,Z2040,Z2040⟩,⟨(R u63 Z2814 63),Z6222,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3810,Z7321,(R u15 Z308 15)⟩,⟨Z1247,Z4812,Z1247,Z1247⟩,⟨Z2225,Z5505,Z2225,Z2225⟩,⟨(R u90 Z3007 90),Z6500,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z590 u4 4) u28 28),(R Z4064 u76 76),(R Z7544 u88 88),(R (R Z590 u4 4) u28 28)⟩,⟨Z1493,(R Z4964 u76 76),Z1493,Z1493⟩,⟨Z2401,Z5818,Z2401,Z2401⟩,⟨Z3182,Z6706,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z762 15),Z4356,Z7795,(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),Z5116,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),Z6067,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3296 127),Z7004,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R Z7206 u88 88),(R u65 Z69 65)⟩,⟨(R u22 Z1083 22),Z4704,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2115,Z5306,Z2115,Z2115⟩,⟨Z2871,Z6292,Z2871,Z2871⟩⟩,⟨⟨(R Z374 u4 4),Z3860,(R (R Z7404 u88 88) u104 104),(R Z374 u4 4)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4878,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u36 Z2251 36),Z5640,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3057 127),Z6560,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,(R Z4118 u76 76),Z7591,Z671⟩,⟨(R u22 Z1520 22),(R Z5030 u76 76),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u110 Z2493 110),Z5839,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u110 Z3217 110),Z6907,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4468,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,Z5167,Z1871,Z1871⟩,⟨(R u36 Z2657 36),(R Z6114 u88 88),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3399,(R Z7046 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3692,Z7245,(R (R u68 Z188 68) u76 76)⟩,⟨Z1135,(R Z4740 u76 76),Z1135,Z1135⟩,⟨Z2150,Z5447,Z2150,Z2150⟩,⟨(R (R Z2910 u88 88) u104 104),Z6346,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,Z7452,(R u65 Z446 65)⟩,⟨Z1355,Z4899,Z1355,Z1355⟩,⟨(R (R Z2290 u76 76) u100 100),Z5698,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3105,Z6597,Z3105,Z3105⟩⟩,⟨⟨(R u110 Z717 110),Z4176,Z7722,(R u110 Z717 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5046 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z5860,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),(R Z6939 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z934,Z4534,Z934,Z934⟩,⟨(R u102 Z1956 102),Z5211,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2697 u100 100),Z6158,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3458,(R Z7094 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R Z7155 u104 104),(R u65 Z20 65)⟩,⟨(R (R Z995 u4 4) u28 28),Z4636,(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z2019,Z5254,Z2019,Z2019⟩,⟨(R u22 Z2762 22),Z6196,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R Z7277 u104 104),(R u65 Z239 65)⟩,⟨Z1191,Z4781,Z1191,Z1191⟩,⟨(R u110 Z2181 110),Z5492,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z2976,Z6411,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z518 15),Z4024,(R Z7522 u88 88),(R u15 Z518 15)⟩,⟨Z1452,(R Z4933 u76 76),Z1452,Z1452⟩,⟨(R u110 (R u102 Z2382 102) 110),Z5742,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u63 Z3140 63),Z6667,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4322,Z7762,(R u79 Z749 79)⟩,⟨(R Z1737 u38 38),Z5071,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2568 113),Z6032,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3268 63),(R Z6985 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z7188 u88 88),(R u1 Z41 1)⟩,⟨Z1069,Z4684,Z1069,Z1069⟩,⟨Z2050,Z5290,Z2050,Z2050⟩,⟨(R u63 Z2826 63),Z6227,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3827,Z7352,(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),Z4835,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2237,Z5587,Z2237,Z2237⟩,⟨Z3012,Z6526,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z622 15),(R Z4092 u76 76),(R (R Z7550 u88 88) u104 104),(R u15 Z622 15)⟩,⟨Z1497,(R Z4989 u76 76),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5824,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3199,Z6711,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z766 15),Z4364,(R Z7824 u104 104),(R u15 Z766 15)⟩,⟨(R u36 Z1820 36),Z5134,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2621 113),Z6079,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3300 127),(R Z7019 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3658,(R Z7210 u88 88),(R u1 Z104 1)⟩,⟨(R u22 Z1087 22),Z4714,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2130,Z5310,Z2130,Z2130⟩,⟨Z2880,Z6306,Z2880,Z2880⟩⟩,⟨⟨(R u68 Z390 68),Z3864,Z7413,(R u68 Z390 68)⟩,⟨(R u90 Z1324 90),Z4884,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2255,Z5647,Z2255,Z2255⟩,⟨Z3068,Z6566,Z3068,Z3068⟩⟩,⟨⟨(R Z693 u46 46),Z4124,Z7621,(R Z693 u46 46)⟩,⟨(R u90 Z1532 90),(R Z5034 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2511 49),Z5845,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3221,Z6912,Z3221,Z3221⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4488,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),Z5178,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2666 36),Z6132,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3420,Z7057,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3703,Z7249,(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1167,(R Z4749 u76 76),Z1167,Z1167⟩,⟨(R u110 Z2163 110),Z5456,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u49 Z2920 49),(R Z6362 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3946,Z7478,(R u65 Z452 65)⟩,⟨(R u92 Z1369 92),(R Z4904 u76 76),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5706,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3109,Z6611,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z728 15),Z4184,Z7735,(R u15 Z728 15)⟩,⟨(R Z1629 u28 28),(R Z5050 u76 76),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2536 113),Z5866,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),(R Z6946 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z948,Z4539,Z948,Z948⟩,⟨(R u102 Z1960 102),Z5218,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2701 49),Z6166,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3464,Z7118,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,Z7160,(R u65 Z24 65)⟩,⟨(R u92 Z1005 92),Z4648,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R Z2027 u104 104),Z5260,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u102 Z2782 102),Z6203,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u22 Z261 22),Z3764,Z7285,(R u22 Z261 22)⟩,⟨(R u22 Z1195 22),Z4801,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2192,Z5496,Z2192,Z2192⟩,⟨(R Z2990 u26 26),Z6428,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),Z4036,(R Z7528 u88 88),(R u79 Z551 79)⟩,⟨Z1465,(R Z4953 u76 76),Z1465,Z1465⟩,⟨(R u110 (R u102 Z2388 102) 110),Z5746,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u127 Z3154 127),Z6679,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4338,Z7775,(R u79 Z753 79)⟩,⟨Z1765,Z5091,Z1765,Z1765⟩,⟨(R u113 Z2572 113),Z6040,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3272 63),Z6990,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R Z7195 u104 104),(R u1 Z45 1)⟩,⟨(R Z1074 u86 86),Z4694,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2104,Z5294,Z2104,Z2104⟩,⟨(R u127 Z2841 127),Z6234,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3831,(R Z7381 u104 104),(R u79 Z335 79)⟩,⟨(R u90 Z1268 90),Z4851,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2242,Z5601,Z2242,Z2242⟩,⟨(R u63 Z3024 63),(R Z6544 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4104 u76 76),(R Z7559 u88 88),(R u79 Z647 79)⟩,⟨Z1503,(R Z5004 u76 76),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5830,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3203 u46 46),Z6891,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z787 79),Z4440,(R Z7832 u104 104),(R u79 Z787 79)⟩,⟨(R u36 Z1826 36),Z5140,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2632 113),Z6093,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3323,Z7028,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3666,Z7217,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u22 Z1091 22),Z4724,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2135,Z5435,Z2135,Z2135⟩,⟨Z2884,Z6314,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z415 1),Z3874,Z7434,(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z4889,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u36 Z2259 36),Z5657,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3092,(R Z6576 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R Z697 u46 46),Z4140,Z7696,(R Z697 u46 46)⟩,⟨Z1542,(R Z5038 u76 76),Z1542,Z1542⟩,⟨(R u49 Z2524 49),Z5850,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3234 63),Z6917,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z888 u26 26),Z4504,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1899 102),Z5185,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2680,Z6138,Z2680,Z2680⟩,⟨Z3436,Z7080,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3719,Z7254,(R u1 Z201 1)⟩,⟨(R Z1177 u88 88),Z4757,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u110 Z2168 110),Z5460,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u113 Z2940 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z472,Z3982,Z7488,Z472⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z4914 u76 76),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R Z2316 u46 46),Z5729,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u92 Z3113 92),Z6627,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u15 Z734 15),Z4206,(R Z7741 u104 104),(R u15 Z734 15)⟩,⟨(R u92 Z1645 92),(R Z5054 u76 76),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2540 113),Z5870,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),(R Z6951 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z961,Z4543,Z961,Z961⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5235,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z2724,Z6172,Z2724,Z2724⟩,⟨Z3491,Z7128,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z7170,(R u65 Z28 65)⟩,⟨(R u92 (R u68 Z1016 68) 92),Z4658,(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨(R u36 Z2036 36),Z5264,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u102 Z2793 102),Z6211,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3774,Z7296,(R u102 Z286 102)⟩,⟨Z1200,Z4807,Z1200,Z1200⟩,⟨Z2217,Z5501,Z2217,Z2217⟩,⟨(R u90 Z2998 90),Z6440,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z586 u4 4) u28 28),(R Z4050 u76 76),(R Z7534 u88 88),(R (R Z586 u4 4) u28 28)⟩,⟨Z1481,(R Z4959 u76 76),Z1481,Z1481⟩,⟨(R u110 (R u102 Z2392 102) 110),Z5750,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u127 Z3165 127),Z6686,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z758,Z4346,Z7782,Z758⟩,⟨Z1808,Z5098,Z1808,Z1808⟩,⟨(R u113 Z2576 113),Z6058,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3292 127),Z6996,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3632,Z7201,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1079 22),Z4700,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2109,Z5300,Z2109,Z2109⟩,⟨(R u127 Z2850 127),Z6260,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3848,Z7395,(R u79 Z344 79)⟩,⟨Z1280,Z4855,Z1280,Z1280⟩,⟨(R u36 Z2247 36),Z5606,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3049 127),Z6550,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4112 u76 76),Z7578,(R u79 Z658 79)⟩,⟨Z1510,(R Z5009 u76 76),Z1510,Z1510⟩,⟨(R Z2477 u46 46),Z5834,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3212,Z6902,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z794 79),Z4456,Z7846,(R u79 Z794 79)⟩,⟨(R u36 Z1835 36),Z5144,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2636 113),Z6099,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3327,Z7036,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,Z7239,(R u65 Z129 65)⟩,⟨(R u22 Z1095 22),(R Z4733 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2140,Z5441,Z2140,Z2140⟩,⟨(R Z2906 u104 104),Z6331,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,Z7441,(R u65 Z434 65)⟩,⟨(R u90 Z1333 90),Z4895,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2269,Z5662,Z2269,Z2269⟩,⟨(R Z3096 u28 28),Z6584,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u110 Z710 110),Z4160,(R Z7713 u104 104),(R u110 Z710 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5042 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),Z5856,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3239 63),(R Z6932 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z917,Z4526,Z917,Z917⟩,⟨Z1911,Z5190,Z1911,Z1911⟩,⟨Z2691,Z6146,Z2691,Z2691⟩,⟨Z3452,(R (R Z7088 u88 88) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3735,Z7260,(R u65 Z221 65)⟩,⟨(R u22 Z1183 22),Z4765,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u110 Z2173 110),Z5481,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u113 Z2952 113),(R Z6384 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4000,(R Z7496 u88 88),(R u90 Z491 90)⟩,⟨(R u92 Z1427 92),(R Z4919 u76 76),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u110 Z2327 110),Z5734,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u92 Z3117 92),(R Z6644 u104 104),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u15 Z741 15),Z4241,(R Z7749 u104 104),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5060,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z5903,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3259 127),(R Z6957 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z967,Z4549,Z967,Z967⟩,⟨Z1980,Z5243,Z1980,Z1980⟩,⟨(R u113 Z2733 113),(R Z6180 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3498,Z7132,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3536,Z7146,(R u1 Z15 1)⟩,⟨Z977,Z4628,Z977,Z977⟩,⟨Z2002,Z5250,Z2002,Z2002⟩,⟨(R u113 Z2745 113),Z6192,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R Z7273 u104 104),(R u65 Z233 65)⟩,⟨Z1188,Z4776,Z1188,Z1188⟩,⟨Z2178,Z5489,Z2178,Z2178⟩,⟨Z2961,(R Z6398 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z512,Z4006,(R Z7517 u88 88),Z512⟩,⟨(R u92 Z1438 92),(R Z4929 u76 76),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u110 (R u102 Z2376 102) 110),Z5739,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u63 Z3128 63),Z6662,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4252,Z7756,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5067,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),Z5943,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3265 63),Z6982,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7181 u104 104),(R u65 Z34 65)⟩,⟨Z1037,Z4676,Z1037,Z1037⟩,⟨(R u36 Z2047 36),Z5287,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z2815 63),Z6223,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3813,Z7343,(R u15 Z309 15)⟩,⟨Z1248,Z4826,Z1248,Z1248⟩,⟨Z2229,Z5506,Z2229,Z2229⟩,⟨(R u90 Z3009 90),Z6511,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z591 u4 4) u28 28),(R Z4072 u76 76),(R (R Z7546 u88 88) u104 104),(R (R Z591 u4 4) u28 28)⟩,⟨Z1494,(R Z4965 u76 76),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5819,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3188,Z6707,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z763 15),Z4358,(R Z7800 u104 104),(R u15 Z763 15)⟩,⟨(R Z1815 u100 100),Z5124,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),Z6068,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3297 127),Z7006,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R Z7207 u88 88),(R u65 Z70 65)⟩,⟨(R u22 Z1084 22),Z4708,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2121,Z5307,Z2121,Z2121⟩,⟨Z2872,(R Z6294 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R Z375 u4 4),Z3861,(R Z7406 u88 88),(R Z375 u4 4)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4879,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2252,Z5643,Z2252,Z2252⟩,⟨(R u127 Z3061 127),Z6562,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z676,(R Z4119 u76 76),Z7596,Z676⟩,⟨(R u90 Z1527 90),(R Z5031 u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u110 Z2496 110),Z5841,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3218,Z6908,Z3218,Z3218⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4470,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1885,Z5168,Z1885,Z1885⟩,⟨(R u36 Z2661 36),Z6118,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3412,Z7047,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3697,Z7246,(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1151,(R Z4746 u76 76),Z1151,Z1151⟩,⟨Z2151,Z5450,Z2151,Z2151⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6350 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R Z7469 u104 104),(R u65 Z447 65)⟩,⟨Z1356,Z4900,Z1356,Z1356⟩,⟨(R Z2291 u76 76),Z5700,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u92 Z3106 92),Z6599,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z718,Z4178,Z7730,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5047 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z5863,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),Z6941,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z935,Z4536,Z935,Z935⟩,⟨(R u102 Z1957 102),Z5214,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2698 u100 100),Z6159,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3460,Z7101,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,(R Z7156 u104 104),(R u65 Z21 65)⟩,⟨(R u92 Z998 92),Z4638,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2022,Z5255,Z2022,Z2022⟩,⟨(R u22 Z2768 22),Z6198,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z244,Z3761,Z7280,Z244⟩,⟨Z1192,Z4782,Z1192,Z1192⟩,⟨Z2186,Z5493,Z2186,Z2186⟩,⟨Z2977,Z6416,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z519 15),Z4028,(R (R Z7524 u88 88) u104 104),(R u15 Z519 15)⟩,⟨Z1454,(R Z4934 u76 76),Z1454,Z1454⟩,⟨(R u110 (R u102 Z2383 102) 110),Z5743,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3151 127),Z6668,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4324,Z7767,(R u79 Z750 79)⟩,⟨(R u102 Z1755 102),Z5072,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2569 113),Z6034,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3269 63),Z6986,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7191,(R u1 Z42 1)⟩,⟨(R Z1070 u86 86),Z4686,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2054 u38 38),Z5291,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2834 127),Z6228,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3828,Z7356,(R u79 Z328 79)⟩,⟨(R u90 Z1262 90),Z4838,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2238,Z5591,Z2238,Z2238⟩,⟨Z3018,Z6535,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z634 15),(R Z4096 u76 76),(R (R Z7551 u88 88) u104 104),(R u15 Z634 15)⟩,⟨Z1499,(R Z4991 u76 76),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5825,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3200 u46 46),Z6712,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z767 15),Z4366,(R Z7825 u104 104),(R u15 Z767 15)⟩,⟨(R u36 Z1821 36),Z5135,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2622 113),Z6083,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3316,(R Z7020 u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3661,(R Z7212 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u22 Z1088 22),Z4716,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2131,Z5311,Z2131,Z2131⟩,⟨Z2881,Z6308,Z2881,Z2881⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3866,Z7417,(R (R Z403 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z4885,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u36 Z2256 36),Z5650,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3071,Z6567,Z3071,Z3071⟩⟩,⟨⟨(R Z694 u46 46),Z4130,Z7622,(R Z694 u46 46)⟩,⟨(R u90 Z1533 90),(R Z5035 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2514 49),Z5847,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u110 Z3223 110),Z6914,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z864,Z4498,Z864,Z864⟩,⟨(R Z1894 u38 38),Z5179,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u36 Z2667 36),Z6134,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3432,Z7058,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3704,(R Z7250 u104 104),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1168,(R Z4750 u76 76),Z1168,Z1168⟩,⟨Z2164,Z5457,Z2164,Z2164⟩,⟨(R u49 Z2921 49),(R Z6363 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,(R Z3976 u76 76),Z7480,Z455⟩,⟨(R u92 Z1375 92),(R Z4906 u76 76),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2295,Z5725,Z2295,Z2295⟩,⟨(R u92 Z3110 92),Z6619,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z730 15),Z4186,Z7736,(R u15 Z730 15)⟩,⟨Z1630,(R Z5051 u76 76),Z1630,Z1630⟩,⟨(R u113 Z2537 113),Z5867,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3252 127),(R Z6948 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z949,Z4540,Z949,Z949⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5219,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u49 Z2706 49),Z6167,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R Z7121 u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,Z7161,(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),Z4652,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2028 u104 104),Z5261,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2787 102),(R Z6206 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z275,Z3765,Z7290,Z275⟩,⟨(R u22 Z1196 22),Z4802,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2193,Z5497,Z2193,Z2193⟩,⟨(R Z2991 u26 26),Z6431,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),Z4038,(R Z7529 u88 88),(R u79 Z555 79)⟩,⟨Z1470,(R Z4954 u76 76),Z1470,Z1470⟩,⟨(R u110 (R u102 Z2389 102) 110),Z5747,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u127 Z3162 127),Z6680,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4340,(R Z7777 u104 104),(R u79 Z754 79)⟩,⟨(R u36 Z1770 36),Z5094,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2573 113),Z6042,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3273 63),Z6992,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3618,Z7197,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1075,Z4696,Z1075,Z1075⟩,⟨Z2105,Z5295,Z2105,Z2105⟩,⟨(R u127 Z2846 127),(R Z6238 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3832,(R Z7382 u104 104),(R u79 Z340 79)⟩,⟨(R u90 Z1271 90),Z4852,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2243,Z5603,Z2243,Z2243⟩,⟨(R u63 Z3025 63),Z6546,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4106 u76 76),(R Z7560 u88 88),(R u79 Z648 79)⟩,⟨Z1504,(R Z5006 u76 76),Z1504,Z1504⟩,⟨Z2454,Z5831,Z2454,Z2454⟩,⟨Z3208,Z6896,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z788 79),Z4444,Z7834,(R u79 Z788 79)⟩,⟨(R u36 Z1829 36),Z5141,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2633 113),Z6094,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,Z7029,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R Z7220 u104 104),(R u65 Z126 65)⟩,⟨(R u22 Z1092 22),Z4728,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2136,Z5436,Z2136,Z2136⟩,⟨Z2885,(R Z6322 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z423 1),Z3875,Z7435,(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z4890,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u36 Z2260 36),Z5659,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R Z3093 u28 28),Z6579,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z702,Z4142,Z7703,Z702⟩,⟨(R u90 Z1545 90),(R Z5039 u76 76),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2525 113),Z5853,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3235 63),Z6921,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u90 Z904 90),Z4510,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1900 102),Z5186,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2684,(R Z6142 u104 104),Z2684,Z2684⟩,⟨Z3437,Z7081,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3721,Z7255,(R u1 Z206 1)⟩,⟨(R Z1179 u88 88),Z4761,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u110 Z2169 110),Z5461,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u113 Z2943 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z474,Z3983,(R Z7490 u88 88),Z474⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z4916 u76 76),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R Z2318 u46 46),Z5730,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3114,(R Z6630 u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z735 15),Z4208,Z7742,(R u15 Z735 15)⟩,⟨(R Z1656 u88 88),(R Z5055 u76 76),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2541,Z5872,Z2541,Z2541⟩,⟨(R u127 Z3256 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z964,Z4544,Z964,Z964⟩,⟨(R (R u102 Z1973 102) u104 104),Z5236,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2727 113),Z6174,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3493,Z7129,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3577,Z7171,(R u65 Z29 65)⟩,⟨Z1023,Z4660,Z1023,Z1023⟩,⟨(R u36 Z2037 36),Z5265,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u102 Z2796 102),Z6214,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3793,(R Z7309 u88 88),(R u102 Z288 102)⟩,⟨Z1202,Z4809,Z1202,Z1202⟩,⟨Z2219,Z5502,Z2219,Z2219⟩,⟨(R u90 Z3001 90),Z6446,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z587 u4 4),(R Z4052 u76 76),(R Z7536 u88 88),(R Z587 u4 4)⟩,⟨Z1482,(R Z4960 u76 76),Z1482,Z1482⟩,⟨(R u110 Z2393 110),Z5751,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u127 Z3166 127),Z6687,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4350,Z7786,(R u15 Z759 15)⟩,⟨Z1809,Z5099,Z1809,Z1809⟩,⟨(R u113 Z2577 113),Z6062,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3293 127),Z6998,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R Z7202 u88 88),(R u65 Z66 65)⟩,⟨(R u22 Z1080 22),Z4701,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2110,Z5303,Z2110,Z2110⟩,⟨(R u127 Z2852 127),Z6272,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R Z7400 u88 88),(R u79 Z346 79)⟩,⟨Z1287,Z4856,Z1287,Z1287⟩,⟨Z2248,Z5607,Z2248,Z2248⟩,⟨(R u127 Z3050 127),Z6551,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4114 u76 76),(R Z7581 u104 104),(R u79 Z659 79)⟩,⟨(R u22 Z1514 22),(R Z5010 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2478 u46 46),Z5835,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u110 Z3213 110),(R Z6903 u88 88),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R Z810 u76 76),Z4458,Z7847,(R Z810 u76 76)⟩,⟨(R u36 (R Z1840 u4 4) 36),Z5145,(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,⟨Z2645,Z6102,Z2645,Z2645⟩,⟨Z3393,Z7038,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,Z7240,(R u65 Z130 65)⟩,⟨(R u22 Z1096 22),(R Z4734 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2144,Z5442,Z2144,Z2144⟩,⟨(R Z2907 u88 88),Z6338,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z437 65),Z3880,Z7442,(R u65 Z437 65)⟩,⟨(R u90 Z1334 90),Z4896,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2271,Z5683,Z2271,Z2271⟩,⟨(R Z3097 u28 28),Z6591,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z711,Z4164,(R Z7715 u104 104),Z711⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5043 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),Z5857,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),Z6935,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z922,Z4528,Z922,Z922⟩,⟨Z1913,Z5191,Z1913,Z1913⟩,⟨(R Z2694 u100 100),Z6147,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3454,(R Z7089 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3737,Z7262,(R u65 Z225 65)⟩,⟨(R u22 Z1184 22),Z4769,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u110 Z2174 110),Z5484,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u113 Z2953 113),(R Z6390 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z495 90),Z4001,(R Z7499 u88 88),(R u90 Z495 90)⟩,⟨(R u92 Z1429 92),(R Z4920 u76 76),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u110 Z2328 110),Z5735,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3118,(R Z6648 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z742 79),Z4242,(R Z7751 u104 104),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5061,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),Z5915,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3260 127),(R Z6958 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z969,Z4550,Z969,Z969⟩,⟨Z1989,Z5244,Z1989,Z1989⟩,⟨(R u113 Z2738 113),Z6182,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3500,Z7134,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R Z7152 u104 104),(R u1 Z18 1)⟩,⟨Z983,Z4632,Z983,Z983⟩,⟨Z2015,Z5251,Z2015,Z2015⟩,⟨Z2750,Z6194,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3758,(R Z7275 u104 104),(R u65 Z237 65)⟩,⟨Z1189,Z4777,Z1189,Z1189⟩,⟨(R u110 Z2179 110),Z5490,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z2965,(R Z6399 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z513 15),Z4008,(R Z7519 u88 88),(R u15 Z513 15)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R Z4930 u76 76),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u110 (R u102 Z2379 102) 110),Z5740,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u63 Z3137 63),Z6663,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4318,Z7758,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5069,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),Z6030,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3266 63),Z6983,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z7183,Z35⟩,⟨Z1063,Z4678,Z1063,Z1063⟩,⟨(R u36 Z2048 36),Z5288,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z2820 63),Z6224,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3823,(R Z7346 u104 104),(R u15 Z315 15)⟩,⟨(R Z1257 u26 26),Z4827,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2230,Z5507,Z2230,Z2230⟩,⟨(R u90 Z3010 90),Z6515,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4078 u76 76),(R (R Z7547 u88 88) u104 104),(R u15 Z619 15)⟩,⟨Z1495,(R Z4980 u76 76),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5821,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3195,Z6708,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z764 15),Z4360,(R Z7802 u104 104),(R u15 Z764 15)⟩,⟨Z1817,Z5127,Z1817,Z1817⟩,⟨(R u49 Z2609 49),Z6071,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3298 127),Z7007,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R (R Z7208 u88 88) u104 104),(R u65 Z71 65)⟩,⟨(R u22 Z1085 22),Z4710,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2122,Z5308,Z2122,Z2122⟩,⟨Z2875,(R Z6296 u88 88),Z2875,Z2875⟩⟩,⟨⟨Z377,Z3862,(R Z7408 u88 88),Z377⟩,⟨(R u90 Z1320 90),Z4880,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u36 Z2253 36),Z5644,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3062 127),Z6563,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z688,(R Z4120 u76 76),(R Z7616 u104 104),Z688⟩,⟨Z1529,(R Z5032 u76 76),Z1529,Z1529⟩,⟨(R Z2505 u104 104),Z5843,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u110 Z3219 110),(R Z6910 u104 104),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4472,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,Z5169,Z1886,Z1886⟩,⟨(R u36 Z2664 36),Z6130,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3417,Z7050,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3699,Z7247,(R (R u68 Z190 68) u100 100)⟩,⟨Z1153,(R Z4747 u76 76),Z1153,Z1153⟩,⟨Z2152,Z5452,Z2152,Z2152⟩,⟨Z2912,(R Z6358 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),Z3886,(R Z7471 u104 104),(R u65 Z449 65)⟩,⟨(R Z1364 u28 28),Z4901,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5702,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u92 Z3107 92),Z6600,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u15 Z726 15),Z4180,Z7731,(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5048 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z5864,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),Z6943,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z937,Z4537,Z937,Z937⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5215,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R Z2699 u100 100),Z6160,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3462,Z7105,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,(R Z7157 u104 104),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z4640,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2024 u104 104),Z5256,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2774 u38 38),Z6199,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z247,Z3762,Z7281,Z247⟩,⟨(R u22 Z1193 22),Z4783,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2189,Z5494,Z2189,Z2189⟩,⟨(R Z2988 u26 26),(R Z6422 u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z4032,(R Z7525 u88 88),(R u15 Z531 15)⟩,⟨Z1456,(R Z4935 u76 76),Z1456,Z1456⟩,⟨(R u110 (R u102 Z2385 102) 110),Z5744,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u127 Z3152 127),Z6671,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4326,(R Z7769 u104 104),(R u79 Z751 79)⟩,⟨(R u102 Z1757 102),Z5089,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2570 113),Z6035,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3270 63),Z6987,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,Z7192,(R u1 Z43 1)⟩,⟨(R Z1071 u86 86),Z4688,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2083,Z5292,Z2083,Z2083⟩,⟨(R u127 Z2837 127),Z6230,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3829,Z7361,(R u79 Z331 79)⟩,⟨(R u90 Z1265 90),Z4841,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2240,Z5595,Z2240,Z2240⟩,⟨(R u63 Z3019 63),Z6536,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4098 u76 76),(R Z7556 u88 88),(R u79 Z645 79)⟩,⟨Z1500,(R Z4999 u76 76),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5826,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3201 u46 46),(R Z6887 u88 88),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z768 15),Z4368,(R Z7830 u104 104),(R u15 Z768 15)⟩,⟨(R u36 Z1823 36),Z5136,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2623 113),Z6091,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3317,(R Z7021 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3663,(R Z7213 u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u22 Z1089 22),Z4718,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2133,Z5312,Z2133,Z2133⟩,⟨Z2882,Z6310,Z2882,Z2882⟩⟩,⟨⟨Z406,Z3868,Z7421,Z406⟩,⟨(R u92 (R u90 Z1326 90) 92),Z4886,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u36 Z2257 36),Z5655,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3073,Z6568,Z3073,Z3073⟩⟩,⟨⟨(R Z695 u46 46),Z4132,Z7694,(R Z695 u46 46)⟩,⟨(R u90 Z1538 90),(R Z5036 u76 76),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2515 49),Z5848,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3225,Z6915,Z3225,Z3225⟩⟩,⟨⟨(R u22 Z876 22),Z4500,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R Z1896 u38 38),Z5183,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2669,Z6135,Z2669,Z2669⟩,⟨Z3433,Z7062,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z194,Z3706,Z7251,Z194⟩,⟨Z1171,Z4751,Z1171,Z1171⟩,⟨Z2166,Z5458,Z2166,Z2166⟩,⟨(R u49 Z2930 49),(R Z6364 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z459,Z3978,Z7481,Z459⟩,⟨(R u92 Z1376 92),(R Z4910 u76 76),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2312,Z5727,Z2312,Z2312⟩,⟨Z3111,Z6620,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z731 15),Z4188,Z7738,(R u15 Z731 15)⟩,⟨(R Z1631 u28 28),(R Z5052 u76 76),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2538 113),Z5868,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),(R Z6949 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z950,Z4541,Z950,Z950⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5220,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u49 Z2712 49),Z6168,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3467,Z7125,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3561,Z7162,(R u65 Z26 65)⟩,⟨(R u92 (R u68 Z1010 68) 92),Z4654,(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z2029,Z5262,Z2029,Z2029⟩,⟨Z2790,(R Z6208 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u102 Z277 102),Z3771,Z7291,(R u102 Z277 102)⟩,⟨(R u22 Z1197 22),Z4805,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2212,Z5499,Z2212,Z2212⟩,⟨Z2992,Z6438,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z556 79),Z4040,(R Z7530 u88 88),(R u79 Z556 79)⟩,⟨Z1471,(R Z4955 u76 76),Z1471,Z1471⟩,⟨(R u110 Z2390 110),Z5748,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3163 127),Z6683,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4342,(R Z7779 u104 104),(R u79 Z755 79)⟩,⟨(R u36 Z1771 36),Z5095,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2574 113),(R Z6046 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3274 63),Z6993,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3619,Z7199,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1077 22),Z4697,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2107,Z5297,Z2107,Z2107⟩,⟨(R u127 Z2847 127),Z6250,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3842,Z7387,(R u79 Z341 79)⟩,⟨Z1273,Z4853,Z1273,Z1273⟩,⟨(R u36 Z2244 36),Z5604,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3037 63),Z6547,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4108 u76 76),(R Z7564 u88 88),(R u79 Z656 79)⟩,⟨(R u22 Z1508 22),(R Z5007 u76 76),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2475 u46 46),Z5832,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u110 Z3209 110),Z6899,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z792 79),Z4452,Z7836,(R u79 Z792 79)⟩,⟨(R u36 Z1830 36),Z5142,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2634 113),Z6095,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,Z7030,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,Z7225,(R u65 Z127 65)⟩,⟨(R u22 Z1093 22),Z4730,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2138,Z5439,Z2138,Z2138⟩,⟨Z2886,Z6326,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z424 1),Z3876,Z7436,(R u1 Z424 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z4891,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2261,Z5660,Z2261,Z2261⟩,⟨(R Z3094 u28 28),Z6580,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u110 Z704 110),Z4146,Z7704,(R u110 Z704 110)⟩,⟨(R Z1550 u86 86),(R Z5040 u76 76),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2526 113),Z5854,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3237 63),Z6929,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u90 Z905 90),Z4512,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1901 102),Z5187,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2686,(R Z6143 u104 104),Z2686,Z2686⟩,⟨Z3439,(R Z7082 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3724,Z7256,(R u1 Z212 1)⟩,⟨(R Z1180 u88 88),Z4763,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2170,Z5462,Z2170,Z2170⟩,⟨(R u113 Z2946 113),(R Z6379 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3990,(R Z7491 u88 88),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z4917 u76 76),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R Z2319 u46 46),Z5731,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u92 Z3115 92),(R Z6632 u104 104),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u15 Z737 15),Z4212,Z7747,(R u15 Z737 15)⟩,⟨Z1659,(R Z5056 u76 76),Z1659,Z1659⟩,⟨(R u49 Z2542 49),Z5883,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),(R Z6954 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z965,Z4546,Z965,Z965⟩,⟨Z1977,Z5239,Z1977,Z1977⟩,⟨(R u113 Z2731 113),(R Z6177 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3495,(R Z7130 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,Z7173,(R u65 Z30 65)⟩,⟨(R u22 Z1025 22),Z4664,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2038,Z5266,Z2038,Z2038⟩,⟨(R Z2801 u86 86),Z6215,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z294 u86 86),Z3797,(R (R Z7313 u88 88) u104 104),(R Z294 u86 86)⟩,⟨Z1207,Z4810,Z1207,Z1207⟩,⟨Z2223,Z5503,Z2223,Z2223⟩,⟨(R u90 Z3004 90),Z6494,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z588 u28 28),(R Z4056 u76 76),(R Z7537 u88 88),(R Z588 u28 28)⟩,⟨Z1483,(R Z4962 u76 76),Z1483,Z1483⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5752,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3175,Z6703,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z760 15),Z4354,Z7788,(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),Z5100,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2593,Z6063,Z2593,Z2593⟩,⟨(R u127 Z3294 127),Z6999,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R Z7204 u88 88),(R u65 Z67 65)⟩,⟨(R u22 Z1081 22),Z4702,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2112,Z5304,Z2112,Z2112⟩,⟨Z2855,Z6276,Z2855,Z2855⟩⟩,⟨⟨Z353,Z3858,(R Z7401 u88 88),Z353⟩,⟨(R u92 (R u90 Z1315 90) 92),Z4857,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2249,Z5629,Z2249,Z2249⟩,⟨(R u127 Z3051 127),Z6552,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4116 u76 76),Z7585,(R u79 Z660 79)⟩,⟨(R u22 Z1515 22),(R Z5011 u76 76),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2479,Z5836,Z2479,Z2479⟩,⟨Z3214,Z6904,Z3214,Z3214⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4460,Z7852,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 (R Z1842 u4 4) 36),Z5146,(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨Z2647,Z6103,Z2647,Z2647⟩,⟨Z3394,(R Z7039 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3690,(R Z7241 u104 104),(R u68 Z173 68)⟩,⟨Z1129,(R Z4736 u76 76),Z1129,Z1129⟩,⟨Z2145,Z5443,Z2145,Z2145⟩,⟨(R (R Z2908 u88 88) u104 104),Z6339,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,Z7448,(R u65 Z440 65)⟩,⟨(R u90 Z1339 90),Z4897,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2274,Z5689,Z2274,Z2274⟩,⟨Z3099,Z6592,Z3099,Z3099⟩⟩,⟨⟨(R u110 Z715 110),Z4168,(R Z7716 u104 104),(R u110 Z715 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5044 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z5858,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3242 63),Z6936,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z925,Z4531,Z925,Z925⟩,⟨Z1923,Z5209,Z1923,Z1923⟩,⟨Z2695,Z6150,Z2695,Z2695⟩,⟨Z3455,(R Z7090 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3738,Z7263,(R u65 Z226 65)⟩,⟨(R u22 Z1185 22),Z4771,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u110 Z2175 110),Z5485,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u113 Z2955 113),(R Z6394 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z502 90),Z4002,(R Z7512 u88 88),(R u90 Z502 90)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z4922 u76 76),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u110 Z2329 110),Z5736,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3124,(R Z6652 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z743 79),Z4243,(R Z7752 u104 104),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5062,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z5931,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3261 127),Z6961,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z970,Z4551,Z970,Z970⟩,⟨Z1993,Z5245,Z1993,Z1993⟩,⟨(R u113 Z2739 113),Z6189,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3510,Z7136,Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31658 ok31658)
