import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s13249 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 945837291514511380) (lf 57349) (lf 57349)) (lf 12685090995) (lf 16980582645) (lf 6420223628153316507676)) (node (node (lf 9731948684) (lf 97861904154674) (lf 9731948684) (lf 9731948684)) (lf 33539064438813) (lf 2105593) (lf 123157785247802)) (node (lf 103914386186381) (lf 48933972369429) (lf 3293511) (lf 1004418177570586674)) (node (lf 31338833158153) (lf 1892519) (lf 1008889889078575120) (lf 111056043720712))) (node (node (node (lf 2617319431) (lf 8707628904894762926116) (lf 2617319431) (lf 2617319431)) (lf 846777896962130068) (lf 1153058410315284664) (lf 123156576960552)) (node (node (lf 10182981044251920580612) (lf 990893079265935416) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12685090977) (lf 3178765) (lf 1135030265761988694)) (node (lf 1826967) (lf 48934106603545) (lf 3514795) (lf 122609103208522)) (node (lf 4094009387) (lf 15906726059) (lf 783705503087034384) (lf 738667310071709708))) (node (node (node (lf 11476770955) (lf 8707709969688055742500) (lf 11476770955) (lf 11476770955)) (lf 1107986675685179542) (lf 114852675792889672658419772) (lf 1008923975550156840)) (node (node (lf 1253401) (lf 129749620490310) (lf 1253401) (lf 1253401)) (lf 1053962173398212746) (lf 3490079) (lf 129757338238984)) (node (lf 319523) (lf 15101304989) (lf 3539325) (lf 738667307118723080)) (node (lf 3154468903) (lf 16175194347) (lf 1008919575892967440) (lf 8707691942095406694412))) (node (node (node (lf 5301985295) (lf 91264834388006) (lf 5301985295) (lf 5301985295)) (lf 16711622809) (lf 2105591) (lf 131956428636204)) (node (node (lf 14698127515) (lf 990907372917162066) (lf 14698127515) (lf 14698127515)) (lf 130856783569038) (lf 3309875) (lf 122605479329812)) (node (lf 88859811084653856798556166) (lf 942183) (lf 95668450738220) (lf 90165859352584)) (node (lf 7583670289) (lf 16577896691) (lf 8855193843688383250456) (lf 6936714443421567451156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1098959680724205588) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16443138213) (lf 16712130791) (lf 123155771654172)) (node (node (lf 1204243) (lf 1098976173398556722) (lf 1204243) (lf 1204243)) (lf 1548475) (lf 3162371) (lf 123159127425102)) (node (lf 8117414157133615939732) (lf 64327672078421) (lf 3440975) (lf 1062972119954849848)) (node (lf 12416524453) (lf 2040039) (lf 1008892088101863440) (lf 134148203872264))) (node (node (node (lf 11208417415) (lf 9002812838871671652388) (lf 11208417415) (lf 11208417415)) (lf 1098981675118133396) (lf 16980599019) (lf 1008901985317273640)) (node (node (lf 85772108734610) (lf 103359462293564) (lf 85772108734610) (lf 85772108734610)) (lf 140750106329248) (lf 3326221) (lf 1135039062526099568)) (node (lf 2214830105) (lf 1794139) (lf 3285391) (lf 122609640030288)) (node (lf 59927477723179) (lf 9224444023324234301610) (lf 1080943082922672144) (lf 9002749775282748817420))) (node (node (node (lf 7453250302387237781643) (lf 90165859713060) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11511308765289750265880) (lf 141304224719085) (lf 9150666016837537234984)) (node (node (lf 48932092846089) (lf 1062960569982255178) (lf 48932092846089) (lf 48932092846089)) (lf 15906611403) (lf 3227941) (lf 1004403881369075724)) (node (lf 1400995) (lf 1843423) (lf 3473791) (lf 76971182751752)) (node (lf 96218677297294) (lf 16040943791) (lf 1008926172962832400) (lf 846753701128798220))) (node (node (node (lf 11745222795) (lf 9002812842170206535722) (lf 11745222795) (lf 11745222795)) (lf 1531963) (lf 2056431) (lf 1008906383766503470)) (node (node (lf 14698373275) (lf 1098999263142838360) (lf 14698373275) (lf 14698373275)) (lf 184725470322704) (lf 3178809) (lf 1004403882979688484)) (node (lf 100616656707719) (lf 1990887) (lf 819750800632234030) (lf 828755793682972680)) (node (lf 1466419) (lf 16577880275) (lf 1080947480969183256) (lf 6789167512429386874900)))) (node (node (node (node (lf 1335435) (lf 747687703466000420) (lf 1335435) (lf 1335435)) (lf 16443220153) (lf 16577781943) (lf 1008919576698273820)) (node (node (lf 10134659219) (lf 8707709980683172020280) (lf 10134659219) (lf 10134659219)) (lf 16980091067) (lf 3293443) (lf 1117015866715603022)) (node (lf 1319067) (lf 12544200349672429731860) (lf 3244369) (lf 1062972120223285308)) (node (lf 58827831877675) (lf 1974441) (lf 6715371526736136437776) (lf 666609716570521612))) (node (node (node (lf 9740061028098951421958) (lf 8707691955289546227748) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 93696104730989123407855638) (lf 16846250203) (lf 1008906383363850280)) (node (node (lf 10268893319) (lf 945859281344397372) (lf 10268893319) (lf 10268893319)) (lf 614467) (lf 3424537) (lf 122607492284424)) (node (lf 1319069) (lf 9224371956933029609626) (lf 3252619) (lf 122609640079442)) (node (lf 4094009357) (lf 13429788193594314407980) (lf 8043564121643404345360) (lf 765688908372852748))) (node (node (node (lf 9887652997286160605194) (lf 990882084149723172) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 16711622839) (lf 9445872513900345131228) (lf 1080959575597105196)) (node (node (lf 87971199107220) (lf 1062964968028782672) (lf 87971199107220) (lf 87971199107220)) (lf 1941645) (lf 3162407) (lf 1004423672578670604)) (node (lf 10773096719422698307588) (lf 140752589668572) (lf 89619861700624) (lf 765693303332175880)) (node (lf 3154485289) (lf 7584194641) (lf 9150666003643397701648) (lf 9002857861673805905932))) (node (node (node (lf 1187857) (lf 846770193803214890) (lf 1187857) (lf 1187857)) (lf 103916399648939) (lf 1958111) (lf 1080959575597416494)) (node (lf 51131384569869) (lf 102158438020455122562727954) (lf 3359035) (lf 1004418176631062564)) (node (lf 1384489) (lf 1990819) (lf 1080959579020197934) (lf 1098976173398310920)) (node (lf 11289920815357025861650) (lf 16309182643) (lf 123155503546392) (lf 828743700665794580)))) (node (node (node (node (lf 1409359877) (lf 6936741473815424745508) (lf 1409359877) (lf 1409359877)) (lf 12684927125) (lf 113643749955258445950812216) (lf 1117015863360159772)) (node (node (lf 14161436819) (lf 909828285167910968) (lf 14161436819) (lf 14161436819)) (lf 16980091037) (lf 3227913) (lf 131956428636244)) (node (lf 1269911) (lf 122060220809366) (lf 3342675) (lf 122610311200838)) (node (lf 1053944579064422562) (lf 7315742795) (lf 1008898685171728400) (lf 6789140486433576091660))) (node (node (node (lf 5033271307) (lf 846766895268331556) (lf 5033271307) (lf 5033271307)) (lf 135802102669479) (lf 68727329366109) (lf 1008919577503580200)) (node (node (lf 14429642899) (lf 1098981670956695612) (lf 14429642899) (lf 14429642899)) (lf 12175328513094792527882) (lf 3440925) (lf 14965932040)) (node (lf 1319057) (lf 68725718605853) (lf 3187075) (lf 1062972122370768988)) (node (lf 59927477723173) (lf 16980517101) (lf 9297942718657935556624) (lf 9002812825677532119052))) (node (node (node (lf 10537246859) (lf 9002812839971183280166) (lf 10537246859) (lf 10537246859)) (lf 1515673) (lf 9335178535360133824700) (lf 123159127375916)) (node (node (lf 1269787) (lf 134148203937872) (lf 1269787) (lf 1269787)) (lf 100949364644900102929432590) (lf 3326247) (lf 1004403881905946644)) (node (lf 10773348923200854310916) (lf 843877) (lf 783715955561054232) (lf 765702099425329160)) (node (lf 7583686697) (lf 1990771) (lf 756688303235072024) (lf 1098955282677628940))) (node (node (node (lf 44531361882121) (lf 828760193340211250) (lf 44531361882121) (lf 44531361882121)) (lf 1126003273486450842) (lf 8658034801) (lf 1135030263077634094)) (node (lf 85837127663780156267462668) (lf 133055538421906) (lf 3547567) (lf 1004418176765280294)) (node (lf 2751782921) (lf 7852564517) (lf 684626311150501904) (lf 1098979471933243400)) (node (lf 16308986035) (lf 13724936101522781798484) (lf 1008926173499703320) (lf 1098959680724058132))))) (node (node (node (node (node (lf 90117) (lf 8117513229723985657876) (lf 90117) (lf 90117)) (lf 12416606357) (lf 138555110105330) (lf 1008898685977034780)) (node (node (lf 87970662170764) (lf 1098976173398474802) (lf 87970662170764) (lf 87970662170764)) (lf 68723570860077) (lf 17248952545) (lf 1008926175781404730)) (node (lf 88521223348365) (lf 64327672045651) (lf 3342663) (lf 1004413779926663224)) (node (lf 3825541129) (lf 16577781927) (lf 8855121781696298680336) (lf 5906235400))) (node (node (node (lf 4764803079) (lf 9002776810074652622884) (lf 4764803079) (lf 4764803079)) (lf 1098981675520901284) (lf 8389615707) (lf 1080956277062205480)) (node (node (lf 10268876947) (lf 1062950674377605176) (lf 10268876947) (lf 10268876947)) (lf 17248526521) (lf 3195149) (lf 1080987070501879898)) (node (lf 1826959) (lf 66526426882073) (lf 3309923) (lf 1004423676739420234)) (node (lf 3020251149) (lf 16040943787) (lf 927820693310373904) (lf 7748371178268217606156))) (node (node (node (lf 11476787339) (lf 1062939679261245476) (lf 11476787339) (lf 11476787339)) (lf 1515577) (lf 114852675792889672658288700) (lf 1080987067146436648)) (node (node (lf 31337759285257) (lf 134148203872326) (lf 31337759285257) (lf 31337759285257)) (lf 1810635) (lf 3522847) (lf 134155384815624)) (node (lf 417827) (lf 16980353181) (lf 3359103) (lf 765688905285599240)) (node (lf 96218744414351) (lf 16175194343) (lf 123154966675472) (lf 9002839847275296391180))) (node (node (node (lf 9731956875) (lf 91265371340838) (lf 9731956875) (lf 9731956875)) (lf 12416524441) (lf 2105583) (lf 136354475212844)) (node (node (lf 12550627475) (lf 1098993765584666706) (lf 12550627475) (lf 12550627475)) (lf 1071978770998050958) (lf 3326259) (lf 1062972117538930708)) (node (lf 88859811120682653817520134) (lf 942187) (lf 15033720876) (lf 1062939679260966920)) (node (lf 7583637521) (lf 16846332147) (lf 783709901133545496) (lf 738671708655091732)))) (node (node (node (node (lf 1138823) (lf 9003001981259928535060) (lf 1138823) (lf 1138823)) (lf 16443138197) (lf 16712130775) (lf 1008901984511967260)) (node (node (lf 3422724115) (lf 9003001997752602951730) (lf 3422724115) (lf 3422724115)) (lf 12685107357) (lf 3187075) (lf 1008923978100293710)) (node (lf 8117414157133615939724) (lf 51133264076821) (lf 3457359) (lf 1004413780195098684)) (node (lf 101166412513444) (lf 1892521) (lf 8855139796094808195088) (lf 120952453791752))) (node (node (node (lf 22541666230281) (lf 6936804524210208047140) (lf 22541666230281) (lf 22541666230281)) (lf 1098981675520786580) (lf 16980598971) (lf 8855220874082240544808)) (node (node (lf 3691192343) (lf 1062952873400778812) (lf 3691192343) (lf 3691192343)) (lf 17181409440) (lf 3195157) (lf 122604941836296)) (node (lf 2214830097) (lf 51133398278219) (lf 3482023) (lf 14965997648)) (node (lf 4094009381) (lf 1941613) (lf 1116971880478507024) (lf 6789167508031340363788))) (node (node (node (lf 1155085) (lf 990882084149657636) (lf 1155085) (lf 1155085)) (lf 1405189058262794264) (lf 141304224653501) (lf 9298239969427482083368)) (node (node (lf 84626873552489231146975240) (lf 1098989367538090058) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 15906463885) (lf 3260709) (lf 122604942311436)) (node (lf 1466531) (lf 1827035) (lf 3506559) (lf 76971719622664)) (node (lf 130853629149350) (lf 16040911023) (lf 1080987065535823888) (lf 7748479264659274694668))) (node (node (node (lf 13892706443) (lf 6936804527508742930474) (lf 13892706443) (lf 13892706443)) (lf 67623924949019) (lf 2056415) (lf 1008908582789791790)) (node (lf 1286173) (lf 1728595) (lf 3211577) (lf 122606552924196)) (node (lf 8486322024707362447522) (lf 1892515) (lf 837765199141748782) (lf 846770192460890120)) (node (lf 32439284424723) (lf 16577880243) (lf 783709903683698712) (lf 9002776801278559600660)))) (node (node (node (node (lf 1335443) (lf 747687704002871332) (lf 1335443) (lf 1335443)) (lf 12416491669) (lf 16577650871) (lf 123155771981852)) (node (node (lf 10403094675) (lf 101160439038008) (lf 10403094675) (lf 10403094675)) (lf 1548445) (lf 3350935) (lf 1135030265225117774)) (node (lf 1319063) (lf 1761367) (lf 3342673) (lf 1099000917242314812)) (node (lf 102816082649227) (lf 2039977) (lf 6862945479326081286160) (lf 9002677717688710758412))) (node (node (node (lf 9740061028098951421956) (lf 9002839860469435924516) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 93696104730989123407757334) (lf 16846119099) (lf 9150404808059149271080)) (node (node (lf 12282175639) (lf 103359999246396) (lf 12282175639) (lf 12282175639)) (lf 680003) (lf 3490073) (lf 122607894986760)) (node (lf 15100813469) (lf 1810525) (lf 3375481) (lf 1062972121699680338)) (node (lf 7315365933) (lf 13429788191944845590572) (lf 1008901983706660880) (lf 8707628891700623392780))) (node (node (node (lf 9887652997285959254020) (lf 1062939679261392932) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 12416639145) (lf 9445872513900345131196) (lf 963870381587218476)) (node (node (lf 101165338640532) (lf 1098993765584617552) (lf 101165338640532) (lf 101165338640532)) (lf 15906611341) (lf 3211559) (lf 1099000914021089292)) (node (lf 10773348923201055662114) (lf 123709958095008) (lf 783715955024183312) (lf 81369229328392)) (node (lf 3154485265) (lf 16175194349) (lf 9298239956233342550032) (lf 76971183226892))) (node (node (node (lf 1140973581) (lf 8707709972986590625834) (lf 1140973581) (lf 1140973581)) (lf 103916399583387) (lf 1153058960071049438) (lf 8855419035764380090414)) (node (lf 85835946946058649289785356) (lf 133055538446547) (lf 3391803) (lf 122606553071652)) (node (lf 2751782949) (lf 133056612319394) (lf 1116988376039227438) (lf 101160438923272)) (node (lf 12282388627) (lf 2007157) (lf 1080947480969510936) (lf 8707691946493453205524)))) (node (node (node (node (lf 2483101701) (lf 765702101975515172) (lf 2483101701) (lf 2483101701)) (lf 16443220133) (lf 16712130745) (lf 1135030261869674524)) (node (node (lf 7748434236364146507923) (lf 909828285704781880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 516155) (lf 3260681) (lf 136354475212884)) (node (lf 1269903) (lf 1108007568553951382) (lf 3539285) (lf 129757338239046)) (node (lf 1053937981793255562) (lf 7181262891) (lf 8855193839290336739344) (lf 6936714439023520940044))) (node (node (node (lf 5033517067) (lf 7748479277853414228004) (lf 5033517067) (lf 5033517067)) (lf 828762948696850582) (lf 68727329366077) (lf 9150512894450206359592)) (node (node (lf 12282159239) (lf 111056043720774) (lf 12282159239) (lf 12282159239)) (lf 12175328519691862294538) (lf 3522845) (lf 122609640030216)) (node (lf 15100813457) (lf 68725718556701) (lf 3219847) (lf 1099000919389798492)) (node (lf 59926403915789) (lf 138554573168874) (lf 1008906381753237520) (lf 6936804511016068513804))) (node (node (node (lf 10537279629) (lf 6936804525309719674918) (lf 10537279629) (lf 10537279629)) (lf 2039993) (lf 9445872510601273245884) (lf 15033073708)) (node (node (lf 3959660571) (lf 1062970465587003472) (lf 3959660571) (lf 3959660571)) (lf 130856783569098) (lf 3211569) (lf 1004413777510744084)) (node (lf 11275640994) (lf 876645) (lf 783715955829489692) (lf 828752495148040200)) (node (lf 7583686673) (lf 7852679251) (lf 6420223625954293252120) (lf 1062926485121859596))) (node (node (node (lf 5435957261) (lf 9002839868166017318962) (lf 5435957261) (lf 5435957261)) (lf 1126003273486385306) (lf 17249050873) (lf 9150666020136072118318)) (node (lf 85837127663781805736230924) (lf 1089990970954113170) (lf 3162439) (lf 122606687289382)) (node (lf 31338833174537) (lf 6912794663) (lf 6420151563962208682000) (lf 103359462211592)) (node (lf 133603213631667) (lf 139104933028083) (lf 1080987066072694808) (lf 9002920916466635718676))))) (node (node (node (node (node (lf 155653) (lf 990873288056700948) (lf 155653) (lf 155653)) (lf 12685041829) (lf 8121147447) (lf 8855193845887406506012)) (node (node (lf 10738606222) (lf 97862441107506) (lf 10738606222) (lf 10738606222)) (lf 68723570860061) (lf 2105585) (lf 1080987068354396218)) (node (lf 121506840682645) (lf 51132995624981) (lf 3162443) (lf 122607895183416)) (node (lf 11342766245) (lf 1974503) (lf 6198808649475800924176) (lf 120952453726216))) (node (node (node (lf 4765048839) (lf 6936777502612443775012) (lf 4765048839) (lf 4765048839)) (lf 1098981675520901268) (lf 8389615675) (lf 1116985074618040360)) (node (node (lf 10537312403) (lf 1098979471933440056) (lf 10537312403) (lf 10537312403)) (lf 12617973920) (lf 3244301) (lf 1135030266030424154)) (node (lf 999887088542466190) (lf 66526426865689) (lf 3244397) (lf 1062972121162809418)) (node (lf 7315234859) (lf 16846250155) (lf 79170474704912) (lf 738667310608580620))) (node (node (node (lf 11476885643) (lf 909817290051633188) (lf 11476885643) (lf 11476885643)) (lf 31339772715033) (lf 114852675792889672121417788) (lf 1117015864165466152)) (node (node (lf 48929945329673) (lf 120952453791814) (lf 48929945329673) (lf 48929945329673)) (lf 1941707) (lf 3178789) (lf 1004384090159480844)) (node (lf 1351843) (lf 1135030266232520860) (lf 3383707) (lf 828739301008310280)) (node (lf 131403384971431) (lf 16175194319) (lf 1080943082922999824) (lf 846753700457709580))) (node (node (node (lf 9731956871) (lf 1098969576328790054) (lf 9731956871) (lf 9731956871)) (lf 16711622825) (lf 2105567) (lf 138553498501164)) (node (node (lf 14698111123) (lf 9003002015344788996178) (lf 14698111123) (lf 14698111123)) (lf 62127843434513) (lf 3359031) (lf 1099000914557960212)) (node (lf 100617059377319) (lf 106994141370981130044981282) (lf 131952334995500) (lf 91264834125832)) (node (lf 11216124825265393434640) (lf 16443662547) (lf 83568521216024) (lf 9002749779680795328532)))) (node (node (node (node (lf 1204359) (lf 9003074038853966594068) (lf 1204359) (lf 1204359)) (lf 12685090981) (lf 16577880279) (lf 8855220867485170778140)) (node (node (lf 5570207763) (lf 9003074055346641010738) (lf 5570207763) (lf 5570207763)) (lf 16980091067) (lf 3219847) (lf 1008926177123582030)) (node (lf 270363) (lf 64327403610133) (lf 3539279) (lf 122608163618876)) (node (lf 32438747504683) (lf 2040049) (lf 756683905188560912) (lf 129749620555784))) (node (node (node (lf 9740061023700435124228) (lf 828752496758816804) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1499191) (lf 16846315739) (lf 9150368779262130241576)) (node (node (lf 5838675991) (lf 909830484191166524) (lf 5838675991) (lf 5838675991)) (lf 17181376672) (lf 3277077) (lf 122605478772744)) (node (lf 2214797329) (lf 9224371956933029675210) (lf 3277173) (lf 122610311200848)) (node (lf 3020201997) (lf 68727060930605) (lf 6715398548333900709904) (lf 6936741460621285212172))) (node (node (node (lf 24740957921293) (lf 1062939679261327396) (lf 24740957921293) (lf 24740957921293)) (lf 1515703) (lf 139104664395965) (lf 9298275998224501112872)) (node (node (lf 84628054252200188107210772) (lf 990902974870650954) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1941725) (lf 3309861) (lf 1004418175020449804)) (node (lf 24741763391493) (lf 1827031) (lf 95668450910254) (lf 1062926485121237000)) (node (lf 130853629149326) (lf 16040714415) (lf 1117015862554853392) (lf 8117414146134136815628))) (node (node (node (lf 11745222791) (lf 828755795830571050) (lf 11745222791) (lf 11745222791)) (lf 94905178124558541550665754) (lf 2023663) (lf 1008919577906233390)) (node (lf 51129237020685) (lf 50033618231379) (lf 3277113) (lf 1004413778584485924)) (node (lf 8486322021408760414342) (lf 1990891) (lf 95668451049518) (lf 1062942977795899400)) (node (lf 63225878470707) (lf 16846315731) (lf 1008901984243531800) (lf 9002812830075578630164)))) (node (node (node (node (lf 89070240874630) (lf 8707610890496253411364) (lf 89070240874630) (lf 89070240874630)) (lf 16443187365) (lf 2039929) (lf 1008926173768138780)) (node (node (lf 12013707411) (lf 101160975908920) (lf 12013707411) (lf 12013707411)) (lf 2072765) (lf 3178761) (lf 123159664312404)) (node (lf 1319055) (lf 48934106587207) (lf 3162451) (lf 122609640030278)) (node (lf 129205167055019) (lf 136355549855912) (lf 7600815242275805528080) (lf 6272631652368769122316))) (node (node (node (lf 1138699) (lf 846766894597242916) (lf 1138699) (lf 1138699)) (lf 101717107957927) (lf 9298289549712696230074) (lf 1008908582387138600)) (node (node (lf 14429659287) (lf 990895278289190972) (lf 14429659287) (lf 14429659287)) (lf 12027736546106338197510) (lf 3375389) (lf 103360468844552)) (node (lf 10805780625) (lf 68725718605909) (lf 3449251) (lf 1099000918718709842)) (node (lf 7315234829) (lf 13429788193594314358828) (lf 8855220860888101011472) (lf 9002776796880513089548))) (node (node (node (lf 9887652997286160605188) (lf 9003074047650059616292) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12416639129) (lf 9445872513900345000124) (lf 123157516566572)) (node (node (lf 101165808427158) (lf 120952453791824) (lf 101165808427158) (lf 101165808427158)) (lf 1695823) (lf 3227943) (lf 1004392886789505044)) (node (lf 88255274378863047984037892) (lf 1153045214564941984) (lf 123156242235408) (lf 1062930883167813640)) (node (lf 7583686701) (lf 17248952557) (lf 6420169582758764707864) (lf 76971720179724))) (node (node (node (lf 1140973577) (lf 990885382684606506) (lf 1140973577) (lf 1140973577)) (lf 846779546229620890) (lf 2105473) (lf 1080987067549089838)) (node (lf 85837127663781805736280084) (lf 119861130453138) (lf 3506491) (lf 1099000915631702052)) (node (lf 31338833174565) (lf 7852630117) (lf 1135002774548742190) (lf 101160975794184)) (node (lf 16308953267) (lf 68727597867093) (lf 1134990677303263256) (lf 9002839851673342902292)))) (node (node (node (node (lf 2483134469) (lf 765702102512386084) (lf 2483134469) (lf 2483134469)) (lf 16443220117) (lf 16712114361) (lf 783718697226567720)) (node (node (lf 1220629) (lf 9002920936257845018680) (lf 1220629) (lf 1220629)) (lf 516151) (lf 3293449) (lf 138553498501204)) (node (lf 1826971) (lf 135254830145686) (lf 3211609) (lf 134155384815686)) (node (lf 1053944578863022218) (lf 16040960235) (lf 9150341744470226436112) (lf 738667309400621068))) (node (node (node (lf 9597722763) (lf 846766895805202468) (lf 9597722763) (lf 9597722763)) (lf 1107986675685277862) (lf 68727329235005) (lf 123156577288232)) (node (node (lf 14429642887) (lf 5906235462) (lf 14429642887) (lf 14429642887)) (lf 13893197963) (lf 3359007) (lf 14965997576)) (node (lf 1843361) (lf 15101305051) (lf 3375485) (lf 1099008066416705644)) (node (lf 59927477723149) (lf 1957999) (lf 1008908580776525840) (lf 828739302619283468))) (node (node (node (lf 85771571798154) (lf 828753596270444582) (lf 85771571798154) (lf 85771571798154)) (lf 12416524441) (lf 115457138689183988937637950) (lf 123159664312364)) (node (node (lf 6107144219) (lf 1098999263142838352) (lf 6107144219) (lf 6107144219)) (lf 122059683872910) (lf 3244337) (lf 122605479264276)) (node (lf 30239321546759) (lf 942181) (lf 92369915838504) (lf 846766893925957640)) (node (lf 3020234769) (lf 7852679219) (lf 756688305919426584) (lf 9003074034455920082956))) (node (node (node (lf 5435957257) (lf 846774591849726002) (lf 5435957257) (lf 5435957257)) (lf 1126002723126591642) (lf 17249050849) (lf 9298239972726016966702)) (node (lf 86322065875085) (lf 51133264076883) (lf 3211591) (lf 1099000915765919782)) (node (lf 3825541157) (lf 1958119) (lf 7600743184681767469072) (lf 1062952873400696840)) (node (lf 133603213598867) (lf 16712114419) (lf 1117015863091724312) (lf 81369766690836))))) (node (node (node (node (node (lf 286725) (lf 1062930883168370708) (lf 286725) (lf 286725)) (lf 12685041813) (lf 16712130803) (lf 9150341751067296202780)) (node (node (lf 10738606220) (lf 1062947375842721842) (lf 10738606220) (lf 10738606220)) (lf 68723570745373) (lf 2105569) (lf 981897974504915022)) (node (lf 121508719730837) (lf 64327135158293) (lf 3195211) (lf 122607895248952)) (node (lf 12416524455) (lf 16175128745) (lf 6420169578360718196752) (lf 129749620490248))) (node (node (node (lf 11208351879) (lf 801730898994544676) (lf 11208351879) (lf 11208351879)) (lf 1098979476094877844) (lf 16980599027) (lf 783718699776720936)) (node (node (lf 10537345173) (lf 1062950674377670712) (lf 10537345173) (lf 10537345173)) (lf 17181409464) (lf 3293453) (lf 1117024664016584816)) (node (lf 1318945) (lf 1549287205854937112) (lf 3342701) (lf 1099000918181838922)) (node (lf 24741897609229) (lf 15772246187) (lf 123154966347792) (lf 8707601870102859120652))) (node (node (node (lf 13624500363) (lf 8707773020082839044132) (lf 13624500363) (lf 13624500363)) (lf 66524279136281) (lf 139105067180221) (lf 1135030262674980904)) (node (node (lf 48932092846101) (lf 111056580640842) (lf 48932092846101) (lf 48932092846101)) (lf 1663117) (lf 3195173) (lf 1004392886252634124)) (node (lf 1368227) (lf 778319) (lf 3408255) (lf 846753699786227720)) (node (lf 131403384971407) (lf 16175194287) (lf 1008923973939544080) (lf 7453331359479384997900))) (node (node (node (lf 11745239183) (lf 990883183661350950) (lf 11745239183) (lf 11745239183)) (lf 16711622809) (lf 2056439) (lf 1117024657037197356)) (node (node (lf 14698111115) (lf 1062970465587003480) (lf 14698111115) (lf 14698111115)) (lf 1513271052884099088) (lf 3424567) (lf 1004400584444756004)) (node (lf 96218610196615) (lf 1925351) (lf 138549404860460) (lf 91265370996744)) (node (lf 1369155862324903952) (lf 16443662515) (lf 123155503218712) (lf 6789149498030877360148)))) (node (node (node (node (lf 1204363) (lf 6936723459416915230756) (lf 1204363) (lf 1204363)) (lf 12685090965) (lf 16577880247) (lf 1008906382558543900)) (node (node (lf 5570453523) (lf 846777890384609336) (lf 5570453523) (lf 5570453523)) (lf 12685107357) (lf 3227907) (lf 1080987069696573518)) (node (lf 86441664369572614215221262) (lf 64327672045589) (lf 3211601) (lf 1004418178241675324)) (node (lf 32438613270539) (lf 16712081577) (lf 6420223621556246741008) (lf 6789068428839538032652))) (node (node (node (lf 9740061028098481635332) (lf 828752497295687716) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 31339772796967) (lf 16846315707) (lf 9297942731852075089960)) (node (node (lf 10268893331) (lf 8707773033276978577468) (lf 10268893331) (lf 10268893331)) (lf 581699) (lf 3408153) (lf 122606552645640)) (node (lf 10805813393) (lf 9224371956933029675162) (lf 3342709) (lf 134155384815696)) (node (lf 7315234853) (lf 13429734148749317144620) (lf 783705505637187600) (lf 765688907835981836))) (node (node (node (lf 9887652990688889487364) (lf 1098968476817162276) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12416639145) (lf 139104127525053) (lf 123156979630124)) (node (node (lf 828750302635278484) (lf 990907372917112912) (lf 828750302635278484) (lf 828750302635278484)) (lf 1810573) (lf 3326245) (lf 122604942458892)) (node (lf 55528357437477) (lf 1827023) (lf 756694357259911184) (lf 738671705165299720)) (node (lf 130853629116558) (lf 1974385) (lf 1135030261064368144) (lf 8707709956493916209164))) (node (node (node (lf 13892968591) (lf 8707691958588081111082) (lf 13892968591) (lf 13892968591)) (lf 94905178124558541550600218) (lf 2023647) (lf 123156979941422)) (node (lf 51131384569877) (lf 102158438002440724053245970) (lf 3309881) (lf 122606553006116)) (node (lf 8486322024707295297670) (lf 1925283) (lf 123156980588590) (lf 97861903990792)) (node (lf 11289920813158002606098) (lf 16846315699) (lf 8855220865286147522584) (lf 6936804515414115024916)))) (node (node (node (node (lf 872488965) (lf 6789167521225479897124) (lf 872488965) (lf 872488965)) (lf 16443187349) (lf 66528305946681) (lf 1080987066341130268)) (node (node (lf 14161191059) (lf 1098979471933358136) (lf 14161191059) (lf 14161191059)) (lf 16980091037) (lf 3211529) (lf 123159932780628)) (node (lf 1826977) (lf 135254830145746) (lf 3293523) (lf 14965997638)) (node (lf 837765199679471754) (lf 1925227) (lf 756683907872915472) (lf 6567779557548658819084))) (node (node (node (lf 2885787659) (lf 7453331372673524531236) (lf 2885787659) (lf 2885787659)) (lf 101717107859607) (lf 2072701) (lf 9150422822457658785832)) (node (node (lf 12282159251) (lf 1062952873400860732) (lf 12282159251) (lf 12282159251)) (lf 12027736550504384708614) (lf 3391773) (lf 122609103093768)) (node (lf 1319065) (lf 51133398294557) (lf 3506553) (lf 129757338239064)) (node (lf 33538124849165) (lf 16175177963) (lf 9150368766067990708240) (lf 6936777489418304241676))) (node (node (node (lf 9731940491) (lf 6936741474914936373286) (lf 9731940491) (lf 9731940491)) (lf 1515689) (lf 9445872513899808129212) (lf 123157785034796)) (node (node (lf 101165808427156) (lf 129749620555856) (lf 101165808427156) (lf 101165808427156)) (lf 44535523139655) (lf 3309863) (lf 1004400583371014164)) (node (lf 10773348921001831055364) (lf 140752589668512) (lf 1134996725959720976) (lf 1098959680723648520)) (node (lf 3154452497) (lf 140753663541484) (lf 1008892088638734360) (lf 1062926485121794060))) (node (node (node (lf 1140957193) (lf 6936804531906789441586) (lf 1140957193) (lf 1140957193)) (lf 1126003273486450858) (lf 8658067577) (lf 1117015864568119342)) (node (lf 85837127663781805736280076) (lf 133055269986450) (lf 3350935) (lf 1004400584578973734)) (node (lf 22542605918217) (lf 7315693605) (lf 6198790635077291409424) (lf 1062950674377408520)) (node (lf 12550824083) (lf 13724918087124272316500) (lf 1008923974476415000) (lf 9002857866071852417044)))) (node (node (node (node (lf 2483200005) (lf 8117333094534983532580) (lf 2483200005) (lf 2483200005)) (lf 16443023509) (lf 17249018041) (lf 927833887449907240)) (node (node (lf 46731190542357) (lf 101160975990840) (lf 46731190542357) (lf 46731190542357)) (lf 516143) (lf 3326217) (lf 1117015867252473942)) (node (lf 1237135) (lf 66526426882133) (lf 3318163) (lf 1004418179181199434)) (node (lf 3020251173) (lf 15906726091) (lf 9297915697060171284496) (lf 7453223273088327909388))) (node (node (node (lf 10403029131) (lf 8117414159328276348964) (lf 10403029131) (lf 10403029131)) (lf 1107986675685277846) (lf 68726792364093) (lf 1080956277062533160)) (node (node (lf 14429905047) (lf 120952453726278) (lf 14429905047) (lf 14429905047)) (lf 14698504331) (lf 3440927) (lf 122610311200776)) (node (lf 303139) (lf 16980386013) (lf 3416479) (lf 666609712007053320)) (node (lf 1433647) (lf 7584211023) (lf 927820693713305616) (lf 828739303156154380))) (node (node (node (lf 5301739535) (lf 828753596807315494) (lf 5301739535) (lf 5301739535)) (lf 16711622825) (lf 2105595) (lf 123159932780588)) (node (node (lf 12550643867) (lf 1099008059235991632) (lf 12550643867) (lf 12550643867)) (lf 1071978770998050958) (lf 3162419) (lf 1004418175557320724)) (node (lf 56628540153895) (lf 876647) (lf 783718705078321192) (lf 90165322481672)) (node (lf 7583670313) (lf 7718199347) (lf 1008898685708599320) (lf 6789140490831622602772))) (node (node (node (lf 87970662170764) (lf 9002857882564526833714) (lf 87970662170764) (lf 87970662170764)) (lf 1548349) (lf 2105597) (lf 1080987068085960758)) (node (lf 121506572230805) (lf 64327403610195) (lf 3227975) (lf 1004418177033715754)) (node (lf 2751766537) (lf 2023655) (lf 684626313834856464) (lf 5369282568)) (node (lf 8929061901273685835922) (lf 16980549875) (lf 1135030261601239064) (lf 1098959680724140052))))))
set_option maxRecDepth 524288 in
private def p13249 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x129c29282b9009e0b941d74961819200ba4afc039099a129c029495d87ca100a4adc09907e207fa4acc0c30af1255e0c4815a92ab129426449538082065a4a8c3df011e0aca4a7c15907ee14a426544c187ba0fda14dc29b084a13021f7c149028e072a1f5c3ef07d511162128444827704ec1ab412f80b604bc085494d826e0a924a5c02f129323fc0ab494781d210cc197406380c6019400a426d81b610941364933827a0d4a3edc13904cb09943ed418d850e0634499485384b61f6e24082ac83e702dc00a81f3047d0246020814901211a5619c83370d3908ce12380ab080a08ca348c1b5035e1e62329c7c1035a20c225ec323064a1a5225cc853035e06b43ed40ad815602b432944b5852a149a258c0df04f5124635385cd05ca1a42170c3cd00de0b82079c04100eb0e840cd407381b60a6c095807501e601cc03b84bd0962032a03ac4b9096a12c424880750195251601081629287108c2224941817e0c72312c1e303c2189249fc92f039d0afe15f80e7066124f612982ad08c2118c49e40f78a8203da49ec165039e047c120453b80de14ea488c11b010913f624284fc84df036c142826e8a4f04e448844a98952149a49dc3b908ad24e6217827907d70fac2394937826224d624282aa8913122426281589267036c137c42504dd1ebe1d081988a6306b43d74483890614c22a5c341026704cc1a9447d88fa0cfc1aa4351867e11f41a84549823e033a2a3c13704c60ab213ec42f01c607f413e4541897615022a2c37703761fdc1d9c8f9076514c609985308a8703a42198330895f019c29f435582760d52214c429095d14fe1e381cc8a770f340e64539823e0352298c34106a90d9609882ac801300241b2452d826e0ab2295c10f098514861da805d00d2072228fc3c7039513e6025808089ef051c49942ef890a0f5a003c219000d054609f8150856f0abc15b4233853a08ca0b1c14102c505860a0816085730ac415c4157827e055a0a9c13f02a5056609f815883e3050c0f842b385660bba15ac2af056912fe27c84be821f148408744cf89ee133a254c4f70951127e27b849e89c713dc27140098a3e0022253c51f094d145e28f85168a1714ac28544f38a7e13ca260c545098112462a2849089e3151427844e58a8a1392294c5290a5913b629484ec8a2314c428844dd8a621372252c5310949147629d851c8a1f14ec28744eb8a7613aa26dc53b09b5122629c84888a2b14e428a445d8a921172291c54708b9130e2a5845c8983150c22e43658a460d92087c4c1021d12fe261810e897b12fc0874491897a043a004c4910011123e247800889131224004426d853609b2137c29b04dd0b661a382d885770ac415d42f185660bc248dc18502b50d5e1a48356890f04f4243491584b2246a489c139122912de1f884b68fef0ddc3fb4905855e24120cbc149032d066e0a4819a833305240cc432d86960cb216ec34f05b90b6e1a782da85c30d3c170416d828e05b20b5c14702d505be0a3816e833b05240ce431d869a0c7218dc34d063507fe0a581fe862f0d3418b4319869a0c62197c34b065d0cc61a5833086a70d241a9435186920d421aac34906a91fa60a487e88a6f04c44894535869a14da11bc147046d12c629a84b092670e040b644e78a6a139a498c135010924be0368069002924b606d80f4897713e425d492b826a033a494c31f0c81249e192831f0bed0f0e1e183c106e52496059823a92470e041ca42f787e2026417b49218222046406742f386960d3417941ef828607ba48fc42b04f1247623f82a8893b147c24e491b826e0a5415447e9874e011c0ce479182620a921e5c1cb07930f2c1e4837286af120c1ab478f8f220324062878e8f231efc0618790890f121c15647698ed21fa4062886c9233044408c80d4886b0d9c1b48434922f121c09e82aa922b019c0414913852e244623f82aa89fb04e4155447b86ea13f2213c42708f611ca06bc48701ad137e20d841f08e5021e29c84de8103021c08a808081af0d2409e835681a7034c08980d6896f026417d4231853a08c2214c53f096d02d609b80b501a9109e214842706e5243e09c890d80ce02120adc14502b5242e20e839485c70d3c03782e2921304e4042409181220052483c0b3026e095406a490586f6009415b490382aa240601688ff898e125e29d849691fb0f1c1eb48fb80ee013a47cc52509911fde09f801d0fed23de02e80fd02060492292c5310a4923d60e0886c91e703ac05447f7837605623f7c413017e08fa29bc413017e0c6a256c529095912ce25985210a6d1fb608a8113039e11b4120474d878e073a282c505035e06b43a645058e8206d43b143b58082017211bc381030e08dc014816c87630ed41ad83b089b30e641d9409381261fdc10a87ee8127086c10687f4800f086c10287ec800b001c00284d88123024c048812488b70d3c171c3cd05c5116622c845f08b513661ee81ee85bf0d3c16f449389261362280c51f0a0113ee29c85048917122c27d48f185a22132246c48d0a0d13f621d83b2891b123427e48ef8036005c3d044d38a76134a268c53909a102e605c80bd002902de05d80b7002902be05880af002923b609882aa8f6706bc0d6819f0f65214e42981b50f49215642a81b50f51055609f815483f7051c1b481fb02dd23ae01380290249) (ReplayFast.packedGroup 6 0x4f60bf8766825b1674096813d06ae075a066c0ab080a03320ebc12d0682121a096c663025a07a433081d7096a0f1432c834708c604e415589990486199423b8655080a0ef426b865b04a614cc14d82890cad075e231826b025b198c0f4805508c60ef423686610b4e193c2b185e703ae0f14096829f078619641a38257055a0a9c08981310c12139414a86570cca036c23b84250c6a1954055840509851396231828912d211a413c814b03f20f0a26bc6630b6e196a25fc11f0109117623184be83d3117423181e9097f096c4cc445d88c607a4221c999079e0d0612b8340873b0e741dd4419828e052c11e437d87461cea1a0c37d07290b66231826b849a26620f4c055079e078c056895500ab07a402a425388ee0fd420c405580aa0f1c330423386820d5202ac05503d3110c056c257090d0156221839300aa0f34221816508c6151c2f386590caa198c05681e908f2101414e834708c6151c2f383bd00be04b412b82a705260a5414486090cca195c118c42501b614aa0b2c253127a05943f6405588860e4c02a866281b3095c1564055882a110c236805508c6151c1e682330bce196432a89ab01b207a648785a681b31014055829d068e11e423483bd00be04b416c85090a1a142c27384bf08ba08c406c826b03d2195c1448278846711e4221846d00aa0c4c231854702e206fc26b85e70caa26ac20282330cb613942db85330832263c332863984ae0a54153405584a6015231ac1f5047d18c60a48147132d110e48784428c5b02e418e45b7864a179a2cec4631335110e06b83c7088515060898852888726543304423884607740e885b6884718b40e9859c83af075c31040f58086066a06ec42301ba110c2a080f48c47177c0e885ec80c30a7c31c8645068e11dc49b824d0512180c318863500c204a431145e381b6178a214c19f0ed904063d98100819710a406540cd819a10624a4c09f07ea252249bc293126d26ce31781d30b3d075e2d381d70c9d26c630f86428bdf17bc0e885e09337096429645018a02077c0ea85da8aef266c0ef81e10aed26be12b81e2935b192c0ee85d29357198c12386548ccf1e9c3334823934e1982312c82303461ea230fc5cb03ba19822cac59503c2187a2cdc62503be166a2e8c64903ba17424d4c9a90f32067c3d549a9835a068c40b49a78b96074c33a49a58b16074c306496d83aa07842db495592aa07840ed864e92ab16cc0ea85a689af135c0b049498fd6067c3f24943803625b216ec39905b905861bd8160806f007401b827192aa055207bc0dd01ee250a086c949005903ee138822681f303e408680fa91db118c328c29311d918ae31586208c47036c21285e283c7163c0f186230b52075c32849a3834a205a3d3c67b03a61742315c1e10b31166e2ce81e10c91040631587a6807f00fc080458f8b3607840ea81df0b1d268642681b50f4116d62da86a690271d840bc88128f4f20840d187a6933f06943ac462b836a06943ca45b58bf60c9434c459b8c56166c0e885b48c57074c0ee862a8c3b125401645e3880a02ac29545d9846e0492080c10100b9078e30e81d903c61682280c5e303b2176226bc4d70a02241230ec58d03b618724cec3231209266e2bc81e30bb1189631285aa933304e415640bf801e017202ac0bf02ca0902028c4a709a5000e02a800300a1265e03381c8932b18844b5c1e30b4d25a608882aa91f323e40d981b10f4d23e63cd81b510810b761bb88f8857b0b7415e43bf924e0efa4a0c01d12d1043e14f810e82d3121415640bb817605a2136c28504d90d4e09c8352922b11fc48a48718356067c43842dd83ae074c2ae42bd8a9e07442a8406b857a01ac16e44138826250234fc37d06fe11ca0bac17512d508c62028230807b010401e81cc81c3038419740bd88da02f418e416982d209022fec5fd00fa01ec3a545fd8f0601dc3ea416b84a2097c0b543bf8bfa0c8434f42d980be0b941df82d887cf0f9c2014993808206724b1c48112c5264609882a8931f196c1fa8662931b1b14180830d0d9a0bcc369498b87ba07ba4c4c31512a1028618583050e61023604683010141261e26884948e7701040cd46d78dbe12dc36b47138e7a1cec21f8712930b07040ae498385da1a224c0c2d712f1113607584370689041e0838349069611324bfc3a1033925f616686e292f70e841dd42f186560bc24bcc02506f60ad24bbc21701a925d61a4869c92e70d2c1a78047074e0b02226c44d068915f603c82d70af925c61a485f08bff0d341a584b68bf3175c2fc83390bfd17de1a4834d0bed25be252849892db136401942f5869a0d2c17a42f387ca0bca17ac09705e9258e09b82670559171e148891e8b7f171c2e64161804a058228bc0390732258a270c2d70b7d135628b84e089a700e4027423580720e6415c415f846a05b20aec16103ca137426a414189a6131a004c14102ba057c00443b38766055a178c08f07be0bc2261c10f098525ae117824886db0db4201436186c207ba4a5c02102ee252a4b4c1bb02a923e60a983af91f20eba050c0c70141259e01c82b88943128427d82b8891b123415c4159887e0562259c4cf02ad033625980cc92cb008c0174037806e013a47fc37902ad171e19185c689b323fc0aa410f868e0184087415986ee056447c84d892c7131426684c909f6)) (q (ReplayFast.packedGroup 6 0x142e1e4837307420732284c1cf0e9a0e72279c3a109e5141e08a81ce8a030a4c3c844f591ea217a0f8c3dd03e113ce4bf81990086073a273c3a11325139613f81ab11f113660648964898700840bd89608953098c4a640f7867203da133c48104cd127e254857f0bca127c0f085f2893f12a42bf85e503ba127a25fc485054d12f60958394896b12144cc44a98bca12a42f981d5121e17aa258c257054912a62f2890f0bd6074424fc3910bb911c6234847108c61a7c485443186ee10c20f7c08f03dd10c600e81bb0861120e1b3839486d70dac1ca405180a21332041c72d08e2048c2328349022e120c16382c50da21ce404183d700f60f442e544838e46120c39c87190e5a0b5c238846506920d3c1eb83d10d1d120e16887190e5a0b5c0918349022e0d3c36880830d7e01e42e0421b85ae168a073c1130559039607380e48413086c104827883eb07d43f7447d82720a92133c267026e0aa21b8c3710805039607280148863145c3fb442d885a10c41b9440d802602a21bfc37f081a0dca23bc50f0a0d11ce00680a887bf00b424f851283df0f7c0f7445d88fe0a9a222c017005910a631281ad033e1ed20b7c8eb02dd102e1e3874d0816072a211c379129d0fb62ec874c80d3002c034816d0e990fa61f683e908e50c6e206847307da0c6a205c06903390f861f183e108e50ace1ee808f1316135415944098e0e0492203c409080e0dca1d8c48104b60d92019c4811331000e1d884a9000500c6205831c800300cc0008030851f0a3c258439f873e0b02059c0b3019d04ae1b383ba809b04ac143804d01ed0c8e0bf8322883311fc31c432386ee2502118c6450c820c8c2ef41f58a6a07d4118440586020c2c47243cd861a0c2417f8802878704e414a891c877b0e3402f4355815e24aa0c6c17f03190256115809504450d1e006816c85b3085c068429f8fc6030c417410d8036043214ec3f104610a6e1bb8156834f26840d787d7035a268204ac0950151058e25e89270be102de02b80b6806f069c01b40498232047c02480ae804b00940b1423181320be2017c4d9005d05963c18165113d07ce04b80a883d3006c481418d803624040a840bb817607ca0b2c0c30ff904b608984be821f0ddc4a1405f8b3a017a06dc4290ec5017e02a812d00be036c08785010bdd036e14d813b00aa04b402f83910c45017e14d812d00aa118c0b2805f03a2036c08786490272266415582d9051212d4106820f042207a432589490c7d043e14d84630461036e49b829d078a015402f829b08c60e440e886070c76266427e84b5051204a4126864d0c6e18cc0c680db0156043c27a4233801e02a206ec8711072068440d40cd82222442030c2470199017e14d829f025a0594030860d0cf6118c119805e80c30a7c0b2812d00c219f414d847d01b9018614f8165025a018433840dd82ca04b414f805f0cf5018602a828702ca04b414f867b08ee04a414d84630676027c1fa80dd00c219cc19e8354853f0a7414d812d027619da14ec29b0276018214dc29d053601540e980d70b010a76096829b00aa15ec0ee85db015a17b214dc29d025a0a6c0b2866700aa0e44211429d825a0154231829d0c72108a14ec35100c10a6e030812d00aa0a6c0e881d3090e09342318257048626cc2c885970ca203342c2429b80c2121c09689af090601842438257025a018424389af00aa245c14d84e50422083c10681e9079a252414e406180c212d4030805500be074c0e884630c721662030c05500be074423183bd08320f1414f899909fa095c0308646853f0f1402a81d303a20a7c23183bd08da173c2aa85c10b3211dc1e183470ca2095c2728589055a16f4089818d084a18d427985bb080a148a20cc05500be07440b2812d08c6208c118864285b319444d282310c09017e096805508c6017c25a8295054e095c222429d8b5e0774313405f82ca04b402f829d0832118c09c82ab0526183214ec46300be2664121812d05b219e433480cd0cdd017e0b2812d08c6017c14e8419926e182a14ec6510c19017e20c83bd025219d41e284e50b6619e433686690cd611dc212834700be0a742f144458b66110e0ee8628883319d4231846d049a0ab420c81130c6a0f0a1e6c62f03ba16e214dc58703ba1802118c257133107a61d1819882cb118c0968443079e078c0568954825b243c09683c700aa05942fd8583090e077412b85e082cb04b402a81e10aee02b42c0412d878e04b40b286a7090e0154487825703d10596487805503c204b41e385cd015a166a096c8ed121e04b41e3846302ca0d4431c89b082cb04b406b8164819b11dc0664165878e0f3423183bd1362185c34786a90b960594094834708ee017c12b867f054e0a7420280ab051208c434240cd82520c9404f83f5019904b6487812d02ca11e402a81e1079a118c1de8257090e0a9c2e085bb04fe0a541448347080a173c2de829b075a109429e844107ea170a096c47900aa07840ef83c7079a0ef42ca862b068e245c13f845d0b220a541448405025a164c14d83ad0a7a1114199893288bb09342434341868206cc0d0886e868321ac0d2889084d71a44329425388d2118c22982d308a9036608a80d883d3166c2e8412d935a077c0f0859e80ab01541c6812c80ab015422e812c80ab04b402a839303c5075e0a381450315) (q (ReplayFast.packedGroup 6 0xf7409786f0835306e40a984cb099214a429283f906c611ea097c5ff0dcd04262328117041a0aaa050c12f03520ccc23581230242119408b811d02120344050822102e208e435e86e10186102420e82150de605dc37d82111276248a110c2210242045c08480d1014204bc091811d04721af437080c304ae102211cc349069a064420e82390db203243564239818a031c35940a1814225c2110c0a1069218f2075c0eb0d110426084812f0242045c4bb4109814204bc17981a9066611ac2328349069a0d2c1a78401043a064422b82c50472088434340a1825e06a4199846b08ca042422b80a1060a0bf410e86e0814304bc17981a9014211ac23283330212115c10e86de814304bc17980a082130424122812f05e608ec162871f047a1ca211dc109048a0bf416282398e420934395412f83520ccc235846508a20b1409741a9821208e40d4897484730d241a5850f04720cd430d423986960d242878614825f042411c823b025e0954122c245066e09b2097c727060604ba136c34906960d3c346425585ae0954181871c825f1c7c17a812e84ab1c74184812f05ea1cc2122c349069e184211dc23b0e520bd4397812f861e04ba11dc3030e5d08e62358465066606a44ba829508a906a608483490c260d241a583390d2d04be18486e082130a4c084410b88420642084c10b025e06a4084870c83530d241a6834b0cba197c176865a821308e4097823b0666045c08e810908d60d2414181a906560cd412a868112e60a3a0d4c46b08ca0d2408e834b0d060d941018278825f042c1998117023a042417a8728821708e41998117023a042417a810b08ca0d24097870f04da06a4122869c84db11941a4834b0d4a091621e8735042e0d920d4c349069e0cd4349866503521c7c11ec2d70e2906a64b982cb0dfe06a4399412f86920d341a5834f025e1a344c1868a825f08e408e8333025e08ec08b810b00b20d241a5823d0d2e170c19580eb04aa0b2c1228439087a1c4212ac349023a0ccc08b865b02121194385843d05061c9c3408217051508f611d834906960cd417e83030b920b943518245047a093616b8716848b0ccc1a5834f05960b041c6836d0e2508f6385843f05a21c9211dc349069a0d2c35086a505da1a7211cc11d0666045c085846b08ca0b4422b42218e420cac39841ed88ca045c15641db876e0dca075c2e50d3101ce24283e8802301840088073052a155a039c0110012074c0758060802301cc004801103b6074c1c8856480230184149843706de00441c883ba802300442a841eb8cb6179c190865c8323058c1df869a831f0e241b9404d86720132074c0e90866251c17b827882e7011c1d3819a80a306b403b801b00a20c8a0a7c96d0f4d05360a6819f0a61053640d81a30f41052642a81ad035e1f72094c33d06a503ae14a856681b3121447e40cb837e0024497409d861a1012030c0610012149c20c82bc80c3027406584fd00c20daa065c09d015704e4258409d813a05140a5822300c20dc204ec25700e70af400440618762052c0a2825b04ce10341104011828a00440a4823880130184004809d028e052431883ef039201cc2a7409d80e20184004814702920fbc28f81c908c6045404e82ab028a00441b781490ca20a5402e855d0776040204ec009028e05241f781c900e7118c06c40618012051c0a4851f001205240a381c9022a05c4429836a80571e6c0d188188027067c0d687ac80131584004855f04ae121c2b7400981d615640948569013a09d42b5854d00260914015806100120ec403980a90a6501ce094856901d6156412280730762156c14a8575015609d42b58147043a15b404f833b0fce05dc06540738762156c075855900e60514419821d0fbe027c2b6406184b600ae0b880eb0ab202740a28061029a0dac27e802b0aa50536030809d028e05240cf817310ad00260a58145028e0524415887710d6002442d40618ae604a42b480eb0ab20a5414985750ab601842b64129849a052c0a380e7847a08ec23080e681d7052c0a380eb04aa15a2075c96304b204a42ad82750ad624542ba84250ae604dc0b4857108f20274039814506de051c2b083bb075a110429e84f104da03ac40a822f106103ae04e8573026e09640b4857108f201cc13a856b122a15d42128561075a110429e84f101d604a60a58145014e0a4c11040eb8ac209d42b5855b033e09ba004c191031e07b40f5814f029a0022039c073013b09d42b5856105060a042ba85370ab500ae015875c80e701cc2ad83b10ae615b41fa85370ae901ce1f9814b028a03ac2ba81290ab20a5411182290486095c126809d0ad202ac293855f0ab209d42b5855300561ad4039412981d624542ba40eb81d604a414283c48a67052c0a28226878b0fcc0a58145081a096c113428592c604a62b983f50ad9032e09480cb050909d60a58149051209d408883c504ed14ae13c82750a470e9439d4517834a2612289c9290c79143e19b833b0d4913ae27584c685170a2c4c84285850a24b2244c19f035a1ec209fc13f003a00e424443af80360ddc1d781548a1b120415342dd835e0b7209ec81302e604f2012c37b004908e602e810082db08e40b64297826e09640b4413182620a5c48e43c588be0aaa115c3c505b503ee07d822a85f30fa417c425584aa2492283c5070555) (ReplayFast.packedGroup 6 0xdca046c40701a101c600983a10016018403884e707760b4c21580dd011a0e4c1c5805f06e6041c23f845481bb0e841dd842b001601840e181c50702142c06e8107030e07e4111408d811a11fc283847102c5041e224812281bb0e54083845c811b0a9422e81150a1101c600983a1077606b40d5800b0f920b14170874706a2098403e85c0802706ac136400b801613f4005801304be04e4155841f01ba23e403881a10366208439d8257090501c600980dd11f2097c00581390556107c42081a5103205cc39d8041032e20dc24181710eba01c406688390a560f4410187e10032023441a40dd84be002c09c82ab083e149c12b84bc801703741c6848500be0f5c06e838d00be004c00582d10055002e49a81110742002c13784f281e720dc16b8834805700ac0d081b10f29037612f82570b1d004e12f825704be004c06e80f306fa1cec1b383a5020e0bbc1ca40dd84be06bc0cf81ab10e603740cc813909fa149c155812b083e0e520ccc19f0356245c3b5817f00fa1662009c1ad035e06ac00987cf00ea0e84022819904de25ec12b85270b1d09be0308385090a0f4c13841fb87a609d2005c38100c201d41d0800b008a06641b981fb085e09e212fc47d04bd09863e387c505ae1f2212fc26f04c2097c1c8879108ba25ec1da88f884bf0984137825f035e06b41c8879108ba25ec1da87ce84df09bc12f881903461e6c0d282d1108109be0cf825f035e21cc136c2d10025097e0d881a1035609b43ca81b31042097c243894d0f220a94153845d0222117c16982cb103e0cc42fc875901922072136c47d04c209bc1c7826104de09b41d0819900ea011402f827580c20e1c1ea827182160dca137c26d074211741dd426d88fa13943c883b484c312fc2c7425f84be06ac0d081b30362205c41880f30f31097e415819f035e06b4435889101e61eea12ac0e5065d0946223811c849f10b41964243887e10f446f4239835a08e41ad8242848b0ddc1bc880c847301ec00e82710471090e03d8039094208e211ec3d105b908ee05c8318847300742694221878208f210ac8a1111e10fc45141ed909a212c21f8838832b10b4198418f81c600520bbc01711f505be08a85488147028c065416b86fe18b2013c029004e02820b1c42b051a115205dc24f017501ce0398163019203143ef41638eb6031c3a74073853e1d82006c00d00e5057e00682f88297003418d412f801a0fb2092c00d07d1048e00683e0824300340b7411d801a1a7a08bc00d07d5024600680908217003449c4109801a23da083c00d09bd0346006842681430034092408d85ae008c1ef82e681070d7c15c400d8142020c006808d059e1aaa046c00d021202840688082801b04240508083020e11bc006824308ca02342108121022e035408e408d821202340508083020f0b3416182cf0e6e1c8436784310e5502360838109001a090c090811701aa028404182f30302006c1a4834d059e0b340f5808d09b21b2c0dd871a811b003408481810036126c24b84ad098e0a6c371808d0e65041e0068243022e02840418465020e0aa2084c00d0486042409081170d5e035437980c9021609b437583150bed042e08486af00321bcc00680c90486048408b80d502161bc4180808d0956147410a40d185861adc12286c108621ae203fc2d70b810036006872b02121bcc050808304de1b3c03f82c30e4101fe050808308620b3439b400d83da003403f86c3083a04841a4834d022e0b640c8407f82121abc0908349069a045c03f86ad01a20c3400f819102c60e3434c812307ba0f6c11d412382121abc1bc842307ee14bc26781df02ad01fe08486af06f20bd435d83db05fe01fc1fb852f099e042435780a101060b3c16686ab0fee1b0203fc0a101060fcc235846506920d341a58163041e04ba006c1ed001a01fc08480a1010611ac090846506920d3408b834b0322034412e80a7041e085c11083450dea05dc22983b912461bf203fc3f303da0284041846b08ca0d241a5807f041e048c097c0a7068a0b34229412383da003408ec349069a064203fc00d02420d241a6811701a20642006c10908d60474128825f00fe08e41ae83d9025e0f741ed838902460954062824d04c21c0437c814b0402057c0b5818f001a06540ff4261869a0d2c2ff82fb068e1bda12ac34d06961b5a091c2f504061c0203fc1090142020c03f8255042e048c37a407f80fe098413a407f821201fc20e86f480ff0284041807f042e048e16182cf059a1cbc39386d308621cf203fc2610142020c12a80c5059e26340508083059e0b0c0918117069e107438e87270e5e01fc2be4255883a1b9211cc1090142020c11c82ff061a0b0c167826d04aa1b1436e86db086225f212ac0a104aa020a136c6f105ea1b5211cc10904da09bc11c4275818a25c2137c0a1059e020a136c41500360de41fb852f099e05fc0ab425585ea0b3439487330e3e10c4366410b88ca0d241a6846f05e6042a126c01b129507b608486e90142020c16182cd059e1c0c38486c908621c12084c10903d9091605082cd010508f61db83d684770d341a586b1096e1aea10ac215064d08e635786c70142020c0918117069e0b0c377807f0dda1bac03c84e084430d241a685130c8906560ca827a842b1bc418a86ea842306bc0bf83ae821b01f4086412f87b6)))) (q (q (ReplayFast.packedGroup 6 0x1a4057823e80d30344005803d07420e44144806881a300f400582890f5d01ce03981ad01be0342020c20d008102b6168803c80e3047c11b81ce807b00f405680d7005201c2034c19d08160e0403440ad81b202b2051c029014502b601e802903c60e34014803d00be0bbc0f1403d872600f2020c21901a500f6056825701ba010401e8101016e062c0e1826b072200a400582890fd2116c25c80d3034e124410e841702910376020803d0972010401e839104d61414064808c807b02dc005802900be00f4149805c8083002c01480b7030a037402f81cf043205bc1c88041011b00a404640dd8526148205bc0ad016d036e09b89071232042a05dc02901c902de014839101c9010602080dc8123042c0c54033897a112c019402980520202019c033097900a64878028806709441ca402980520244019825b00160a5414482a3016e04a407481df03a219d205bc0b7023a0e5205bc435072902461688064801b0dcc031800d013501961de82ee8067243c0198029096a0f0c25e815b09061cec079848701b6060c07440298102002c014820f0052002c4878207043204e44cc8461019a075c0c5810b016e08fa020c0df036a0102014c0810052098c0eb805706a900a612b890f0052062c0eb899908c204e406680570176042a014c2d10fb604e40b481d700160a240c2820501ce0e2c4a98487020601942da81d5012200a42f640918b6a075433b80f70bd9019609c808500ca121c1e182c7059e024409181118d2a143c34b4103827205a400582890526061410280e712a6121c08181110052010406380c9034a1d42088c5fb03aa1752081c4870fb6040c0888618824721d40d288e68223175c123860e82170e04090410987520dfa083c4d512a1040e43681a5114d03de123866881e703cc437819f106103ce0d789a281d3190c0ea862881cb269c0f081d50b6500a63b481a50051036e06d81af133d028e11881dd014501c6038859903c2190a03dc07b00fa1d040cf874280430974010400180ee0002020c0410eaa031c3c640df8f1e1cfc063874a81bb03440da802881a31e3c3a240cf883225ea057c411081e0dca004c1bf0012064c13980af0141028e2df8580812310b40728330811b17ec0f0858080ff13cc0e5404d89220532015c4890f4a068c40e402784e601144bf4021822a047c05180ce801700840ad800a80430084013879080531fcc3bb80c5114d009e0c4800a80430e441c9800b031211f4048805f054a04540e7814f08ba044c15384610482117c23a81270952245c0158027009a0082013c9170952002c0c4839108fa11741528127054e11d422f80910726017c08a81cf02261184120814f005600a44bd802701a2037c046807e805701741da802b0682013606f81d303c219d2015c04b00520eac16982bf01ba00ac02640df8b9607542bd82470b59037601485cb03aa00ac1d685b8809b074c33e860d009a19ca014c02901ba074c33e82870c1903762c582870ba503463be81b50e8d024648d800a811f0e0c0b6408d836a01dc3be407f80fa1f22013c027036606c43e04021804206840d887aa808303240618806805707840ea85870b7203dc2d8402983c207542c382870b71009e3dd81b5112100863dd81a310d5004e02b80ba8017002c00980d10026002c06c80210026002c1e3803d00c20e041ea81db022e048c014822900ba040c07e8027014a0052014c3c7095e033408584e68027002c0108029058e004c0df8041101e20dc41c802b1069010616881bf0366205442388f10056210a014c00b121e01fc0108013001600a40d081b3109a20843b183b500fa0b1c16782e3108e0104421402980fe0084009800b0eba20e4420807d034a0f4440c81c3076a00a43f082cf0b8a20fc185883c80ff0b44010402b85ae260428184ff092614440b081dd03be0b9a010c0211226002a010c013004206c43d088f900560e8400580610e821e7417087a500fa01fc1e383d507220e141b98123024a045c3d487a30f2e0c5417f808f13120acc28c822d09c601a40f8826912fd01fe3d082c507761e7c1a8807e80e3077c30f402180261e6c41c807b00e2203c47c875d004205e42228495058a122c41a80f312f101c6009875d002620e43cd801700ee23e4015800b106a0b84011808d005a125424584fb00e20d7c162883701e6259a038c835056e0ad4189807101e50236009883500460abc3cd801700ee23e401583a100c20e041b9800b038a05c40ef8183105608dc0468117024a052c412883b00e2050c047883701e600e41738511091d023620f83d5124501c6023839f0fd20b2407440138016243c0d781ab033e004c43981ad0f9e002c3be88b700fa0ed416382cf05c622bc45b88ab008304cc03f40298082042408180290121004e005806100260e8403883c7011a139c1ea80dd0e9a046c085838506e503761ea804109ce0f1c1d0806107020dcc08580cd01be0172046c00b00e20234068c74d022a24d2046c00b00e2004c0d581ad07aa0f1c1d0806107020dcc09187d106f204943e581170f6e023416682c50f9a1f1c18182f10e8e146400d84b2811b06b40d5817f0e8d01c6005807100ce01840468509039e017c1e483fb04a60202046c07100260e840058061038a0e041dd808d072a02040b380cd09ce010448f801503fa) (ReplayFast.packedGroup 6 0x592031c22912ae0892025c20d001605140318067040a056c167811b023e026c175827f022a0f0c13289990a02121c22f82c70662040409681130096047432d84d7013e0c4407c84bb0a35019e10c811512ae0a92032c98700490006000896f02ed017e03b807d0fad013e03e85a8806b00d404e830f060a238a010c023004100de03380b6805703ac015833501e61a3417286a2806b0274065402d844e03ec4ad4003809e000c01a87570ff2008c3ff807d12ae1f9400d810d005a0d6424a848b006d013e00180350ff21ffc3ab804f12ae1f92027c023048a043201bc2b505ae0192001c8090eae1fd406480d30ffe000c005803701020b4440683d10bd100de3ff875700fa002c40487f50192034c2bc40358eae00d40bf87e4806b05c40ad40218072005c03c805f0c39000e3ab80690f2601dc00b800b008e20341e780030fca05fc1228323099a132425384dd011a06fc1088037009e0e5c3f580350335000e3ff87570ff2008c034879300ee005c0058047101a0f3c01087fb0586202c0018075005a126428882e880eb060c049406980161d5c00682c70ff61ffc03e87f90456086a032c2c50ff5017e27d848b00460b5c04182b480ab015402e8233026e084c10c82a480ab08641098790802b005405c80bd00fd014e3fb84cd094e131427d801d073200e415d854500a60ca42264047872200c41dc800b070a00341c683d507a600444ab80d7076e0b3416282d100f6017c0928047006617f407980550b19011e1bf8316808b0de400d818102ad001e0058007105201143dc801d0ee205fc02384cd02a1011e02287b90ee201dc003882902fe12744418023088901163b8888300460114168888c808b001c414817f00160ddc0f4807d1111001e003888d008a255c243804707a22222023c00b0cc101160328007800e0b443dc4007801613e44ab80ad00d2010c27c804510d2255c43d8219000e1dc403b804702de07342d08295026e070409580b310b101a6006895710f601a425f80070ee2011e03b8958808b002c0ad8075006a01141e781710ee2005c03b804f0946136c0474045801625ec02280070532113c09680ed1115011603a804512f6171c3d789570016011c007822501c60d0c06881130151038e4ab887f12f6002c44580f1026204b2068c33f01fe222203ac07502b6061403940ad929a143401e40a383ea0642050c01d12be049a03fc31d06321184233833102bd01ce039804300fd01ce039815b014602b42318469079204bc07a83ff03f20a4422a85c70312034408c822512320282056c0a302b602b40e780e30242047c2e3897b026a086404d813b00f60f54092413b815a028c09080e302b6171c1c3897a826b028c1d080ad01c6171c0fd897a825f0f1c1ce412d81ae1822094c3930061039e073863c824f00740aa402f803600ba091c2d1059e1162090c00f03ee25fa08ec1130bcd045e17e830911a5044e09a8259025a0352059c0b312420482085c37903d104260058620820b00ac1fa80ea81cf039c32341038876040a05bc073016d03d61d180f4807711b401d410386ea06a2074c0e90c2500f616880d70016135c01e41018cca197c19c860881ff0b8c07b409584ae0252075c0eb0b8503de33085a705ca1962063c0c701921d4a07ac1c701e9012602480d480bf0da402f40cb900a23a418388e0812f025c11d40a3814609f406581c881e7170c2e783350b910286239810501fe0282074c61b066a1852073c33b0c0503163b980c50fe100c624380308163092c2758156806300c40738137120e035415680b108c6121427b81cf1262078a073c1150a7100c60ad803081bb020401ec5fd0b4d00c6018800b0c4200f406e81830079039602183d6806300c400581ea8063037c2a0803081bf002c26b40dd82fa1d8206cc4811321034613b82790326063a015c6a90b9e0b943494029805600a40dd81bd1071033e216832e800710fc078800281770da41ca40b78792073a057c00b031902b61f7893e814701cc1e5408f8016079a046c00b03c901ee0ed800d002101ce318801080e30ac409f406d80160572013c875118a219c46a8027119901a6242852c80bf049412740558f1605fc428404d88761e22006c13b00160e34242899909fa0804107805f02720e14066812d010a08842b1800c8087002c02a403d8eea05fc417403b88ce0422019c65b0cc60c7c32e402b8fae21340db88b680531e840dc87c8804f0e6c01d82d7091a2602010c2d7046a11dc173400b801600f401380210066096c03480210052009c005803d0066163c24082ad022a073414a839c8043009c01e802b016e151c231847f12f600840e6402b804e00f4005839300be02dc0158187039601fc146897a805702dc1c98043004e00a4005848700d214ec05689a900da0874214804d082e00aa036c02700e60232034c027007a002c14a897a8087002c106818500860e4c02f81cb090e009c05d4043807a033c013c297072201a401380ad001608340a6807b071a002c150820d004e02b401e83d306ae00ac05180430a7e147c038806d011e0c72034c03d07aa0ab408a8391004e14fc243804303a6110a021c0290b6607442cc4027807a002c03480d1004e0a840978043051225fa034c0d1007a0e841e983d5005200440b48113022a1d341c08373022e)) (q (ReplayFast.packedGroup 6 0x1fa40064009826e2534021800f023e00240e6400f826e0352006c03b01660e44069800b01ae25340018005800a03da003c05d000b006423e8005016604e44cc808103ae00f42308012800b04e400680808003000405b8003001e001c008843f11aa001410f81ed0372085c10a843f03da1e141bb8153099a127421f80c90036259445f4011801e001c0028217025222d4459877b001e001c002843707ce257443e88b1043e0bf40f683770036055c2628515131222a2002c005003e22e2007c019086e04a4162802b00c20b44023802c800f10dc03088b7000a085c10a800708060e3400780d904ce07ca007c8db11ae234417e847d006d001e002820b110e085c46d88d7086e0da41f283fd07c6234417e8007014e04cc04e849f0d360c4c12380bc800f035c03480cf1232009a000c0b700060b3400388c1001e0004008400f915210ec4614001859a001c46082cf05861f4c45d821f0001001e166800f11ae0b3c16187871192008c00388df00be087c057884c800f1f5c00b8023000e255c45180c909b2105c24d84ed0495001e3eb884d00520de400380a0801f0b34007803f0023087c16182cd059e00a43a487810ebe035c029400f80460b3c161801d002222b4463843b037a232c00c821f113201dc0078844803b1f543e4843b0fb200643de800b0192087c04787a080230b0c16782cd0002087c1098039002e0074010801109b10086459843b11b10076447843b0041004624c84a50105001e017800700e100060148039003202040288077000204a442485a5064a16aa003c0c1011223ca002c243013d000e05b8005000e0864424821d00161e0c45e802311b2042c00185fc801f03240874007841e04a4003800f01ae0642007c147001e0a4c0544007806a04a410c821d016a000c0d380d70065001605b8219041e08741038003000a218c008878311b222144248045045e131426880251179001600380050ee61d943b7877f0ebe1d24117801d004a050447f4005809223bc025882d10220014413404b86f2055c266849d0096217426c886080970de40ab84cb09da14a4266849d098a122c02580c909b205d4440404b86f221e444984c1049a0c844824049882e21743b98893105a23bc47f8379098a0934245899c800f22943c48865000e23bc11788c300ca136201fc787009a1dea01ec0cd121a024201dc06f05bd00de06b865b006e078405640378016169201ac0190062106409482c505a2011c04081d7005b25ec01e8137009100ae1688080801f003c04b40218f8600843bc402781c211cc12a401984ae02ca002c17b0192105c117824909d213bc043849d000a130a00ac16500ce0312008c775001600540188171113e01f444a8023003220bc0f483770021006600a8011112a00c40c2885f06f6008c00a889f00fa0e440b883d10a2e01b443681bf0a46254c00c8003019a082200ac027002a229a013c031072205c40058027105e1efc162889f0102226c11c82d501ae03da013c00b0f7e227c03c8015114e00c40c2808100e6168427a8419017100560188391113e020400c401185a2229a006c04b0109000e001800d058e0b3c168805700b600ac00a802706d60a540084027819a0d4c089838b04ae075c0ca8027030a00d40c880a3047600ec0f9802c806b06140b8835300ea0a5403440278136012c4844015800600ac030812301560046167835300b6015c1638113001a056c018848312460054008873b004d00ae1c980b2802b003405d8923006d000e001803f095202ca008c16b0c5a106c2414003816600ac01f8393007a05c41678123006a0044001801511662354027843d12ae05942fa40158726002c06b84d6802300fc0b88393007a00ac01a801100aa013c00a8092809f22cc46b88490206236201ac2cf058e004401a8055009e22cc46a88d71092231c46c843d0f0606e41cc807a809f0b3c00a81f3022e233c17f88dc806b00d4031402b807e0b3c1638391009e00ac0318059006b00d404c829d07e20bdc2a1841303fd016649980ea80570e4c01f801100aa00ac04a8015859e0b1c04e80a501fa016400a402b80aa00fc09182cf058e0e4c1c8838b009e0254008813301fa12440ca8105005623a2013c191004d00ee01d862c804f04f40738026807f0a4c16782d1076a0b1c01f804f01660a5406b801102e20e441c5839304ae0654034807f030a002c07b88dd1142236c3c2884b11aa105c1ba801b019202c203fc18b004e010406f404f858e010c16d401f887222d200cc00b07a2013a001c2d111be00644278003003e22e40dc82cf058e23740ac88ca80331e244ab88a50306031c0018019018601fc102891b000e2194045822f0196125405f40cb89a2021c1b0894480ff031c4ab82cf1172000c00588dd01de01fa063c95700aa086423e40bf92ca230a05ec10703dd02e6046897a816f05c4059c00b0166035c31040b3816602dc06b800b12d502de48780d7021202cc06b800b03b2193a059c0ad011b121404640ad8016035c330409f91b610ec46e409d8a96064204dc2570315024e05f80a8811f0ddc017407b803601ea046c04701c9020e005817680ff1e44096407b86ee0eca010c8a5113a008444b403580f600d41e6800280f700d406580030606200203ac8d5119a239c11e885080d304440744067818e) (q (ReplayFast.packedGroup 1 0x372000c0d70016000400a85e68003035c0008003001611743324005811a0012004c0b304ba02cc4a680410012036c0c54009801e0024021811f039a) (ReplayFast.packedGroup 0 0x64004850100620e4c06b800100160014035800709ae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13249 : (runProg 6 (evenMask 217) (s13249,get4 s13249 0) p13249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h48 h86 h88 h90 h96 h98 h100 h102 h104 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u114 := (R u102 (R u100 (R u98 Z1750 98) 100) 102)
  have u66 := (R u102 (R u100 (R u98 Z1751 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u100 (R u98 Z1847 98) 100) 116)
  have u108 := (R u116 (R u100 (R u98 Z1858 98) 100) 116)
  have u68 := (R u116 (R u100 (R u98 Z1860 98) 100) 116)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s13249 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7158 u108 108),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u90 Z1315 90),(R u90 Z3004 90),Z5058⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z7598 u99 99) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,Z1508,(R u127 (R u96 Z3297 96) 127),(R (R Z5689 u48 48) u106 106)⟩,⟨Z705,Z2140,Z3649,Z6428⟩,⟨Z984,(R u116 (R u113 Z2624 113) 116),(R Z4747 u48 48),(R (R Z6856 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7200,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u90 Z1335 90),(R Z3120 u108 108),(R (R Z5204 u48 48) u86 86)⟩,⟨⟨(R Z483 u26 26),(R Z7669 u104 104),(R Z483 u26 26),(R Z483 u26 26)⟩,(R u96 Z1644 96),Z3372,(R Z5859 u48 48)⟩,⟨(R u79 Z753 79),Z2246,Z3763,(R Z6612 u108 108)⟩,⟨(R u24 Z1078 24),(R u113 Z2733 113),(R Z4784 u86 86),(R Z6910 u104 104)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7246,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1392 u95 95),Z3199,(R Z5299 u48 48)⟩,⟨⟨Z565,(R (R Z7780 u99 99) u104 104),Z565,Z565⟩,(R Z1923 u97 97),Z3465,(R Z6024 u68 68)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u102 Z2389 102),Z3879,(R Z6714 u68 68)⟩,⟨(R u24 Z1130 24),(R u127 Z2834 127),(R Z4879 u48 48),Z6980⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z7363 u99 99) u104 104),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u90 Z1436 90),(R u127 Z3249 127),(R (R Z5412 u48 48) u86 86)⟩,⟨⟨(R u79 Z648 79),(R Z7833 u108 108),(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z2028 u99 99) u104 104),Z3560,(R Z6152 u108 108)⟩,⟨Z940,(R u49 Z2515 49),(R Z4254 u86 86),(R (R Z6759 u68 68) u108 108)⟩,⟨(R u24 Z1198 24),(R u113 Z2940 113),Z4934,Z7042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7166 u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u90 Z1323 90),(R u127 Z3049 127),(R (R Z5084 u48 48) u86 86)⟩,⟨⟨Z406,(R Z7617 u104 104),Z406,Z406⟩,(R u96 (R u90 Z1527 90) 96),Z3317,(R (R Z5819 u48 48) u106 106)⟩,⟨Z720,Z2148,Z3683,Z6488⟩,⟨(R u116 Z1011 116),(R u116 (R u100 Z2681 100) 116),(R Z4764 u48 48),(R (R Z6868 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7226,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u90 Z1339 90),(R u127 Z3152 127),(R Z5218 u48 48)⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R (R Z7698 u99 99) u104 104),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,(R u96 (R Z1655 u95 95) 96),Z3380,(R Z5870 u48 48)⟩,⟨(R u15 Z759 15),Z2295,Z3823,(R Z6632 u104 104)⟩,⟨Z1085,Z2750,(R Z4796 u86 86),Z6916⟩⟩,⟨⟨⟨Z244,(R (R Z7273 u104 104) u108 108),Z244,Z244⟩,(R Z1418 u26 26),Z3214,Z5310⟩,⟨⟨Z585,(R Z7801 u104 104),Z585,Z585⟩,(R u102 Z1958 102),Z3491,Z6056⟩,⟨(R u113 (R u65 Z856 65) 113),(R u127 (R u79 Z2437 79) 127),Z3884,(R (R Z6724 u68 68) u104 104)⟩,⟨(R (R Z1176 u88 88) u95 95),(R u127 Z2847 127),(R Z4894 u48 48),(R Z6985 u104 104)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z7422,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1447,(R u127 Z3254 127),(R Z5439 u48 48)⟩,⟨⟨(R u79 Z660 79),(R Z7845 u108 108),(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R (R Z2056 u36 36) u38 38) u48 48),Z3581,Z6188⟩,⟨Z951,(R u113 Z2531 113),Z4318,(R Z6781 u68 68)⟩,⟨Z1235,(R u113 Z2952 113),(R Z4949 u86 86),Z7070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7181 u104 104),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u90 Z1327 90),(R u127 Z3062 127),(R Z5168 u48 48)⟩,⟨⟨(R u65 Z434 65),Z7641,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u90 Z1533 90),Z3325,(R Z5833 u48 48)⟩,⟨(R u79 Z742 79),(R Z2158 u34 34),Z3691,Z6528⟩,⟨Z1032,(R u116 (R u100 Z2692 100) 116),Z4771,(R Z6896 u108 108)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z7236,(R Z166 u36 36),(R Z166 u36 36)⟩,Z1364,(R u127 Z3164 127),(R Z5243 u48 48)⟩,⟨⟨(R u79 Z543 79),(R Z7712 u104 104),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u49 (R u1 Z1678 1) 49),Z3434,(R Z5980 u68 68)⟩,⟨(R u96 (R u79 Z787 79) 96),Z2345,Z3854,(R Z6656 u108 108)⟩,⟨(R u24 Z1090 24),(R Z2777 u38 38),Z4808,(R Z6941 u108 108)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z7283 u108 108),(R Z271 u38 38),(R Z271 u38 38)⟩,(R u90 Z1424 90),Z3224,(R Z5324 u86 86)⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z7821 u104 104),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,(R u102 (R u98 Z1969 98) 102),Z3498,Z6088⟩,⟨(R Z885 u26 26),(R (R Z2501 u104 104) u108 108),(R Z3986 u86 86),(R Z6733 u68 68)⟩,⟨(R u24 Z1183 24),(R u24 Z2875 24),Z4901,Z6991⟩⟩,⟨⟨⟨Z353,(R Z7437 u104 104),Z353,Z353⟩,Z1478,(R u127 Z3260 127),(R Z5491 u106 106)⟩,⟨Z691,Z2108,Z3589,Z6212⟩,⟨Z970,(R u113 Z2538 113),Z4358,(R Z6817 u68 68)⟩,⟨(R Z1260 u26 26),(R u113 Z2958 113),(R (R Z5038 u48 48) u106 106),(R Z7111 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7191,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u90 Z1331 90),Z3094,(R Z5188 u48 48)⟩,⟨⟨(R u65 Z452 65),(R Z7660 u104 104),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u90 Z1545 90),Z3353,(R (R Z5847 u48 48) u106 106)⟩,⟨(R u79 Z747 79),(R (R Z2237 u99 99) u108 108),Z3706,(R Z6588 u99 99)⟩,⟨(R Z1071 u86 86),(R u49 Z2706 49),(R Z4780 u48 48),Z6905⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7241 u104 104),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1376,Z3194,(R Z5288 u48 48)⟩,⟨⟨(R u79 Z551 79),(R Z7717 u104 104),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1894 u38 38),Z3454,(R (R Z6004 u68 68) u104 104)⟩,⟨(R u96 (R u79 Z792 79) 96),Z2358,Z3866,Z6696⟩,⟨Z1094,(R u102 Z2793 102),Z4812,Z6970⟩⟩,⟨⟨⟨(R u102 Z282 102),Z7331,(R u102 Z282 102),(R u102 Z282 102)⟩,(R u96 (R u90 Z1432 90) 96),Z3228,(R (R Z5393 u48 48) u86 86)⟩,⟨⟨Z618,(R (R Z7826 u104 104) u108 108),Z618,Z618⟩,Z2002,Z3506,Z6124⟩,⟨(R Z889 u26 26),(R u49 Z2509 49),Z4062,(R Z6749 u68 68)⟩,⟨(R u24 Z1189 24),Z2912,(R Z4921 u86 86),(R Z7021 u104 104)⟩⟩,⟨⟨⟨Z366,(R Z7571 u104 104),Z366,Z366⟩,(R Z1496 u95 95),(R u63 Z3269 63),(R Z5505 u48 48)⟩,⟨Z696,(R (R Z2134 u97 97) u106 106),Z3620,Z6272⟩,⟨(R u24 Z976 24),(R u49 Z2550 49),(R Z4735 u86 86),(R Z6828 u68 68)⟩,⟨(R u90 Z1268 90),(R Z2990 u26 26),(R Z5047 u48 48),(R Z7144 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z7159,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u90 Z1317 90),(R (R Z3012 u106 106) u114 114),(R Z5069 u48 48)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z7604 u99 99),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,Z1509,(R u127 Z3298 127),(R Z5698 u48 48)⟩,⟨Z708,Z2142,Z3651,Z6464⟩,⟨(R u24 Z987 24),(R u113 Z2635 113),Z4748,(R (R (R Z6864 u68 68) u104 104) u108 108)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7201,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u90 Z1336 90),(R u63 Z3127 63),(R Z5205 u86 86)⟩,⟨⟨(R u90 Z488 90),(R Z7671 u104 104),(R u90 Z488 90),(R u90 Z488 90)⟩,(R u96 Z1645 96),Z3373,(R Z5863 u48 48)⟩,⟨(R u79 Z755 79),Z2252,Z3773,Z6616⟩,⟨(R u24 Z1079 24),(R u113 Z2739 113),(R Z4791 u86 86),Z6911⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7263 u99 99),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1394,Z3200,(R Z5307 u48 48)⟩,⟨⟨Z579,(R (R Z7781 u99 99) u104 104),Z579,Z579⟩,(R u102 (R u98 Z1955 98) 102),Z3467,(R Z6028 u68 68)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u102 Z2394 102),Z3880,(R Z6716 u68 68)⟩,⟨Z1167,(R u127 Z2837 127),(R (R Z4885 u48 48) u106 106),Z6981⟩⟩,⟨⟨⟨(R u79 Z328 79),(R (R Z7378 u104 104) u108 108),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u96 Z1437 96),(R u127 Z3250 127),(R (R Z5413 u48 48) u86 86)⟩,⟨⟨(R u79 Z656 79),(R Z7836 u108 108),(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z2029 u99 99),Z3561,Z6164⟩,⟨Z941,(R u49 Z2518 49),(R (R Z4298 u48 48) u86 86),(R Z6762 u68 68)⟩,⟨(R u24 Z1201 24),(R u113 Z2943 113),(R Z4937 u86 86),(R Z7048 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7169,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u90 Z1324 90),(R u127 Z3050 127),(R Z5098 u48 48)⟩,⟨⟨(R u1 Z414 1),Z7629,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 Z1529 96),Z3318,(R Z5824 u48 48)⟩,⟨Z721,Z2149,Z3684,Z6504⟩,⟨(R (R Z1017 u68 68) u88 88),(R u116 (R u100 Z2683 100) 116),Z4765,(R (R Z6874 u68 68) u108 108)⟩⟩,⟨⟨⟨Z158,Z7227,Z158,Z158⟩,(R u90 Z1340 90),(R u127 Z3154 127),Z5219⟩,⟨⟨(R u15 Z518 15),(R Z7703 u99 99),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u96 (R (R Z1656 u88 88) u95 95) 96),Z3413,(R Z5956 u68 68)⟩,⟨(R u15 Z760 15),Z2300,Z3830,(R (R Z6636 u104 104) u108 108)⟩,⟨(R u24 Z1087 24),Z2753,(R Z4797 u86 86),Z6934⟩⟩,⟨⟨⟨Z247,(R Z7274 u104 104),Z247,Z247⟩,(R (R Z1420 u26 26) u32 32),Z3218,Z5311⟩,⟨⟨Z586,(R Z7802 u104 104),Z586,Z586⟩,(R u102 Z1960 102),Z3493,(R Z6068 u99 99)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u127 (R u79 Z2443 79) 127),Z3885,(R (R Z6726 u68 68) u108 108)⟩,⟨(R (R Z1177 u88 88) u95 95),(R u127 Z2850 127),(R Z4898 u48 48),Z6986⟩⟩,⟨⟨⟨(R u79 Z341 79),Z7423,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1466,(R u127 Z3255 127),(R Z5450 u48 48)⟩,⟨Z671,Z2083,Z3582,(R Z6200 u99 99)⟩,⟨Z965,(R u113 Z2533 113),Z4322,(R Z6782 u68 68)⟩,⟨Z1247,(R u113 Z2953 113),(R Z4959 u106 106),Z7081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7183 u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u90 Z1328 90),(R u127 Z3063 127),(R (R Z5174 u48 48) u106 106)⟩,⟨⟨(R u65 Z437 65),(R (R Z7653 u99 99) u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 (R u90 Z1538 90) 96),Z3328,(R Z5834 u48 48)⟩,⟨(R u79 Z743 79),Z2189,Z3696,Z6532⟩,⟨Z1063,(R u116 (R u100 Z2693 100) 116),Z4772,Z6900⟩⟩,⟨⟨⟨(R Z167 u36 36),Z7237,(R Z167 u36 36),(R Z167 u36 36)⟩,Z1366,(R u127 Z3166 127),Z5245⟩,⟨⟨(R u79 Z544 79),(R (R Z7713 u104 104) u108 108),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u49 (R u1 Z1679 1) 49),Z3437,(R Z5984 u68 68)⟩,⟨(R u79 Z788 79),Z2348,Z3858,Z6668⟩,⟨(R u24 Z1091 24),(R Z2778 u38 38),(R Z4809 u48 48),Z6944⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z7285 u108 108),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u96 Z1425 96),Z3225,(R Z5346 u86 86)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z7822 u104 104),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,(R u102 Z1970 102),Z3500,Z6100⟩,⟨(R Z886 u26 26),(R (R Z2502 u104 104) u108 108),Z3990,(R (R Z6741 u68 68) u104 104)⟩,⟨(R u24 Z1185 24),(R u116 Z2886 116),Z4902,(R (R Z7002 u99 99) u104 104)⟩⟩,⟨⟨⟨(R u24 Z356 24),Z7442,(R u24 Z356 24),(R u24 Z356 24)⟩,Z1481,(R u127 (R Z3263 u95 95) 127),Z5500⟩,⟨Z692,(R (R Z2130 u97 97) u106 106),Z3591,(R Z6216 u108 108)⟩,⟨(R u24 Z971 24),(R (R u113 (R Z2540 u97 97) 113) u114 114),Z4362,(R (R Z6822 u68 68) u104 104)⟩,⟨(R u90 Z1264 90),Z2965,(R Z5039 u106 106),Z7116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7195 u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u90 Z1332 90),(R u116 Z3106 116),(R Z5189 u48 48)⟩,⟨⟨Z455,(R Z7662 u108 108),Z455,Z455⟩,(R u63 (R u15 Z1569 15) 63),Z3355,(R (R Z5848 u48 48) u106 106)⟩,⟨(R u79 Z748 79),(R Z2238 u108 108),Z3715,(R Z6596 u99 99)⟩,⟨(R Z1072 u86 86),(R u49 Z2719 49),Z4781,Z6906⟩⟩,⟨⟨⟨(R u1 Z213 1),Z7242,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1388 u95 95),Z3195,Z5290⟩,⟨⟨(R u79 Z555 79),(R (R Z7769 u99 99) u104 104),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1896 u38 38),Z3458,(R Z6008 u68 68)⟩,⟨(R u79 Z793 79),Z2367,Z3868,Z6700⟩,⟨Z1095,(R (R Z2801 u86 86) u114 114),(R Z4834 u48 48),Z6971⟩⟩,⟨⟨⟨(R u102 Z288 102),Z7332,(R u102 Z288 102),(R u102 Z288 102)⟩,(R u96 (R u90 Z1433 90) 96),Z3229,(R (R (R Z5399 u48 48) u86 86) u106 106)⟩,⟨⟨(R u15 Z621 15),(R Z7828 u104 104),(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z2024 u99 99) u104 104),Z3546,Z6140⟩,⟨(R (R (R Z913 u66 66) u86 86) u114 114),(R u49 Z2510 49),Z4130,(R Z6752 u68 68)⟩,⟨(R u24 Z1192 24),(R u49 Z2920 49),Z4922,(R Z7029 u108 108)⟩⟩,⟨⟨⟨(R u24 Z369 24),Z7577,(R u24 Z369 24),(R u24 Z369 24)⟩,(R Z1497 u95 95),(R u127 Z3291 127),Z5506⟩,⟨Z697,(R Z2135 u97 97),Z3642,(R Z6276 u108 108)⟩,⟨Z978,(R u49 Z2610 49),Z4736,(R (R Z6832 u68 68) u104 104)⟩,⟨Z1274,Z2992,(R Z5051 u48 48),Z7151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7163 u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u90 Z1319 90),(R u63 Z3025 63),Z5070⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R (R Z7613 u104 104) u108 108),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,Z1510,(R u127 (R u96 Z3299 96) 127),(R Z5702 u48 48)⟩,⟨Z710,Z2143,Z3661,(R Z6468 u104 104)⟩,⟨(R u116 Z1000 116),(R u116 (R u100 Z2679 100) 116),Z4751,(R (R Z6865 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7216,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u90 Z1337 90),(R u63 Z3128 63),(R Z5206 u86 86)⟩,⟨⟨(R u90 Z491 90),(R Z7672 u104 104),(R u90 Z491 90),(R u90 Z491 90)⟩,(R u96 (R (R Z1653 u88 88) u95 95) 96),Z3375,(R Z5865 u48 48)⟩,⟨(R (R u79 Z757 79) u95 95),Z2258,Z3813,Z6624⟩,⟨(R u24 Z1080 24),(R u113 Z2744 113),(R (R Z4792 u86 86) u106 106),(R Z6912 u108 108)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7265 u104 104),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1402,Z3201,(R Z5308 u48 48)⟩,⟨⟨Z580,(R (R Z7787 u99 99) u108 108),Z580,Z580⟩,(R u102 (R u98 Z1956 98) 102),Z3488,Z6032⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z2397 u106 106),Z3881,(R Z6719 u68 68)⟩,⟨Z1168,(R u127 Z2840 127),(R Z4886 u106 106),(R Z6983 u99 99)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z7382 u104 104),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u96 Z1438 96),(R u127 Z3251 127),(R (R Z5414 u48 48) u86 86)⟩,⟨⟨(R u79 Z657 79),Z7839,(R u79 Z657 79),(R u79 Z657 79)⟩,Z2040,Z3572,Z6168⟩,⟨Z948,(R u49 Z2524 49),(R Z4302 u86 86),(R (R Z6772 u68 68) u104 104)⟩,⟨(R u24 Z1205 24),(R u113 Z2946 113),(R (R Z4945 u86 86) u106 106),Z7052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7172,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u90 Z1325 90),(R u127 Z3056 127),Z5099⟩,⟨⟨(R u1 Z415 1),Z7632,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u96 Z1530 96),Z3320,(R Z5828 u48 48)⟩,⟨(R u15 Z726 15),Z2152,Z3688,(R Z6508 u104 104)⟩,⟨Z1025,(R u116 (R u100 Z2690 100) 116),(R Z4768 u86 86),(R (R Z6876 u68 68) u108 108)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z7231 u104 104),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1341,(R u127 Z3162 127),Z5220⟩,⟨⟨(R u15 Z519 15),(R Z7705 u104 104),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u96 (R (R Z1657 u88 88) u95 95) 96),Z3417,(R Z5960 u68 68)⟩,⟨(R u15 Z763 15),Z2342,Z3847,(R Z6640 u104 104)⟩,⟨(R u24 Z1088 24),Z2768,Z4800,Z6935⟩⟩,⟨⟨⟨Z261,(R Z7276 u104 104),Z261,Z261⟩,(R u96 (R u90 Z1421 90) 96),Z3222,Z5312⟩,⟨⟨Z588,(R Z7808 u108 108),Z588,Z588⟩,(R u102 (R u98 Z1967 98) 102),Z3495,Z6080⟩,⟨Z876,(R u127 (R u79 Z2446 79) 127),Z3915,(R Z6729 u68 68)⟩,⟨(R (R Z1179 u88 88) u95 95),(R u127 Z2852 127),(R Z4899 u48 48),Z6988⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z7429 u108 108),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1470,(R u127 Z3257 127),(R Z5484 u48 48)⟩,⟨Z689,Z2084,Z3585,Z6204⟩,⟨Z967,(R u113 Z2534 113),(R Z4342 u106 106),(R Z6791 u68 68)⟩,⟨Z1248,(R u113 Z2955 113),(R Z4962 u48 48),Z7106⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z7186,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u90 Z1329 90),Z3071,(R Z5183 u48 48)⟩,⟨⟨(R u65 Z440 65),(R (R Z7655 u99 99) u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 (R u90 Z1539 90) 96),Z3351,(R (R Z5839 u48 48) u106 106)⟩,⟨(R u79 Z744 79),Z2191,Z3697,(R Z6580 u99 99)⟩,⟨Z1064,(R u116 (R Z2695 u114 114) 116),Z4776,Z6902⟩⟩,⟨⟨⟨Z194,(R Z7239 u99 99),Z194,Z194⟩,Z1369,Z3175,(R Z5254 u48 48)⟩,⟨⟨(R u79 Z545 79),(R Z7714 u104 104),(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1788 u36 36),Z3451,(R Z5987 u68 68)⟩,⟨(R u79 Z789 79),Z2354,Z3861,Z6672⟩,⟨(R u24 Z1092 24),(R Z2779 u38 38),Z4810,Z6945⟩⟩,⟨⟨⟨(R Z273 u38 38),Z7292,(R Z273 u38 38),(R Z273 u38 38)⟩,(R u96 Z1426 96),Z3226,(R (R Z5348 u48 48) u86 86)⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z7823 u104 104) u108 108),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,Z1977,Z3501,Z6104⟩,⟨Z887,(R Z2504 u104 104),(R Z4034 u48 48),(R Z6746 u68 68)⟩,⟨(R u24 Z1186 24),(R u116 Z2896 116),Z4906,(R (R Z7017 u104 104) u108 108)⟩⟩,⟨⟨⟨(R u24 Z359 24),(R Z7479 u108 108),(R u24 Z359 24),(R u24 Z359 24)⟩,(R Z1494 u95 95),Z3264,(R Z5503 u48 48)⟩,⟨Z694,(R (R Z2131 u97 97) u106 106),Z3595,Z6232⟩,⟨Z972,(R u49 Z2546 49),Z4366,(R (R Z6824 u68 68) u108 108)⟩,⟨(R u90 Z1265 90),Z2977,(R Z5041 u106 106),Z7117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7197 u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u90 Z1333 90),(R u116 Z3112 116),(R Z5193 u86 86)⟩,⟨⟨Z459,Z7666,Z459,Z459⟩,(R u63 (R u15 Z1572 15) 63),Z3357,(R (R Z5849 u48 48) u106 106)⟩,⟨(R u79 Z750 79),(R (R Z2240 u99 99) u108 108),Z3726,(R Z6600 u99 99)⟩,⟨(R Z1074 u86 86),(R u113 Z2727 113),Z4782,(R Z6908 u99 99)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7243 u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1389 u95 95),Z3196,(R (R Z5294 u48 48) u106 106)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z7777 u99 99) u104 104) u108 108),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u102 Z1901 102),Z3460,(R (R Z6012 u68 68) u108 108)⟩,⟨(R u96 (R u79 Z794 79) 96),(R u102 Z2376 102),Z3873,Z6712⟩,⟨Z1096,Z2806,(R Z4845 u48 48),(R Z6975 u104 104)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),(R Z7336 u104 104),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,(R u90 Z1434 90),(R u63 Z3247 63),(R (R Z5404 u48 48) u86 86)⟩,⟨⟨(R u15 Z622 15),(R Z7829 u104 104),(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R Z2025 u99 99) u104 104),Z3547,(R Z6144 u104 104)⟩,⟨Z925,(R u49 Z2511 49),(R Z4190 u86 86),(R Z6753 u68 68)⟩,⟨(R u24 Z1194 24),(R u49 Z2921 49),(R Z4930 u106 106),Z7036⟩⟩,⟨⟨⟨(R u24 Z372 24),(R Z7581 u104 104),(R u24 Z372 24),(R u24 Z372 24)⟩,(R Z1499 u95 95),(R u127 Z3293 127),Z5507⟩,⟨Z702,Z2137,Z3644,Z6292⟩,⟨(R u24 Z981 24),(R u116 (R u113 Z2621 113) 116),Z4743,(R Z6837 u68 68)⟩,⟨Z1280,(R u90 Z2995 90),(R Z5052 u48 48),(R (R Z7153 u104 104) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7165 u108 108),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 Z1320 90),(R u127 Z3045 127),Z5071⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z7616 u104 104),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,Z1520,(R u127 (R u96 Z3300 96) 127),(R Z5818 u106 106)⟩,⟨Z716,Z2146,Z3663,(R Z6476 u108 108)⟩,⟨(R u116 Z1005 116),(R u116 Z2680 116),Z4753,(R (R Z6867 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7220 u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u90 Z1338 90),(R u127 Z3151 127),(R Z5215 u106 106)⟩,⟨⟨(R u90 Z497 90),(R Z7680 u108 108),(R u90 Z497 90),(R u90 Z497 90)⟩,(R u96 (R (R Z1654 u88 88) u95 95) 96),Z3378,(R Z5869 u48 48)⟩,⟨Z758,(R (R Z2264 u36 36) u48 48),Z3817,Z6628⟩,⟨Z1082,(R u113 Z2745 113),(R (R Z4795 u48 48) u86 86),Z6915⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7270,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1404,Z3212,(R Z5309 u48 48)⟩,⟨⟨Z581,(R (R Z7798 u104 104) u108 108),Z581,Z581⟩,(R u102 (R u98 Z1957 98) 102),Z3489,Z6036⟩,⟨(R u113 (R u65 Z853 65) 113),(R u63 (R u15 Z2421 15) 63),Z3882,(R Z6720 u68 68)⟩,⟨Z1171,(R u127 Z2841 127),(R Z4890 u48 48),Z6984⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z7388 u108 108),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u96 Z1439 96),(R u127 Z3253 127),(R Z5415 u86 86)⟩,⟨⟨(R u79 Z659 79),(R Z7844 u108 108),(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R Z2053 u36 36) u38 38),Z3575,Z6184⟩,⟨Z949,(R u113 Z2530 113),(R Z4310 u86 86),(R (R Z6774 u68 68) u108 108)⟩,⟨(R (R u24 Z1208 24) u32 32),(R u113 Z2947 113),(R (R Z4948 u48 48) u86 86),Z7056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7177,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u90 Z1326 90),(R u127 Z3057 127),(R Z5123 u48 48)⟩,⟨⟨(R u1 Z426 1),(R Z7636 u104 104),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u90 Z1532 90),Z3321,(R Z5832 u48 48)⟩,⟨(R u15 Z741 15),Z2155,Z3690,Z6512⟩,⟨Z1031,(R u116 Z2691 116),Z4769,Z6889⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z7233 u108 108),(R Z165 u36 36),(R Z165 u36 36)⟩,Z1343,(R u127 Z3163 127),Z5221⟩,⟨⟨(R u79 Z539 79),Z7710,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u49 (R u1 Z1675 1) 49),Z3433,(R Z5964 u68 68)⟩,⟨(R u79 Z786 79),Z2344,Z3849,(R Z6652 u104 104)⟩,⟨(R u24 Z1089 24),(R Z2776 u38 38),(R Z4806 u106 106),(R Z6939 u104 104)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z7277 u104 104),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u90 Z1422 90),Z3223,(R (R Z5323 u48 48) u86 86)⟩,⟨⟨(R Z612 u68 68),(R Z7819 u104 104),(R Z612 u68 68),(R Z612 u68 68)⟩,(R u102 (R u98 Z1968 98) 102),Z3496,(R Z6084 u108 108)⟩,⟨Z877,(R u127 (R u79 Z2447 79) 127),Z3982,(R Z6731 u68 68)⟩,⟨(R (R Z1180 u88 88) u95 95),Z2859,(R Z4900 u48 48),Z6990⟩⟩,⟨⟨⟨(R u79 Z346 79),Z7432,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1471,(R u127 Z3258 127),(R (R Z5490 u48 48) u106 106)⟩,⟨Z690,Z2107,Z3586,(R Z6208 u104 104)⟩,⟨Z969,(R u113 Z2536 113),(R Z4354 u48 48),(R (R Z6811 u68 68) u104 104)⟩,⟨(R Z1259 u26 26),(R u113 Z2956 113),Z4963,Z7107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7190,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u90 Z1330 90),Z3087,(R Z5187 u48 48)⟩,⟨⟨(R u65 Z441 65),(R Z7659 u99 99),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1542 96),Z3352,(R (R Z5843 u48 48) u106 106)⟩,⟨(R u79 Z746 79),(R (R Z2236 u99 99) u108 108),Z3704,(R (R Z6584 u99 99) u108 108)⟩,⟨(R Z1070 u86 86),Z2700,(R Z4777 u106 106),Z6904⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7240,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1375,Z3177,Z5256⟩,⟨⟨(R u79 Z550 79),(R Z7716 u104 104),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1789 u36 36),Z3452,(R Z6000 u68 68)⟩,⟨(R u96 (R u79 Z790 79) 96),Z2355,Z3863,(R Z6684 u108 108)⟩,⟨Z1093,(R u102 Z2782 102),Z4811,Z6960⟩⟩,⟨⟨⟨(R u102 Z277 102),Z7296,(R u102 Z277 102),(R u102 Z277 102)⟩,(R u96 (R u90 Z1431 90) 96),Z3227,(R (R Z5359 u48 48) u86 86)⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R (R Z7825 u104 104) u108 108),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,Z1978,Z3505,Z6120⟩,⟨(R Z888 u26 26),(R (R Z2505 u104 104) u108 108),Z4046,(R Z6747 u68 68)⟩,⟨(R u24 Z1188 24),(R (R Z2909 u88 88) u104 104),(R Z4917 u48 48),(R Z7020 u104 104)⟩⟩,⟨⟨⟨(R u24 Z365 24),Z7567,(R u24 Z365 24),(R u24 Z365 24)⟩,(R Z1495 u95 95),(R u63 Z3265 63),(R Z5504 u48 48)⟩,⟨Z695,(R (R Z2133 u97 97) u106 106),Z3613,Z6244⟩,⟨Z973,(R u49 Z2548 49),Z4734,(R Z6827 u68 68)⟩,⟨(R u90 Z1267 90),(R Z2989 u26 26),(R Z5043 u48 48),Z7127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z7198,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u90 Z1334 90),(R u116 Z3115 116),(R Z5200 u86 86)⟩,⟨⟨Z472,(R (R Z7668 u104 104) u108 108),Z472,Z472⟩,(R u63 (R u15 Z1573 15) 63),Z3359,(R Z5858 u48 48)⟩,⟨(R u79 Z751 79),Z2245,Z3756,Z6608⟩,⟨(R u24 Z1077 24),(R u113 Z2732 113),Z4783,Z6909⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7244,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1390 u95 95),Z3197,(R Z5295 u106 106)⟩,⟨⟨(R u79 Z557 79),(R (R Z7778 u99 99) u104 104),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u102 Z1906 102),Z3463,(R Z6016 u68 68)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u102 Z2388 102),Z3875,(R Z6713 u68 68)⟩,⟨Z1129,(R u63 Z2814 63),(R Z4876 u106 106),(R Z6977 u108 108)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z7338 u108 108),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u90 Z1435 90),(R u127 Z3248 127),(R (R Z5408 u48 48) u86 86)⟩,⟨⟨(R u79 Z647 79),(R Z7832 u104 104),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2027 u104 104),Z3553,Z6148⟩,⟨Z926,(R u49 Z2514 49),Z4194,(R (R Z6757 u68 68) u104 104)⟩,⟨(R u24 Z1195 24),(R u49 Z2932 49),(R Z4933 u48 48),Z7041⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u104 104),Z7587,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,Z1500,(R u127 (R u96 Z3294 96) 127),(R Z5647 u48 48)⟩,⟨Z704,Z2139,Z3645,Z6328⟩,⟨(R u24 Z982 24),(R u116 (R u113 Z2622 113) 116),(R Z4744 u106 106),(R (R (R Z6849 u68 68) u99 99) u104 104)⟩,⟨Z1287,(R u90 Z2998 90),(R Z5053 u48 48),(R Z7157 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13249 ok13249)
